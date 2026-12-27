import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31010 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391821) (lf 90117) (lf 90117)) (node (lf 11879702701) (lf 9150296715071022415900) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1107974028549603342) (lf 1728595) (lf 1728595)) (lf 111225898279995991730552880)) (node (node (lf 43432789794827) (lf 3252619) (lf 43432789794827) (lf 43432789794827)) (node (lf 16778772667) (lf 9297996769550045495326) (lf 16778772667) (lf 16778772667)) (node (lf 135804653068487) (lf 14094180434) (lf 135804653068487) (lf 135804653068487)) (lf 66528440393833)) (node (node (lf 100615985504407) (lf 878304192522305566) (lf 100615985504407) (lf 100615985504407)) (node (lf 2105505) (lf 9371927873127721943092) (lf 2105505) (lf 2105505)) (node (lf 16980353229) (lf 115458787917846) (lf 16980353229) (lf 16980353229)) (lf 115457138711704186097745982)) (node (node (lf 270365) (lf 1080980466318344259) (lf 270365) (lf 270365)) (node (lf 8560262142083443753096) (lf 9371927890719907987540) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803241) (lf 115462009143366) (lf 136905372803241) (lf 136905372803241)) (lf 3473689))) (node (node (node (lf 22541666230281) (lf 3391829) (lf 22541666230281) (lf 22541666230281)) (node (lf 64325524299813) (lf 9371765730346996776988) (lf 64325524299813) (lf 64325524299813)) (node (lf 8929206034056095482002) (lf 17247387674) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577880275)) (node (node (lf 927837191354310794) (lf 3391869) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12684992669) (lf 8043618178033072422952) (lf 12684992669) (lf 12684992669)) (node (lf 5973385241) (lf 1157554862176436328) (lf 5973385241) (lf 5973385241)) (lf 9445854496202495295672)) (node (node (lf 10268893321) (lf 918826688061136936) (lf 10268893321) (lf 10268893321)) (node (lf 11953868503918561476612) (lf 9372080996614564446262) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 17114587355) (lf 1126008766681628698) (lf 17114587355) (lf 17114587355)) (lf 2105597)) (node (node (lf 1491118) (lf 1144050653250650179) (lf 1491118) (lf 1491118)) (node (lf 1062970472298815684) (lf 9298276037806919712880) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 68726792233005) (lf 3260709))) (node (node (node (lf 1812045835) (lf 3490145) (lf 1812045835) (lf 1812045835)) (node (lf 1107989974287310998) (lf 8043735265026314502172) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14832804051) (lf 141302814277668) (lf 14832804051) (lf 14832804051)) (lf 139104933028021)) (node (node (lf 7674638256168252850316) (lf 819734301515366416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325179) (lf 9371783753541599313964) (lf 17114325179) (lf 17114325179)) (node (lf 67626341195859) (lf 107761266884616) (lf 67626341195859) (lf 67626341195859)) (lf 9372081034555501134010)) (node (node (lf 10404369013426366930954) (lf 927841584031490102) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 117661167575234) (lf 9372026955618059157562) (lf 117661167575234) (lf 117661167575234)) (node (lf 1056849) (lf 409636) (lf 1056849) (lf 1056849)) (lf 3449251)) (node (node (lf 1417261) (lf 9371864802941729341456) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 1157507576733286408) (lf 114912858267791) (lf 114912858267791)) (lf 1135039063399415980) (lf 3195187))) (node (node (node (lf 95118293049483) (lf 3244397) (lf 95118293049483) (lf 95118293049483)) (node (lf 16711622825) (lf 6862972508620426952734) (lf 16711622825) (lf 16711622825)) (node (lf 47834326425623) (lf 13154394180) (lf 47834326425623) (lf 47834326425623)) (lf 140204444672243)) (node (node (lf 98966516727954) (lf 878297595318222876) (lf 98966516727954) (lf 98966516727954)) (node (lf 1056817) (lf 8855337970971087274030) (lf 1056817) (lf 1056817)) (node (lf 6241869909) (lf 78068681228302) (lf 6241869909) (lf 6241869909)) (lf 114852675792886373586534460)) (node (node (lf 52228882915343) (lf 1135017065582231619) (lf 52228882915343) (lf 52228882915343)) (node (lf 119310502125765) (lf 9372081006510169096264) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445732885817342951584) (lf 14093533234) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293455)) (node (node (lf 7449468943) (lf 9372026936926361485336) (lf 7449468943) (lf 7449468943)) (node (lf 5436448841) (lf 10805673996) (lf 5436448841) (lf 5436448841)) (lf 140203907735727) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1204363) (lf 1204363)) (node (lf 11879686313) (lf 8043537106642709839900) (lf 11879686313) (lf 11879686313)) (node (lf 1522266157712302146) (lf 141297310908438) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 132507192107185)) (node (node (lf 9961593105864873598986) (lf 3375481) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8389107771) (lf 8043708244528061857822) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571270) (lf 17248878696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 66528306077785)) (node (node (lf 118209782210711) (lf 954849988058832926) (lf 118209782210711) (lf 118209782210711)) (node (lf 581699) (lf 8043618185729653817398) (lf 581699) (lf 581699)) (node (lf 6376087639) (lf 135249997512726) (lf 6376087639) (lf 6376087639)) (lf 140204578824415)) (node (node (lf 1319069) (lf 1144030862041055299) (lf 1319069) (lf 1319069)) (node (lf 59929625468941) (lf 9372062998708729348180) (lf 59929625468941) (lf 59929625468941)) (node (lf 136355549880488) (lf 134153707094086) (lf 136355549880488) (lf 136355549880488)) (lf 3375389))) (node (node (node (lf 9740205152083120300036) (lf 3424599) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16443220149) (lf 7822257242551085383708) (lf 16443220149) (lf 16443220149)) (node (lf 64327672045651) (lf 1056794) (lf 64327672045651) (lf 64327672045651)) (lf 68727597867093)) (node (node (lf 44531361898509) (lf 3506557) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228341815) (lf 9371864816135868874792) (lf 4228341815) (lf 4228341815)) (node (lf 14564384981) (lf 1157562558757945448) (lf 14564384981) (lf 14564384981)) (lf 68727731871803)) (node (node (lf 7969822190145161576584) (lf 1080956277062393896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 116561655931074) (lf 8043699252721969889338) (lf 116561655931074) (lf 116561655931074)) (node (lf 14967038111) (lf 15972810778) (lf 14967038111) (lf 14967038111)) (lf 3187075)) (node (node (lf 89464347826477860678565896) (lf 5829873768000938803216) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1062970472097415308) (lf 88520082333708) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1639378441399271468) (lf 3506473))) (node (node (node (lf 9597722763) (lf 3195235) (lf 9597722763) (lf 9597722763)) (node (lf 8120639541) (lf 8855419025868775440412) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771141) (lf 141300398063666) (lf 134704738771141) (lf 134704738771141)) (lf 1135043461982863540)) (node (node (lf 1728659) (lf 954842291477438480) (lf 1728659) (lf 1728659)) (node (lf 12819226783) (lf 9371900847131911159852) (lf 12819226783) (lf 12819226783)) (node (lf 12765696389844770185298) (lf 134149546344456) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 9372076526007534436538)) (node (node (lf 51129237069837) (lf 963872580610580538) (lf 51129237069837) (lf 51129237069837)) (node (lf 48933166964805) (lf 9371864833728054919240) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827025) (lf 14093533220) (lf 1827025) (lf 1827025)) (lf 3383707)) (node (node (lf 7315234853) (lf 9372062961325334003728) (lf 7315234853) (lf 7315234853)) (node (lf 131406606491791) (lf 17248092168) (lf 131406606491791) (lf 131406606491791)) (lf 1957999) (lf 3326259))) (node (node (node (lf 112710479126669) (lf 3342703) (lf 112710479126669) (lf 112710479126669)) (node (lf 67624059232283) (lf 9371756724247253647390) (lf 67624059232283) (lf 67624059232283)) (node (lf 103367511432038939215151126) (lf 1157552660737228868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204444672183)) (node (node (lf 116560313417880) (lf 900827138327379996) (lf 116560313417880) (lf 116560313417880)) (node (lf 1564849) (lf 9298086850338686091310) (lf 1564849) (lf 1564849)) (node (lf 6241820749) (lf 108861181181966) (lf 6241820749) (lf 6241820749)) (lf 139104664527037)) (node (node (lf 52231030431767) (lf 963882483530252364) (lf 52231030431767) (lf 52231030431767)) (node (lf 114912455614601) (lf 9150566957436944203852) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990851) (lf 16375513138) (lf 1990851) (lf 1990851)) (lf 3457297)) (node (node (lf 16040583343) (lf 6346391615862070296604) (lf 16040583343) (lf 16040583343)) (node (lf 5436416017) (lf 1098966829160628236) (lf 5436416017) (lf 5436416017)) (lf 140203773255855) (lf 3342661)))) (node (node (node (node (lf 872488965) (lf 3539279) (lf 872488965) (lf 872488965)) (node (lf 16174686353) (lf 9297933718055750565916) (lf 16174686353) (lf 16174686353)) (node (lf 118211795902611) (lf 1062938032812687382) (lf 118211795902611) (lf 118211795902611)) (lf 9445818464107210014896)) (node (node (lf 113811198713999) (lf 3473785) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107757) (lf 8855419026968287068190) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061472918) (lf 17248977012) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 113643749955258445950812216)) (node (node (lf 963870386419859607) (lf 981891931754414110) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1728707) (lf 9371864823832450269238) (lf 1728707) (lf 1728707)) (node (lf 6376054863) (lf 294938) (lf 6376054863) (lf 6376054863)) (lf 9445881521099197104318)) (node (node (lf 10773132750418941878276) (lf 1135026961187029059) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 100344827939109294114897932) (lf 9372062999808240975958) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 129756465823826) (lf 16040960235) (lf 16040960235)) (lf 3490077))) (node (node (node (lf 110512261177481) (lf 3440987) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424633258007) (lf 9150422815860589019164) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544200349672429731908) (lf 141303082745882) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1675407239156768820)) (node (node (lf 44533509398537) (lf 3408255) (lf 44533509398537) (lf 44533509398537)) (node (lf 4228309023) (lf 9298239969427482083368) (lf 4228309023) (lf 4228309023)) (node (lf 14564368585) (lf 1157562559026380908) (lf 14564368585) (lf 14564368585)) (lf 1702429936633724986)) (node (node (lf 32437539397643) (lf 1135001672419401772) (lf 32437539397643) (lf 32437539397643)) (node (lf 12027664488512367419458) (lf 9371873833230728282170) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 778333) (lf 1062964968028782618) (lf 778333) (lf 778333)) (lf 3252619)) (node (node (lf 15637881001) (lf 6862900443329807499280) (lf 15637881001) (lf 15637881001)) (node (lf 52232104501263) (lf 141301337702433) (lf 52232104501263) (lf 52232104501263)) (lf 139104127639757) (lf 3260715))) (node (node (node (lf 42333143965709) (lf 3342691) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639157) (lf 9372026939125384740892) (lf 12416639157) (lf 12416639157)) (node (lf 16443482325) (lf 141302814277682) (lf 16443482325) (lf 16443482325)) (lf 2023543)) (node (node (lf 14295441555) (lf 1116971880478695440) (lf 14295441555) (lf 14295441555)) (node (lf 516153) (lf 9298276000423524368428) (lf 516153) (lf 516153)) (node (lf 138003676356819) (lf 9395650572) (lf 138003676356819) (lf 138003676356819)) (lf 68727732019293)) (node (node (lf 12684861581) (lf 1116994970222878778) (lf 12684861581) (lf 12684861581)) (node (lf 57730333745223) (lf 9371909869724328706120) (lf 57730333745223) (lf 57730333745223)) (node (lf 1810641) (lf 16375513124) (lf 1810641) (lf 1810641)) (lf 3260681)) (node (node (lf 130304812884109) (lf 8043483061248158040088) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071978771065200782) (lf 1071945231127920648) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 69826438094895) (lf 3522871))) (node (node (node (lf 918820095555379338) (lf 3457393) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8254873651) (lf 7379535385880762466334) (lf 8254873651) (lf 8254873651)) (node (lf 135804250415303) (lf 1157562556342026308) (lf 135804250415303) (lf 135804250415303)) (lf 135805995245751)) (node (node (lf 47832447000599) (lf 963877533110681628) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548465) (lf 9372062977818008420398) (lf 1548465) (lf 1548465)) (node (lf 6241755165) (lf 10066542614) (lf 6241755165) (lf 6241755165)) (lf 9445872513899808129212)) (node (node (lf 86441664369572614550765582) (lf 1135019269370642508) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114912455598217) (lf 9372062994310682837068) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 108864805060676) (lf 66528037642281) (lf 66528037642281)) (lf 3211543)) (node (node (lf 3288719377) (lf 6862900449926877265948) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 17248141326) (lf 16174948559) (lf 16174948559)) (lf 1144046262788145326) (lf 3260743)))) (node (node (node (node (lf 4630618117) (lf 3277139) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 6862999529118679597084) (lf 1482805) (lf 1482805)) (node (lf 8929206034056162730178) (lf 1157559254720086038) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16577896691)) (node (node (lf 783713206245908618) (lf 3219847) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16980091067) (lf 9372026940224896368670) (lf 16980091067) (lf 16980091067)) (node (lf 8120901719) (lf 1157554860700041298) (lf 8120901719) (lf 8120901719)) (lf 136905641238745)) (node (node (lf 10330428900450345598984) (lf 1135014319085289502) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11953868503918762827842) (lf 9298140897932261146678) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6375989279) (lf 409626) (lf 6375989279) (lf 6375989279)) (lf 1056893)) (node (node (lf 1315079681447600132) (lf 1135039060579942512) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 130306960629957) (lf 9372026973210245202010) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 137453047332946) (lf 1941613) (lf 1941613)) (lf 3522847))) (node (node (node (lf 109962438246537) (lf 3375457) (lf 109962438246537) (lf 109962438246537)) (node (lf 16577405111) (lf 9371846795140289593372) (lf 16577405111) (lf 16577405111)) (node (lf 134704738771155) (lf 17247387684) (lf 134704738771155) (lf 134704738771155)) (lf 139104664576213)) (node (node (lf 79724190736521) (lf 3539327) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341855) (lf 8855220876281263800364) (lf 8523341855) (lf 8523341855)) (node (lf 16711884953) (lf 630578717978099720) (lf 16711884953) (lf 16711884953)) (lf 140204578791643)) (node (node (lf 50029859659787) (lf 1144009971319988270) (lf 50029859659787) (lf 50029859659787)) (node (lf 1468220762757849154) (lf 9150566947541339553850) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 761937) (lf 1099008059235991578) (lf 761937) (lf 761937)) (lf 3318163)) (node (node (lf 163831125229612) (lf 9371765723749927010320) (lf 163831125229612) (lf 163831125229612)) (node (lf 12322848423588720590862) (lf 134151224172660) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 139104396091565) (lf 3457327))) (node (node (node (lf 81000834017446539126980612) (lf 3260777) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416622761) (lf 8043537107742221467678) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254355) (lf 141304022384690) (lf 65426915254355) (lf 65426915254355)) (lf 1684415537923154006)) (node (node (lf 12147990681) (lf 711652308504789016) (lf 12147990681) (lf 12147990681)) (node (lf 499761) (lf 8043618181331607306286) (lf 499761) (lf 499761)) (node (lf 137453853442267) (lf 127552744914956) (lf 137453853442267) (lf 137453853442267)) (lf 114852675792889672658419804)) (node (node (lf 17044242358287) (lf 954873077803057219) (lf 17044242358287) (lf 17044242358287)) (node (lf 99135754527527676485877828) (lf 9298239987019668127816) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2105561) (lf 13153894450) (lf 2105561) (lf 2105561)) (lf 3244301)) (node (node (lf 1062952877965025420) (lf 8043618169236979400728) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436465229) (lf 1125988426656464904) (lf 5436465229) (lf 5436465229)) (lf 1648386740299874350) (lf 3440961))) (node (node (node (lf 1171471) (lf 3277173) (lf 1171471) (lf 1171471)) (node (lf 137451705696443) (lf 7896044219945569435678) (lf 137451705696443) (lf 137451705696443)) (node (lf 122609976631447) (lf 1062958374515998790) (lf 122609976631447) (lf 122609976631447)) (lf 1117028513516011702)) (node (node (lf 1252047979033116695) (lf 1080971123422527516) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1515681) (lf 9371846808334429126708) (lf 1515681) (lf 1515681)) (node (lf 16980353243) (lf 1125982378402283542) (lf 16980353243) (lf 16980353243)) (lf 69827243728991)) (node (node (lf 999903581619609742) (lf 1117005965339246659) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 128107132035209) (lf 9372026966613175435342) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361844068098088) (lf 130855037943876) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3326231)) (node (node (lf 7583703085) (lf 7822131141761518780444) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 1157554856136638478) (lf 14027432081) (lf 14027432081)) (lf 62129856946257) (lf 3424585))))) (node (node (node (node (node (lf 548869) (lf 3440973) (lf 548869) (lf 548869)) (node (lf 11879702697) (lf 9297870667660967264284) (lf 11879702697) (lf 11879702697)) (node (lf 50033618231379) (lf 1157560353694859278) (lf 50033618231379) (lf 50033618231379)) (lf 111225898279994892218925104)) (node (node (lf 43433863667727) (lf 3277175) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124085) (lf 9371783745845017919518) (lf 4094124085) (lf 4094124085)) (node (lf 122609976533143) (lf 14093918290) (lf 122609976533143) (lf 122609976533143)) (lf 66528440393817)) (node (node (lf 118208171548823) (lf 900806791725080606) (lf 118208171548823) (lf 118208171548823)) (node (lf 9445588753034933305504) (lf 9372026952319524274228) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 127553416003606) (lf 14832738461) (lf 14832738461)) (lf 115457138711701987074490430)) (node (node (lf 270361) (lf 1117009263874179139) (lf 270361) (lf 270361)) (node (lf 1679437) (lf 9298239993616737894484) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 127556637229126) (lf 132506789159081) (lf 132506789159081)) (lf 3490073))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 40133852274697) (lf 40133852274697)) (node (lf 11363716799950966136882) (lf 7379535384781250838556) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1744981) (lf 141300398063642) (lf 1744981) (lf 1744981)) (lf 16846315731)) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 16980091053) (lf 9297996775047603634216) (lf 16980091053) (lf 16980091053)) (node (lf 8120901705) (lf 1157559260223012968) (lf 8120901705) (lf 8120901705)) (lf 2056315)) (node (node (lf 14563877015) (lf 927833887450095656) (lf 14563877015) (lf 14563877015)) (node (lf 117111747322053) (lf 8043681238323460374586) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 14093533210) (lf 14967070879) (lf 14967070879)) (lf 2105593)) (node (node (lf 1384489) (lf 1144050657881211000) (lf 1384489) (lf 1384489)) (node (lf 990906280989720716) (lf 9372063014101892137072) (lf 990906280989720716) (lf 990906280989720716)) (lf 1639378441600868428) (lf 3309861))) (node (node (node (lf 106507) (lf 3514795) (lf 106507) (lf 106507)) (node (lf 3825655833) (lf 9371900838335818137628) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319301) (lf 141303082745892) (lf 134704470319301) (lf 134704470319301)) (lf 136905641074869)) (node (node (lf 7674638256168252850312) (lf 900799095143686160) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292335) (lf 9371864818334892130348) (lf 12819292335) (lf 12819292335)) (node (lf 52232909905947) (lf 108860778528776) (lf 52232909905947) (lf 52232909905947)) (lf 9372081034555501002938)) (node (node (lf 10404369013426501148682) (lf 1135014320695902262) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 117661570228418) (lf 9298276008120105762874) (lf 117661570228418) (lf 117661570228418)) (node (lf 106390194915959185433296928) (lf 129749620244516) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3482023)) (node (node (lf 3288703013) (lf 9371873810140984098832) (lf 3288703013) (lf 3288703013)) (node (lf 131406606491847) (lf 1157532865501102088) (lf 131406606491847) (lf 131406606491847)) (lf 1080994218401956012) (lf 3227955))) (node (node (node (lf 112710479093899) (lf 3211631) (lf 112710479093899) (lf 112710479093899)) (node (lf 16711622809) (lf 8043564129339985739806) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003799) (lf 17248583748) (lf 65426781003799) (lf 65426781003799)) (lf 136905775538391)) (node (node (lf 116558702772370) (lf 878301993364799516) (lf 116558702772370) (lf 116558702772370)) (node (lf 96718788214909369626001440) (lf 9371846805035894243374) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869901) (lf 9529671694) (lf 6241869901) (lf 6241869901)) (lf 139105067245805)) (node (node (lf 52231030431771) (lf 1135017070347386952) (lf 52231030431771) (lf 52231030431771)) (node (lf 128106595147973) (lf 9371873843126332932172) (lf 128106595147973) (lf 128106595147973)) (node (lf 2900034) (lf 15570108466) (lf 2900034) (lf 2900034)) (lf 3375377)) (node (node (lf 11142328850567662002190) (lf 9372062965723380514840) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 7583965261) (lf 17248124940) (lf 7583965261) (lf 7583965261)) (lf 132507191861423) (lf 3178821)))) (node (node (node (node (lf 1597579) (lf 3408207) (lf 1597579) (lf 1597579)) (node (lf 16174686381) (lf 9371702679952213475356) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157846519874) (lf 1157532866440626198) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 132507057856721)) (node (node (lf 96216999387275) (lf 3408249) (lf 96216999387275) (lf 96216999387275)) (node (lf 4094074909) (lf 8043735266125826129950) (lf 4094074909) (lf 4094074909)) (node (lf 8191327264458147414166) (lf 15839010924) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 66528306077753)) (node (node (lf 819742003801809042) (lf 954870333990141982) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 680003) (lf 9297996782744185028662) (lf 680003) (lf 680003)) (node (lf 6376087631) (lf 137449020801046) (lf 6376087631) (lf 6376087631)) (lf 140204578693311)) (node (node (lf 1319065) (lf 1135024766928781398) (lf 1319065) (lf 1319065)) (node (lf 12249124504285802504260) (lf 9372081013107238862932) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 131957033337000) (lf 135253218738246) (lf 131957033337000) (lf 131957033337000)) (lf 3391773))) (node (node (node (lf 9740205152083657170948) (lf 3539287) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 134153036562613) (lf 7896044218846057807900) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327135158341) (lf 2105370) (lf 64327135158341) (lf 64327135158341)) (lf 68727597867061)) (node (node (lf 26939175854089) (lf 3539325) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228341807) (lf 9371873823335123632168) (lf 4228341807) (lf 4228341807)) (node (lf 14564384969) (lf 1157559260491448428) (lf 14564384969) (lf 14564384969)) (lf 69827243499579)) (node (node (lf 17044376608779) (lf 1116985074618228776) (lf 17044376608779) (lf 17044376608779)) (node (lf 116561924366530) (lf 9371864826031473524794) (lf 116561924366530) (lf 116561924366530)) (node (lf 17114587343) (lf 16375513114) (lf 17114587343) (lf 17114587343)) (lf 3195139)) (node (node (lf 11879653513) (lf 6862891436130552741904) (lf 11879653513) (lf 11879653513)) (node (lf 8707854109071898083468) (lf 141296773898254) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104396091627) (lf 3162411))) (node (node (node (lf 1155085) (lf 3228003) (lf 1155085) (lf 1155085)) (node (lf 3825541145) (lf 9150566931048665137180) (lf 3825541145) (lf 3825541145)) (node (lf 14564368581) (lf 409633) (lf 14564368581) (lf 14564368581)) (lf 1117027414004367540)) (node (node (lf 14161207443) (lf 963849490866397200) (lf 14161207443) (lf 14161207443)) (node (lf 17114325167) (lf 9298140892434703007788) (lf 17114325167) (lf 17114325167)) (node (lf 12765570287955625000986) (lf 135249057988616) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 2072701)) (node (node (lf 10478164998020239958042) (lf 981886979388497978) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 57729259987013) (lf 8855365006862502707272) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105567) (lf 15570108452) (lf 2105567) (lf 2105567)) (lf 3178761)) (node (node (lf 7315234829) (lf 9372080975723843518480) (lf 7315234829) (lf 7315234829)) (node (lf 1071978771065200838) (lf 1157540562082611208) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 69826572574799) (lf 3391797))) (node (node (node (lf 112711552868493) (lf 3375473) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228341787) (lf 6863008537417445982238) (lf 4228341787) (lf 4228341787)) (node (lf 119311441748167) (lf 1157554859760517188) (lf 119311441748167) (lf 119311441748167)) (lf 136905775308983)) (node (node (lf 1237015) (lf 918841536836894748) (lf 1237015) (lf 1237015)) (node (lf 1564833) (lf 9371873826633658515502) (lf 1564833) (lf 1564833)) (node (lf 8389369941) (lf 115458251046926) (lf 8389369941) (lf 8389369941)) (lf 9445872513900345131228)) (node (node (lf 52231030431759) (lf 1080976068271767619) (lf 52231030431759) (lf 52231030431759)) (node (lf 128107668906183) (lf 9371927886321861476428) (lf 128107668906183) (lf 128107668906183)) (node (lf 16242262210) (lf 16509747250) (lf 16242262210) (lf 16242262210)) (lf 3490065)) (node (node (lf 16040452239) (lf 6420178592157042720796) (lf 16040452239) (lf 16040452239)) (node (lf 7583965201) (lf 1157559254048997388) (lf 7583965201) (lf 7583965201)) (lf 1144046262788374734) (lf 3162439)))) (node (node (node (node (lf 2483101701) (lf 3162451) (lf 2483101701) (lf 2483101701)) (node (lf 168228903354419) (lf 9371720694350722990108) (lf 168228903354419) (lf 168228903354419)) (node (lf 133605361377491) (lf 1157554856673509398) (lf 133605361377491) (lf 133605361377491)) (lf 9445818464107209818288)) (node (node (lf 96217938911371) (lf 3506553) (lf 96217938911371) (lf 96217938911371)) (node (lf 8389107741) (lf 9150566932148176764958) (lf 8389107741) (lf 8389107741)) (node (lf 9076798001593970114710) (lf 17248993398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 113643749955258445145505848)) (node (node (lf 963870386419851410) (lf 1080950779504255006) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1613893) (lf 9371873831031705026614) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 115454224138266) (lf 8523604055) (lf 8523604055)) (lf 9445881518900173848766)) (node (node (lf 1315079681447624741) (lf 1144034160575987779) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 130306155323589) (lf 9372081014206750490710) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 130855977467986) (lf 16846266603) (lf 16846266603)) (lf 3359007))) (node (node (node (lf 110512261243017) (lf 3473755) (lf 110512261243017) (lf 110512261243017)) (node (lf 93696104730989123407855638) (lf 9297996768450533867548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262711230546) (lf 141303619682330) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1675405039931916340)) (node (node (lf 82209907429036952849072140) (lf 3441023) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341879) (lf 9372026945722454507560) (lf 8523341879) (lf 8523341879)) (node (lf 16711885013) (lf 1126030759531855982) (lf 16711885013) (lf 16711885013)) (lf 140204713140467)) (node (node (lf 50029725442059) (lf 819750794189783086) (lf 50029725442059) (lf 50029725442059)) (node (lf 12027664488512367419458) (lf 8043735281518988918842) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 778329) (lf 1098993765584617498) (lf 778329) (lf 778329)) (lf 3260675)) (node (node (lf 15637749897) (lf 8043492064049366286352) (lf 15637749897) (lf 15637749897)) (node (lf 61028197523471) (lf 141302814277665) (lf 61028197523471) (lf 61028197523471)) (lf 139104127639725) (lf 3309867))) (node (node (node (lf 42334217707533) (lf 3178857) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639145) (lf 9372062967922403770396) (lf 12416639145) (lf 12416639145)) (node (lf 16443416773) (lf 141303082745906) (lf 16443416773) (lf 16443416773)) (lf 69827109511255)) (node (node (lf 12147990675) (lf 1134986279256612880) (lf 12147990675) (lf 12147990675)) (node (lf 516145) (lf 9372062976718496792620) (lf 516145) (lf 516145)) (node (lf 1126021967399051474) (lf 107761535320076) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 68727732019261)) (node (node (lf 14832345229) (lf 1135009369000796218) (lf 14832345229) (lf 14832345229)) (node (lf 48933166964745) (lf 9150566955237920948296) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105565) (lf 16509747236) (lf 2105565) (lf 2105565)) (lf 3293449)) (node (node (lf 103365905588364) (lf 6862900447727854010392) (lf 103365905588364) (lf 103365905588364)) (node (lf 8781650092566125265038) (lf 1098966828892192776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1648386740367253582) (lf 3350935))) (node (node (node (lf 918828891648401546) (lf 3482023) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 67623924949019) (lf 7527109338470707314718) (lf 67623924949019) (lf 67623924949019)) (node (lf 119311441649815) (lf 13288874054) (lf 119311441649815) (lf 119311441649815)) (lf 140204310192311)) (node (node (lf 47832447049751) (lf 981870486714081308) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548449) (lf 9372080992216517935150) (lf 1548449) (lf 1548449)) (node (lf 8389369885) (lf 945838390623027222) (lf 8389369885) (lf 8389369885)) (lf 9445872510601273245884)) (node (node (lf 122606218043535) (lf 1144026463994478659) (lf 122606218043535) (lf 122606218043535)) (node (lf 128107668906181) (lf 9372081008709192351820) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 115461874925636) (lf 62129453998121) (lf 62129453998121)) (lf 3227927)) (node (node (lf 7583703087) (lf 7379409283991684235292) (lf 7583703087) (lf 7583703087)) (node (lf 14027448465) (lf 1157540562485264398) (lf 14027448465) (lf 14027448465)) (lf 1144045712696787118) (lf 3293511)))) (node (node (node (node (lf 4630814725) (lf 3293523) (lf 4630814725) (lf 4630814725)) (node (lf 31339638579237) (lf 8043591149838238384156) (lf 31339638579237) (lf 31339638579237)) (node (lf 8043744303020015894674) (lf 1157560354231730198) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16846332147)) (node (node (lf 927828394321764490) (lf 3244411) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685058221) (lf 9372062969021915398174) (lf 12685058221) (lf 12685058221)) (node (lf 5973401625) (lf 1157559258746617938) (lf 5973401625) (lf 5973401625)) (lf 9445854497302812360920)) (node (node (lf 10330573028833030774806) (lf 1144001175226966046) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 97926090784102505085681668) (lf 9371927874227233570870) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523603999) (lf 13153894426) (lf 8523603999) (lf 8523603999)) (lf 1056889)) (node (node (lf 12282355881) (lf 1144046255204073539) (lf 12282355881) (lf 12282355881)) (node (lf 121509793800333) (lf 9298276025712291807322) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 129757942218856) (lf 68727060930637) (lf 68727060930637)) (lf 3178789))) (node (node (node (lf 109962438312073) (lf 3408225) (lf 109962438312073) (lf 109962438312073)) (node (lf 12819292311) (lf 8043699236229295472668) (lf 12819292311) (lf 12819292311)) (node (lf 14564368595) (lf 1318948) (lf 14564368595) (lf 14564368595)) (lf 139104664576181)) (node (node (lf 114908697059465) (lf 684626312694005776) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819325111) (lf 9371729710346070769708) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 9127018504) (lf 1794139) (lf 1794139)) (lf 138005018534075)) (node (node (lf 50031738740763) (lf 1080962874132160564) (lf 50031738740763) (lf 50031738740763)) (node (lf 118211393167559) (lf 9298140900131284402234) (lf 118211393167559) (lf 118211393167559)) (node (lf 729169) (lf 1108015258624950298) (lf 729169) (lf 729169)) (lf 3326211)) (node (node (lf 163830319906826) (lf 8043618164838932889616) (lf 163830319906826) (lf 163830319906826)) (node (lf 12322920488879407095822) (lf 137449759055994) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 132507057627309) (lf 3506479))) (node (node (node (lf 86321394720907) (lf 3309929) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416622745) (lf 6862963501421172195358) (lf 12416622745) (lf 12416622745)) (node (lf 52232641470535) (lf 1157533969039278148) (lf 52232641470535) (lf 52232641470535)) (lf 1684415537923153974)) (node (node (lf 14295474329) (lf 1143997876692082712) (lf 14295474329) (lf 14295474329)) (node (lf 466993) (lf 9297996778346138517550) (lf 466993) (lf 466993)) (node (lf 137453719216338) (lf 129751768203276) (lf 137453719216338) (lf 137453719216338)) (lf 114852675792889672658419772)) (node (node (lf 34636696870935) (lf 963880284506996808) (lf 34636696870935) (lf 34636696870935)) (node (lf 99135754527527676485877768) (lf 9372026963314640552008) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777825) (lf 1126007667169984562) (lf 1777825) (lf 1777825)) (lf 3293453)) (node (node (lf 129754989961356) (lf 9371846792941266337816) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436465225) (lf 1157503178955145228) (lf 5436465225) (lf 5436465225)) (lf 140203907735787) (lf 3473729))) (node (node (node (lf 25840603766799) (lf 3309941) (lf 25840603766799) (lf 25840603766799)) (node (lf 137451705696443) (lf 8043618172535514284062) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804116164807) (lf 1157554859894734918) (lf 135804116164807) (lf 135804116164807)) (lf 1144050661371592886)) (node (node (lf 87421443301523) (lf 1135014318951071772) (lf 87421443301523) (lf 87421443301523)) (node (lf 2105529) (lf 9371864822732938641460) (lf 2105529) (lf 2105529)) (node (lf 14832853149) (lf 10066739222) (lf 14832853149) (lf 14832853149)) (lf 69826975227999)) (node (node (lf 8191210140627843072142) (lf 1135020364117164099) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262142083443769540) (lf 9372062995410194464846) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621357445551554600) (lf 134153572876356) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375385)) (node (node (lf 3288670225) (lf 7895918118056491204636) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 1157555955648282638) (lf 16174948553) (lf 16174948553)) (lf 62129722695761) (lf 3457353))))) (node (node (node (node (node (lf 548875) (lf 3457357) (lf 548875) (lf 548875)) (node (lf 11879702673) (lf 9371657643955939688476) (lf 11879702673) (lf 11879702673)) (node (lf 12470404365078758056002) (lf 1125988427059118094) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 132507192107241)) (node (node (lf 9961593097067841052682) (lf 3309943) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4094124077) (lf 8043681222930297585694) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068439) (lf 17248698450) (lf 135804653068439) (lf 135804653068439)) (lf 66528440393785)) (node (node (lf 118209782161559) (lf 900827138461597726) (lf 118209782161559) (lf 118209782161559)) (node (lf 1597507) (lf 9372062981116543303732) (lf 1597507) (lf 1597507)) (node (lf 16980353181) (lf 130851950936086) (lf 16980353181) (lf 16980353181)) (lf 140204578889967)) (node (node (lf 270353) (lf 1135023662652096579) (lf 270353) (lf 270353)) (node (lf 59929625468997) (lf 9372026969911710318676) (lf 59929625468997) (lf 59929625468997)) (node (lf 136904835670185) (lf 129755660517446) (lf 136904835670185) (lf 136904835670185)) (lf 3522841))) (node (node (node (lf 40134926016521) (lf 3539285) (lf 40134926016521) (lf 40134926016521)) (node (lf 11363716799950966136868) (lf 7527109337371195686940) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 48933972369477) (lf 270362) (lf 48933972369477) (lf 48933972369477)) (lf 1126035163149394130)) (node (node (lf 9346855575561) (lf 3441021) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091037) (lf 9371783751342576058408) (lf 16980091037) (lf 16980091037)) (node (lf 5973286937) (lf 1157560359734657128) (lf 5973286937) (lf 5973286937)) (lf 69827377979483)) (node (node (lf 12416393353) (lf 963862685005930536) (lf 12416393353) (lf 12416393353)) (node (lf 954875284611965122) (lf 9298059835337991585850) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967038159) (lf 15570108442) (lf 14967038159) (lf 14967038159)) (lf 2105585)) (node (node (lf 57727112224777) (lf 1144052852273938499) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062963875027648652) (lf 9372081028500401651824) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1639378441600868396) (lf 3326245))) (node (node (node (lf 122891) (lf 3539297) (lf 122891) (lf 122891)) (node (lf 8120639543) (lf 8043744272225569259548) (lf 8120639543) (lf 8120639543)) (node (lf 14295916741) (lf 134151224066084) (lf 14295916741) (lf 14295916741)) (lf 139104664330421)) (node (node (lf 7674638256168252833928) (lf 918813493921603600) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292319) (lf 8855364991469339918380) (lf 12819292319) (lf 12819292319)) (node (lf 67626341195803) (lf 115457848393736) (lf 67626341195803) (lf 67626341195803)) (lf 9372081034554964132026)) (node (node (lf 1286173) (lf 1144014369366499382) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 9372062984415078187066) (lf 1646665) (lf 1646665)) (node (lf 1827037) (lf 13153894436) (lf 1827037) (lf 1827037)) (lf 3514795)) (node (node (lf 4094009381) (lf 9371900831738748370960) (lf 4094009381) (lf 4094009381)) (node (lf 122609439662223) (lf 1157533965012746248) (lf 122609439662223) (lf 122609439662223)) (lf 1135037413930401964) (lf 3277107))) (node (node (node (lf 112711552835723) (lf 3244399) (lf 112711552835723) (lf 112711552835723)) (node (lf 1531963) (lf 6862999530218191224862) (lf 1531963) (lf 1531963)) (node (lf 65427317907479) (lf 945863684692525124) (lf 65427317907479) (lf 65427317907479)) (lf 136905775538359)) (node (node (lf 116560313385106) (lf 837755297094647836) (lf 116560313385106) (lf 116560313385106)) (node (lf 1564861) (lf 9371864819434403758126) (lf 1564861) (lf 1564861)) (node (lf 8389369947) (lf 9529868302) (lf 8389369947) (lf 8389369947)) (lf 139105067245789)) (node (node (lf 34636696838159) (lf 1144024264971190339) (lf 34636696838159) (lf 34636696838159)) (node (lf 110514274869385) (lf 9371900864724097204300) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990891) (lf 15838576690) (lf 1990891) (lf 1990891)) (lf 3408145)) (node (node (lf 11879702671) (lf 9372080980121890029592) (lf 11879702671) (lf 11879702671)) (node (lf 5436448785) (lf 1157540562351046668) (lf 5436448785) (lf 5436448785)) (lf 140203773485263) (lf 3260741)))) (node (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 11879653521) (lf 6862963500321660567580) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 1044923634303172630) (lf 120410953392339) (lf 120410953392339)) (lf 132507057856689)) (node (node (lf 113809185431691) (lf 3424633) (lf 113809185431691) (lf 113809185431691)) (node (lf 8389107765) (lf 9371900839435329765406) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061571222) (lf 17248911468) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 66528305946681)) (node (node (lf 963857191877664914) (lf 963877533244899358) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1614019) (lf 9371783759039157452854) (lf 1614019) (lf 1614019)) (node (lf 8523604059) (lf 3355738138) (lf 8523604059) (lf 8523604059)) (lf 9445881521099734106334)) (node (node (lf 1319057) (lf 1144031966183538774) (lf 1319057) (lf 1319057)) (node (lf 12249124497688531337228) (lf 9150666042126304673878) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136355079848104) (lf 137452242026566) (lf 136355079848104) (lf 136355079848104)) (lf 3440925))) (node (node (node (lf 92919001391241) (lf 3359067) (lf 92919001391241) (lf 92919001391241)) (node (lf 1499191) (lf 8043618171436002656284) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 141301337702426) (lf 64327403610181) (lf 64327403610181)) (lf 66528305913909)) (node (node (lf 44531361898505) (lf 3359103) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228341791) (lf 9298140890235679752232) (lf 4228341791) (lf 4228341791)) (node (lf 16711885015) (lf 1157560360003092588) (lf 16711885015) (lf 16711885015)) (lf 1702429936701104186)) (node (node (lf 32437673631771) (lf 1134999473396146216) (lf 32437673631771) (lf 32437673631771)) (node (lf 1630279) (lf 8043708259921224646714) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 16509747226) (lf 14966972575) (lf 14966972575)) (lf 3219847)) (node (node (lf 15637815465) (lf 8043483056850111528976) (lf 15637815465) (lf 15637815465)) (node (lf 1695823) (lf 88520216551438) (lf 1695823) (lf 1695823)) (lf 132507057873101) (lf 3195179))) (node (node (node (lf 24740152582149) (lf 3260771) (lf 24740152582149) (lf 24740152582149)) (node (lf 8120639529) (lf 9298140883638609985564) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 1056818) (lf 134705007206597) (lf 134705007206597)) (lf 1135041812513849524)) (node (node (lf 10537345171) (lf 981863889644314640) (lf 10537345171) (lf 10537345171)) (node (lf 17114325151) (lf 9371927868729675431980) (lf 17114325151) (lf 17114325151)) (node (lf 12765696389844770185242) (lf 137448081276936) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 68727732084845)) (node (node (lf 85837127663781805736280076) (lf 981891933633462330) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 9371873840927309676616) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826977) (lf 15838576676) (lf 1826977) (lf 1826977)) (lf 3211529)) (node (node (lf 59926403915789) (lf 5829873772398985314328) (lf 59926403915789) (lf 59926403915789)) (node (lf 999913480378695822) (lf 1157552656710696968) (lf 999913480378695822) (lf 999913480378695822)) (lf 69826572574767) (lf 3424565))) (node (node (node (lf 112711552966797) (lf 3408241) (lf 112711552966797) (lf 112711552966797)) (node (lf 67624193450011) (lf 8043600158137004769310) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804250415315) (lf 1157559257807093828) (lf 135804250415315) (lf 135804250415315)) (lf 140204310421719)) (node (node (lf 30238650343447) (lf 927848736091652124) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105535) (lf 9150666020136072118318) (lf 2105535) (lf 2105535)) (node (lf 6241820701) (lf 127552879132686) (lf 6241820701) (lf 6241820701)) (lf 9445872513900345131196)) (node (node (lf 86441664369572614550798358) (lf 1117004865827602499) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 128106595147913) (lf 9372026965513663807564) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 16778215474) (lf 1908841) (lf 1908841)) (lf 3522833)) (node (node (lf 1071961176731410574) (lf 6641539521041959993372) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448525) (lf 141296773922830) (lf 14027448525) (lf 14027448525)) (lf 1144046262788374702) (lf 3211591)))) (node (node (node (node (lf 4630585349) (lf 3195219) (lf 4630585349) (lf 4630585349)) (node (lf 168229171789875) (lf 6862972507520915324956) (lf 168229171789875) (lf 168229171789875)) (node (lf 133605092909203) (lf 1071945232067444758) (lf 133605092909203) (lf 133605092909203)) (lf 9445818464106941382832)) (node (node (lf 113810124955787) (lf 3539321) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685107381) (lf 9298140884738121613342) (lf 12685107381) (lf 12685107381)) (node (lf 5973401685) (lf 17249026170) (lf 5973401685) (lf 5973401685)) (lf 113643749955257345633878072)) (node (node (lf 1253401) (lf 1116979577060089886) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 9371900852629469298742) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 107756703334426) (lf 6376054815) (lf 6376054815)) (lf 2105473)) (node (node (lf 1315075283132653572) (lf 1117024657037197379) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 114912724033677) (lf 9150666044325327929434) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 134154512400466) (lf 16846282987) (lf 16846282987)) (lf 3408159))) (node (node (node (lf 92369178460297) (lf 3539291) (lf 92369178460297) (lf 92369178460297)) (node (lf 11437512784544570728470) (lf 9371783744745506291740) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 12544308438262711230532) (lf 141303753916442) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1675407238955171892)) (node (node (lf 82209907429036952849072136) (lf 3473791) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228243487) (lf 9372080988917983051816) (lf 4228243487) (lf 4228243487)) (node (lf 16711885001) (lf 1157562559563251828) (lf 16711885001) (lf 16711885001)) (lf 140204713140459)) (node (node (lf 50031738724379) (lf 1116988373153112110) (lf 50031738724379) (lf 50031738724379)) (node (lf 1468216364308684866) (lf 8043744288718243676218) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 778321) (lf 1108000964973576218) (lf 778321) (lf 778321)) (lf 3285391)) (node (node (lf 1044936280432255112) (lf 9371720687753653223440) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 61029271330831) (lf 141303082745889) (lf 61029271330831) (lf 61029271330831)) (lf 130307900154029) (lf 3326251))) (node (node (node (lf 42334217805837) (lf 3211625) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639129) (lf 9372080982320913285148) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 141303619682354) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 69827109511223)) (node (node (lf 14295474323) (lf 1135014318145765392) (lf 14295474323) (lf 14295474323)) (node (lf 1056831) (lf 9372080991117006307372) (lf 1056831) (lf 1056831)) (node (lf 122060556427474) (lf 108861046964236) (lf 122060556427474) (lf 122060556427474)) (lf 68727329366109)) (node (node (lf 990895282853224588) (lf 1135014320964337722) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 57729259986953) (lf 9298140907827865796680) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810593) (lf 16778215460) (lf 1810593) (lf 1810593)) (lf 3326217)) (node (node (lf 129754989985965) (lf 8043492068447412797464) (lf 129754989985965) (lf 129754989985965)) (node (lf 1071978770998018190) (lf 1157559253780561928) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1648386740367253550) (lf 3375425))) (node (node (node (lf 918828892453707914) (lf 3506545) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8254873627) (lf 7600896314765679738910) (lf 8254873627) (lf 8254873627)) (node (lf 122609976631495) (lf 17248600134) (lf 122609976631495) (lf 122609976631495)) (lf 1144050661371822294)) (node (node (lf 1252047977422454807) (lf 981891931620196380) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 2105533) (lf 9371765743541136310324) (lf 2105533) (lf 2105533)) (node (lf 14832853205) (lf 10066624534) (lf 14832853205) (lf 14832853205)) (lf 2089087)) (node (node (lf 999887088878010510) (lf 1144026468625399884) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 119310502109321) (lf 9371927887421373104206) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 127556503011396) (lf 66527500509225) (lf 66527500509225)) (lf 3277079)) (node (node (lf 3288703017) (lf 7526983236581629083676) (lf 3288703017) (lf 3288703017)) (node (lf 14027432137) (lf 1157552657113350158) (lf 14027432137) (lf 14027432137)) (lf 1974385) (lf 3342663)))) (node (node (node (node (lf 1122313) (lf 3342675) (lf 1122313) (lf 1122313)) (node (lf 33538661834789) (lf 6863008536317934354460) (lf 33538661834789) (lf 33538661834789)) (node (lf 8929188018558074372242) (lf 1125988427595989014) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16443662547)) (node (node (lf 927837190414786698) (lf 3342715) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685058205) (lf 9372080983420424912926) (lf 12685058205) (lf 12685058205)) (node (lf 5973385289) (lf 1157560358258262098) (lf 5973385289) (lf 5973385289)) (lf 9445854497302812229816)) (node (node (lf 84628054252200188107210760) (lf 783718698635870248) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11953832472922519257092) (lf 9372026953419035902006) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 14967070935) (lf 1126007667169984538) (lf 14967070935) (lf 14967070935)) (lf 1056881)) (node (node (lf 1425576) (lf 1144046259834699888) (lf 1425576) (lf 1425576)) (node (lf 130305886822541) (lf 9372063002007264231514) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 134155988795496) (lf 68727060930605) (lf 68727060930605)) (lf 3195173))) (node (node (node (lf 900812294652559497) (lf 3440993) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16577454263) (lf 9371864809538799108124) (lf 16577454263) (lf 16577454263)) (node (lf 121510330785989) (lf 2105380) (lf 121510330785989) (lf 121510330785989)) (lf 134706483601589)) (node (node (lf 6493974569610265067656) (lf 711647910458277904) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12819325103) (lf 9371765739143089799212) (lf 12819325103) (lf 12819325103)) (node (lf 51133398278171) (lf 9127100424) (lf 51133398278171) (lf 51133398278171)) (lf 138004481663163)) (node (node (lf 50031738707979) (lf 1135006070465912884) (lf 50031738707979) (lf 50031738707979)) (node (lf 963883583378350274) (lf 9371927876426256826426) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1056857) (lf 1126034055449444378) (lf 1056857) (lf 1056857)) (lf 3350935)) (node (node (lf 163831125213194) (lf 8043681215233716191248) (lf 163831125213194) (lf 163831125213194)) (node (lf 100949364644900102929432590) (lf 1157502079175065608) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104127393965) (lf 3522863))) (node (node (node (lf 95117487743115) (lf 3342697) (lf 95117487743115) (lf 95117487743115)) (node (lf 16711622837) (lf 8043555122140730982430) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907539) (lf 13153894433) (lf 65427317907539) (lf 65427317907539)) (lf 1684412239320891446)) (node (node (lf 14295670937) (lf 711654507528044572) (lf 14295670937) (lf 14295670937)) (node (lf 1056825) (lf 9371783754641110941742) (lf 1056825) (lf 1056825)) (node (lf 137453853434066) (lf 134149814779916) (lf 137453853434066) (lf 137453853434066)) (lf 114852675792889672658288700)) (node (node (lf 52228882915351) (lf 1080973869248479299) (lf 52228882915351) (lf 52228882915351)) (node (lf 99135754527527676485861384) (lf 9298276015816687157320) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105553) (lf 13288128562) (lf 2105553) (lf 2105553)) (lf 3162383)) (node (node (lf 1062952877965025420) (lf 9371864807339775852568) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965263) (lf 1157507577001721868) (lf 7583965263) (lf 7583965263)) (lf 132507192090799) (lf 3506497))) (node (node (node (lf 43432789811215) (lf 3162487) (lf 43432789811215) (lf 43432789811215)) (node (lf 137451705696443) (lf 8855274911780210950174) (lf 137451705696443) (lf 137451705696443)) (node (lf 118211661586583) (lf 1157559257941311558) (lf 118211661586583) (lf 118211661586583)) (lf 1144050111280234678)) (node (node (lf 100615582834835) (lf 819741998096760862) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450145) (lf 9371900851529957670964) (lf 1450145) (lf 1450145)) (node (lf 14832804045) (lf 107762206408726) (lf 14832804045) (lf 14832804045)) (lf 115457138711704186634747966)) (node (node (lf 1318945) (lf 1144027563506122819) (lf 1318945) (lf 1318945)) (node (lf 7969930299079227113608) (lf 9372081009808703979598) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621361843598065704) (lf 135253084520516) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3408153)) (node (node (lf 7583703081) (lf 8043492070646436053020) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 1098966829294845966) (lf 14027399313) (lf 14027399313)) (lf 111225898279995991999184944) (lf 3490121))))) (node (node (node (node (node (lf 141841429250052) (lf 3490125) (lf 141841429250052) (lf 141841429250052)) (node (lf 16174686383) (lf 6862945485923151052828) (lf 16174686383) (lf 16174686383)) (node (lf 1522263958689046594) (lf 141297310793750) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 132507192107217)) (node (node (lf 9961593105863934074890) (lf 3342711) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4094124061) (lf 8043699237328807100446) (lf 4094124061) (lf 4094124061)) (node (lf 135804116066455) (lf 15570575464) (lf 135804116066455) (lf 135804116066455)) (lf 66528440295513)) (node (node (lf 100615985488019) (lf 918841536971112478) (lf 100615985488019) (lf 100615985488019)) (node (lf 565315) (lf 9372080995515052818484) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 134150485868566) (lf 1826911) (lf 1826911)) (lf 140204578889951)) (node (node (lf 1319071) (lf 1135023667417153620) (lf 1319071) (lf 1319071)) (node (lf 59928551661581) (lf 9298276022413756923988) (lf 59928551661581) (lf 59928551661581)) (node (lf 136355549880520) (lf 130855172161606) (lf 136355549880520) (lf 136355549880520)) (lf 3293467))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 16443187381) (lf 7600896313666168111132) (lf 16443187381) (lf 16443187381)) (node (lf 51132995625029) (lf 1318938) (lf 51132995625029) (lf 51132995625029)) (lf 2007157)) (node (node (lf 26939175854093) (lf 3473789) (lf 26939175854093) (lf 26939175854093)) (node (lf 1564735) (lf 9371846801737359360040) (lf 1564735) (lf 1564735)) (node (lf 8120901657) (lf 1126027460996972648) (lf 8120901657) (lf 8120901657)) (lf 69827377979451)) (node (node (lf 14563877001) (lf 981877083783847976) (lf 14563877001) (lf 14563877001)) (node (lf 112163609419970) (lf 9371846811632964010042) (lf 112163609419970) (lf 112163609419970)) (node (lf 17114587351) (lf 15838576666) (lf 17114587351) (lf 17114587351)) (lf 3162371)) (node (node (lf 10920940896786848227336) (lf 1144052856904466556) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1062970472298815628) (lf 9372081032898448162936) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 1639371844329504812) (lf 3424553))) (node (node (node (lf 221195) (lf 3162467) (lf 221195) (lf 221195)) (node (lf 3825639449) (lf 9371909845535072895004) (lf 3825639449) (lf 3825639449)) (node (lf 16443416787) (lf 141303619682340) (lf 16443416787) (lf 16443416787)) (lf 1135043461982863572)) (node (node (lf 1237139) (lf 927820693310562320) (lf 1237139) (lf 1237139)) (node (lf 17114325175) (lf 9371873825534146887724) (lf 17114325175) (lf 17114325175)) (node (lf 67626072694811) (lf 129751499767816) (lf 67626072694811) (lf 67626072694811)) (lf 9298289549712696230074)) (node (node (lf 33537051025421) (lf 1144021519950659638) (lf 33537051025421) (lf 33537051025421)) (node (lf 44535120453701) (lf 9372080998813587701818) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827033) (lf 13288128548) (lf 1827033) (lf 1827033)) (lf 3547567)) (node (node (lf 3020201997) (lf 9372026932528314974224) (lf 3020201997) (lf 3020201997)) (node (lf 131405532684431) (lf 10805641224) (lf 131405532684431) (lf 131405532684431)) (lf 1135039063399170220) (lf 3309875))) (node (node (node (lf 95118293082253) (lf 3285391) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094124059) (lf 8043591150937750011934) (lf 4094124059) (lf 4094124059)) (node (lf 65426780905495) (lf 1157540566109143108) (lf 65426780905495) (lf 65426780905495)) (lf 140204444672215)) (node (node (lf 116560313417874) (lf 878304192388087836) (lf 116560313417874) (lf 116560313417874)) (node (lf 1564857) (lf 9150512897748741242926) (lf 1564857) (lf 1564857)) (node (lf 6241869853) (lf 107761669537806) (lf 6241869853) (lf 6241869853)) (lf 139104664527069)) (node (node (lf 52228882882575) (lf 1144024269602144328) (lf 52228882882575) (lf 52228882882575)) (node (lf 128107132035271) (lf 8855419052257054507084) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925315) (lf 15972810802) (lf 1925315) (lf 1925315)) (lf 3440913)) (node (node (lf 12819226767) (lf 6198817663272125448220) (lf 12819226767) (lf 12819226767)) (node (lf 7583965257) (lf 1157554856002420748) (lf 7583965257) (lf 7583965257)) (lf 140203773485231) (lf 3293509)))) (node (node (node (node (lf 13020315786) (lf 3490127) (lf 13020315786) (lf 13020315786)) (node (lf 16174686377) (lf 8043555121041219354652) (lf 16174686377) (lf 16174686377)) (node (lf 133605092925651) (lf 1157552657650221078) (lf 133605092925651) (lf 133605092925651)) (lf 9445818464107210014928)) (node (node (lf 96217938927759) (lf 3449251) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094009373) (lf 8043744273325080887326) (lf 4094009373) (lf 4094009373)) (node (lf 9076770979996205891734) (lf 17248927854) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 113643749955258445950943288)) (node (node (lf 963870386017198226) (lf 981871586225709086) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1630403) (lf 9371846809433940754486) (lf 1630403) (lf 1630403)) (node (lf 6376087583) (lf 108856349065242) (lf 6376087583) (lf 6376087583)) (lf 9445881521099733975230)) (node (node (lf 29140078338053) (lf 1117012562409111619) (lf 29140078338053) (lf 29140078338053)) (node (lf 12249124504285802504204) (lf 9372026971011221946454) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1117024664621220008) (lf 127557442535506) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3473693))) (node (node (node (lf 110511187435657) (lf 3391835) (lf 110511187435657) (lf 110511187435657)) (node (lf 34638307680279) (lf 8855274910680699322396) (lf 34638307680279) (lf 34638307680279)) (node (lf 102762974726248130400632900) (lf 141302814277658) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727329169461)) (node (node (lf 44531361882121) (lf 3383707) (lf 44531361882121) (lf 44531361882121)) (node (lf 8523341883) (lf 9371927866530652176424) (lf 8523341883) (lf 8523341883)) (node (lf 14564384921) (lf 1126029660020228204) (lf 14564384921) (lf 14564384921)) (lf 1702428837122097210)) (node (node (lf 50029859676187) (lf 1116987273641484332) (lf 50029859676187) (lf 50029859676187)) (node (lf 47834058006599) (lf 8855364999165921312826) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 16778215450) (lf 17114587295) (lf 17114587295)) (lf 3227907)) (node (node (lf 12416524425) (lf 9371648630159615164432) (lf 12416524425) (lf 12416524425)) (node (lf 61029271330887) (lf 2105377) (lf 61029271330887) (lf 61029271330887)) (lf 132507057873069) (lf 3244331))) (node (node (node (lf 24740957921293) (lf 3309923) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639513) (lf 9371927859933582409756) (lf 8120639513) (lf 8120639513)) (node (lf 14832804037) (lf 2105394) (lf 14832804037) (lf 14832804037)) (lf 1135043461982617780)) (node (node (lf 12147957907) (lf 1080943082922860560) (lf 12147957907) (lf 12147957907)) (node (lf 516157) (lf 9372026947921477763116) (lf 516157) (lf 516157)) (node (lf 138003542139091) (lf 9395453964) (lf 138003542139091) (lf 138003542139091)) (lf 68727732084797)) (node (node (lf 10478164998020239958028) (lf 1080966172667043898) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 57729796874311) (lf 9371900862525073948744) (lf 57729796874311) (lf 57729796874311)) (node (lf 1810649) (lf 15972810788) (lf 1810649) (lf 1810649)) (lf 3227913)) (node (node (lf 130304007577741) (lf 6862891440528599253016) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074416623758) (lf 1157554855733985288) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 62129856700463) (lf 3359031))) (node (node (node (lf 774704907479523466) (lf 3441009) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3959840795) (lf 9371765731446508404766) (lf 3959840795) (lf 3959840795)) (node (lf 119311441748119) (lf 1126007669787672644) (lf 119311441748119) (lf 119311441748119)) (lf 140204310421687)) (node (node (lf 47830836387863) (lf 954870333855924252) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548473) (lf 9372026949020989390894) (lf 1548473) (lf 1548473)) (node (lf 8389369933) (lf 82465788215318) (lf 8389369933) (lf 8389369933)) (lf 9445872513900345000124)) (node (node (lf 86441664369572614550798350) (lf 1135019264605519939) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128107132035269) (lf 9298276018015710412876) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 1126015363751493682) (lf 66528037642313) (lf 66528037642313)) (lf 3162391)) (node (node (lf 1450033) (lf 6715326497336932417564) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 1157532865903755278) (lf 14027448521) (lf 14027448521)) (lf 1080995317913600174) (lf 3227975)))) (node (node (node (node (lf 2483134469) (lf 3227987) (lf 2483134469) (lf 2483134469)) (node (lf 168229171806259) (lf 8043564128240474112028) (lf 168229171806259) (lf 168229171806259)) (node (lf 133605361344659) (lf 1098966829831716886) (lf 133605361344659) (lf 133605361344659)) (lf 9445818463007429755056)) (node (node (lf 113811198697611) (lf 3187075) (lf 113811198697611) (lf 113811198697611)) (node (lf 12685107373) (lf 9371927861033094037534) (lf 12685107373) (lf 12685107373)) (node (lf 5973401673) (lf 1157552661676752978) (lf 5973401673) (lf 5973401673)) (lf 136905775554793)) (node (node (lf 48929945346057) (lf 1134993975838007326) (lf 48929945346057) (lf 48929945346057)) (node (lf 46734143692805) (lf 9371909859828724056118) (lf 46734143692805) (lf 46734143692805)) (node (lf 8523604047) (lf 108856349179930) (lf 8523604047) (lf 8523604047)) (lf 1056895)) (node (node (lf 1315079681179164676) (lf 1135039055815114819) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 130306155323533) (lf 9298239996915272777818) (lf 130306155323533) (lf 130306155323533)) (node (lf 137454927315179) (lf 135254024044626) (lf 137454927315179) (lf 137454927315179)) (lf 3490079))) (node (node (node (lf 109961364504713) (lf 3318163) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416639127) (lf 8043681221830785957916) (lf 12416639127) (lf 12416639127)) (node (lf 119311307530437) (lf 141304022384666) (lf 119311307530437) (lf 119311307530437)) (lf 139104933028083)) (node (node (lf 82209907429036952849055752) (lf 3506559) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8523341871) (lf 7600842279266732589100) (lf 8523341871) (lf 8523341871)) (node (lf 14564270233) (lf 1126035157578367094) (lf 14564270233) (lf 14564270233)) (lf 139105067163867)) (node (node (lf 32437673615371) (lf 1135002771931029550) (lf 32437673615371) (lf 32437673615371)) (node (lf 1468220762355195970) (lf 8855419042361449857082) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 761945) (lf 1126015363751493658) (lf 761945) (lf 761945)) (lf 3293443)) (node (node (lf 3959808045) (lf 9371756716550672252944) (lf 3959808045) (lf 3959808045)) (node (lf 12322920488879407095878) (lf 141303619682337) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 139104396091597) (lf 3359023))) (node (node (node (lf 81000833945388945089052676) (lf 3228009) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16711622839) (lf 6862945487022662680606) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 141303753916466) (lf 1761367) (lf 1761367)) (lf 66528440148023)) (node (node (lf 14295670931) (lf 1143993478645571600) (lf 14295670931) (lf 14295670931)) (node (lf 499769) (lf 7600896323561772761134) (lf 499769) (lf 499769)) (node (lf 1126021967399051474) (lf 115458116829196) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 68727329366077)) (node (node (lf 1302559) (lf 1144016568389754938) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 9371927884122838220872) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777873) (lf 1108000964973576228) (lf 1777873) (lf 1777873)) (lf 3195149)) (node (node (lf 129754184654988) (lf 9371765728147973521432) (lf 129754184654988) (lf 129754184654988)) (node (lf 1712209) (lf 1107974028146950152) (lf 1712209) (lf 1712209)) (lf 1648379043718479918) (lf 3408193))) (node (node (node (lf 918828892453732493) (lf 3539313) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12752224443) (lf 7822257243650597011486) (lf 12752224443) (lf 12752224443)) (node (lf 135804653068499) (lf 1157552660871446598) (lf 135804653068499) (lf 135804653068499)) (lf 1144050661371822262)) (node (node (lf 1252047979033067543) (lf 1080949679992627228) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1515697) (lf 8043618184630142189620) (lf 1515697) (lf 1515697)) (node (lf 14832853197) (lf 945838390623109142) (lf 14832853197) (lf 14832853197)) (lf 69827243729007)) (node (node (lf 999903581619609750) (lf 963883583041880142) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 128106595131529) (lf 9150666037728258162766) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361844068098120) (lf 129755526299716) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3293463)) (node (node (lf 3288702993) (lf 7600770212876601507868) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 1062938032275816462) (lf 16174948557) (lf 16174948557)) (lf 62129856946281) (lf 3408201)))) (node (node (node (node (lf 13745036271621) (lf 3375445) (lf 13745036271621) (lf 13745036271621)) (node (lf 64324987412517) (lf 8043600157037493141532) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929206032956583854226) (lf 17247272986) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16846348531)) (node (node (lf 927837191354318991) (lf 3375485) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16980091061) (lf 9371765736944066543656) (lf 16980091061) (lf 16980091061)) (node (lf 8120901717) (lf 1126015366369067090) (lf 8120901717) (lf 8120901717)) (lf 9445854497302006923448)) (node (node (lf 10330573028833030774792) (lf 900812289283219496) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 11953868501719538221060) (lf 9372062982216054931510) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 14967070927) (lf 13288128538) (lf 14967070927) (lf 14967070927)) (lf 2105599)) (node (node (lf 1491112) (lf 1135043453861691459) (lf 1491112) (lf 1491112)) (node (lf 130306960629901) (lf 9372081016405773746266) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722466349) (lf 137454523727976) (lf 62129722466349) (lf 62129722466349)) (lf 3227941))) (node (node (node (lf 1138699) (lf 3473761) (lf 1138699) (lf 1138699)) (node (lf 16577388695) (lf 8043708243428550230044) (lf 16577388695) (lf 16577388695)) (node (lf 134705007206611) (lf 141301337702436) (lf 134705007206611) (lf 134705007206611)) (lf 139104933028053)) (node (node (lf 7674566190327676371080) (lf 756683906732064784) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819325087) (lf 8043618180232095678508) (lf 12819325087) (lf 12819325087)) (node (lf 67626206978075) (lf 9127215112) (lf 67626206978075) (lf 67626206978075)) (lf 9372081034555501134042)) (node (node (lf 10404368998033204142090) (lf 837769590745808950) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 113263121064130) (lf 9298239979323086733370) (lf 113263121064130) (lf 113263121064130)) (node (lf 729121) (lf 108856349179940) (lf 729121) (lf 729121)) (lf 3416479)) (node (node (lf 163831125229578) (lf 9371846788543219826704) (lf 163831125229578) (lf 163831125229578)) (node (lf 131405666967751) (lf 725162012505718792) (lf 131405666967751) (lf 131405666967751)) (lf 1135039063399416012) (lf 3162419))) (node (node (node (lf 112709673787531) (lf 3178861) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416524441) (lf 9371720695450234617886) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003847) (lf 13154656324) (lf 65426781003847) (lf 65426781003847)) (lf 1684415537855774774)) (node (node (lf 14295670941) (lf 878288799225069596) (lf 14295670941) (lf 14295670941)) (node (lf 401441) (lf 7600959373956556062766) (lf 401441) (lf 401441)) (node (lf 1810525) (lf 9224317869750525509644) (lf 1810525) (lf 1810525)) (lf 114852675792889672121417788)) (node (node (lf 34636696870927) (lf 1117002666804314179) (lf 34636696870927) (lf 34636696870927)) (node (lf 114912455614661) (lf 9372062992111659581512) (lf 114912455614661) (lf 114912455614661)) (node (lf 1712289) (lf 1126008766681628722) (lf 1712289) (lf 1712289)) (lf 3244303)) (node (node (lf 1433647) (lf 9371900836136794882072) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 88520081571852) (lf 5436465169) (lf 5436465169)) (lf 140203907735759) (lf 3522881))) (node (node (node (lf 43433863553039) (lf 3211639) (lf 43433863553039) (lf 43433863553039)) (node (lf 16778756283) (lf 9150422816960100646942) (lf 16778756283) (lf 16778756283)) (node (lf 135804116164759) (lf 14093533217) (lf 135804116164759) (lf 135804116164759)) (lf 2039929)) (node (node (lf 118207768879251) (lf 837756396606275614) (lf 118207768879251) (lf 118207768879251)) (node (lf 2105521) (lf 9371909858729212428340) (lf 2105521) (lf 2105521)) (node (lf 16980353237) (lf 108861718052886) (lf 16980353237) (lf 16980353237)) (lf 115457138711704186634616894)) (node (node (lf 270367) (lf 963886881576763476) (lf 270367) (lf 270367)) (node (lf 8560262142083443769480) (lf 9371909876321398472788) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 137452107808836) (lf 136905372803273) (lf 136905372803273)) (lf 3424537)) (node (node (lf 7583703057) (lf 8855148809891132719132) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 1157559254183215118) (lf 16174948497) (lf 16174948497)) (lf 111225898279995991998988336) (lf 3375437))))))
set_option maxRecDepth 524288 in
private def p31010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c3639287210f9a170438f8723163e2c844a382fb05ea0bb45ca856b0c46388c57a862b1d163a1a22ec7cd0e3e251c22e8b0d172b18742b54b0d88ba1c7c3928723163e1f343908b21128e0bec2e08e2315ea18ac2b58b950c463a2c5864e498bfe01e47244e99801e01947144e89911e22923c2c7470f09117622e871f0e4a2c743918b1f0ade2c3c3e685990e422c8438a82fb0b8216fc7118af50c560a34744831306462c5424f84eb0dc222943a0882308693a2638f8723163e1c9458e856f161e15c454f856d0aba15642a98455070200cc074806d1d05117638f87250f9a16644a387210b7e0e0c744856b0e3e1c8c58f8725163a15bc5878571153e15742b68559070200cc4eb84a7049e00c44dc83eb03fe061400e86270e422c8438a855306020bd422e863d15ea0a3408f877d0efe1cfc3a088a10ece1b8405b84f300963a4e0aa8a2088bb1c7c3918b1f094e093c3928b1d07d607fc0c286270ade1c8459089450e2a2c54275811f0efa1dfc3c1873f0e821d144108767107a224c21a8433016e150c3488019063a117432f87e3112e21f2744c7250e421f342df871f163a1c8c58f856f161e15c454f856d0e2a15642a9854b05fe0bec18983230c8e2c5430c861b09a606d458d803106ca26e4244818507d6390458b4e7f98a209c465447cd8b2615942cc871f0e462c7c3908b210e2a0bd41768e9915ea1924315828d049232d473f85b5162213bc37088a50e821f3411182711d0f09e45864e7f8e3e1c8c58f8721164239fc74c8af50c5615943248725163a25142e38e8707060e74651856f1d2539fe2b287250e461c842ae855305fe0bd40e985c7074639fc22986469cff3a2473f4e998aca1c8c39082fb05ea3a64323822a9d33164c390871f1642154c2a582f505da037c510827d09b22c3458d81351d2f1aa461b4e898e3e1c8c58f872116420bec17a8e889d2b2c4c28c8a6e9d1732d41388c549d0f3a1c025856d0e3e1c8c58f8721164225143928715157a17042e382910aca0e0c1ce8587068a3a2c74986470c92037406f89d71442060c12784a709e61a540a78e0911153a4e6368c471d23006c747c31d1d1b158c3f18897108d3a2e38f8723163e1c8459082fb05ea189c744c62b04562bd2743c71f0e462c7c3908b210e4a15742a982ff05ea074c2e085c70aca161c1d183230c8e2c543148e7e9d0b2f9c0e38c429d07154c18082f502a93a0606381769cff2fac38f82ff05ea311c0e981c715792e5617a82ed0c4609e25b4c7250e462da42cd8b949cfb09c46ed4e7b8e4a1c842c885be8e67102c003881910ce1cca3a5c8970e9539e623e8e709cef1c7c29585609ceb16043504a119cea0a241428a109ceb28341488a329ce71c6c24c85090a8539c618783429cc70fd47314e459c8a053a737c2ed0a9605e271fce3f0a8539b62a18e3f086939ae2a186ff115a20e2734ce5509a9399e30d856a9ccb149419d83cc9cc70c8c1be4e61861a147c72d8e508c2f1c941fd86169cbf0c8c27e83a29cbb1c9430b4e5b89ea13dc1954e598fae0b8a72bc5f70bad39461f78e510ac1395620d841d0c461362729c30d065138e671c82e282eb061c0ba4e5186c20f32727c30f001d393630f86749c971d1c4224e498b9207b2723c741111939162a1878b114620ea720c4e10a123902721c1890a0601b40aa4e41892a100c2a184311c7f20ec71ec8a3104121063a288410a8538ee0aa8063001d201e42188069c731f54456c8af11591dc644c87709c6f228c3e54e35896a1a7a719c49f086938c62c985c49c5f114c1154e2d8b0a1a82715c5930b8538a6104829b03a5389e0c58e130ab20c0a112c14f044a1e3444787cc9c4b187c2b54e23853608aa710c29b04120c0a70fc5930ad5387629184d49c370aec13b4e03861a380a70cc8670f61385e186800e9c2b062c25b81289c27062c0944e118526382a3afc8810ebd383e064800e9c1b16542b5433d861e0cf2381c7170e05382e38c84f305c6053c3eb8e0991461e2a703c71d0c023816171887110e61f6a701c445083d226e40b887b9102226a413c8af104d202645788089037206c31a873910f5217e44b885e9c0321242b1477590ce1dd26ffc55d06020bfc03580c08fe720dc3f9472f8e5e001a6fec03f001d37ee05c809a8f6b36a46d9473d8e7a1ed26fcc0070e6f1ce439b47ed86161fb26fbc47d022537d630d8646902b1c9438f85ea8fdb0ce420587ed113220526f9c3210f5f1f8c39487278e4e001a398c7af032a1cc43cf47a58e7a1e926f8c30b081137be6e987aa9bdb37044094de5842e37943e24deb861618ac31482151bb210226f4c8371035379e43388189bcb1cd4426830b0ac5378e1378dc89bc3031c0074ddf8812377640c87351bad376e185840b042e376640d88370f8d37262b18dc9042d375e42685629bab1efc6e9c8970f3537466e78dc90ac5373e10f82149b9b1c8c39084470c8d372e2b182151b9321346e3c8670f8937166d481bc9b87012404e4dc1912e1f8a6dfc7230e3e11ec33a4dbd809202e404e4dbb86460e826dcc197000e1e6c44b87269b6f01240074db585ea0bb413b4db3808e06fa6d8c8491b5f22643f64da78ac6369c0df4dad91021eba6d5c84b0ac536a62b18da78f5e3696440884a9b470c2463a4405861610126d0c33b06f5) (ReplayFast.packedGroup 6 0xc54635408f88ba1c7c3918b1f0e4a2c743908b21128e15742ac81a9003a2a7c588859b011e2c543148cab06560e046358589002a193c0d1821918a6084c3df872918861e6c0cb408f8aba06a400e8559011e0dfc2b68b1306261c7c3928b1d153e2c441f187211642166c2778723163e251c38a830105fe2c5c02583911002201439f874310da229c30182d903fe1b844dc862b01862bd4537c0d71b6d023e589831308ba1c7c3928b1d0e422c8454f8b110b362ed41f184ef0352007438a82ff05da068458b804b14de0e4475688010e7e1d9441d886d0a86023c4dc81ff1c9202ca047c71f0aba0c0417f80c30122023c74a4b178e3e2a7c58881a9003a157418082ff162d2c4e38f8a9f162206a400e855d06020bfc5898b17818a3a4c4dc4b13835200742ac855d06fa2c5c537c71f0e4a2c743908b21153e2c442cd81a9003a11742ae830105fe00240248e6f1862030c5fc8a6f1372056403e8c1316260cec0894b17835200742ac855d070215b438f8725163a1c845908a9f1622166c3918b1f128e003c75980d70c562bd254fc1a9003a1c94391855d0ab22c5c54f83230b120e0254fc71f0e4a2c743918b1f162e2a7c2b8824d08ba1c8459087150aba154c58a8629093e13ac34a888b0e7e208421a831307412c5e0d4801d05fe0bec58b856d03692c5e58d845d1d6232ac1c18ca11d6a06a41a2845d0e3e251439187210ab2152c32786470432186430e8cad1932314c10987bf0e521f8c75b8c6b06c631ec244845f162d3ade00a831c9d6b11742ae85531b753ace38f8723163e1c8459089470e2a3ab400780d701aa2bd451082491d453ac622e871f0e462c7c3908b210aba154c3148dbb16292c6e22e855d0aa62c6c1d04eaf81ae003a756c71f0e462c7c4a384a713ae03440074ea98e421c7c590829309e61c9458e83eb03fe06143918b1f0e2a0c0434a888b111a1cfc3a0878b0ece20f40a680b30a86058403c8e6f14dd2c6e38f872116422c6c3918b1f0e2a0c4c1918b150c52127c2758ea90ada1a54445873f104210d2754c1a9003a2c3617f82fb036906a638f8723163e1c9458e82ff05f606a42b68571153e2c340da4e9f8e7e20041c74e938e3e1c9458e87211642166c22e82ff05ea2f9c0298eac961b1c7c3928b1d0e462c7c0d48571153e00c44dc803313ae3a7c754855306020bd45868eaf1d622af40278e929d63117417f82f503b93abe390871f164211743928b1d05fe0bd45f3859d1d5b077455e4b0d8e3e1c9458e83eb0e462c7c253818300961f3605b85fd8ece1d043bf811e82d303ac390871f16421c542a5830105da13cc149854305c605a40bb8a6e8353117438f8725163a1c84590855d0aa606a42ce859b157a2c4458d87cd161a0eac025806b00da26e4510818503fe13cc14985fd0eca1cfc3c5814e96371c7c3928b1d0e422c842cd8b110b3a2af422e8723163e251c2ac82ff05f60bd41278e9f13ae384c0ee80c700ca003a3e6c71f0e462c7c58a849f0e422c843148725163a06a42cd8b110b3a2af422e871505fe0bd434a888d0e821d9c58d8e9d137207fc3e64b1b8e3e1c8c58f8b15093e1c8459086290e2a1a5444687410ece1c9458e81a90b362c442ce8abd08ba0bfc17a8ea90f9b07742fec04b00d626e40c287cc8353117438f8723163e1c9458e872116421c545e78ca106da0ddc75485fd10de1d044468e9f03522c54314849f0d2906a638f8723163e11745e78e9f19420db41bb8725163a3aa42fe886f0e821e9c6358c7b068a25142118b1b0932129c4eb8033153e06a400d8337063e37043f54e9f849a093c54f803313ad2c6e22e8bcf19420db41bb871f0e4a2c7475485fd10de1d04446877f176a1c8c58f872116421c5434a86930c562c6c57a811d1d3d17f622e871f0e4a2c7438a855d0aa6152c30185fd07c60f741f585c916222c4c4dc83ab01720f4a754c1fd03fe2a7c01889b8963703ac328845d0e3e15642a58ca106da31ec2488467162d2c3622e871f0e4a2c743908b2106462c442cd8bcf06ee32823e6c3eb016d117622e87cd0b321c7c3918b1f0e4a2c743908b210e2a15642a9854b0b8216fc5868b1b0a6e14ec24c849f0946129c58b8b15161e275c19184550c4e036c06e8a210c920a4c30c86e1091a2284090873f1d3a21b44dc8ea583fe180a58dcb0d0e4a1c843e685bf08ba166438f8723163e2c8438a85590aa6152c75286270c5218ac58a8af508aa037406f83130646275c5108b0f030613cc1498ea90e7e1e2c450814b0dbe135458d84c719093aa638f8725163a0f9c3918b1f049e060c38a85590a961df43fb888b02360d6434980eb08ce19442468b169d4b11742cc871f0e462c7c3928b1d0e422c8438a855d06020bfc7528a21030213cc1498ea30dc20b6c126824f114222a454f89d70e7e1d1443687910c06053c1f383eb00962c3c4dc803301893a9639287210f9a16fc2e0845d0b321c7c3918b1f163a1c54752869511162234449873f0e821d14450886f0f063aa44eb8183023e007474e89b91d5707fc1f586029d531c8438f8b210e2a036c06c8b1515ea13ac753c28d0dc13a96127824913ae036457a4ea3852613cc34a86e111163a8645188a09d3f03744eb4e9d8aba0c0417f806b01893a6e39187250b113a2e30e8dcc9d0f1e8c5cac8370fcd)) (q (ReplayFast.packedGroup 6 0x1564244871f162e2d445e1cc7b1932117c6564b6583222b0c2ac855d06fa1c94391871f05fe0bec5e18c5b18d20d545ad8b5f0ae206d45534b178e4a1c8438f8b610b362d6a0c8c45d1d5a1c9439185890b0e0d146248c4f03223acc63544098e4a1c8438f8b651c922e920c8c2ff0346117439187210e3e157418084090c92191c73f821908462c4458b80c51862310c5f3819100aa014c4d7440983461174390871f05ea0bb430d840904322f3c588827b192a2d941388b4698630bfc17a81dd16ca38ba5e7cbcf1962310c00a81970f361ca43df82710429102630e861b060e068c39187210c9e108c6338bcf193232c400a831f0fc61ca44098409098e30c2633c30708ba1c94390871f187a006c18f87e70e721e8c0ca859f0b422e92624c2ff03460c3c39287230e4215742a582f505da171c51e85bf1cf6164c0e082190aca074c6e686470846035c007804907a207b473881a11847115c1168c23187206446244c239846064461e4c2398ce308c6388e7d898e39f20c8c30700360644743831e9d6b15943234ead88ba15742ac838114de2c347568eb38e421c7c759859b0b3e2c4456a4eb38e4a1c8438f8ba516222d92756c55d0ab20e0439287230e3e3ab46508ba316b63ac62ba8ab294df0c3c39287230e4215742a582ff05ea171c51e85bf1cf615940e9833f0c8e29bc1e84ead8aba15641c087230e3e32846358bcf06ae2d7c754c571154d32d6391872101b6036432749db8aba15641c087250e461c7c4f089e3196a276a74ac657171d3a4e39187210e3e2e9c32b8b929cff1c8c390864901be191a724c59f15a938be390871f0e4a2e942ae830105fe0bd406281dd13962b54029859f17cd2d96392871f16c932d62b7816918d22dc61a68c7696db1c94391858f0e3e2e8c4f08ab316b615d40138bcc96cb166c2d08ace95f71c8c39080d501a6193a561c7250e4615742ac837d0b0d25d6229832a88bb1c7c3908b73128e1c945b6845d0b3a2c44561445d92ea068c74d845c92eb251c621845d0e3e25cc4ba872316e21c845b98afb16ca18a4655864f06562a7c10c8c6b068a006c5b1831c95f7251c6298c430e3e25cc3918b710e422dcc2118afb18d6006c1908b6b0fc60864315872919561efc4098649088e186430d8c99195a32c420384090cae1aa410b4afb928e1c8c38f8b710e422dcc6548afb0c56114c6554ca985f60bd47174bb586ee0c9a5b5c32116c73a1c0cb4b498e4a1c8c0d985888edb1d1c3b64b2b85fe1c7c4a3872116e61c945b682f503ba2b0c2ce8e8495eb00845e64aa982b22fd222ec45d128e2c424e0c24f0bf911764a3871f0e462dc43908b730e4a2db417f82fb15861674650856f0ae22d2455481b5003a00c474287250e3e2db44e083eb128e1c845b98ac30b3a2ed414881f90e2a012c57a80b70eca117439f88a10db52c7e1988b1d9b62158a58dc7250e46161c6504b178aba0c0417f807700ea012406142258302089258ac4a7023d20663e288190426195c2034abd908e158a4a3c7230e3e2dc43928b6d0e420bd417685c7128e2af42df85931c52162455482790ae239fc5954abd8e421c9438f872316e22dcc57d8a3d0c5616fc2c9845d1969288639087250352171a4eece870329251e392871f0e462dc45b6804b128e007457a8abd14422bec1248a3d19462edc2b7857116922aa40188033138227740ff83eb094e1f3251ec7250e461c8432485650b7d288602587210e4a251c00e8af50b321c7c3918b130b7e15942c986471442037c51e4b1385f62c3e17a822a95eb1c8c38f8b710e422dcc315862915f62d9406f80dd147a27740c084f30526053c253824f023e2b963c588a30ef9251e391871f16e21c845b98ae50c56251c57d4ae58e421c94391871f16e22db417f82fb157a06d455485710b7e164c22e8ca8957b1c8439285c70096166438f8b6d0e2a15742a582ff05da15b42df8e7b0b26288451e8067138206140ff83eb0c0621d43a2876b016601e40f683d115ca01fc5b14a218e3e1c845b987150aa6152c17a82ed030213cc14986e111521d143c8814d04fa1364595813516d5275e3a188709373017400749478e3e1c845b9872316e218a45b280df147a0a4c2cc84f30e2a0604025814f0f221d1445486df08bb1a8c38f872116e6154c2a582f505da09f426c8b2b0d522daa0d4c2ff05ea074a0b4cbc517860d2c5e6408f8e3e1c9458e808f161e0f9c3918b1f0ade1c845908b13157a167438a81f90c0621c43a1883f0fb621bc3a0877f128e1174655862b15ea26e44eb824f030606a425180df023605a45104b1388ba2c4617f82f503a926e60d4871f0e462c7c22e82ff05ea2c4c58880dd01b62bd4510824913720772588c1a90e3e1c8c58f872116222c82589c94703521c7c3928b1d0e462c7c22e872116422af42ce8cab162318ac58949478e4a1c8c0478587128d26e6025871f0e4a2c743918b1f011e2c3c2b784a30e422c8438a8ea31d52166c4dc806b1621251e31381a90e3e1c9458e8723163e023c587856f094611743908b210aba154c650859d0b362af458889470756012c035806d13722884754824f0492275c589c0dd15e9251e22981a98e3e023c4a383290e3e2c542a9855d08ba1c7c3908b210e4a2c740478b0f03520e845884a9f8e4a1c8c2c341a98b36) (ReplayFast.packedGroup 6 0x18744e2856d0912134c0c283eb03fe180c5bf8b8110e213943a1883f1ce50c6e391871f0aba15641be8ac302d20c6c5af416996e205a462d835518d10c6e561809105fe0bec0da871f0ab215741be8b4f088e259456180e10706189c38a8af5154e31dc6348bcd192e093400a831b0fc61ca440984070932117c7518ca51472186473f40918e461c8438f855d0ab2152c2118091134618a4198837d0ad2191c56186190c3a2c342448af518ee31a45e68ca5192e0d3422f8b508ad315642ae837d0e4a1c7c17f82fb17aa31b463e834d16b615a45538ac3036915a63928723034615c42c78ca28663268c24f86290122211c1c184230aba15645a4837b0ad22edc6518c6d18fa2bd41a5884d188e1c7c3928b5b03460c1c27584230e2a006c18e87e30fce1ca439c87eb0f46065c0ca8219066203941f5802d137d15a639187210c9e15a463d8cb11bb200dc6ff80b91c5137660678e98996315742a980391bfe02e41d14cad8e8a060c3c1811e98f71c9439187210c8e15942e04af58e4a1c7c57a856f1d612bd6392871f1d522d6a54dc57115e9268e0488a9b134531c62a180b30ed220fa4dccb171071268e38f87230e4a2e8c423855d0a9626e463589a307ba0fac5bd89c901720f32635c55d0aa60e8a621c54317231dfc447883c93731c7c39189e30e4a2e8c2ae855906020bfc1be8b5f07ce268c06289c900462b0c0b449a38e461c7c4d18847009626e4031800f01a62bec582862f18d526e638f872313c612844dc84eb08461c542a9854b14a6038c14980c9147a391426a8b910a122e7254dc9b90e461c7c4d18091108e13ac2ae85530602310c529829318e218bc58280cf001e31ec54d83a3193701247374c7b8aba154c63d801d07461c7c39187251746012c032805f029e2b4c4e4878f03f20fac05b87698e861da263dc71f0e461c945d187150aba15642a9854b06fa2d7c24e83e70746012c0248e45079a14645bd4c718e461c7c42380911886294c14989b909d61c542ae85530dc222a43a28791029e012c1d14c6b98fa1c8c38f80c9018e28f464d8c1908c22e42621c7230e3e268c2a9830105ea033471d49b98e461c7c0c0818314a6278c65a80d9176e18bc5824091908e108c391871f0aba0c0417f830d073a0ca44dc8091030606144f189c9005e0312048c71f13721c8c0488495172212844f1853b0a660c342118329108e0e742a9854b06020bd40aa8a531886135426c84131c3d310e51e87230e3e15642a58b9d188612442458621083d310e38f87230e4a2e8c38a855d0ab20c0417f80eb0242041408180c506fe023c54d89c90ada0ac409781ff0c0605b4611c86b162f22bc3c94a3d8ab2152c06480c709150246391871f13721c945d18847062613ac38a855d0a9628f458b8c230122150a611c847062626e451e839d0aa60c0417a853502aa13ac391871f0e2a154c2a58c23173a135426c84010d4610c436f8c319d12208a611c4230e461c7c38a854b06020bb4720850f17222a6c0bb8103018e038a048c3dd07d62dec4e483cb079a0244609c5910bd92c5e27587230e3e1c542a9854b10761cfc41088a108621b7c20086a309a62e74537c4c7185528f6391871f05ea0a4c1488a531c862b4a4dcc423108e0e7439287230e420bfc17a86291922191c2b2897583a6170243fc30d0655213663e871f0ab2152c06480c71936122c60c846116a12126618879a908f038439087250b8e1c8c38f8c910c5218bc58282fb1c452066390871f19561c8c5d38b8b0c5a0ebe5898b06866307e414886e11142229439f8741107621b441185430bfe10cc1d7845b06611cd608f8ae5029d1cb632f863d8f82064644c887e81c303842b487210e46193c10c89750322117439286470aca186430e85bf0c7a31ac6568bcf18860c1c5a48121018e006c0078735012a158c42388490e521cb43cd887f032e068c0cf8457045a197a04ac3011ce2043404a8e6e8e6b31ac38f855d0ab2152c2448bc316fe0dec18a8b168c7b1c9439080e10e46191c2b285bf1d6611722b4c7230e4215a432340e188ba1c94390871f0ab2152c211844701c20c141878567133a269c2df859b18f632646298c67091232b422f898c81c3111c211897503221c94390855d0a960bfc17a82ed137203842e38a3d0b7e39ec2c98a6f0382086406e80d703a60d14007804900ba07b41e88035034239c40d18c2281c311744ba819113723acc223842318d632646298307169232846338bcf0242031c00787350c7a038460983451892006c6214735860e319c65687250e461c8438f86491886086400d8563108e213439487350f361f8c40c8197063e15cc5d14c678e461c8438f86190cea19dc3248457045a08642038dd904253126746831e98631ca455e4c138aba0c0417f833f006e016c04680c0979f304c62982fb05da09046568231011d2d96391871f0ced26e64ba81910aba15644dc8b4906f52c6e09080c7021d26e622e8975032226e45b2844712ea117439187210c92186458b8eb318d631ec1a58b1a96cb037406b803b03460864588800f081200fc6358c43060e006c6dc49b98e4a1c842e38a3d01ba035c51089b9006d25d6186897483231c94391871f0aba156417f82fb03220df45618b6516e22d6c5af81b5154e15c46444b7182d20d5c5b84b178a96))) (q (q (ReplayFast.packedGroup 6 0xd4a394c71f0e461c945d1824f094e060c4cd8721174a1c5408d8c09180e302c3be878300362dac39f8745032e13ac41088930f3610cc3488729080219443df87d104251fae38f872501fe2a6401689e10e461c8417d82ed19521f3432386190482023c07687d08fcf0384313871f0e461c945d1802d13c2093c25381830e422e944ce80eb018e046c007877d00c61cfc52880e309e60a4c22983528fa31c7c3918725174615642a58c1b091a3a523e6c7230e42110c30e86468f270b8c08e87d90e93223c3bf40ff846a1c7c392899d01fe003a3a1ca5109e60b7c572811a8d1b1f6417142358602326a07fc54b06020bb474040fd84f62d02067c1830f9903363bf888f0ecd00b6025802d019a03ac392871f0e422e944ce872317461c542ae85530602003c02480cf1cde294454c818109e60a4c16f878d0f221d043a28823115203ec34687430dc2023c0708599020a0e845c7831308a6126421a8b8481f71c8438f8725174a1c8c5d186290c562e1406e8b02819b03ac392871f0e422e943918ba30e2a03ec06680ff01fa032c54c8a51171e023c33d84990cae09141588c35193a315c097812d1bd61a4444a82350e8e1f42346c7210e3e1c945d2829309e6060438a85530a960ac4346814d0f121e443a487450f2622a40b686dd0a1e1a8c26c8b988d1b1c7c39282f505da1a323e7c8af0f9d1d0e38f8725060239bc54c82f505da30cc346c12d01b709dc5a0402d85fe0bec17a82ed005a389a067c7210e3e1c945d2872301b62e8a016c04b0e4a1c7c4ce802d001e0c04390871f0e4a2e943918ba30e2a154c2a582ed0192034406780cd02ee2e14581864f14a22a642758629051a2edc16f8c330f2204bc3a28b991152135c35186dc805b0c04390871f0e4a2e943918ba30a960bb4024817b153200b452880db81b632d40318061170a11742e38acf0c5205ae2d08caa805b05fc02587210e3e1c945d2872317461c5417a84f305260b7c3c5873f0fae1a34567802d156609340fa82e305620ab40478e1b168100b638f87230e4a2e8c019802d16b6271c0fb816a8d1b1c8438f8725174a13cc0bf804b05be1e2c39f87650092007417f82f505da017403289c708ba0f9405b81f115de07b473d81d482d71c9438f8721174a13cc1f487150946060441d85430a2a2e3c3eb87650526156417d80b701660074011816b13c20b8c7098245020a023a1a9c7150aba154c3c588a105be1b84025859907550cc61278691023e0c6e44980d790861e0a048c7250e4615742ac80d706fa161c2ac855d01ae0df418d80910e4a1c8c38f855306020bfc0b4896716b62d7c5a7845501920cc4651862b15f203744ed8b0d154e2a6c4df80c51b6e030a198c0d70ab21c7c2ae837d02d21c8c5af82ff05f60cae0da8af481af1c8c38f855d0ab20c3406b837f064e0ca41ce844506562d7c1a9868d06622f12346c35518e90d4e17f87230e3e1c945d1855d0ab20dfc5af8301018a27240ff818507ce1c542a9854b18ee2f3464b860306a6008c436887113c61cfc3a180dd01b61e2c41f8b0514a60a34279814b09aa150c2618b9c8ad31c9438f81eb0bd90e462c885ea8657035c17f82fb036a0caa198c35517910cae2ae855906fe2bd464440d78e4a1c8c2c380910e4a1c8c390871f0ab2154c2a580d71712398c22285bf0b26134c5ce8c9501bf29bc64240d78ada0c6c04887250e3e1c542ae855906020bfc17d856901ae037c4a3839d1cc603145c28b7f138a06141f581ff0c0621b443788710e7e1d043a188a10efe22343ed832b15fa0cc43468391049e09144ef808f0e73041470943918e3e1c542ac854b0d26194424880eb02360e444ef468d8e3e1c542ac82fb094e1a344ef8e1307230364081810514862a34047829305620b8a198c71f0e2a0cac57e83910dc20b5c14986951486129c19843918e3e1c5429b84f30d2a290c127833181b2277a195c62b0492163c29b869481bf15b4189830d06361c9439187210aba152c18082ff0706171c1958e7b088a0f2c2c487e70fd61cfc4368baf01be031471483310c563242198c7250e3e1c544db8ea51605037e27787230e3e1c542ac854b00960e4440287430f1e229c2c782df01be122c244823f0ced037e57f80df148d0b7e149814e81af024418d85690ada0c4c18687250e421c7c38a855d0ab2154c2a5830105fe0bb439c8e63088a11742e385bf1cf613bc2c983cb09a61f9c3f5873f107621b416f80c500ba012c1c88805001e1d0c06380d7114e05dc2c78b0114d205fc19842df89321c9438f8715108e14442a1818505be180c4e3484796ea270c0c283308fd71f9c277880107151f9e392871f07c60f645bc473988ae0c34392871f0e2a15742a9854b06020bfc5c2832b073a03144e2818507d607fc30188710e8620fc1988b8109aa1a3e064841c8ad315b439287210e3e1c542ac85650b7e17047318e9d170a27141f581ff0c0621b4437873f0e822284446868f0ad22dfa347c71f0e2a15642a582fb0e72122432886711c46023c57e82450c561a3a39cc71f0e2a0bec2098b811c46139457e858f8c563a9a2b4c71f0e2a0bec24c8e2315fa18ac124869486631394739431b81221c9439187210e3e1c542ae85590aa6152c18082ff01c20c6c1868453073a0ca45c28b890c8e03141bf86190c36) (ReplayFast.packedGroup 6 0x3ee13a81bc81b71c7c17f82f517ce076406d89af00aa26d206dc05100a6284a030c55d0aa60bfc17a80e1074e0e8c22981d318f500b6392871f0aa60c0417a802d00c2055452840ab8b261b12030c02d0e421c7c3928ba50e462e8c2ae830105fe0bec17a82ed00c203ac06d80c51c4e271c4f080ab08ba01445de8021156603845f5862b160638a406ac5c708122f9a055c71f0e461c945d182ff05da0bd417d806101d6036c71389e1049e129c2ae8301005a03144e38721174a0a4c27980ab0c522e1406a8e5f16b6008c07d40ab81fa15740168553074e166438f87230e4a2e8c17f82ed05ea0bec03080eb01b6389c4f0824f094e0c0406289c70e422e9438a8bd51d46008405540fd8aba00b42a983a3074e166438f87230e4a2e8c17f82ed05ea0bec03080eb01b6389c4f0824f094e0c0406289c70e422e9414984f303021c542ac854b0c4e1f3437088a10e7e20ec44586910ca212345c7846308ca2f945e580af0a85036e390871f0e4a2e9414984f30e462e8c00e80fd170a035406d89e1094e040a07dc1810201036e06a87210e3e1c945d2829309e6060401687150aba154c17f82f501f6052c3c8874511521b842cc81dd01b5035603080eb0e4a1c7c2a9854b06020bb40bb8a99025a04bc5a08b9909b2135435e86bb01aa278407d8dcd192103f603080eb0e421c7c3928ba5052613cc3918ba30e2a154c2a5830105da18a424f810502ee2a640978b9909b2135435184010dba22943a080fc820b1c7c39187251746127c3908ba50c520a4c2798181005a1c542ae855302961e343c887410e8a208c45484350dc20c4c1d1845d01c20e1c5f541038302093c080c11f15ca052a07fc2f505da09e2048c599012103f6411843281ab1c7c39282ed0a960184075830102ee2a644ce855901de03b45c7808f081a1234338856a80c31c8438f8725174a13cc030873f0e2a1c8c5d188a101aa16642c78b0305261b843138b1281ab018439f878b01aa03f438f8725005a0bd417f81dd03962b3a07ec71f0e4a00b417a82ff03ba3a1456740db874e102422e40d58e3e1c943908ba5052602a627980a78302053a030c71f0e4a06043918ba30efa01844f084a7049e046a030c71f0e4a0184581888b0e462e8c39082fb05da029c07d80dd18322e1424f80a9048a023c12086190c8d02a617d80fb18320bb438f87230e4a2e8c38a86910ca209040478e8b0fa1029e016871f0e4a157418082ff014e271c09080c4814f1c7c3918725174603545c7849910761e543908ba509e606040168715014e0b44122808f0202048454c85150a8605c405680a91779029e445871f0e4a1c8c5d180d5171e126405387d70e422e9414981810e2a0bd417682e301f61a4432b808f02022a6415680da814f1c9438f82db03f62acc38f87230e4a2e8c38a80fb0242029c34a40d58e3e1c940308b0311161f5c3908ba505260604016872317461c542ae830105fe040c0828a99011e091415882e301f6048406e80c5170a271c24f81fb0d2a02ae55980a78ada2c32030c7d70f2a1df4390871f0e4a2e941498181005a1c8c5d187150aba0c0417f862b049201844f080d50a66126424f84a3171e2e145ad80fd0206041454c808f05620b8c0b880790182271c05380aa81fb00b407f8c18814f1c9438f855905f60b4c0fd80a7156605c40198a990206384a055c71f0e4a1c8c5d180d509462d6c24c8b8f0a661df403089e104921f5c3ca8721174a0a4c0c0802d0e2a2f7408181051532023c15882e302e207ec0558ab300662ef206ac71f0e461c945d182490e422e94315871511161a543be806113c20354390871f0e4a2e943918ba30c56086401680fd1832193c07fc0e108a631aa07ec56d0e3e1c8c3928ba304320514016855d06020bfc17d8121018e03144e3805116560cac2ae855907020c8c07340d58ada1c7c3918725174609243908ba50c560a4c279802d05fe0bec5ee822502422ef40da81a5156501861248181094e046a016c7210e3e1c945d287231746012c01689e10306129c12780d50e860354390871f0e4a2e943918ba306a62c0c315899d00c2003c0638afb18310356390871f0e4a2e943918ba306a62c0c31580ff153200b44f0824f094e012c38a82fb05da03ac076808f04821944348888b0e7e1e2c07e80d514a103f60c184f305bd035638f87230e4a2e8c01689e1049e129c38a8721174a0d4c581862b01d603fc54c80ed011e0bec17682410ca21a44445873f11421f2c146899d05ea088c030800f15f603546198b8509d61b74351827301f90186390871f0e4a2e943918ba306a62c0c315806100c62b3c2e3845d01c205aa394c12f1d2d0d4e392872306a616243bf83530e3e1c945598b130e521faa3bfc3530efe1c7c3928ab30aba15641c0801d033e2c4c31387d88e6b060c39a47d98e3e1c8c3928ba3005a278425381830e2a0bec176872906621944120477f805a00ec5b647298e3e1c9407f8a990e462e8c01689e1049e129c0c18721174a267438a82f505da03ac063811b001e1dfc3a082770fb22d0414482ad05c607ec0fa89c700ba2b3a1a9c2fb161e068c10c871f0e4a03fc54c8723174600b44f0824f094e060c3908ba50e2a0bec176862701c20e0c3f387eb0e5203b404782410ca21864348888b0e7e39fc52884f30526)) (q (ReplayFast.packedGroup 6 0x2d842b78a9f179a2ecc0308ca318820f9c251802f065a0d6c3fd88730f021ff442187dd134e1c54180855d0a960bfc17682490c5a088408f8b8b13ca0344090800f02f6303c0b58a9d02ca030417181ff13951196390871f16c21c8c39283010aba0bfc17d801d0186272c0128ab50b0e06d21d7cbff17ea1a0460143ab86c62a7a11ac8510ac505a6310822480d311542158b8a80cf012c390871f0aba154c2cc8e83075629540288b7280bb18846df402f8e421c7c180854b05da1af4390871f0aba0bfc180802f0186272c2a583cd16fa01f45f8402f8e421c7c3918ba7005a0074017856f0ae22d8455a8741006600c44f289cb049e129c1f580cf009600b438f87210e462e9c017856f16c215c455a8031139600cc2ae85590ada0dec030805d16263a0c074405d80961c8438f82ff05ea0c8c5b9805303a62b52017c7210e3e1c8c5d3872902d21ca411a871f0e4200bc4e58185003a017442187830e462e9c0338ab500662c544f2406783463a6a02ec71f0e421ca411a8741003a1c8c5d387a903662ad412681a6805f1ca411a8377003a0184390871f0e462e9c180855d05fe0304018802f00962ad44f2824d094e01a402e8b8b08ca2b540338a550e7e0a2c1d744658e3e1c845b98061005a1c940e0859f0b8e206202ec71f0e4201a45b98723174e129c0258061134e15642a984550192003c02d805d14aa2b54278846480d31c8438f8723174e129c0258061134e15642a9805f00d601a40078ad514aa0a3c39f8b8b0192115239fc4ed0e6914ee00e87210e3e1c8c5d3802d0602157417f853b0a720fac1f189cb16e60304018802f00d601a40258ab513ca2b5452a824d08cb0a3c39a42358e521d0401687210e3e1c542ae854b17ea31dc39f82350c020f741e68b7c846b0074390871f10e221cc11a89e50242119211ac78111222ecc63b87210e3e1c8c5d387150ab2152c12784a70d260474328846701d608d23a0c02d0e421c7c0fe81ff156a00c44e5473f8e421c7c2ae854b0b920ecc1e98b7c8e532a7c64446bd82f22a7226bcbed0e421c7c5888ad503922fe2232c7210e3e152c176830102f62a745fa8c0f02b230ba198c7210e3e2df40168af30b9e1c8438f8b7d0e4a2bcc2f8807f17f50cae43a829190861daa122c1ff07d602ca11ac49117250896391871f0ce905ae390871f046a012454e8aa9185d05a6126824f156a00cc4f240e1992e303c2308b9280c305a45a487210e3e189c0b580e1044a05a400e806115aa0e0c3918ba7134a00b438a855d0ab20dec5b0856f0946310463b8bb318d2006c1228423088e0c8464b87e3112e204c203845f08c20cc4607812113c9091663d81c9194108960b4816b00c21c8438f89a7005a1c8c38a85590aa6152c18987cd08a62e2c63d86470652186c30c837709ae12245cf8b9308062f0c5d88c970bf639020b4c16b00c21c8438f89a70aba1564112837f16c205a42298328844b05ac030871f0e422b5439185590aa6152c56187cd08a62e2c63d86470c3618642448b931786135c5cf84030f2906a6590867b093105ae0d4871f0e4203840368a5500ca1c8438f89a7001e1c8438f89a50e460c042a9854b05da032406384d502ee2e7c54e812f0cae30b461086190e510186070806100961c8438f8245001208d4031805f02d62b54195822505220724620432b81c21c9439187210e3e15742a982f505da161c1b1827707422d1c204846506a50896390871f153a29542a9854b05ea0bb41488ca1185e31ec1128593025a111c13d84d706550a46390871f14aa1c8c5d380e1005a15742a9854b05fe0bec17a82ed0ae215bc55a8b61036a0d9401983a101c608942c9844704f6135c1a9832a82d7189c01687230e3e1c5417f82fb0d7a294c50989af03f20a442ce818507d605ac450873f0eca21b405b8eab003a15b42b881b514151af60708627005a1c8c38f87150aba154c0c084f30526053c16f878d0b3216743a083a115a6208c18984531c662b22122c30f0c4e018402587210e3e1c542a9854b06020bd4176800f15f6032406381770e8e1af456a8a1305260604279814f0f221d1445486dd0d4609ec26b82448d7b0bb42a5830102ee00b4390871f0d7a167452a8a9d0cae18643bf46578e421c7c3918ba70ab2152c17d82ed091a09045c9808f0cae03cc60d477f8e421c7c176854b060205dc016859d153a1c8c33b8675045a115c3c5877f0f2b072461f478b839230e23bfc77f0392307a3bfc12f025a376a3a3c7230e4231ec1128eaf0aca192235ec7230e422f3c6298c990c320c2c39442df89e60b7c35e86e081ab1c9439080d508b91d0e1878365064d1266390871f1d2612645c9472998ce108c323431b8306093c253811b06361a5235ec8a90d77210c3c8458f8c3215aa24cc0f1183503f607e8a4f146a04ec50240fd81fa2a0c0978b3c88cb1c8438f861b0d8510ce19183aa86a70d4c13a826f18b102ae390871f01551026390871f0aa6152c26c84d50b26188c36043878e8e1e621a9cc3704e23082195c71f167a2a0c0978c2a848b1c8438f8ad514be2b343948ac0844b1c9439085c081b71c94390845d0b8e102406d416b8e421c7c52a87150aa6152c37086db09ca1a8c26c8a4e820b3814301410386ca00e2080c02d0e461c7c5a28571154903f609a812d152d) (ReplayFast.packedGroup 6 0x5520bdc18702f505de0c381768c2b1c9430a46138e4a184a308c7250c21183e392860e883b0c4420e441b8622106a20cc31108310c96186832486830c3c1a0433f861e0cfa20fc311083d108618884208de71c8437946a18e461a82389c71f0e251a7e391869e8d3b1c8c34e469b8e461a6a0bcc18702f11c4638f87108e1f1c7c387470d8e3e1c32378c7210de11bbe39086ee8ddb1c8437646eb8e421baa110c18d044121461868bb485430a8472147a7911e1e9a426c2170f8a06f23efc2e30a86392c3ef47d58faa0b8a425c2e30fc21f7a423c217037e1f1670c87c486870c3c1e3834287ab158c6d28864879f0f542a483ce90432d2456147b7915e1eda40ccdaf0f391fee11682168fe3324c22f8c848f6b1ed45f840958e421c7c04a47eb9b5e1f023b0c8370ec11f9e23383388fc71c8c3908b5d0d4a2d4a3ecc6810cb91f5e32e87f10fa3219c44147b58f6a323a3e5cdaf0f591ed61d98c74866b0c2419a479b909206623ccc7230e3e00b45ce8571155d18e62a9854b09b1023e31c86010e42023c31c86a716311e563928721005a2e5c3538b368f231b342b186af10f6212a232c7250e3e11923c5c88110c91e0e44b879b03291dfe1c185be8e7f131c39f47378ac6001c39b884e8ed72dec57385cd16ed195e39287230e42195a3a3c6b11136102a3a2c4a30e4a1c7c59785cd16611d061168dc88e7f377420547298dee176235ec89910c5195e5d08ab10aea2d6231cc721011e2c243528b0a8c031aac354802e8bfb30ac13a87b48bab011c6e2453b9572172c55b44d7957e1a9c56544a38ba2173c016449f80fa01fc53144998ac636c419a446595be2d342e68b4a87c70604125811e875f008c0fb804f019d0cc631c856a8657148438943018a4e1222112c5d50ae2196a110c3ff0422030a0d4c2a50de105ae1fa84f70ac105a638e860082cb1c8412e86410d39053e14986de825315142a483a681c312ac29283ef0ac103762c885f281b7150c4dc817081ab061402884f1029d02ae0c0828f009e053a030c61d06220324223841e80ab093c25385431722046a017c055005e0124390871f134e0c042a9854b05ea0bb400780c7019209dc0bb8b47153a0d4c32b861f09aa1b0a02ac5530aba01841d18054812b187c36040558e421c7c180855305fe0bd45b98a2103b22b5406a805502aa2952030c71f0e42154c017809505ea0c04024815514aa157417f87230e4a018405580c5139600b40c080790e2a15b406d85991d5621d4421876b048a013c56a805116e600241d5855901ba16247318e2901cd036e2ae855305fe0bd40ec83a701b5037654f806081570ddc2c340958e421c7c4d3800f00c20eac390871f0602152c17a82ed018e032451e8177153a195c112861f04f60d4c5a34061805e01e4390871f0e462e9c016855d0ab201840558b8b093e02542b7857116c22ad41bf8031006600743a089cb13ca06141f589c10169025604a80610e421c7c4d38c7701ba003a055c0610156038404a87210e3e269c00740e198ee1c8438f80dd818e032451e80e08157018401780790e421c7c3918ba7005a15742ac856f0ae22d8455a837f064600c400e874100662dcc4e589e507c601a60c28068812b018401780790e421c7c3918ba7005a0c042ae85590aa60bd4024815514aa06040b2856f0ae22d8455a837f006200743a08033139627941f58069849e129c2fe80b480c3018401687210e3e1c8c5d38b610ade0592030c36500c1019e20480aa80c31c8438f8723174e00b417f82fb036a2ad42b88164805f1c8438f8723174e00b417f82fb005e019c03083ab17ea15bc2b88b61156a0d940da406180ce00bc03087210e3e1c8c5d383010aba0bfc034805d075e02544e580c306da2a7a04ac067175600b438a856d012a135c0258599048a0cac755406980ce2fbc0308bff0e421c7c2ac855300d22fca04ac06717b61c8438f83010aba154c17a815514aa01441d18b7280cf0c042a582ed02f21c8438f8a9d01ba00bc2ae82ff0602019c1b680c3139601f45be833b05f6156404a8129018e044c03d8af303363a6a04ac02f01ba019c1b180610ab2154c17d82f502d21154115809482d31c8438f89e5005e0c042a582ed019205a423e8179021905a638f87210aba0bfc180802f01ba019c1b680c31396152c176817b153a01ec03e8af316fa0cec5c9816901de12645e08b210042066c55a40958e3e1c8458389e500ce0c042b680610e462e9c38a854b05da2e2c316831b01d605ec54e81591865019e06e802f0e421c7c3918ba7005a0c042a582ff05f60bb40b28571156a06d4018803313962794033817b153a01ec03e8af316fa066c19d81a880cf00b417f82fb036a00bc1b2871f0e4200c44e587410a7600743918ba700662794253824f019e019c38a8185023e1e0c42188750bfe17244d382ed018e003c0b5819b06620cec04a416b83da06820b2c06119463104390871f05f60bd41158c51043e2c1a06ec02f065a1c8438f8723174e00b45b083e70ade128c232835b0ff621cc3c08a9f176603744f2824f023d037638f872102ca2c1c0168723174e2d842b78465153e2ecc5e683e7094600bc196835b0ff2223c41e87150602152c176812101ba03640bd8c0f1716295454e816709da150a0b2c465005a1c8438f8723174e)))) (q (q (q (ReplayFast.packedGroup 6 0x105406585fc8e8b0c4c39287210aca17042df81b7061e2ec42ae85590aa6152c176861d0c320e8c0358065001e031c24685fd82ee39c429dc09907a1128e1388043109911961908b95066b0c1c2b141b79762323c3918725036e16240d18587068a15745d8854b07960bfc17a8c75187a11940e9853b094607845f88dbd1b862f24051801300520cd43aa87f48a770bd40db82ff08ca074c0e08c3d18ea1c8c39285890346161c1a2855d1762152c1e58721169220845e4839d002616fc2c98c950a762fc43da8045066a1f2c0dd453b9b8606840518029189e1d441388dc70ff511960db8c3d0e4a15745d8854b07961c842e38465038e2f8c1ce882088cb1c9438f853a836f1c9439082ff05ea11944ba8bb1191e15742a583cb05ea0bb42c98a210b6a17f456281b704f21d122fec593192a368c2fe4a21944211965d88465191e15742a583cb0e4a1c842ac839d0b7e0c9c2c9837f192a36f45f887b503c22b5a576c9d711692bae25d82650d852ba63a4811e95c732b41714ad78e422ba438f8aeb05ea0bb4353827d15ad2b8625187250e461c7c57685cb15e111962ae8bb10a960f2c2ac837b15761194563cc8918ea0d2c6314abb9762323a29dcac50a762aea562c4a30e4a1c7c56285cd158d1196392871f08ca128c57085cb15c52ece02181ba97631c9438f8c12975717a4389425784ae1a7a5d3c185107620e43b48749016a0b6c08f4ba5840e184a5d1c2c902f12e7e2248b9986c2394a5c9c6810af12e46050809b171f081406249db83be276a2b3c567001d2dd60ef81b716e92e2e22f8338971314ac1e54b85868a0d025c0cc0f181a0c0a5bfc6dd16fb3a8472c4b7b845a067a5bcc1df045a211a5bac74103412dce118821696e3165457d4b6d82ee02825b5c6810af918c6340863096c30fdc72e4b5d8416184a5adc6d709ca1f7a5acc45f066d2d4e1f8833e96a338e43804b4f880e0d1422b8340969b1fec0d048698e7a21a25a5c3771ca52d1e1df8ab686571b1c36082c706552d06270832096630a7c3794b2f84ae1a72595c3bf06ce0cfa590c6230d1d27764ee831c8f3f1e7c6d681bc963306f43e28214962b0d941a04b139bc6344a588c457066d2c3e2218e52961b0324220841e961710f45094b07888a394a582c38310fd2c0e25584909603133c268856095ff0d8c1934afd888621fa57dc6230ad52be631184208f5f1ebc18e4af58b2a399a579c1b1046e067a577c0150e5d2b9e1f8861295bf08643274ad583462b32567c59513392b362fb857a8ec31d843d94acb8d3a1622564c23114dd2b0e2118df095830d947294ab9849e1f7a55bc35f067d1b161b1833e8d871b142b286c2956b07840dd4ab3868a0cca558c0131bf12abe3cb82e29553203441d4aa786c60d0218bce010ac636bc6f484071bf20c5c19b4aa5868a2a7658e83369537394c19384a909fa158254cc58b0b0e0984546c4ad0d3929be10f821294d30d1452fc4231ca52956187856a94a31c5c15988a10e01293e05c8038948f048401d4a4386aa0cda51ec1a3033d225e44b8562947337e43e38212946b1acc2b54a13873621fa505c7c9042528160e489de93cb394c1a2833693c7086432549e1869a0cda4efc1a5002606524edc22d0341226622b88989397068c0ce49c983d606724e2c1a1033e077c0d189c4938f0eb419f49c58e6206ea4e1c61b0dca1b1a4e0c21f137f084c4dccdd5033126de0dd89b5834626be0ef819c9347005c0ca499d861a399a4b3c681128f38040c8865c915f0c342b548a38242038a450c841116d22661d68e70912f37a4203472b8e56223e6d78336910317fc43cc9d710751d1e185874690e7060472243af87d20eba02ac18300a90b7e0c082de90cf1c6475148618616319a42ac3111ca9214e0c08e0a8f6b17243da4843830238421f1c4a107c50c6e38d831a829f1c640a74091812200ba41bc7231ce9203e12c8e208fc31c8c7164319860e0c62190c30706411a5638d86948d271c6c349414d830205320a5c18102951bfe38b86fe8e031c5c38046fd8e2e1bf218fc307063d0c76183831c8d231c6c34846db8e321b6a199c30906650cde1848336816f061405b40b3830a02ca301c71d0c05047e0c1811e8237060c08d41198306046208ec18302391b7638c86dc8dc31c6437046d98e321b6236fc7190dbd17fe38e85fe8f7b1f843de47fd9086203a3e9c8430ff91e5e4218796800f1f4c00347c98fa61f223bcc7d30ef11d563e987548f0f20dc3c34777906e1dda3adc8370eb51d4e41b8752901b21cc406480590e620123dcc8730f7120a644788289047223c41147f9911e1fe2417c8a3105d20064518800905b22bc416484f90ce21e2422c88110c11d664408758907f226442a474d91321d3241ec89710a5158e42785628a8721142a1483b907e150a41cc83d0a851f7641d85428fb720e42a142e38fba0b8a39dc7db05c5001e39d80068e571cac00344078616101a205c30b0815226e1868db682db05fc0b6416f82fe05ba05ac18501690ce6184833882e305fc0b8432b8e3e0caa446c7231c6906a639081a8848b061412248838e3a3aaa347c3110d1d21c61868e5a90df12c4731486587ea397a431c2591c4503160c680c4817f063405f40bd831a02f2061c18d01850c9e18683268183063406041558312) (ReplayFast.packedGroup 6 0x15e22d1c30f1c1914ee0338c8c882b08c44a344058e421c7c11a8dd70e7a379c0df8aeb08150246048806d192a12ec390871f1b6a1b0a1f3c30b060e3214631805d0fc509ee32886fe836f01b464a4095868a0c9c563409180ce32342b7806d0e4a1c8404a89971bae2af46f3885f0b4632542b6834507060c9c3928721172e2b1c631831517060d0422b840d0122321204ac575068a02541c185a1064e14ea04ac06d192a0d14033855d0aa606dc1d08e53084609ec64887fb0f9a375c04a8c8484f7108c391871f0d02324c30f867508ae111420a8c84836f01b464a856f068a15b439287230e4225ac5b38dd7064e379c5638c630682115c0488c850c46017420686470f96324a048c7230e4210140db84231bea3242036c09100da00b435286a30aa6152c17a82ed09b209f43ca40df8e4a1c842a986a30a96134c06f8b9681231c84392806d0d460bd4176809104fa2cfa048c7210e4a01b435186010c722e5a047c6f70cb101b62b786a3068a15b403387230e4215742a982f505da01b45638c6307420d040478b6f062a2e1c13d8b9b0c0209e45a1408f80ce3234351859b08ba1a9431c8b6880db019c6468baf0ade0f9c35183450e461c7c38a855d0aa6152c048859d0da21b4c366859b011e1fec6488ad308ba1f346eb8e53074e32142698de70846012c0368b9d14a6131c260814d080e382424b87dc8123019c646856f068a1c8c390899f157a217c19383830b52019c64681c91879023e0338c8d0d4a1b343fd8c910f9a32146eb8de71586394a033c7250e421c7c0338c950b2636d436086230b7e1704642830b011d019e3178dab1b5a1fd403381df1b6630aa047c1c101223224047834500ce077c17f82f51b5608d46d687a50376074c61e800100d6277c0ca876b179118be351809119121c8c17a82ed06160c1c6d18c8518c601743f18c4f04f209c44a8432180360c82048c08f068a2a7a047c2ff0c5e0bd43928721011e17042df839d03a5023e047862f0e4a1c8c2c383770b120eac033871f0aca16442c9819b0cee324c64a8c8f0dee0242047c08f191118be0478c890c5e0e0c63183071d2230f233dc01b13b918be39187250b12068c39085c7038214ee6318307187a1026424810681ff006c4e240959bce37c2047c08f0aa6152c07f8409189e36d404a8c95192214ec08084d3062218842b5453b80ce1c8c38f853b190a18840cd86768a77025464a827100ce077c39287230e421c7c29d867b08ae17040e081b90f661ec46f48dc7080e0854317862d168514ee18587408813023c03387230e3e0bd417685650b2619dc0cd8279192a1024080427b8aa6152c20684d281ff1c8c39086190c8e108c7458c8510c2313a047c0ff011e325463183070b2630f400d8e8d0e4a1c843bf831c81ff0bd43928721011e32542c985c10a7616fa047c2f505da1a8c13d808f04f203fa3ccc5910ad503fe03381df0e4a1c8c390879919261a0407f86f7191e164473d85c1073a07045f18bb31b5a36ac4a886a7133d1e663cc87fb861632143e68c908f331a8c03381df0aa6152c11a87a50e7a32443e6879909a6070408081bb187a068c00081948fc70c2c6428c930f9a1f2e3408c908f331c9439085c7064631ea07fc7230e3e1fd45a2408f8d46019c31c80ff0202066c04787990fc61f2c3fd47e38e461c8430086a516861f2e32a8c928f331a8c07f86390e3e1f8c3e589930f311f2e351863901fe1f8c38f860112ae1e663e58681192504064ba81010c021e624bac7250e461c844ba86010d4a2cfc5a18571154525d639087950ff615c455686a715411fee391872117361a9c59c47e38e461c7c5ce8601168909ee13d86a30e461c7c2a9854b19261a045af84d90fc509ee6488e8b0d46154c2a582f505da134c3fd827b10411fee35182f505da09ec30087210e3e1fea410c7210e3e2c8c5ab86a716a91fee59386a516491fc63f88c748f97019c0ef8abd046a370439e8c6319221f2c0e081b90feb09c462747cb8e4a1c842e38c7b0706108c18c47b595da17fa3b5c1a300711d16340865885f70d2c74741b788561012033c2fb0b26019c52a81b685f732545d882fb191d189675087dc85f7189403382fb19262d941168c4f18c609c41838dc885f7019c0db86510dee068435185530a960bec17682410e8a032c23e84d908411d1635182f505da09e438f85530a96134c1a980df1679189603381b7061e0bd4176856b0b2609e43a2876b034208b455d86250f961ed462a47cb80ce1c8c3908647195219223dac6f70e3e09c44ab8dc88ed706dc18780670ad6164c64a46258e8a19443124745836e0c3c033856b0b2632546498067036e2d94116805d189e32141388de48ce32b8439287230e3e1daa312c1b7061e019c2b5859307561c8c38f8c891926325434086f713421a0437b865b0bfb1f446eb40678e421c942b285bf00ce170417a853b873a0bfc0e9406780ce318a20ac30b1bba1012083c01b0329019e5d881b706261c8439285650b7e15742a983a30b8201ac032854b00ce041c1e88e710ce20682083c30f001e041c2a582ed0bf9041e391871f0aba152c243867b1ce2041c29d4067976206dc18987210e4a15942df855d0aa60e8c2e0806b00ca10543a282f505da189413b80668bfb05dc04c4415861e003c2ae854b05da)) (q (ReplayFast.packedGroup 6 0x2d2247c4930a8e123a568c24f0d212b1e1838d70958b131c6f84ac3896212a41a04abb8a8a15441e8496b880e37b418f42c58092079c04c82c503410ca6187833b12d60c9c27e8328955b39c42f785f10b2a1c92551c75d16a6185230bc61716a6397254fc2070fc61d7419f4a9b895a1a6a541c23b03412976230840694b70fc43074a5384aa067a510cce51ace0ecc6ae44b3896a12cc19449e98d861b2430d86f293bb20b426549c78a5626d6163870e8be717ac2f98975840e39724b5c0e10a4a0ca42548302928f0cfc738880f8a3a203a430c6250db90c761ab831c8ebb0fec30a43a983d606821d2c3a90aa20e923a5c0290e961d72410c52b175520560d9819c901f12ac0b547fb84ae19942b543cf8a5205ea084c2c50a5a0f3c1e8817b07de04241a047f5808a001a3f6c4610fd91fc60c6818b00691f8e1f885e3040e18523f0c3fb0c1d1d5e294817480b30164014874d0ead1f3659786651c3d1f2e3358b2e8f2b12b434f477f89521034246453f8a6e14f429f86a7055e2dfa3b5c0cb08fe188420e476184c21f820a6c4f31d42382436f8275029918ae124862b0d211c9629387248e83027c2948109058a05da392c2c70ce61c3a25bc2110189043e25584b7021d1c8e2b587218b5e1774309471f8c261c5637885950da3399c3794671890e39c232ccae50235195e31d829f0ad616543784639873a0c9a317c6050c020b2c2f546018c0a17ba2fec54f02a6110407380e304b6384a2d1c1b10472067a016c02d153515860168b0082d700b40b540e1805a03822aec02d1cc1154e016880e8a9700b47284303805a1582140c02d060509fe13f82e505010cce22f833280cf072403344098ab22a521f3c12f14650eae56d8add0d4a2b621a9c01b16c60c7a18cc51b057239aa17ac2b90e010bb6700883f159909e651d8a87025a2ca207fc9e914ba04d452d40df817200da04ac1df169901b613a81be80cf004c4e2405d8e7a06f2016c05d005a32245a487250e46019c5e48c3d002616240d18c8d039206546e98da315790176033855d0aa6152c02e80df18c601b41b28743067e394c1d383d10172226c068803680db03fc02e8c8f012a32240368067191a2f2455e883d159a069461e40ff80ba323c0338c8d012a32242fb87250e460f9c4ca40df987a0c1c04a8c8900da019c64687230e42006c07f8c9101be158c5ca845d063e16842118adf0f35037e07f8c910036019c183805d191e323404a8c890bee01b462487210e46108c323861d0c36037c64a40ff80360c4c183805d191e019c6468095191217dc03686270ac62af45ca883d063e2b342bb862903460c6204ac3ab18c60c1c61e801b0e4a1c8c2c383450b12068c0338c8d0e4215a42b187a5172a041c0cb845d063e08642cf85a10846193c5d0862d192101760338c8d00ba06740d1809519120eac61e8c630392102204ac7250e3e01742f68595192a09e40d0822d012901760ef81eb17e2011407f8c8900ba168c64a8279046a1cf41a981be84f3019c64687230e420c1c1f3899f18c61b343fd405d83d62fc402280ff03be017464982790c463214627830b046a1cf40df826f185509e66448067191a1c8c39082f505da32543008c850c3a324462782790d021b341388b4280bb07ac5f8804503be01742fe8c850c03313c64a830b04e2369a2fec61f0b4503fe0338c8d0e4a1c8c2c483ab033630f463181c901fd15e634085f7132915a618382348ab32cec0968a4c8a7708b433b44d38192380a204c307081112660d18849032d117600d831c8823391c41c43d587aa1ca2047c5fd011d10166eb83cd9b8e084a18ccc891922318c39287230e4215742ac85531742195c340837b19260174642845508562e0a17fc045010d06e637b8746836f272c08340898ec20222078ca7914d603c44e941018d4a2a0a017c6d70fbd00b66d18067191a31d40db83ad0202324c391872105fe0bd47008daf107e104464788150b2a32540168c910d9a1a040ea8c3d03922b42016c06d18ea04046498067191a368c7008daf107e06dc1d683cd0822323c392871f0be200b440a8595192a077c2b18b951b5636b439187210aa6152c3238423080a00bc2cd859d063211740dc8c630646099430087cd09a62082202c1df192631d4202849903d62fc224cc067191a31d439187210aba154c0228337037e06ec3f886a70b3e1f341d08b6e8823019c646806d0bee00b60168577080b194c19b43cd80ce3234392871f0aca17ac7008c8f107e17dc2bb802d0d021bdc648861b192904060db83ad18ea019c6468da300da1c9438f85530a960bd417683cd080a159430f86210bd6380464a827909a6323c41f8ad502011016391871f162219d21e6cda3163906de03681b6865f194c58f41b798ea368c24c4095989e02461388dc880db1c9438f855d0a9601b40db80910b2a17ac2b483cc812301b417f82ed012215742a583cb191e19c40f680671b460d142b687250e46154c6468ac718ea17dc7298b77084602546eb832f074e379c2038b8d11361044642406d80da32541a2853b0e4a1c7c2ca85ed0682115c40a83c703be18bc6428bf106160114202453b868a0244647862f190a0c2c4e3853b0bee15e2317c6230b4614ec0488345191e1c9439185f7138e26542bccdab1c021e2c41f8e57136a) (ReplayFast.packedGroup 6 0x184c2e48701116622dc45c8e4710961a540f886d5142e21042f183df147d104638c8189031a26b4058818702fa157c32884110ada1a4c4448895115a212c0fb81f103fe283c50b8a4916ba17842e486fd01f9104632880b1195e1c640c4818d135a05f42af82fd1cba329c52481ff0ae216744258a09141e2254348862b0c4e218c50d423385121c643658187031227f4156818d135a2754058855b05f205f42af82fd04661b0c07e8caf0822397434f86a1194e292432886270bee07fc37e88b111723a8442586dd048e13ac50d84698c862902208c0b1031206344d6832f17b2008c0108a370b0a2822197c18d03162b942c2803484db00f40108bd884671b2c2ad854d05f20bac11987130e1e1a742ca861b0d8d08ce1448719030e06244fe82ad031a26b44ea80b102fa157c17e818b0ca219a43338a1f022203b41218c1d0e0a184c52481ff04de1f543e782328163153417586a3065e1c3c13686690cce02c413a8187031604442aa82f30d461bc40c6817d0312157c17e8a7b13762cec51689d9166a2c2438c84f3052603cc24d851504860ac460886cd182e1a5c72e8b3703fe0fac3ef40b18d461534175870f0ca21c442aa82f30de2061c0be818b097e131c26283ab139e0f9c38c80b1025e2eac0788a79093620e4414846881631c640c3818b022206340be818913e226ac50e8a2b01da090c158849b08d2304441588270da61e143ea87db016204721d5c18703121042136c32f0aaa0bcc35186f1030e062413683ab082304ec09a86a914050eae351854d05d61c3c3288711031a06245d983ab08222eac09789ab07d60f7c51785df144d10464e784a7049e155417986a30de20f9c38c84c5097e06340be81890abe0bf420888410ada224c72e86910d9e1f7c5d7812f135607fc5174baf831a061c4d881ff14f90eae2aa82f30d461bc41f389cf0a9a0bac38885c90e1e19445d783aa9767061c0c48a7f025e28c21f3c18703120f9a5d7c18d03122eac09782b5135628541f585e1145d2eae0c6818713620fac1ef8a7d0bbe29d24e7c1870312062c4e7812f13a50eae16982d105aa131425f818702fa06242af82fd094e1044420856d112621d472e86910d9a17fc53e812f145d09b6351854d05d60cbc38885c90e1e19442aa82f30de206340c3817d0abe0bf40c583ab1cba2ec41368a7b13762cec4ec8b39166e1c64149824f094e07fc1f58bab0f0a212c0ad811a84db06340c3817d04d209b44ea812d15262a544d98baf15212ec60c6817d0312062c5168a4d149626b44e88a4904d209b45d7c719049e129c0ff83eb10962eae44a88770d221b342ff43ab8d461534175832f0e1e1944388855505e61bc42b6827507552e9e525812d15252e862e4818d031226b456983df1492177c51f4b9b825a13cc54a49d5830e06240c589d5025a2742208c71b049e129c2088692875717240c6818702fa06240c58a7b13762cec51689d916721c64279824f094e1a4c448889313ae2b4c59b85df165a14641ef8840865f155417986a30de206340c381890abe0bf40c580fd0e2e2e345c38a7b13762cec51689d90a3613cc5cd832f03ee07fc0fd81f109ae2cdc55083ab16ba39742c085830bc62ce45918b2d094e008c1f4807d174d0cbe0c48a2d0aaa0bcc35186f1167613cc149818714f6146c15c818b13b206344dd871702fa157c17e8ba105c6212c45c88950e0619445d58b371cba15b41978b390afe2c8c1f484a50fbd0cbe0c48a2d0aaa0bcc35186f1167613cc0c38a7b0a36062c4ec818d1376252c38b817d0ca6129c59a88410d2a0fa41ef86cd16460cbc596833b18f12eae0be884b10ee062c4ec818d1376156c17c83eb15a61f7c2b684a70d3e2ce25d0c18714f6146c15c818b13b206344dd87170ab60be40be824b0486093c1238aa116122ce457b8b9d166e0fac5d0869f089a19443358b330e062cd424a88a0974315b42c28169164621d42528840973b157c17e85811cb92e6e2aa82f30d461bc40c3818901fa2e345c38a2d16760a4c53d851b057206344dd87170abe0bf42e48613166e17340ff83eb0756062c4ec818d1376061c53d817d05fa0bac0f68079155e2c240cd8aa10042092c5cbc0b50ed21cea557c0ed04862abc0b84b8d830e062435586a708112e1e0c381890d4a0f9e1f38a80938713dc4e14b83867e39c41a2845712d506560e3819496ff14742454b77830605fc23080f4953b0c241a58a9c96df1c3c57a8712889b097432186a088931124226830296d307244dc81bc96cf011c0034b6586820fbc7384b639bde06625afc61f0b261b22044c089037d2d5e2c9861b0dc61b1a5aac4f7074d2d3641f879c842b1f0c40b82151be2086421180e6969314bc3874b458aca191c12e864c968710dc7294b3f88f639c2593c4ff164b140443f4125824a00d258fc5010dd52c5e6d5878b1cad2c461858dde96030d8c2c549a3839a268a578c1df0e512bb623181b895d71c142f54ae5831a062c01b4ae188c6376a4dcc001137208523c4c6210cf905b60218be08297052c0b68b170f11196608d87490d190b3e16782d10cb2029a56fc2930db92b7621180e895b708640744ad7898e102a0edc36d067d075e0eb82f103b52b5601d803509560ff41814ad383fe0fac0b44493861e177c1f883ca819b093c253811d019a))) (q (q (ReplayFast.packedGroup 6 0x1f7a17ac51b05e90f8e17985550e290eee0c5813113b208cc59c84a7049e0aa40c48a2d031a26ec0c38a7b02fa0bcc2aa82fd0632156437886f30776058c14781d5157d0eee4a6818714f6062415c83bb01f9058e0b183eb03fe1f7c17181490522035c12281590235058e0ff8162863307fc253824f05260c640b1c16302ba196218cc29309e60fac0ff84a7049e1f7c0ad805484670aa4098894d031627640c48a2d031a26ec0c38a7b0162156c17c817d05e6155444482330496090c1238aa116122bdc5ce8825166e03f41f5851b07c61bcc34e87610ab2194459184f3094a0c621f1c18b13b20624516818714f605f431386430c822ccc2ac84ed09422182154c131129a061c53d80b103120bcc2aa87170e322eec07e85590d6a1b42119c13115262224119818b13b20624516818d1376061c53d80b10ab60be40be82f30aaa0bf41718e590522035c5268ea116461b4c550802107c62ccc15486f30d4215642bf84f3029e2cdc1f5859d016e2afc02581dc8da704c45498889046606344dd80b1173a1b4c1f58b36952725340c38a7b03120ae415880fd104a2c22444c189026228b40c38a7b05e61554145829315ee22242ac46d3831627640c48a2d031a26ec0c38a7b0ab605f41718e5901ae3a845268b230ec20aa459984ed09421b4c3ef4a4d81ae12943e742a98c4e18fc2ac84f30db908ce0c689bb03f607fc5508b9d166d04c6058818d030e05f40c489d5046604b41438911136604c4299853d0a6e128424d84a5094e2a2c5478a8515260aa448780fd0822292c42581fb03fe29644088a909497156c0c3824b048e296453386430ec110462ad82f9030e22e445586ff0ca21a74313863f0821243e2ad854d05f20bac33388a196de1a72154c1871222062415482af14da1ede41280fc8263061c119812d031a26cc14389d5031204c452c802103f6092c3db80fd11422a441f580cf030e062417982fd0096013c0ee80fe8d9f092c36748a1831a061c4d9817d0abe0bf430985df0a2e2a2404f8a6307be127c1558bad172d1ede4ea824b031a061c09689b3050e05f438b82af0d9d04c60c38233025a06344d9891113aa02c40be818905e615543db813105a2090c127824714da2a4c5338b9d15220fac41280fd105219443358a8f0a261bfc45b88411736222632086f29053061c0c4812d1222209407e818d13660fac143855b05f205f40b2869f165e2e6c54a86c30ada189c65b86dd114e22a44eb88410df62b4a412c55b0a9a0bac3348b6f165d04c613581308e430eec37945178abe0bf42f08612826308cc09687b7031a061c4d980b102fa0624179855f0aaa0bf409881f703e207fc07f8a6315221c8430988110b92178c2f08a85151203f44f483e90a2e1bc43808b9b1141104636e8a94826308cc09681870822299c4ea818d136605f43db82870d1a1d2417187cf150a204454886bb10962094455890f02620bcc2aa88290de6189c3228a8b09da20aa208c17d046604b43db82870d1a1d244ea8411023d20ae08f80d5086a007c3d74829846604b4058818703120bcc17e8b9b152a053c413c59d03aa03fa408c55f05fa160c72e47cf8046047a3dbc1870e3a1c6c5488b9d152510460c38233025a2444179855f0aaa0bf4208871d0e322a4438f8a94882308cc0c3812d13aa06344d98023150a0864143817d0312157c2aa82e30d76035413c84111b762a2a208c18903162b72119c18905e615540c58233149a1bcc20886d58c8218fc07446cf804207ec57144118aaa0bcc0c48233149a1bcc0c389fd026e0ab44ea855f05fa292c12784a70822397452486cf0daa0a1450782f305fa075236ac189031a26b41f581ff094e093c38d86270a9a05f4175884b0faa0b8c44a88770f6e0a4456886510e26172436a85fe8dfb00741bf46d5831223cc11a854d05d6194438985c9031206344d681ff030e27f439e86d5142e06ec41081cb147e01f412246d580f6078a367c189031a26b417e855f046629344ea8a4b049e129c2088e5d149207fc38d855505e61bcc313818713fa0ab4058817d01fa146c133884b1172225438086950bee322a208c18914961c6c2aa82f30de21bcc313818713fa0ab40c689ad11ea05f42af82fd0ada2bd434a8613112a29240ff884b050a075450743bb8a9a0bac35a858f16dd08ce0c3818913fa0ab40c689ad13aa157c36582890466292c12784a708221b0c367856d077607dc0f881ff141e285c52485e116b90eee36586c3094e093c38c8189031a26b40c389fd0a9a05f4175884b112a204443b86930ca21c4c2e48ba11c0e29242ef8a3f0a3201f41dd46cf8d96093c25384110d861c640c4818d135a15340be855f05fa0bac72e8a4903fe0fac42582e3112a035c36786931c0e19442e487128d9f22ac0c482fd0abe397452480b1030e15542b78a370d9e1b6c36f862909de29046dd82788d9f062417e855f1cba29242b78a37031a26b41f584a7049e1c640c389fd02fa166c13c86cf0a861b4e0ae811a8d9f06242af855509d636ec52044118e3206240c689ad030e27f4058854d02fa157c17e82eb195e104438780fd0a361b3c2b68e5d149207fc2fb8b508d9f061c0c489fd0a361c640c689ad02fa1b3c52481ff07d6212c3ef88950daa1a52367c187031227f428d8719031a26b40be855f05fa) (ReplayFast.packedGroup 6 0x129c4f9815f140102a60178187026204ec09a818911be157c17e861307c6280c14487190b9206344d4818b139a02c40be853507be0fa44fb89f303ba178c0af80fd13d6280415781f1049e2d42017c131016206340c3817d03120bcc2af855505fa273c017890113e226c414680db1766093c054853507d60f7c53e8a750c2607742f1871f0b9203f453083e7056e07c41498b508153061c0c6802f136204c44e7818913e2036c5d9824f094e0a34273817d015203f428685430562007c09988ff0e6d02a61468131139e036c5d984a7030e062401789f109ce05f40548543049e04cc0c689b111fe0ac4197c01f0e6d0ac63c2811e815304c406d8bb3030e00bc480854d05d61424261850b14f229d40ee8a7d01520ac42f283bb065e1c3c336856a865f1c1419743bb830e0cec538856f190d0cbe2ad854d05e6155424484910c46032c36382a9083d0ac62a682eb04671c4c2a6855f079611ec64040a9805e061c098850b14ea07742848a79139e036c5d984a7049e06344d8854d0abe0bac2b680a90e2619443498893149a29c419d8b88815315b4017818714fa04c40c489f109ce06344d88901016217241f18ad307ce21d443686bb1d4202a20eec55f05fa177c30940db851a061c0178901026206240ee823301b614242868a79121e03f2146c187005e2404058818905e6155438b8719177603f43908a808467061c017818913e2240409889cf0ab60be4250849b094a29dc53c8a71121e03f40af8baf04660ac434f86a1089a19ac31f8a6514d60f9c14682470566214a158c15f175e061c0ee818d136215b42c28a570042092c05b87670f4e069a119c187031a26c40c489f10abe15540258051086629ca0afc55f05fa057a0eec187031a26c42af82fd07d60fa453e8a7102bf15fc72e40db8262061c0c4802f13e2139c0c689b1139e05f42af82fd10821f742a188a91c1238f43c280db14fa39745ce857f14ae29c412587ce81b704c40c38189005e27c409984e7139e02c4179855501b6189c37983e70153053c2ce80ff030e06244f8829302be012c054415f85e60bf40ee40db830e06344d8818913e223fc179855515be2a04379863f0c8229dc532824705161f3c415402f8262062417985550316057c379802f0daa2eca017c55505e6057c01786f30c4e0624098812f01b628bc0c380fd0e2e143c4e7855f049e129c1588c870ade288c1198189026204bc06d8a2f0a1e061c01780fd0e2e06344d583eb139e129c4728139016205f442088b7046a0bd439e85cd037d0ac633f818d031226ac51783eb02fa157c2aa856d0b0e1a5444988410467138c2708a251b7628a20afc233031a0624098812f1356036c51783eb03fe061c01780fd0e2e057c28789cf016205f41f386c309ca32bc65985f7194e0ac45d9824f094e1f7c42086d711261a52158c18d031226ac1978bd9004600845118585140d08ce0c68189026204bc4d580db145e0fac0ff8187005e03f438b815f0a1e273c058855b05f205f417985550b921c0445a88b713ae05a42b6826d0de20f9c2728841094e2ecc11986a084db0bcc2aa859513d108ce31388b11d4222dc0be818909ca1b74420828d094228643218a2881b7061c0c4802f01fa1c5c0af818d026204bc4d588e70a1e273c058855f05fa062c3098e5d0b9215b41f1870107ce1b0c45988b7117213946578e4701b62ecc5ce857f04da281a06dc18d031226ac0be824f094e1a5442086d707be212c51381f10bc62852017c15f031a0624098812f1356239c28780b10ab60be40c3817d0abe0bf406d8a2f0c26145c2ef85db07c62854513809f05620f9c0f8807b07be2fdc60287190e0a2bd4600869d17fa2ecc3418685005d036e0af8189026204bc47389cf0162156c2a682f9030e0bac0c580db04660eec5d98825121e287408880ed183a1c1445043bb8b9206340c4812f1356285403d83eb03fe1c7428789cf02fa129c1dd88410f76078a1ddc18905e615542728a330ab21bc2119c131025e06240af854d05d608ca06dc15f026204bc2a6818905d6036c119c7130e2219441198bb30776139451985598d6a0ac21ddc131139e129c127818d031204bc4d583eb03fe1c740af850f02fa0bcc2aa82fd0fbe210444986910c4e1bcc0ea8a10846715341758713031a062409789ab07d607fc38e88e70a1e273c17c818702fa0bcc2aa82fd031620944878a1d022228ac07682431822126c60a85f717021a5c3798c1716b60f9a06dc18d031204bc4d583eb0e3a239c28789cf02fa17242f385e9144e01f41588233176620944878a1d145603b424d80da8467129c11942b18312239c179855509ca13845198a2905530cc43794233831a06244d583eb03fe1c742ad817d0abe21043ed854310ea20243b68169077a02d42b6856f065a00741bf8a2282bf06340c48131025e26ac47389cf030e0b4c15c815f02b60ad415880fd142a287428b8825145e2ecc1f580cd0042066c5034131830e06240988a7b07762cdc11982b9056a03f428b8ad8846706240988a2d030e29ec4a6855f05fa0eec59b861307c6156414984f30b92062c4ec82331672129c12782a9031a26ec058817d0cb203f428d8701116e22e4420884b07be07c459685e315b119662af82fd0c2606344dd818714f605f428b85df15b22cb40f8851907be)) (q (ReplayFast.packedGroup 6 0x61c53d802f0a9a157c0c98b370b762ca41f2805105161da4059807900f601f456c8b2d0bc60f42145c18d137600bc09583e303262cdc2dd8b29019e1e3c06a419389e61c64067818d1376062c4ec818714f62534613802f0b32156c17c817d03120c641f582ab0d422a4c2b6888310ea21dc4eb8291109614fc1218aa105521d844128b2301fa129428d883a8257033c0c689bb005e16e42de8b3716520144278812b0f1e029a095c18d13760fac0178599100a0e3a067cc27030e29ec095818d1376062c4ec802f05ae0b64147814705160a4c55f8af7167616e459b80cf0042064c550862710c5033e0c689bb07d6062c4ec802f0b32156c05b80cf05221284253887516660aac301856d0899064e55f802f0b662bdc0c689bb031627644a6894b0042007c6fc87a3032615ac31d8c448d531b841f28624820b07fc1f581048d2706240c689ad145a309c01781f703fe283c2dc859c8d0b16dc5c3465987d621e4441464587ca014474f87dc8987309c315802f16ae189c2cc81870312062c473840901fa1b540c3818913e20ae4287818d1356273c2ad82f903160f9c5c384e50db2227c45388ad13ae1bfc38086510b921a7c2b68883145e16042bf84c3140d18ae0178b570c4e309c2cc855b05f206340c38189031604d409d89a911be273420480fd0d56143415785e714060a2436d889f114e22b44eb86ff0e0219442e4869f0ada220c4ff85810afe130c4f345e78316062436a4223830e0624613802f16ae23d420480fd13fa0ab44ea862702fa09a45c682730c82286c1238e591c6e088a2cec187031229240968a908913061c0c48c270a9a0bac38780fd0ab60be434f89d5005e06340c586050b0215fc01e85590912008401389bc8ab3061c0c48a09025a296228bc4330a2d14fe010824b016e051c42545178ab60be434f818d1376062c4ec802f0c0a16042bf8aa1098700f4010848997b22f5c37b8bd08867157c17e86190d2e1e6430a44098a9a0bac388870f0b22163a155cc2705562ce21f1cc27030e06242044331855e1bfa155c18703122e9a154cc27030e06245848a6b025e2872146c21f1036101a136c02f0b261b1c36482678b2628d2122c6b3115d07760ff85fe826307fc1f588808203129c55c40db8dee197a058c6970b0d02a634b858880a7014c35486a7152d014e0808a7a805f309c2ad82f9031a061c0be818905e615540c580b1026200bc09d8135139a26a405489ff0e3a07fc1f580db00a617240ee80fd04da0abc3788701140622c445a88ad09ca0a2475089d70fb61b740b484a70c4e15b43508a0083bb014c2e480db031204c4017813b031a061c09a89a9015227fc1f5871d11be05f4179855502be07745698875108213942708a0313f21bc437986b506610776098802f027604d40af805301b606240c68187135202a44ff83eb0e3a04f4058855b05f205f417985550ada077432887050de232bc50184e5051216743ee883901fe3a8472386dd0c4e1a8450085710c56279c43189ec83bb15b40c4818711be062c4e6855b0a9a0be4179855505d61c3c34f85951402093c0ee824509ca138450182a913f109160af8189031a061c4d483eb0e3a062c4e6817d04672ba441c41dd831206340c389a90316273446e832e80a7036c0c48131005e04ec0c68187026a26a405489ff07d607fc38e818b139a02c4179855f0aaa014c3798a0309ca0a240ee80fd0d860abc657859b13ea08cc25084a513f236ec4f94233830e062c0c489cd0ab605f43ed87df115a090c12786ff13de28043288b2e83bb0624098802f0276061c09a855505e61bcc501828909ca036c0c689a9015227fc1f5871d016205f417e815f0fba3a8441386de82bf06240c388df0316273424d84a713f6243c500405381b60624098802f027606340c38135135202a44ff83eb03fe1c7446f818b139a02c40be862700a6280c27282890dba22a442084a10936129c4fc89fb1402190c48789ed01fa091c29f405381b60624098802f027606340c38135135202a44ff83eb03fe1c7446f818b139a05f417985550de2186c02986410c8a28044fc856b049e129c27086b5108203f4157826705c5014e2aa82f301b60624098802f027606340c38135135202a44ff81ff0e3a062c4e680b102fa157c17e82eb13da0a0c123815f01fa0abc171884b052222e438085cd13d607b403c824500960e9c0ec89f500a603fa0afc189030e155417986f111be062c35a833101d1036e098802f027606240c381350a9a0bac284850d0986142c4fd80fd13ee08cc0c48131005e04d409d818711be0bcc2aa80db05120a0c50189ed0cae1bca06dc02f026204ec09a81870312143407e850b13ee17a44f582ab0b92062c4e688df0a1227ec4878a01049e14cc0c689a9015227fc1f581ff0e3a156c0be855f1c0e0b8c2b6856f01ae27cc19d837f003a047a054c131005e04d409d81870312157c17e86130152143428580fd0bbe27da054c131005e04ec09a80db0152061c0c488df0abe0bf430983e314060a242728719031a26a40c589cd0162156c17c817d1082150c45487850dba189c0af89f3004607745008b9d0d3a00f45ec87050d8507760c3818b03122734127811e82bf036c0c38189031a26a40c589cd02be204450089e7049e008408f40db830e062c0c489cd094a) (ReplayFast.packedGroup 6 0x287c41282ab049e1cec3b480b50166008c0258865146d064e0c480ab145a09d46134101831202ac51683e305121c640b1818713fa0ab40c589d1031a26b447a8c2702fa064c35380fd01aa28fc03e8519155e040450f882505550356351854d05d6061c0c48c2707c602ac51686a701fa1c3c32887110b9223d406a85e517620b3e330856a832706240558a2d05121c640b1818713fa0ab40c589d111ea309c01785990ab60be40be86df113e22a445588ad1096090c1278247143e0aac50d882501fa146c37f88410ca21284234869c82c706240558a2d030e27f4156818b13a206344d688f5184e00bc2cc855b02fa150429c83e507d60f7c13c859d147e16ec2d685b707c6284406a86df1156212c1258243049e282450f82ab0b021fea06acc270a9a061c0c482eb0d461a9c067c0fd0bbe1c42055cc27019e03540b1826b0155058e0c68187184e033c09689b3005e062438e87190b3a2a542db85b9150e01dc0288ba881ab06340c38c27019e04b44d9802f0a9a062417581f703e207fc07f8a630b3a16bc2dc80d50bc21c4438981498c3e1b1a06ac18d030e309c067812d136607fc2ce802f031207dc07f85bb150e16e45cd83e3050e1664029814f11521aec06a40ab830e309c067812d12220a1c4ea817d03120bcc2aa80ab0a6614dc24d84a1094e12945478a8b05562a144878a4b01fa212c20886a3171a18fc37740ab830e309c067812d122227540178599031202ac121824f048e29b41558a67104a03f409583e317361b0c5c6814f1152227c45681490a262a3c3358489105216720a4c18d030e309c067812d136605f442083eb0dfe16743288488825700bc2ad82f30aaa05943208b5f0ddd02ae0c68187184e033c09689b3050e275401785990ab605f40c4855f0e76212c72c82e313ae22ac70480d7149a2a1409586cf029202ac3ef8b9b09e213b413c811f151616dc00e83230b3a0e042b681048157309c067812d030e2964542818d13660a1c01785990abe0bf429881630bfe16742c1861501560f8c36f80530bbe178424f8a88815706340c38c27019e04b44d9802f031216e405580fe82c701e40c38c27019e04b42a6855f0b920ed41e88a88829b099c363414982fa033c1438e590256212c455873b13ae1da40c68187184e04b44d9802f0b3215340c482eb029202cc298804f00a203fc13c85bd0b760f8c2ce86df03ba1a8c02985c90e2104ae0c68187184e033c09689b3050e00bc2cc818907ca0fac13c859d0b6e16ec1f180ff009e0532067cc27005e06340c3817d0312157c17e818b129a29ec4ec89bb019e0b3c0c982dd05561c6c253812b16ae102407e82b902c62cdc1c7856d0c2a172418c8b2d0fc62b640f8807b0e761ee40f1431982fa309c0c38a7b031a26ec0c589d905ba0aac38d84a70326033c0c4802f025625345ab840901fa0ae40b18b370a360b3c2cc83df00fa05240fb8abf0b720f8c279884111521b820a4c73b0fbe1da40a480b28257062c4ec82dd0556129c38d8193019e06344dd818714f62534613802f02fa0624179855502562cdc18c816316760ae4377844d84ce03f2095c18714f62534613802f0a9a0624175812b05720ad407e8ad90bc20ebe38887130517187c70f412b8316276416e82ab094e1c6c0c982cf019e06344dd802f0b3205f40c4855f05fa0e3c2b686150256212c14588ab157e013c5f480770b6e0f8c27986e08257062c4ec82dd0556129c38d82cf019e06344dd818714f6309c017859902fa06240fb81f1157e2b6409585bb0bc20f8c59480fd09e61b841f2851b0c490e3e38d859910ce1a5459d88950b72212c0fb8abe85bb064c16780cf031a26ec0c589d9184e00bc2cc855b05f205f454982dd17721a842b68105166e20dc2bf8aa1007a00845e942dd984e2a4c0c982cf019e06344dd818b13b2061c53d894d005e16640be818916ae102407e871705ba2cdc0ff8163109614dc25088ab16661b8431f8b3a85bb061c0c48c27005e25345ab84090a2e03f20c9c2cf019e06344dd818b13b2061c53d894d184e00bc2cc817d03120b74121824f048e0aa41558af7104a03f428d81930c82190c1f18b3309e6128437082df1152013c0288841157e09e41f585bb166d064e0c589d9049e0aac12182a904962a8416d894d005e156c17c82f30aaa20dc3e68b370dde064c1f142cf831627644a6802f0ab60bcc2aa8627059e2cec377838f0486093c15487cd05550e3e0c689bb071e2afc0fb80cf03162764613817d075e14f429b84a701560aac35d8a9305c50ebe01782f30aaa189c1678b3b0dde164c0c689bb071e2afc0c589d9129a309c2ad818703120ebc591844d09e213b413c8b3306462bec22a444d831a26ec0c589d9071e2afc1d78b23009e07dc31380cf030e29ec613855b02fa02ac39a878d0d7600843a48aa102361d840ad82ab0e360b8a167c18d13760e3c55f804f03ee062c4ec818714f6309c279844d0556129c127884302b60b3a226c627031a26ec1c78abf03ee064c59b8719019e062c4ec8c270ab60be40be86a1152620dc2bf8aa11646092c52682e2871f189c067818d1376062c4ec818714f6309c017855b05f204ac1f1871909e60a2c16d81fb03fe2a8459b88370b760aac59484a707ca014405388730f1a05743a4811a851704ac1f1818d1376))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10242f380fd170e1fc45ec4051984e02ac01e81350316061c09789d3031a26c401081fb14fe240401785990ab60be40c4869d0d4202cc06680b7009e014407f8a730b7a16d42b583e70cc21994331861f00a603c40888c1c819b061c0c689b105f2156c35080b30ada062c4e9802103f6092c3b382910e9221d43018a7d0afe046c53840b387d60fa453e857f14e100f60558c27005e16642ad82f9031a062406a84c3019a1a8405980ed139e26ac01e80d707d60fa4517857f1445035e0c681891356281c01081fb025602d201ec18d031226ac50380210496061c4f882f90ab61a842b6859900f2056403e8a27007a28bc441887501ae046201ec54d031a157c0c5857f0c0a00f41e98bbf090e0d02095c18d031226ac503802103f6092c17c855b0d4215b43b382910e9221d43018a2f0afe288c08dc4a5023d03b617c855b0156130c350856d019a1944613802f031a061c0c4818b027626a446f89cd01da279c12581fb0042046c4ff857f0c0a00f44f98bd102561ea40d3412b831206340c389a907d2062c4e684a50a9a157c14887d3016a0d6c03c832d07660f4c4fb411b830e062c0c48c27015604ec4e6818d135200840178599110621ac43a88ad0236057c07e86ab0661046e06b824b023d02ce61380ab01aa0be42ad84c30d4215b40178599030e06240598761025604ec46f811a825706340c3817d0312273c4d588e513e228bc51181390a1e1c740ff83eb11061294011887505221f4c42080b706ba138c27080191be5046e17c855b0156130c350856d184e00bc2cc818d030e05f40c4818b027a04ec4d488dd139a27fc4f9871d03fe0fac44184a5004621d44eb82910fa602dc1ae8019000e1fa4076883b09c62d02076c0ab184e061c0c4850d0a1203f448789fa81ab061c0c48bb302762802066c0ab0ab60be4261869c816702ac2ad82f9031202cc51884c3106d02ce0558c270ab60be40c381890276280431588368157309c017855b05f206340c480ab11ea28b44d680b303f607fc504859d019a0aac41b858108661a7a066c0ab0166309c0c48a2d031a26b40ff859d019a07ec50481f1142e0b6c0c389fd0316274425380d5023a03b40c940d5815602cc34983e3031206344d681f7141e00bc6138a2d03fe16742dd8a3b09de0f9416c82e1030e27f42cc817d0efa1d2475088390dbe146406a8a3e820305640b08c43023903360c4818d135a07ec504818b13a20be417e801d004628dc2c181b48167061c0c480ab13fa062c4e8818d135a28b461380b3019a01e40ac807b00fa285c51f815d02020b5c1418a1b02560aac253811b005e062405580b3019a01e40c389fd031a26b403d8a1700fa28fc0ae8a2d02020a0c50d812b0556309c1428a0f0b72167407e816502c2058c15685990ef61e0445689d70446180c2b885588203061c0c48c27015602cc066807913fa06344d6807b142e01f451f815d01fa1c5c0b2816102b228b4156818b13a2156c17c817d026e07b415581010faa1a3445687490dfe047432884a10d3a18fc52041ed894e093c3c9415d85fa0bac2f481ec826f0624055818713fa06344d68c27145a04dc0c5815d13a1088e0c486ff0caa064e0cd8a1e82cb06240c680ab135a061c4fe80cd184e05640598a2d026e0ab40c589d111e623d4017817d05e6155435182690dde102407e871704460aac253824f0d1a1d24197811c819b02cc0b18189015628b4613818713fa04dc156818b13a206344d688f311ea00bc0be82f30aaa033435182690dde102407e871704460aac127873b0ed20cbc05a40cd8316062405589d1031a26b40668a2d184e061c4fe813702bb23cc00f8df9031202ac4798562819b02cc0b18189015628b40c389fd055a06344d6802f0ab60be40be80b50522057406682ab0d3a04040b28b5714362eec14182e2819b06240c680ab135a058c0c389fd0316274417c82eb019a03ac0768241143d05760c4818d015626b40b180b50ec622b41488a2d030e27f4156818b13a2309c32881930556033407680ef02ba287c52286ff0ce603f20c9c0b3031202ac516818713fa0ab447a802f02fa04040c982e3050a0a0c5078a1b0b660b3c0954193831202ac47a8c27005e061c38b844d177504060c581890156274447a8243048e287c50d8825025502ce0b18189015628b4613818713fa04dc156818d135a0f8c080853109de13ac13c8a41032602cc07e86c304da0bd405a876305ba22b413d42f5831606244e8818d135a23cc011801f146e1ebc1918c6e85bb064c0c480ab145a0f8c1448719030e27f4156818b13a200bc2cc855b05f205f43b282911d420b8c36d824f0c4e1a74155426d830e062405589fd031a26b417e82eb00f201ec50b81ed015606240c389fd031a26b403e8a3f00f6285c61380b301fa064c0b18a2d005e16642e485e305ea1ed42ce40b38312061c05589fd031a26b447a854d05d602cc51f82dd00f6285c2f488210e22187c13642dd815606240598a3f07c604042758a41030e309c27782790a6228b4144871902c627f4156818b13a206344d688f502fa2abc50f88250556093c39d82e30ed21e5c05a8171003a008c0778a37148a0cec43740b3831202ac1f1810109d629040c38c2709de09e42988a2d05121c640b189fd055a062c4e8818d135a23d40be807d155e) (ReplayFast.packedGroup 6 0x1c6c01785990ab605f42af805109c613844fa89f90b6e16f44ff80ff03fe0a14082884b0ada15bc45c89f30e021bfc19185cb0ca60dec4fb833b13f501460178c270156007c09a813b009a0abc28686ab007a061c0c58189139a093c25388dd031a26a409e871b05f205f417587db0a8622b43c286ff0ca219544f7832f023a03ac120404d831206340c389a907ca0fac4fa85b713fd007e05581870312309c017804d16ae007c0978901081203f4286818d1362139c01e89cf094e1c6c2cc817d0c8a02ac613801f025e061c0c4802f009a2d5c480840901fa14340c689b10266139c01e89cf049e129c38d8a7300a203340c3818d136205f453e83eb046501460c388ff031a0cbc4d8401f8156309c0c3818913e206344d589cf00a2007c09c88e50e6d01460c38189184e00bc0268b5711ce102407e80ab13e2143c0c689ab0c4e00f44e7824f094e1c6c2cc817d00a201a4517805305b207dc50685bb0b72289435483e680a706240be89cf031a26ac0c389f10a1e01a451782b900aa0f940298685144901a60ff83eb00a90146613802f009a2d5c05584bf097a018464f404d807a309c05589cf049e129c38d802f031a05f40c480510a1e04bc4d580b3145e07fc1f5804d141a01a402a84e509c60f9c2de8a2480d306240558c2700a204bc0c689ab11ca04e419789ce809b06240558c2700a204bc09c89cf005e0bcc2aa80b509ca138c27084bd07ce289451486ef0b62033c61380ab00a204bc0c4818d135602cc51783eb03fe239409c803d139e093c253806902b204743c08769016e013439b40cf8312289447388e5031a26ac011801f14461ebc2b583230c463192034c18d031226ac1f581ff00d102d60c681890156309c028812f135602cc51783eb03fe23942878139007a273c12784a70e3605f42a1876d065e040405a40b3831202ac6138051025e143c01e89cf094e1c6c017817d01ae033c50380b30a861e140c681891356273c12784a705f20bf408f801d004606d42c18a22816702ac6138051025e06240678a07031a26ac01e89cf049e1c6c017818707ca0f7c1f48a25144e288c2dd8583141a02cc0fb80fd057203b402940cf805e309c055812f01ae06340c489ab0a1e00f44e7824f094e1c6c2a6818702fa0bac06a83e507be289451385b707ce03c435186a5019d03c60978189031a26ac0be89cf0a1e035c06a83e5144a16dc1f385bb142200840fd859900a61b7c0ad88a50e92047206bc18909ca138c1f385b71449035601081fb00ab04042a1876d0169014e0c68189135616640be853907ca28942dd85b714220f9c42588ab0dbd014601e8c270156273c12784a7005e06340c38189136227c4273805314ae0084028805507ca0fac5398a7d019b16ec07f828f009e1cd2028c18700a6295c0c689b1007a02ac613802f0a9a0bac02883e507d62eac5398a7d0e261c442d685b7029101464e78187031a26c4010818913e2139c480824f094e1c6c2cc817d05e6155415888ab0a8613140284053830e24040c689b1184e00bc0c4855f05fa014c5d781f703e203fc53085bb14e60f9402a80d50bc21852029c0ab030e06244f884e7031a26c401e8c27139e093c253871b005e16640be805301fa14340668a7101ae03b402a83e507d60f7c5398a7d14ea16ec2db87e301fe0f9c530828f0dbe0adc5be4055984e02ac0c3818901fa03b428689f109ce00f44e784a70e3600bc2cc855b0a9a0be40be82f30aaa0bac0c588411152053c1f386ef0b262d7c364862300aa03ac120848d01e103b617985550d461bbc5c340d7830e06344d8817d0ada160c06b40cd80460fa411940538156061c0c489f109ce24040c689b1007a309c4e7824f094e1c6c017859902fa014c066856d01aa035e32c8a7c81ab15341758605075d03360c3818d1362156c0be855f05fa033453e8615016617245d585e114ea1f6c2a18a6110121e14158807f077a1f3c00e832d06fe29c2066c2f902fa0bf41f58543056200740da4053830e240461380ab139e00f401785990a9a0bac29a850b0a1229d453c8053016629f406687130e2219b42c9814c819b061c0c689b1049e129c2ad855f0b920eec0ee887510ee293415886fd14e102ce2af82fd0bbe1852029c1870a1229e429a89010b321534175856d00a6180c53e86050e261c443368e1e80a7061c262818913e2139c480859905e615544368ea100a3053c1f382670ddd00f60558c27005e16642ad82f9031a061c0be8189031600f409784e7026a26c44e9890114fe014402987610d4220dc538856d016629f4252871d110621d45268841048614343db82a880a701440558c27007a04bc0c3813514fe2404273802f0b3206242af82fd0c4e2d5c20485e701fa0f9c2868b8705261b8444f88ad00a60b4c5d787010b02172430a40538c4e00f461380ab026a04bc0c38a7f0bce0f9c14984e7005e166437088a713ae227c456818916ae240420480fd170e1434028818d1362156c17c805305a21bfc328869f0ada1604059860314f9014e313803d184e02ac09a812f030e29fc2f383e70526139c01785990dc222ac0c48b571202102407e871700a205f4425805305660aa2029c717030e05f442582b703362982028c0ab184e00f40978187026a29fc480818b13a606344d8802f0312295c010805116ae)) (q (ReplayFast.packedGroup 6 0x344229fc6190a7114f6183832f1a8114e634b864a8a6f031c6854535818e33e2299c6970ce9025604a81be8a631afc28bc2c10e2514361e381eb155a0ea2284c64d0c8e09743ca44f3846202420d4c42b03510e161d685d6859f169c2d283850db90b16066867883cb056413781e1011105461cb82ce824b07240dd406f801202e4162812509e607440f2806f02a20a02119c7a50f9208ca279c0b9001236f404c83c502ed13c65a68acc89df0f141e0830289cf12041e28e7089cb072408344dd8a52026a1d9c3b3042d136e1e18e70824b06bc09242a9808e0aa2262c1c9073d130e0218cce897f011c25ec01b055112de3dc878e896709c410b433186860f1c0f583a9139212cc198874089670d0c1e381eb075227243a08031067d129e40e87e9169e0c7a250c46302910cbe6d4826f065d127e1378307046a1cf4197c32f16ea36ca249caa9076d1226183835c88e7072400d8307008a1c9c3978dd31b5a0e7a17cc30703920be2234c23101b50dae1b5846588e20d0219cc307067111560638cfa889b1fe44014433839209bc19787c51b9d0cbe023832e877b03241de4411818e341a204c04707550f4e06483d287ff0d2c16843e9819234c21f3c0c719e90bee18482fa87cb031c67843e38fe60b421efc0c91a450f4e0638cf6879b1f5c02843bd818e33ca1ddc52d02ed0ed61848562808301046fc43b382861e1c3e343af907a15f21d5c3090e6d0e7e4db8106871f1ecc0de433980360ce21b6c67f0af90d760e4835b84de17521a9cd1d04de356a19cc0450e6d0cc61068320823f000408f432f84de06f218bc19f16f20672121c0c719dd047e2308309062d03d607a80f90486047a09ac42b02690c860ce81a104a606d20ccc42b03310c6601b8035068a068c33d42f98ac636ac55e8b95108a374c22e85a70ae6041a17ac2310e590b86230873e85bf08fc0cf42dd8f92227216bc38305ad0b6e2638b1085b3118419c42d78382028c03942d3859205da02ac34b1ba6370441e810700aa167c2bd42d188c20cda167c39f06050ae600d830718910ace115829d01c5016e25784ab01c6016c01b42b18312063403742af828a0502156c6cd0d5d054e1a6835280eb0e7c0a9807485572b2431e87d885530c1c39b4293808e1cda148c2cb0ced0a3615d8280851306cc0cf428586d200da136c2bb04d90a0e3d281df1396065a13dc231080909e60d08203036909b615e81a084d706bc0cf417b859205ea134c0c90882054c073415d8fd21f943e4884f04260574319426788d60dac1a0424f832e0f343d041d183a2073c1404135843e04d2123c7a50f92088a119c21f0447088c0cb4199843e006c203828d1026374c6e081990b420c82111c1a316f6084a0ffc1b3007507ee13086a083ef11ac1a041f388be05220f8c36b08e60d020f6c30716cd07763aa885c83530c1c0c9c56302d32e540c98168832b1fa40b4419388ae05220c3c36d068105f63b880f682d32e1418f4165843e065a09ac01b060e375c11a8135109e1e9431a85a10331001e003823482c7118454e4161869631220afc27103922d8c5b4415d845a19fc33c414f9c263854257833c829b1184215814880b3070403a4011802201620a4c30b112d04f618387ae82771c7432c4089808a022209cc2070e4504de32b8b30826b006c2324133860e2bba098c29305bd00f60f9803c8257005c0ca40078612001a08ec5951c49046e18487e682330fac0ee411188a6394a082c59515d504061b98b4281ff164430040f18a3a1dfa076c5910c5d035e295849281ab0b345a440cf86122b1a066c4b50ec102de18684b2816b12b43e540b387fe12da055c5050351005600a8357063d01a6302858880ab0d2c22e405389ba151426d405188ce0cda026c23f034100f62e78168805f1484388401f8a9a061c0c482eb005e166461380ab003e04d409d805101fa014c01e85310a6a142c4fb804d14060a2436f88a713ae015438887130b26052202ac189031a061c4d485c90bbe07744ff404d830e0624613805101fa02ac00f813b026a00bc46f826705e615540264053830e062409a813b11be0bcc2aa86a30756013620486ee807b309c00f826b030e0624613805101fa00f4055801f026a062c09d89cd094e06344d488df0e3600bc2cc854d05d6014c43b805501fe0a140fb804d0a7213942718a0313ea16dc4ff85ff0b92099c388404d915616640c3817d0312150c36f804d140501560c4818d030e26a40be80550a860f941f589f50b7627fa02ac187031201a2029c03d184e02ac00f8135030e062c0c4813b139a093c0c689a90e3600bc0be805501fe014c034c4e509c6280c2de89f480a7309c0c481870156007c09d817d007a1c6c09a818d1352062c4e6824f00aa03fc02880fd094e237c01785990a9a0bac0298a030b6616e44ff81310b9228d43884055850a07dc4254053807a309c055801f026a061c0c581890276273412784a7031a26a438d802f0b3205f414486df109622a40ff81f7108227fc07f83e50b7627d2028c03d184e02ac00f8135030e062c0c4813b139a093c253818d13521c6c017859902fa1aac28682af00a2280c27282890dbe22a4455884110960f941f581f713ea27fc2dd80fe80a3007c15780ab0a1a1aac01e8c27026a061c0c5818902762734127818d1352) (ReplayFast.packedGroup 6 0x16ec18c441785e60bac2e54319838230ec18c8c3b05e60bac2ad830f14aa003c0038c81082e172e13b801e8ab72f1c189855b0abe0df4639834d0cf6068c0d285ca863306340c583188b97162c643444f8896284c5cc83028897112c2278302891b149424640b7816e1a7a101c20303420b2414045bd909e2162101c19f040606822dcc4ab1b4116ce10680c48b4b09d41388d0c8ab312a427f8302899b138c3ee882f09990a3621f84c084ab095439c425184a20a320f4c1e91505150e27a8521060514f668d8d73098e35fa29dcd111aaa131c6a4453987e2178c5d243bb8d7a1ca204cc0990776027229ac50502a914c63de88b889e7048408644c18c3a107a028c2130f8236bc02842c38586081c14044b7896a1a6a0b0c01b060e0582253c61d08861072231c4631ca5127e1fd85be88c721fc407841e88a30d9c5a98586880f1a54266882f11150fa61848df880b712a402d418586161cca09dc185027504e61fd8138870f03242fe41318e3204c201ec3dd007904f6022813c808303dc0208212868f00fc39b42d9861e36da16ac20f0c2d0b3e30d859314a9076610482a303b10aa62a384d4852f0a5c13b42938dc61afa020c219022a0392003c00700820f92121c6e31c6105be302858681eb117c07a411f85d209da07ac01b12d5034e30d80d28103031c67f4041800e0aa400d83e6800f001c08f8040800f01042308243000e1a8c18381491bae158c39b8427084a1dd46f387f316ee102c16c82d10a160f6c1a684cd106a20b43c283870fb603d416a808102dd01060208d1f04870a4c08f82a8845f193432382190cfe084c31e865c800f08bc0038d2e845f001c117801b048608bc00d80070082047c68741e7847a079c0d0422f800e0f940038d19059e1184003830704e202442b18dab046a052411787f30eee37a443d87f5084e10941688b7708160d341a384c107a6150c3c2838702de03d21e9c7170e321ab21dec045037d0b761078612859f010468f800785ba0b3c003801b0a690cd622f840685bb001c08f82dc800f001c16e42e1843214fa16ec2cf0082127c6af42cf8526127c1678454800f011c18380068373117c0dc42cf860e0b82149c49f00820a4a053c4b7014d0a4e25f8d3e848f186434b8646846708c457040fb808e03ea10ec4c71b190106200804083db011c69740598dca1b0a020c059043a08cc0f680b1008e0c1c62683351b561e1c6f4887b0526118c6b582471ada09d456284c702821abc2158041026107b60588307046a07b400d8d428187083406142c58a4e1c32149cad7080e35b421584511ad108ce02c8d18843b016422a421b8c0a162a037c2dd0d610106183804080b3127c149806f01620fa402c821d0036086c18384f3046a0b1411984511a650a4e149821b046201bc1838b12852701bc02c8d56843701bc18383bd07a6006c1494195859a1c4a037c1950436011c00d830700dd086e0ca82cf00b202c41378d530462118c5b98e7d0f8e37a4203842b1a9a35542288d50832b0b3c02c8d11001a0be40ca856b060e129c30d821b1a59129e17c8d2a832b0c1c0588565094e164c69684f3032a34f2253cd3b1a720656250823108c60652244c3310c0a1432228c00d06d7164c73342f9803610ac11984a685af1b8c2988b5681a71b8c326409589aa007a02cc49f07be127c02c406f9bf21f1c3d9826f01290166037805901a504ce0f081be81a700342b58619060e34ac03ac42b0325016602c806f8036344202cc2cf00b20be4123805304fe007c1238d2f01d60c1c65d8d11046a02443d287f5045a338c0cf806f034604ac66740599a220be4123805304fe007c1238d2f05ae0dac2b2800904e204cc022804319c6333c273815100b2034c695842b043e2e0c4dc84ef038201d2069c36b0a72108c22884ef17050166004821901a601644dc447384320db432542d7860e002469281a506ae0cd411a87370ea62e543d28043005211744ef82d7199d04ce18381331bf236b43e3809485f302c469342cf893e0f92123c00d051501b6023806c836f091c11a40b1816212fc29e40b19a3206dc05883de858b032469b421d819234d2058c1b7016106562028415084615620afc3ad15e102c60ca800d02be15ac05883070c360f9410dc4f31a5d057e0ca80b107ca118c11885650a7a006c18381c9137e0864250841508461692058c53d060e0d74058815f1a590656695842b0329057e29e830706ba14f4006856b0c32187c00d8d2f1a56087c0af40b1816214f4183835d1a5902c60db80b0832b14f400d821f0332091c22b8194836f122429e40b18a7a006c10d8b830a7a07242b2801b0162189c0cc89c108ae08b41a082c5033d02c62398d29036e14f40e4801b0b321594695859701621a5c19d8e4d0cf21ad41168649043226fa0dbc53d03920eb46928307157a2c5c6e981df036d086e212842b084614f40e4801b0b3211cc2d9821b043a3492058c697016216341078ae6843b159469585970d2e192c32382190d6a14ec4df421b8392006c18385f7157a0be43cd8dd3107a217c18a821d0436041c2bb81a30d22067c445822d1d42024416745b39a5211ce29e847319c616be1e389c9066214342c1833e8b4b19fc3254041803201022d0c0c71a0916760638d088ab319fc4f145419bae1f4406d453d8a7a))) (q (q (ReplayFast.packedGroup 6 0x148c36082bd0d5a00f409889871332235424e80f389da04ea01ec8df11f2238447688f111c603cc01e40ff8b2616fc07f858b050238a40a8826d0e161b0207fc30d061e0fd41be40ed8dc6164c2df80ff03a2073c0a880ed0a3e118a07fc6e30b2616fc14d81d31c520ba4100858b0bda03fc1f782b1052e270a08fc6010c29002e30d86e30b26090c1b58311023e094c297800b0d8e270c26a409d91de23ec47888e911da1c6427586d90a220f6c312400b823e090c1b5831104a60b3429785930dc6170406b861b0c8e002c069825d052a06341038211013a05e2129c29309ee387208fc61b0dc6191c12185930b820fdc1b5830f0622182400680d304ba047c25a82530d820b1c334824084a70a5415d82c304a6067208fc3f70b261b8c30d8113021a12e430986c1052a0344306811e8c27097416386690c26095c1dd86050e25182625685810526199c180458189ee14740ea44b58c361b8c323836b096a0c44187848f095a2dfc3338292896b090c2c986e30b820fdc30d86470b02182412386050d320b5c27b81d486f712d41bd460986d60c44121860909ee1352304c2430b261b8c2e083f70c36191c069825d05262d5c14a82c1031a047e304811e8b03090c2c986e30b820fdc30d864701a609742c085470c5619f434f45818b261b8c2e0861b0c8e16040cf446385262d5c3858462886b13ac21a8c310db118ae2a3862a8d7713dc28f84d4823f047c30a43bb8b261b8c30d83bb0a421b0414a8e1a8777151c1498b570e0e034412b860d035a162a11ec23d04720632037c06f16e5091635a824483c304cc0f083bb0f590bb62fb83450fc224a417646b38c421082357c87f064e0fbc225422786ca089a04cc04901720262092c04502490b4e04d82d301390f3e0f08ab510d2395a164c2c9079d1ab6474813112c518ae38387090d3e0bdc30a45138a22144c55542638972098c34f44e987c213a431546ab8a0216c437846a9834a190c502448b8a92155c24546a787320e4c0ea46a186162af2149c61b0b260a4a260c44309811a5623a843d03a91a4e30e85b48d2321fc729868d87ea0e9a342c5650c9519ee1f783fd013512361a0848d067d19d631185b48453032444d4227962a158419f4203824203941148227040519ce3ec80f90cdb1de4443466584e21e42331c3111c1d01461188050879b1a0423382310799130e02384c280bf06cc02f466188ae044a32cc22d147113d623d849b88421074128ce7116ca147c27a8ac303a9060e0c1849a81a30a54128408b8a3e0fb40ea402d8a4a00b2020c7751b8e010202fc19d061a0ddc5a5885101a200e41fc800f0116017c1024133808a04ca058c0b105b118c655386c5041b0d8c2b0411b82361fac5b940bd841a02f22dec6810c6216f42be4657864e394c1f6844a818308340604655868213cc08681230701194611f804d1746044a11dca8304760b2408545538242154a324c7a305d5154e01d803507fa0dea115c121083e107407280e308f20a7427d822b04b2154a159c2b301c9181e30383bf0bde18ec2f546458d020d5c0d282eb0c872d342be45df8bbe342423e8d8a8bbf11ec23f8cfe84a7083c129818c8a6312ac19d85de82e31c0c29881e2807b00f404182b502e119061b2833e8c7f020c03e89331182081610280c08c7b147c1e8463b85961c3a31ac43d10fd18ce30e84470d1d18be10785830eb918ae24e83151cd9184e2bf888c8c070dcc729424984921a52300c69903a90bf617e86468bff13f42fec3f503a917a625c82630d39052e28a80f30295179e55681a08b4f17dc56685a7108a215a101c20302151796302839084cf2cac13381d508ea136a21bc43703a913c60d284f11409177e1f7837e8baf0c2458e8b588bab0fcc2d942f585ea2dca0b8cc2302e1172e1ce887e8b8b18142df44cd84de346a1ecc50b07b2133224dc49b0fb908861108211068618522dac0c9088a0062279c0c709e510ce65d8cc7197a33242198cbe8ac3149419383ed0059157e30e84430031157639881bc83130c440c4455b864e0e54016401980321072231c2950319006600c846288970064225455980321562161c0190585113e00c844e8a8700642a1425180320942101c0190405054600c815089df006427741d180320742224c0190891155600c89468aa7006456a454d8032203a194c019065100b600c802c8a9700642b0416b803205aa070c01901c10c0e00c855c8563006473b42818032154a0ffc0190a95075600c8302831b006414040d181a207fa0a9ca5f029101c6186858e80cb188c20c40198032054c038401f8046021200cc55f0aaa00641d183a100ca0ac400f41898c46387a0b6c30b0e6d006662f816d003600645ef818d031207520b6c307031a0624032807702da1cda20bc46103090c660ac88fe8257010c0e3879f02550bf62b285c48563002c15841538192054a179c21f049d0bae00d819684fb0c2439541d580ca01da0c5c88f0f81054e0c4818b088a038a04ac42b02a501c62a682f30aaa0bac04a406580ca0bf417981d303aa06340c480710016007e00f85930ad6007c2a685550c46135420b401f8a9a155426c801e80cb019417e82f303aa074c1ce8c5e812b09dc04a40658626157c2aa80650745007e00f82f305d609f2032c06507060bcc17e81d50b6a) (ReplayFast.packedGroup 6 0x35f41b383fd1aea12dc34087d90872234443e8021075d02ce18380af19a60074231832b08fa33f423d8d7d09060cec21a84570702062405983910841120e18382311ab1108605783070656118c0c4833b0842029406e8ce6884302bc1838d7f08c60cac23d8d7d11821c942f2839391ae1bdc6bc40b3818a16cc05982f715950e461838d7f1afa055c06a80f90bca0a4e3bb8d79110a036a06ec3071ab2001404f81df06a6211a057c463086a0c2c18484b107320e741c9858103aa141c24085250a4e14a4210847519ae0a4c6ca833f06c60d944328d8f096e33143408979131e268448a839113060374270893509922e3c41988d1101a02bc03e83b8852704441858463086a12c41c9839903aa11d42418d0109020c24210839d06c60d944328d8f198a095c149864f0432358411882130f7e374c25ac1d11a910a4e231843509620e4c1cc81d508ea0c2c1b18d8f09020c2421085810a4a149c1498d9904ae0e44343839d10ca189c6418c7f0a0e0c1c2db85b101ae364c37b897d132626244cd84e107ba38fc21743918616263c4d086a50dee267c6c985b70721095e446825704c2067a258c87f08c610d4193835f0d2a114c231832706163654258830b1b2a0d8c6c78743198a0d146a481a50afa21743d282431ac112c6231832706c60c2c6c7835f0d02365c240844a81bb0c2c0ef80dd0ba2364a24fc30b19ae33140528cea88c7118c24ec30906163602231c307061235c4231839310fe125e1848307088a35c2231c463022a0c1c1848d71086a115c22285b50cea21fc1ed8e531aba18746c683991b1603846c481d50a4e11e467f823101ee10e43bb8681110a360c234848b8bca361a231c307061235c421a8463088a1a9c43f44658d02190a231c307061235c4185845708ee14742928527084211e467f84450612357411883091aba0c1c6b88675019201846c680e51b12086410987c10322036c3ec8d870bca360a21cc0f70cda197221ac4ab0952394c1858307019e11ac6b9442d860a1e62210cd9708ea362a1f7c14914d2175a1ddc27507750f6e31085b4879f0d9408843bb898e1d1a0a7c66f1369038e073814f01c50b562c182d4874737bc4ef4397872e17ca1a9c353073f09d41388d14872f18ec38785ef05d22d8212dc1a50ab9053e12d814e86fb071c02187a50e7a0e7a1bdc33106c604ea1b5c7ef102e0d261688a6914b9063e0c78dca86570c2c6b9431f83a2206452140f5885603d218acb1d13c1062e0c58a6e86030a24007822d007e28e216bc2a50a690b3621f81d4805f188420e84210622163c0ca802f0d2e10e42ed854306f2161a15fc45f076a37a456b42bd8e4a271c738418188c203e20bfc42d06920c7a09fc17f030204fa15dc39506490ade19f848a85530fe405f42a7867e15841a042a18c36114c43f80e90c9e02ac1ce8534853709d40f041f786c207da14bc013002e32e214ac36108c905d63ab81750a5a39c2143c25f14a50a066b08277898e35b2136c39b0649098e3f08a5b067d06d60e481b484a7002473884dd05a500be34b81950cf20b1c0174243843e0742117c30f0c361e62105c4f702521362104c51f02621aec27b885484031a5c05481d38b1a0fec1be41d1834a004c0cb4171856e05c20e7c0790c7d06d602283ce825b164c096405b8012016a025c2590095065630c853282a3006c18f414b87de16e209dc3c7067d022e27b808a826312c42ff412d8c360b5a07fc6970c32191c14f853e81e715ac31b85be81870ff401880c281a32a7c0ce409b8012028404d80f301a22e3a079c0090cf62e42076c00903d6028206cc1df00d9035e29285270bd5034e23881d481a30fe4193409d8a962be2035c5270a2d002e30d8593001615aa025c209036900f6118822e8017034c005829b0c361b8c323825d0b260c3c1868311007a01ac04e804b08ae0344174829681a3097430d818d01a20b04149867d0d3e153c154409d8b261b1c360852109aa153c2a884f70d3e16fc382820b0c2901ae1bd83f5093d012e005804b057e0a5a025c03d0c361b8c069864700160c44006830f0536166431386a304ee386c17482c103a60a4c025806b05420e5c07186090cfa098a035c311001a0c3c076809d02fe12b45bf810b01b21ab40358987134e25c438b851b09d101ae09888ef01ae23aa01ec61b0dc6034c323825d00160a6c01e820b031a09b403540ed92162464483890501af127418a8434813b24344b4898b12fe256c4c6817f0a360272035c0d300160a6c01e820b0c361b8c323825d03a6012c0c682a70afe182c30285bb0d32091c188830f0b26166431386a30d8e1b04195852101ae0c040ca811f09be13ec356806b121a25a44c5897f12ee05fc28c809d8e3213a2035c6ad092e01ac46f817f013901ae098895512862464143812d029500f637185930b7e186c3238699048e0c3400580d304ba03b407f813b0b160de401e81d10746151427b82d6807b186c37186470b2616fc188830f01a60974005869901fe04ec2c583790c120a842b6829b0b32189c17481d3009601ac0a8850708c61c2c28f85230d82034415e803d0262261c4cc898b11aa1254079413b80161b8c2c985bf0542186c32386990ada0c4418780d304ba1664313858505020824714804b072e01ac0a886090a0e118c385851f0776)) (q (ReplayFast.packedGroup 6 0xc241858d81090211c40fd80591b2236646ca86cd1b1e012c6c982630bee26544cb86eb0dda154414f806b1275012e01a830906163604183832b168e0414184830b1b020c1c1958b47016611c40fd80351b2200f46cc8d950d9a012c4ca899f0a021bb44b682a30b3e24ba025c30906163604183832b168e02cc01a803d090211c40fd80591b2236646ca86cd1b1e320c63f868900d6059c19d83650896137c59283070616265c4c2897b127a17ec02589310862167c71e896f0fba1554285899082cf0c241858d81060e0cac5a3816681e31404192406b86120c2c6c080b3006a364401e8d990d9a0864316806b01e215bc4cb84ff130103c64b084ff12b101ae184830b1b0202cc2438481060e0cac1b28e15089603a4282898480b30c2c6c88d991b2a1b346c7830706560c246c082f705de0964376893d133e18b44c28617132e17dc6c98b47089500f6078803500d60784183832b00b22d1c01e81059cba25d4107819c807b0c1c078832b00b2165403580d703fa01ac02c803503c20c1c078832b0616363c6c8803d1b2a041419f8d97068a0d943408cc50d5235220fec33b0cad0166035830b01e2364c0f08d8f060e0cac01a8d91044e331402c82a683c301ac18380f10c620caa0b3c329067d03c6035803d08ae11ac23e847508f603c41c8816703a907360e6899512be15cc49541cd839a247c2b78928839b15d42b8895c82cf0efc183833f168e0da46be8cfd0906059a078c623040a03c20c4c16f00fa234431488d282df2454314891681e319d4035846b08ea075423d847d060e33f41838d7d00d600f422b848301e20da40b3c021198103c6035803d006a0cfc1f88a99153603c20adc25d1519051e6cd8d4b039a3362096c35f1ca503c61838d751af235ec6be85791aed034e25584a91ca502ce24080d280d701ac24e40af855e039a041c37103a901ae18483070cea35c201ec307061200f404180af1ae2110c05986b50b2a3ad4333806a816702bc1848307133a35c2035c309015e02cc6c18d1f006a361401e85271b0e1c4c03585f705d218446ae826f129d02ce057830901060c1c6b8803d0c3622bc22185270d6a1ae475a8247098212b40658490815f186c01e808308f6149c18280af1c1a1c4a057c03d058e0b2c0d04083807a0c2c183832b06123604293861b060a15ac35a8083089202cc05740839d6a2d14333879506c6044201ec03d0c3616d404140b595fa1a345874083807a02d404186b700c1020e01e8061060e033c23d8d7d08fa33f430d8457081a020a05ac3051ccd00f601e8307159e0caa01ec49d060e00f45cf832a80cf0b4c0628b8f05d22db201ec307061635cc01e8525006a0c2c19f8365198a0c2c6c98d910c620cfc6c78059868a13c46a4403d807a019c05780b303aa160402c40b387da2ada057c87f08920d7c1934067860e0caa01ec307065609941858227198a352401a830b1b22001403381c9045a21346b04035815e118c21a8599060e0c14184832b08ea11ec6be8035016600f46bd80f11afe0b8c0ea84df025a35d405a8a550f322a646bc82c50b5a1bdc4b9896511b60f841c585e9100626843fc868306b104b622b8463015e0c1c195847d19fa11ec6be80b3007a35ec3408483087103c61838189065500f62318307015e0cac23d847508fa00f4117800b01e204b201ec307015e0cac30e846308f635f423e8cfd08ae35640ad843f0dce00f2059c0af060e118c195847b1afa11f467e845703c202cc0f084df006a02bc1838463065611ec6be8599060a0c240b38d75031235fc05a8a550f322a646bc82c50b5a1bdc4b9896507c212941c5844d06b102d605783071afe35ec01a8463065611ec6be847d19fa11d46ac823102de02d454682e704c21c3c10d814682df0c1c0578463065611f467e847b1afa3564118840f1afe00d422b816f1af20b1437b846913422624443862d1415059e18380af1af6078426f803508c60cac23d8d7d08fa33f421a830b08ae15b4340869b12be12941d781fd0276339c216840f082635644c1898f046219cc218815902ce277440f43af83c202bc183832b0723188c102c4cf1619078601a80af060e118c195847b1afa11f467e8475086a115c0ea81e11af608146ba833f09de120c673867302b2346a171c0af060e118c195847b006a08146ba847503fa164430341fd815e0c1c6bf8d7b08c60cac23d8d7d086a35e416286f703f908163058a9883fb15b4340869b1341078618380af0656111c005815b815e0c1c6bf8d5902b60c1c057832b086a118c23a81d508f635f41d684ef077e339c6bc827103c1056e2318035067d051e6bc86f7128900d6057830708c60cac23a8035028e111c030800b09b1051e22b8463015e0c1c195847d19fa11ec6be80350167187421f86e7010700f46ac403588c602bc183832b08fa33f423d8d7d09060cec1a28475086a166422b8d7b016633040ed83691aea12dc0ea86810ce61f6426f89790872221443e81150eb620f42be85770346092c1ee81fd072200d41838cd30146051c03c8083040a24d20a3c519060e317463080050612000c1dc880b0ffa346c400815b07160b8c0a3805687230c1c01a8d1b0172056467340b3860e02bc231832b08fa33f423d8d7d090611d421a8457003a00840ea8387016500861838d7b068a) (ReplayFast.packedGroup 6 0x1242030c061003e012402580c91c2d018606680350d2100660258445003e012c065889b00960c2423e8cd5006a361401e8d8d08fe00646c48d1f0d9a072c07d87ab10be2c142d440378046007c0258035061202e401b80d300c203ac23e847908fe177c6c28cd503aa03345a581fd03c2072c6c181fb1b1203c4340804103b224ba030c01f004600dc025807f087a1a540ea847700c101fe560807f00c100de1b880bb006d02e600f80230096037c024814b035602e425580c10922149426e4023803e012c01182290179030623c8100817b008c08a804b034600d41848003017a361466a80c1198606c41a2802b0e9a1e744d18d468183012c060847f004602f401a80cd006600645a580f08183008c12f84af0096384c22280331ca502f612f84af08fa384c2228ac08047097c2578115003e012c01e830708ae033c6bf847d08f633f47098d7d006604ec6bc848301b619b407b401f8096068c01a830708ae007c01180cf1aee334c23e847b19fa35f405e8115090603dc0e7876e817b007c05e80c10096008c067847508d602f40ea830708f635f423e8cfd003e334c01a83a519ce00f46bf817b0676120c11786f9022e00dc660411789be0c1c62e8c610616029445d88c51186045c1f087dd088238f421888c8845f008c183804b019e11ec6be801f19a600d46bb81a308ae197c43e81cf9ba6268c6a2417b817a008c183804b019e11ec6be801f19a6339c01e8d7f006a35dc0bd82c51af20b7412a86f7133602942fb8cc103b635d20bdc023017a083401a803d0046012c067847508f60c1c23e8cfd045e1bd46be8ce7003e0b5424185f102f6066c47e81cf128108be06783071afa0cfc16a84830bce18ec0cd8944817b008c183804b019e11ec6be847d19fa007c6698035074a339c01e8d7f1aee317463083d7045e330405e80a51176231408b838904aa17241df88c704b21be428c88d701aa22f212cc309092509561838d7d007a35fc1628392845f033c1b4820d07e60a12106c33f019d008e02584450096008c23a847d08d62b0472983630a620d7c0ea887f01c7140c06480e2840b13ec07141fd8c3a14242808afc8157367c6cd86cd1b39008e03f801f0096068c01e80350612362c06680231696360c0f080191b1203c41a28033008216f40558ada8033187457e80191ca604a40658b0283c30c2401a8d85007a363436586cd1b1218742844023819a0c2400f8cd519d2330c05e80a5009600f401a86930045062605288d280830c246c48d8b06ee12dc02040cd888a012a03fc3db0095008e1848d851b1a362436688d3164a1baa00fc04b007a00d41838309003e11ec23b847f08da36346b88d8519d2008c6c486cd0296125c0f085510dd6261415d836f0a62030c066897b11a6062403f82c9126d052e184804b08f611dc23683071ae2111418483071ae22c2c0418e528047110c57e8b0b0bfa394a00fc04b003e008c0a581ab00c211e423781018196157c08081e0808301046c14101872a0dc442880f080c30c246c580351b0a00f46c6804b036212ac1bb84911b06151428e8061096e04020d8cb07009506ae235847506ca08bc0ea84450575052e00f8023009600d418380cf1afa35dc673847d19fa06bc0d981ab09061e543ab8d1b1aea185c0ac8913122a23f42fb856f033635e4481814b1559008e02583070612330c66081fd0419007e025801d004606c4102820d003d08be21e826c841b11ac23e8475088a0e1c15d81d4803f008c1838ce7009606c423e8cfd1afa081423587571a360564481801d000a115c19f8483075a23f407c82550ee623643af801e840b012c01181b108ea11f4235801d007a0c1c22b81fd1afa33f41c084830aa2008601084d900c107f623a846b06be078658581d483630074025803d006a0c1c1848d8d1ae236146c58d8301ae12ac1bf8551072a2bf454d81019b121bac03e40d781ae012a078c3091b06362c01a8d85060e35c401e8d8d153603c46c440d786120c1c5838d7080fb1b34020c681133d008e02581a3060e0c240118d711b162c2c5838307061235c40808ce9006a00f422b834506de39940ea851d0a5211e467f8445061236146c680031aba08c4064806100821bac6c487510d9a00a44bd807d122d008e00e804b08d611f423a802306ce0e1c0ea4023809611d406b847d004600741c3826680470c1c01e8d7f009611f46be847508d600741628d790dee259419f81b107a2384c1f988db0046235a06bc3630ab502de183832b06120c2c3188d8080970c2c183832b0612360402586c5060e0cac184830b1b020834025c307065607f4229830b1b1e012c01a83091b02078416a816703fa0c1c195835f067612ac01e8305016e075406b8257026f1a1409b8eb4816f0c1c195854510fe14041cb8eb5168a02da0b3c30b1b2e00d46c8803d02ce36620fec30b060e0cac0258d971b1e00d46c8803d1b32365454d86cd0d02267c59386ea83c30c2c0258d971b1e0c1c19580351b2200f46cc81e11b2a2a6c078c6cd0d02267c37584ff01e1078618381110655059e6c982c500d717dc37b899a80970c1c19583090616360402583cf0616012c6c783070656068c6628111060e0cac18583091b0212041a2835f089202cc43f80598c321404323864d0cfe08642be885d0f4a12d2025c035007a)))) (q (q (q (ReplayFast.packedGroup 6 0x104738804f80fa111406484f70a3e39a2025c47d1ce2032c23e83410646082420d404180620c1c18583091ae235cc673804100960eb40278cfd01960d0424d86210c4635f46bf8d1b0412106c09883c3053635e2027c04b07da016402783a080b30c1c0188ce71a3605641848d7101d605d46ac804b075a01640f28d7880b30c1c68d8d59061635cc182879904de188c05c404f860e0c246b880eb00960fb4020803119ce0c2c6b9854f09fa01946bf8d1b02ea0e7c13f831880970c1c05e804180820fb405d4041860e0c2c6b980c9061235c423e8cfd006a0e94235847b0062339c1d085810a0213f4134828d02b635ec68d8175009500c6183830900620fb402780411ae2016401a8019067611f41d283a1149e0e1a02cc031060e0c240208d71078a013c02c81310192033c42a4059860e0c2402083411ae10106027844500ce013c0188309008200d401e8e530a9a36146c680e10a023574064828d01a50106018806f0792010402c806a80df019c027803107da0f2c292851f00f9019e020803107da0d8c0108aa6808300c41f68023009e01041e4806700d6153c42a80c9009d01ae0278031011601f2033c4fd086d010601883ed0046013c0338041078a0d840b5807c808300c41f68023009e019c19183cb0a3e0102033cb07009f0c2c02783091b020c1c195803107da00841a0404f861600c41848d81078e364c183832b07da0e0c1b0836506c613bc6628d8f07320e6c2818d910c1e335c2fb88f7005a17dc1a282ed0b4e175402788ce80630c1c018832b06160c246c086c500ce19c4035830b1b1e0c1c19583091b02008c1fb8b4702cd01ae018830b061239c46c0406786160c1c19583091b021b1403383f5004639c2033c30706560c2c1848d810d8a0cf415b80228063030422280c11ca6033418480d519fe357403580c107ea00c41b9837700ca3634033839d0732075403e83090976148c290809b0bca347c20e8d8704e618840378d8a80cf01ac1fa80c100fa08a45aa40658a960192018c30901aa01ac01886331b1100c606a83091b0603041fa80cd00d6189c018839d0732019c1ba80c9083610742a5862104fe01fc6c584b70d022542033c37f0a8e2154004806680630fd406a806b0182035c1ba803102d62d5429180491bf500c61848d850c4e106403286211b1a1b3401840d787ea0dfc2a78229074d03560358e70819b01ac73880cc819f13dc27e841a819b03040358b070612357406584a7060a0c8c20d841d0ed613dc3118d8b1b1a347c734827302e6148413f810d1292255c2f4865312a101ae0608309006a00f4064806b019a11bc23c847d1b0a3634067858103aa130428080d39b12347c366827304fe254a067c0cd08fa11e406080c9003200f401a83090aa20fd41fc80391986009426c84c080d700f401a80c1061235746b28d6d167e1b1423a8d6b0046358c1fb8b471ace1c3403540cd818203343628ab7004503360608497006a0324066889b0251033601e8035019e008415d855704160332067c54d0956033620f86210921030618280c1006a0e940248e0e81830c1c05ec3091ce235c205dc3f504190096184803d1b1a00646c28d890dd61b344698961004a24b205cc27f11fd01be37b806e81670fd419e407f80fe09bc13a8d5e80ff345c1388d2080fb111402040618886187420c405986e6195a025c15901750106064841a806f056448b4023804212ac011837f06160c246c083db06120c8c2a6830b1b02357401e8d8d006a07846c580310c3a13040fe850901961bc467f8d1f05ca0bbc14c823104e6090449f4031963e0102011c021064612ac560833b004611d423e80e303a9008e010832315820d1400c803d006a0c2c01180b30a0233146c78d991b2200b449680590d9a3652016c1a51a91008e011802106760c8c01e803506160e9c0948d8f1b3236446cb8501020a059c1cb8565005a142454d402d86163ad403e8d948047008419d8323095600f401a830b0736363c01881d50a4e095c011860f16c217cc17886f11d69008e01a830502ce04dc2f540219ca612a427e81d5005a008419f802280630c2c6cb80351b2200f46cc8d8f0dd6365454d807c80470c2c1848d81161e11dc0784021805a1b14729801f86160c2424b8d80803300d400f8019019e008416a850d0032033c183804b08f635f423e8cfd0042120c01a82d5067600f46bf82c51af21bdc4be89451336173c0cd89388043008400c83070096033c23d8d7d003e11d4235803d1afe00d46bb813b041a0b146bc83c109de1bdc2ac82dd09fa266c4d2859b12e5008600c83070096033c23d8d7d007a35fc01a8d770046007c18583090042137c2a8803102760b146bc82dd0dee236c4b28989133612942fb85f906b21fdc71e84308063068c025801f0032008418380cf08f611f401e8d7f006a35dc002800308ae0cec16a8037198200c468d825305b2334c0e582750aba351201bc0cf060e35f467e84830aa235fc00e80c9070e16cc01b841f01ba15940ab80d50bd60a4c07c403781920812010c307019e11ec6be847d19fa11d4235803d08ae13bc0ea820d06d2330424180208033012c00c846b0956035a00cc04b00c210f4729803700c2012c03f843d00320cec07180b8817705bc48440b9809618d4030407f809601842a2801907b6) (ReplayFast.packedGroup 6 0x18cc6954037805a393a01ac003097618743118d191a56199469740318c4213d2016c003068d0096001845f12cd008e1ba80828043140c0318154803f11f4065841a80330d342eb4011838e128a004c52b0e1900161a282b880070c1c0108d59060e00841848d710022007c0028025108e06fc11687ad0f621af46e3819f003239c45b28341075a000c6bc85d90dea00243c48d7c80130c1c0108011005a1bdc67e8d7f0196043c04e4003860e0c240108d71003e00140128847045a067c00c8e71075a06fc3d88dc7000600441d4804f19ce002431080891afa055c016802319f9009618380210999000e002801f03761ec46e38307004200941168003138a3512012c30700420092016c3070042120c012c03d1ab100860188011861602dc6a4802106160c1c19583091b020044012864106ca2c54192852507e6112a012c30b1b1e0084051830706560c246c0801f0022000c66281a5004a07040e381c919ae364431c8035068a0d7c11080291c561d3c6cc8dad00da348a012c01f000a0e8c0dd4021861600841848d81004a00d4183832b006e39c2012c30b004202dc6c78d91060e0cac1848d81003e00146a481c903761eac1bd8dd31b26277c01c810319890086185830706560c246c0801119d600840818cc5004a36440168aff1b1d00b6185801f00ca3522012c30b060e0cac1848d810042040c6628ceb1906007c00880030b3200d45538d8f005a24744908925117e02b4052832710fe0e341a2835f0ffe201c400880910ea009454f8e7104a201641e889270f5a141c271874d030600aa012c01f123a0c242e4811912521f8c2f089230a260eda010c30b060e0cac1848d81002200640128041004218ba020c04100ad01960928def1409010618583091b020c1c1958019008100e618583091b020c1c1958019154e363c01283450346007c6c88039159a215c738878b0709015e1858d9300220c246c08307065600645538d8f162a33140128345034633ac6a484f11ce236441d68abb00ae127c43f80590f56374c4ef81c11c56171c03b82a508a61bba02cc30b003e004400281bf037607047158d9904ea348a02bc01f00061d2c17f402586160c240128d80809f006406183408097121c089401f809e127400f89ae80730c2c6c785f71b2100de1e28038803f0064738801f078a00dc01cc0110d5d007e0ef81a100320d047388b65006e0d8401c801f0b920c2c0254039803e172403c810901862aec15880390b9a235c03d891a807300e4467807b1225013e0188036809718f403e8cea8073077c0ce801f0b9200dc008862f064d00de0ef803703be0674183830b1ae60c246b88d590072032424d4039860e077c0d0822d03460c2c6b980030c3a35ec1798d44803f077c1838305000a0c2c184801f1ae235cc6bc8039033a068400c822d1ce20d041e180c31ab200f43e0883f16e235fc138884d0012053c025400983820c1c1848d71061635cc008830509361e640048d7700e6072c669404b83460c1c1858d730aca188430e85ed1afa35ec2fa8583172635d201ec307099a085a01cc307061235c41858d7302760f1c1a18b3f1cf2115c01a803d08ea35f467e8d7f090600e42f883fb0096055c07c87710f8212cc6ac404b8142027c0248211018a076c30b4039860e0af438782c106a624fa011c0cb1bed007e01c801f004500e601880390616364c020c011004100e60ef803780320672018c4450045009600c83408047004443f40219ce20f0c357401186160c240128d81002201040108aa6802300841858025061236040208b15008200941858d8f0022008c01b839b073a36440d18021061600c40128ceb0612360402083411ce20d140ff80c3075a0f0c2968d93159a17dc42b88cf12261e2c03d8e56806f00941858041073a36441cd8cc500420c246c08031005a24a42fb8d93068239c41e181fe80470104008839d006e0412008c30b004a33146c780210612360401882a9093e008c0d180110bea2e14001857b03ba00a2011c30b004a008a008c03105520084012849f1196010401c8323119212541a288cf0616335c6628d8f19d6320c63f83091b020e0c18380050006068c01480110e9e1d4c0fc87590ebe216c02b857d09da0a3c73883ad0606021404388cd0a1e0ad409784cb106a20c442588230d1610ba01cc0250616008418483411b0100de010830b061200946c083ed016500861858309004a36040208031003200841ca83f707f22c040818d8f198a127c011c02d117d0086020802306c60082012c04100620c14184803719d2347c01280390096357403e86330192013c33a83db097613dc26c8d891b1a362c2a385230a4209cc02c8cff09e60dfc03282170f8621ec15686b11b0a1bdc2454065845a044a02cc00502b208c41d9404b960e010201cc02500820c142a8854900fa11140648e68804b0c2401b8041006a006402580210aa20e541fc80b5004a00e4661404b861200dc01e8d8d006a361468f803119d201041fa84ab0a9a008c1bb80c9198613046c486cd00960e6c2808cd5017e0622025c309007a363401a8d851b121b340ea86eb0a5211e448b815919fd00de0208059006e0fd41b18022806f00c4020804b00b21d5c23d8019007a00d4010855107ee2c045878a9b0dd607346768d251a0602ac01b4059860a)) (q (ReplayFast.packedGroup 6 0x36ac3c58dd70fa2349c01f8d2f0ac61d4c37b8627003600ac11685410cb6115c22c82491ce20d0444883ad068a275c2e98883005100ae0018dd70fa2158c3a98627003606840ef8d1907aa0eb419f8e71068a115c015808f08d20c6a00fc0051a5a349c0278d2b0856068c25082b919e20d1400f8a471975007e69581a31a5a00140d2801f1a4a347c579858d03e21a72027c003034600fc697804f1976016469489c9033a338c0ef80451b4e09c468c405980061bdc6eb8dab0fa21e2c02b80591a49018668f845f07fe05842a08cf1084608b41014059834606740cf81df045a089202bc003000a0a24116854108ae117c0c38d1e809f00fc69781a300360694692804f1a52014610d83451392338c03486050b2200142eb8d1f061e03cc1c1813c809f000c0028dab0f16013c22b845f1a3e06740af8e70809f000c5bd8540807f0014167800b1a3e00ee21181f280430c340908de1018e114c43f88a301ca0a740104031800608d2017c003003601d4002402d884614fa013c0030326001200fc34d01e900161ef8004803b000c0db4005804e349400e8d23000a188420e84231a22007c68f844502c2346a013c0031a223464691801d000a1acc01680271a56087c31083110b6a346c00d8300805b0f7c0028cbb1a46188400e841d0846001468c8d230c42344400e801f1a3e18cc2da8d2b1a36087c0ae802c804f0c44017858f0d720652002cd11003e347c6968d19000a346c0188d2b004e017c692803b19e208c423382aa8077001468d8027003a348c03e8b0709e621c42918022804f344468c8d2d006234ac10f801f1a3e32ec0138cf1007634940d281d106aa1192013c013043e08c42338ac900a2093c3e0802702f900ee65d80031a46032c0028d1b1a22004c68c80311a56087c00e844510fe01f45838e170c0605ac01f85230cb2044a002cd2d1a32344400e801f1a3e348c189803b000a34941a580311a56087c1e6806319e2068c58d82370196154c090843b056500161ef8d11003e347c6968d19007600c4695801b1a460c440078005007e33c41f487c71591001657981b30242291c00282b28077346400f8d1f1a5a34446918cbb069a00c4695821f00a233c4065803b0c8a349201dc0031a2234640188d2b043e006c24c8d11003e32ec018803b08462bcc18982b30bd2048c0e985888077007c68f8039869a0ae2016c34d02a100760278457003e347c6918d11003a349401c847f0c4211b467880311a5600b468d803d063e32ec68c82130f8236bc3b8833701ee0d1408a803b035e01ba01ec21f1a3100e600e8d25006234ac0018457009e259c696403180c200b6688801b1a460c441ef802c803b344469180390c4200c402b8d191a4611fc678801f1a3e08e4335847708da15b40278457003600f400e81b3102a0164695821f1382084c12781f50f821f1c3b88b9501ee05fc12581a7195a1ea202cc0a90b1a0b0c1bc82cd01fd00f618980571a32007c68f804f08ae32ec1a6803d031634aa01ecd2308da007c10081ad047a111c07f40399a22013c22b8d231a5a346401c81b3102a017c68d803d00060c4430e856b157a38046e081910cba19fc2c4858d027217741a28379057211745d28423070616ac17e40399a2234640278cbb007200f6695821f007900e600f8d1f08ae348c30e80390061015e02782891a3232ec00980571a56087c51e824e80af348c30e80570061013e1168d1908ae007c68f8d231a22016468d80651a56087c0278d25063e32ec035862108da09ac0cf806f8006068c6888d2b1a32087c18884450192003c15984d3007e00cc6dc8325002e16041ca8cce80d7016468d822d1a3201940278d251a5a08c4678801f1a3e115c6888d191a56087c18f8cbb1a46032c135844502420aca033c0cb088a08aa027cd1100b2346c02f8cbb0026007c68f80651a5608b468c821f08ae348c0cf81a3032e1e746d7804e80cb0164030cd1b0d26348a02ccd1100b20184692406396d62d341754061803e347c1a5801b08ae348c188827d007e0f7c0074059845a015e22b82891976000c00f83151a3d013e22289e4807b000c202403980060c52018c5b51a35007e691801f1a4a00c468d803906822c5401e83451a3234ac6888cbb048606943ce883f16d60f6c69640398062346c00f8d251a46115c23e847b007233c46968d2b1a3208c43ec81910f822b24688403d80c22bf40fb808b1ce100e623d847508d6110c0fe812d03a900d6001809080633464688801f1a4600e43198d2b006233c401a8003043e09ea018cd11007218cc695821f1ce20eb45b2801b0626032c018849b1a5a188c697803d1a520cc40f484db02f2195201cc0391a2100b6016800e8083000c2b582350e7a1e941678d27098a00fc2b3401f803e3462002c4230009007e6888d23003e00e468d8363160d00e6001847b1a5a11f4678823108ae006c01c861d0c4634ac697821f1592150412787c31a52068c6d6819d1392077c6718271077900e652a80030462101420a8219043e19fc69584470d09007e691801f006b34b41ef8030803f348c01c801f0aca0f7c24d401f8006061c65d821f1ce20eb40098a550c4634bc01e8d2904ce0d0c671801f19e208c40228a38803f295406580cf0882007c01a84f90b8a349a01ec00307aa0a0c11a40399a46) (ReplayFast.packedGroup 6 0x359a045c4c3000501260018d6c801f09fc02980491136003c1a9853d129900b66b681ed0059005629d827f0b5e00146aa85a5014a139c0f3801502ee29ec0398d411a8a33d4051829501de022c4ec40a59aaa002459e8d530dee353a04accd3014a3302021c043012902a66b38d6b1ada1bdc13a8b3c814b010c0e3803d071d028e56b8e7d102e08b46d680d90341018e13b80631ad5023e021808e814309d4576409f81a2083c551409d8462119c17a811b0ba2211a04dc0871a8100b6016802e8133022c143823f04f20b7a04ac1c7163102466e986a080e701cc002408f838e06f2039c22700963504025807280130b140048e7080a3011c002402f80a200ba045c2871c2502260e380310e7a03ea043c04b000901d61188074805708fc015408587822ada001c00302d900b613780048053118401680288107000c002407f802632fa03ec2d919b501ee25f800480e7011c03940779ab2226c668407584de00ba001c001000501c62ca80711ad501ce25e8d58803f187c00f405d80860172038c61f115d01be023800280d7108c20180ae800709bc001403b83921e0c01d4021808e0082034c7a51409008e30f84450d1e134c23b846d099e152c01182ba806b09c401a406583ce0262031c45f0309007610f801c80c31a040d2857c803b004c00e405d802e008200ac30f047e0052001c03100421cf400181bc806b00d4028c9db00a1016610f801c807f00fc01840578026008202ac1c900ba00c2001c003031d01460018da6809f000c1ad404b80060cba020c00306b900fe00187f4807b000c558403b80062af201cc0030ac500de0018e00805f000c6e4402180061cda00fc30d1c3d00660018dd0801700ec00540158342031c33884870096003c04b852d0ca1001600180051a32344400c8d25003e00541868dd7046a158c6e387a50fe60084695821f0486101465d822d0446005c66782271a3e00ac678846105a200b61a28152805737840908b1b018e012411d810b090a05e2010c003000a158c3f98dd71bce00540158cbb044e347c010834919e100860158cbb00420052015c003003e00540388d110032349455e883d046a1e940d281d104320444229834506da1a1200cc0031a22005400f80191a5618c468f805f1976004c6eb82350ac6379c3d287f3005633c416f81a302ca3462015c349000900660018005003e005403880191a32347c6eb8de7005608b411f840519e208640168a5c8057000c2b187f30d2e186433b867908ae052419b8423068a091c07f8325048a1aaa00cc6970c322a9c00c84510b4612040d6803d089203fa00fc003000a34b4688801f1a5600bc6928abd107a1a0400a802b044e32ec0d2857d068a0a9a017c0051a5a0054318802b9a3e009e22f83ee803f34b400f8d1f000a117c1f78014803f000c00a8d11044e32ec3188d25046a1e9400f8a051a4d007e0018d11002a089c65d8013034a08d43d2819704322af441e82a708a60d1443f857d073a19fc327864b0dd20b5c15080e7050e031c70a40198d8a2a9c2928363033a2c042c682070a72178c1f8811f08920e6419240159a22001468d80150032349c00f8d2b085600bc68f81611a4a009c67882df036600e465d4027805e347c00284610332346200fc0031a3600646938037003e347c0138d2500aa2af2013c0370056009a00fc01f1a3500f611e818d0522068201bc00503460b7c678801f1a3e009c0b18d2480530f8c1da401f800a006c00380368033001400f81a3005234ac21580191a3e058469281b3197600f404a4019800a006468c40298052347c30c801f034600fc692834b000608d455e82b90f4a20f4211847305d500fe0148d1f003e068c015c1b319760d34001823505721e9421182e105d500a630c801f03460014003830f059e1e646978d291a3209c40958ccf0ad21cf409982d919c5007e00282df19e2007c695802f029a347a00fc2df19e2007c68f8029004e3492014c1630009009e00182df19e200142308697154a163200fc005000e0c3c167819d033e34bc0ef822d1a3209c46fe8846802b344400a801f1a56001409a8d18803f000c696801f1092139200fc0030346007c69489c9033a338c0ef8da90249007e001801f1976001400d8c25185201646eb85631bce1f443f980271a3e117c0148d2502c20d2c17d842506660f642054029800a117c313856d051208b419a840b0cbe197421284270df609342034027803e32ec02c8d2f0c360014003830f0081007e0d18003000a2af411a85631ba61cf43f9802b1a3e06740ef8125098a130c0588ce2802b344400f80151a56000c11a87a5007a0baa00cc42b0036087c0b48648802b000c688801f1a4e34b400d803f1a5e005465d80191a5216440138d25046a2af43d2883d020e07040148d1f05f60d2c1c1857b0bea170a014c0291a21009e0d980508033000c0028d2d0036001c2b18057046a1fcc69287a505d608640308d2d000a001c2008019004e108c0728121024e00cc2464019800606740cf81df045a0f5444c8540802b34446968d27003e001400a8d290032347c014c4890672338a00ac0031a4e001400d8563046a2af43f98b950f4a20f41758107043207040158d1f00520d5c00a831d0af615f421183830bea19fc34285c28057117c4f040298006001411a87a505d6))) (q (q (ReplayFast.packedGroup 5 0x18c4113809b010e359465f8d6300d200c2004c009002a000c00580871aba003408e800700323562005c00b0026357200cc0271ad5004e0058015000e356400a800b00521152005c0150006002c006800500260a2c6c580750101002e00a809b000e0034001802d05160064005800500a209bc6bc809d1af90066014800b8006003414583e504de00642ce800b082100b600a809b000e00b400280411aed00b600a802900960f9200ac0871a82014402e84bd00ed004e6a380411b09004600d80131981003e03780048007000c004c0871ac1000e0018015005e003c00885af0c62089c042800d0012031c27381e7052a1c440ea809910e2001413f8177098e113c225887f0732140c280859703ae03a407e84d70b1e08640a3843301220742004c2270012014c002827f098e02a41398033046600b466540338b42131c1398b3d0dee167200ac00f002200cc14a808509ce07544388007002900ce017800f002216bc6a98d4f07ce001429d80a0805f00441138ccd1aaa00b6028805680230044001c09b001e001400380031ab10046008802d03d6026c0078005008e014c13f802f050235b413a80c708aa118420b8b35002e004c2478cd100ca32fa017c3a9045a172403c826f042e1f0c6d6887b005e131c73e80fb00da1ac422f845b038605c2017c3a9045a09bc10b87c11b5e1dc43e38de90a6e0ea41168461030229740ab842301da394c1d68ab2805b00b4008c0110136003c002821d00a609fc6ae8275008e0b6c01c84230f0e37a4729814315ae020401e80ef198627640198316805b004404d800f000a000c06384c71ace33ec23087ed06d60eec6d685d100d90046016809a8007011c001400f801e0014021827f002236dc017805300a209d44a68035050100be0178d6e802300440448cd68023337c0088d6e8087003c6a4402d805a0012017c26f03da00ba016c0470091003e007807b013500460e3804e801f026c0078053005a001403982d904fe011c00880430c623562021c27500e60a5c6688cbf1ac6071c12d4011800a011c13982d9012a028c01c8de9158a125413984c70f0e050427681450286145409f84571ce216bc03c8e170c6201ac10a8097011a027c190821910f626ec59b81ef00860f4c1f58c70801f00b404d8053001e022c0028047098e0ea411681eb0b9209fc13a8ad90022011c6ae8cd1009a005c031401184ea131c03c80390766213400887871bd20ad40e281c302822b140f184ed014d022e04d800f005a130c002808b014a013613a84c71aba33446ac8017011e385c20b87b319f637a4026823f15ae024c33040a584ea131c6ae8d6b0372) (ReplayFast.packedGroup 3 0x1c2048ce08017358c6b281b51acd0026007807f001e008467080450756001e04d8007010e3572003c08719ca021c022807300ae32fa001c00301920052001c0030012001c6a4800b059e01cc6b08cc5003a3652003c0030012002c04d800d00360b3c00381a91ad1001e00382f900620b641be8cdc801b026c001800900e6002c1678013003e3564008800c80270024005809b000601cc16780871ad6356465f8d69006e20fc31882a71ac60d14030400d80b235ea005c00b001a3642005c09b001600240068d770062001c1be807c801b0024039809b0392002c008803100761cf40d1819d03be01440dd400b8012)) (q (ReplayFast.packedGroup 2 0x1c6688d61000a00e401b87f31bd2064400582811ada102c15f84611ad600ac67d400b9ac6312c6b086a3001617245678d6900e2117c2eb81f3004a2e2c3a28351069e10a41d88a5080170c341968a2100162e2c1458d6a8023188c3318693088a134c01180671642134402d8490801f020c006c03f010e) (q (ReplayFast.packedGroup 1 0x3400d800f1ab2002c004800f001a00040038013000a0cb422280110b9635b46b2827500a9004e007800d002e3342005c00900be0c34007800d002e) (ReplayFast.packedGroup 0 0x6021c6a0808719ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31010 : (runProg 6 (evenMask 217) (s31010,get4 s31010 0) p31010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h82 h83 h85 h89 h101 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s31010 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1229 96),Z5070,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2083,Z6162,Z2083,Z2083⟩,Z2865⟩,⟨⟨Z315,Z3854,Z315,Z315⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5266,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2232,(R (R Z6602 u37 37) u101 101),Z2232,Z2232⟩,Z3054⟩,⟨⟨Z544,Z4212,Z544,Z544⟩,⟨(R u96 Z1657 96),Z5646,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2388 112),(R (R Z7370 u37 37) u101 101),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3235⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4659,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1870,Z5846,Z1870,Z1870⟩,⟨Z2672,(R (R Z7769 u37 37) u101 101),Z2672,Z2672⟩,Z3436⟩⟩,⟨⟨⟨Z158,Z3708,Z158,Z158⟩,⟨Z1325,Z5137,Z1325,Z1325⟩,⟨Z2135,(R (R Z6308 u77 77) u89 89),Z2135,Z2135⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z352 u67 67),Z3874,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1559 96),Z5368,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2255 48),Z6656,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3104⟩,⟨⟨(R u74 Z593 74),Z4279,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1737 u50 50),Z5707,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2430 112),(R Z7460 u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z4727,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1971 u101 101),Z5869,(R Z1971 u101 101),(R Z1971 u101 101)⟩,Z2754,Z3493⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3762,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1409 u89 89),Z5173,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u74 Z2169 74),(R Z6380 u82 82),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z2985⟩,⟨⟨Z403,Z4003,Z403,Z403⟩,⟨(R u96 Z1602 96),Z5463,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2307,(R (R Z6840 u37 37) u101 101),Z2307,Z2307⟩,Z3153⟩,⟨⟨(R Z643 u9 9),Z4483,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5749,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2468 48),(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3333⟩,⟨⟨Z1095,Z4875,Z1095,Z1095⟩,⟨Z2010,Z5968,Z2010,Z2010⟩,(R Z2782 u114 114),Z3555⟩⟩,⟨⟨⟨Z281,Z3813,Z281,Z281⟩,⟨(R u96 Z1457 96),Z5224,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2204,(R (R Z6539 u37 37) u101 101),Z2204,Z2204⟩,Z3026⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4136,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1640 32),Z5547,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2349 48),(R (R Z7071 u77 77) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3184⟩,⟨⟨Z739,Z4583,Z739,Z739⟩,⟨Z1846,Z5788,Z1846,Z1846⟩,⟨(R u112 Z2487 112),(R (R (R Z7705 u37 37) u89 89) u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3388⟩,⟨⟨(R u21 Z1164 21),Z5053,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2041 48),(R (R Z6070 u37 37) u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2822,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1238 96),Z5083,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6252 u89 89),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z2870⟩,⟨⟨(R Z326 u3 3),Z3858,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1523 32),Z5287,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2236,(R (R Z6608 u37 37) u101 101),Z2236,Z2236⟩,Z3066⟩,⟨⟨Z557,Z4227,Z557,Z557⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5658,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2402 48),(R (R Z7375 u37 37) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3251⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4671,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1944,Z5851,Z1944,Z1944⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7773 u37 37) u101 101),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3451⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3719,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u74 Z1352 74),Z5141,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2142,(R (R (R Z6319 u37 37) u77 77) u101 101),Z2142,Z2142⟩,Z2958⟩,⟨⟨Z357,Z3878,Z357,Z357⟩,⟨(R u32 Z1573 32),Z5389,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2269 112),Z6672,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3115⟩,⟨⟨Z616,Z4299,Z616,Z616⟩,⟨(R (R Z1762 u66 66) u114 114),Z5720,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2434 112),(R (R (R Z7464 u37 37) u77 77) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3318⟩,⟨⟨Z1015,Z4751,Z1015,Z1015⟩,⟨(R Z1975 u101 101),Z5879,(R Z1975 u101 101),(R Z1975 u101 101)⟩,(R (R Z2759 u50 50) u53 53),Z3514⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3767,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1426 32),Z5183,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2176,(R Z6496 u89 89),Z2176,Z2176⟩,(R Z2994 u114 114)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4023,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1606 96),Z5493,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2316 u37 37),(R (R Z6860 u37 37) u101 101),(R Z2316 u37 37),(R Z2316 u37 37)⟩,Z3157⟩,⟨⟨Z680,Z4531,Z680,Z680⟩,⟨Z1820,Z5760,Z1820,Z1820⟩,⟨(R u112 Z2474 112),(R (R (R Z7539 u37 37) u82 82) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3341⟩,⟨⟨(R u21 Z1102 21),Z4902,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2023,(R (R Z6000 u37 37) u101 101),Z2023,Z2023⟩,Z2787,Z3561⟩⟩,⟨⟨⟨Z288,Z3825,Z288,Z288⟩,⟨Z1476,Z5246,Z1476,Z1476⟩,⟨Z2212,Z6548,Z2212,Z2212⟩,Z3032⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4152,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1645 96),Z5564,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2359 48),(R (R Z7137 u37 37) u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3202⟩,⟨⟨Z743,Z4600,Z743,Z743⟩,⟨Z1851,Z5808,Z1851,Z1851⟩,⟨(R u113 Z2518 113),(R (R (R Z7709 u37 37) u89 89) u101 101),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3395⟩,⟨⟨(R u83 Z1192 83),Z5058,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u48 Z2048 48),Z6090,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2833,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3688,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1247 96),Z5100,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2113,Z6274,Z2113,Z2113⟩,Z2888⟩,⟨⟨Z336,Z3862,Z336,Z336⟩,⟨(R u32 Z1534 32),Z5303,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2240,(R (R Z6620 u37 37) u101 101),Z2240,Z2240⟩,Z3075⟩,⟨⟨(R Z563 u67 67),Z4236,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5679,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2406 48),(R (R (R (R Z7403 u37 37) u77 77) u82 82) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3261⟩,⟨⟨(R Z904 u17 17),Z4703,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1950,Z5861,Z1950,Z1950⟩,⟨(R u113 Z2708 113),(R (R Z7798 u37 37) u101 101),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3456⟩⟩,⟨⟨⟨Z186,Z3737,Z186,Z186⟩,⟨Z1376,Z5145,Z1376,Z1376⟩,⟨(R Z2158 u10 10),(R Z6332 u77 77),(R Z2158 u10 10),(R Z2158 u10 10)⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨Z372,Z3882,Z372,Z372⟩,⟨(R u32 Z1578 32),Z5413,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2279 112),Z6688,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z626,Z4363,Z626,Z626⟩,⟨(R Z1786 u51 51),Z5731,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2456 48),(R Z7469 u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3322⟩,⟨⟨(R u83 Z1024 83),Z4773,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1995,Z5926,Z1995,Z1995⟩,Z2768,Z3522⟩⟩,⟨⟨⟨Z262,Z3774,Z262,Z262⟩,⟨(R u96 Z1440 96),Z5189,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2181 74),(R Z6512 u89 89),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z2999⟩,⟨⟨(R u74 Z489 74),Z4039,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1628 32),Z5506,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2333,(R (R (R Z6984 u37 37) u89 89) u101 101),Z2333,Z2333⟩,Z3166⟩,⟨⟨(R u74 Z714 74),Z4543,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1826,Z5778,Z1826,Z1826⟩,⟨(R u112 Z2478 112),(R (R (R Z7543 u37 37) u82 82) u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3355⟩,⟨⟨Z1141,Z4916,Z1141,Z1141⟩,⟨(R Z2027 u101 101),Z6014,(R Z2027 u101 101),(R Z2027 u101 101)⟩,Z2807,Z3579⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3829,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u21 Z1484 21),Z5258,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2223,Z6568,Z2223,Z2223⟩,Z3041⟩,⟨⟨Z522,Z4168,Z522,Z522⟩,⟨(R u96 Z1649 96),Z5585,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z7299 u37 37) u77 77) u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3208⟩,⟨⟨Z749,Z4616,Z749,Z749⟩,⟨Z1857,Z5815,Z1857,Z1857⟩,⟨Z2646,(R (R Z7733 u37 37) u101 101),Z2646,Z2646⟩,Z3424⟩,⟨⟨(R u32 Z1209 32),Z5062,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),(R (R Z6140 u37 37) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z2838 u115 115),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3703,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1307,Z5116,Z1307,Z1307⟩,⟨Z2130,Z6284,Z2130,Z2130⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z347 u67 67),Z3868,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1549 96),Z5309,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2248 48),Z6636,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3092⟩,⟨⟨(R Z586 u10 10),Z4248,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R Z1733 u50 50),Z5700,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2410 48),(R (R (R (R Z7436 u37 37) u77 77) u89 89) u101 101),(R u48 Z2410 48),(R u48 Z2410 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4716,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1967,Z5865,Z1967,Z1967⟩,⟨Z2734,(R (R Z7802 u37 37) u101 101),Z2734,Z2734⟩,Z3467⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3758,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u83 Z1395 83),Z5156,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2165,(R (R Z6360 u82 82) u89 89),Z2165,Z2165⟩,Z2978⟩,⟨⟨Z380,Z3886,Z380,Z380⟩,⟨(R u32 Z1582 32),Z5427,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2287 112),(R Z6720 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3145⟩,⟨⟨Z633,Z4419,Z633,Z633⟩,⟨(R (R Z1791 u3 3) u51 51),Z5744,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2462 48),(R Z7480 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3326⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4848,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1999 u37 37),Z5943,(R Z1999 u37 37),(R Z1999 u37 37)⟩,Z2775,Z3540⟩⟩,⟨⟨⟨Z270,Z3797,Z270,Z270⟩,⟨(R u96 Z1450 96),Z5203,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2192,(R Z6532 u89 89),Z2192,Z2192⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨(R u74 Z497 74),Z4055,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1633 32),Z5537,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z7010 u37 37) u101 101),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3179⟩,⟨⟨Z735,Z4563,Z735,Z735⟩,⟨Z1839,Z5784,Z1839,Z1839⟩,⟨(R u112 Z2482 112),(R (R (R Z7689 u37 37) u89 89) u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3375⟩,⟨⟨(R Z1145 u85 85),Z5007,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2032 48),Z6026,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z2813 u51 51) u53 53),Z3616⟩⟩,⟨⟨⟨Z300,Z3847,Z300,Z300⟩,⟨(R (R Z1514 u85 85) u89 89),Z5262,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2228,Z6582,Z2228,Z2228⟩,(R Z3049 u115 115)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4176,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1653 96),Z5616,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2377 112),(R Z7319 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3223⟩,⟨⟨(R Z774 u77 77),Z4639,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1863,Z5834,Z1863,Z1863⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7744 u37 37) u101 101),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3430⟩,⟨⟨(R u32 Z1216 32),Z5066,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2071 112),Z6152,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2843,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3674,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z1232 96),Z5071,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2084,Z6164,Z2084,Z2084⟩,Z2866⟩,⟨⟨Z320,Z3855,Z320,Z320⟩,⟨(R u32 Z1520 32),Z5267,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2233,(R (R Z6603 u37 37) u101 101),Z2233,Z2233⟩,Z3055⟩,⟨⟨Z545,Z4215,Z545,Z545⟩,⟨(R u96 Z1658 96),Z5649,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),(R (R Z7371 u37 37) u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3236⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4663,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1924,Z5848,Z1924,Z1924⟩,⟨Z2673,(R (R Z7770 u37 37) u101 101),Z2673,Z2673⟩,Z3437⟩⟩,⟨⟨⟨Z159,Z3710,Z159,Z159⟩,⟨(R Z1330 u10 10),Z5138,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2136,(R Z6312 u77 77),Z2136,Z2136⟩,(R u113 Z2936 113)⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,⟨(R u96 Z1560 96),Z5371,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2259 48),Z6664,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3105⟩,⟨⟨(R u74 Z595 74),Z4283,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1749,Z5712,Z1749,Z1749⟩,⟨(R u112 Z2431 112),(R (R (R Z7461 u37 37) u77 77) u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z989,Z4728,Z989,Z989⟩,⟨(R Z1972 u101 101),Z5870,(R Z1972 u101 101),(R Z1972 u101 101)⟩,(R (R Z2755 u50 50) u53 53),Z3495⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3763,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1419 32),Z5177,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2170,(R Z6384 u82 82),Z2170,Z2170⟩,Z2988⟩,⟨⟨Z404,Z4011,Z404,Z404⟩,⟨(R u96 Z1603 96),Z5480,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2308,(R (R Z6848 u37 37) u101 101),Z2308,Z2308⟩,Z3154⟩,⟨⟨(R Z644 u9 9),Z4508,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5750,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2471 48),(R (R Z7517 u82 82) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3335⟩,⟨⟨(R u21 Z1096 21),Z4882,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2020,Z5992,Z2020,Z2020⟩,(R Z2783 u114 114),Z3557⟩⟩,⟨⟨⟨Z282,Z3820,Z282,Z282⟩,⟨(R u96 Z1458 96),Z5230,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2205,(R (R Z6540 u37 37) u101 101),Z2205,Z2205⟩,Z3028⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4144,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1642 32),Z5550,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2350 48),(R (R (R Z7074 u37 37) u77 77) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3189⟩,⟨⟨Z740,Z4584,Z740,Z740⟩,⟨Z1847,Z5795,Z1847,Z1847⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R Z7706 u37 37) u89 89) u101 101),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3392⟩,⟨⟨(R Z1173 u19 19),Z5055,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R u48 Z2044 48),(R (R Z6072 u37 37) u101 101),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2823,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3682,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1242 96),Z5087,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6256,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z2878⟩,⟨⟨Z329,Z3859,Z329,Z329⟩,⟨(R u32 Z1531 32),Z5293,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2237,(R (R Z6610 u37 37) u101 101),Z2237,Z2237⟩,Z3067⟩,⟨⟨(R Z559 u67 67),Z4228,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5661,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2403 48),(R (R Z7376 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3253⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4688,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1945 u37 37),Z5852,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7774 u37 37) u101 101),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3452⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3724,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5142,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2144,(R (R (R Z6320 u37 37) u77 77) u101 101),Z2144,Z2144⟩,Z2959⟩,⟨⟨Z359,Z3879,Z359,Z359⟩,⟨(R u32 Z1574 32),Z5396,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2273 112),Z6680,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3121⟩,⟨⟨Z620,Z4303,Z620,Z620⟩,⟨(R (R Z1763 u66 66) u114 114),Z5724,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2435 112),(R (R (R Z7465 u37 37) u77 77) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3319⟩,⟨⟨(R u83 Z1021 83),Z4757,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1976,Z5882,Z1976,Z1976⟩,Z2762,Z3517⟩⟩,⟨⟨⟨Z247,Z3769,Z247,Z247⟩,⟨(R u32 Z1430 32),Z5184,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2177 74),(R (R (R Z6501 u37 37) u89 89) u101 101),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R Z2996 u114 114)⟩,⟨⟨(R u65 Z447 65),Z4027,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1607 96),Z5501,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2317 u37 37),(R (R Z6861 u37 37) u101 101),(R Z2317 u37 37),(R Z2317 u37 37)⟩,Z3158⟩,⟨⟨(R Z694 u10 10),Z4535,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1821,Z5764,Z1821,Z1821⟩,⟨(R u112 Z2475 112),(R (R (R Z7540 u37 37) u82 82) u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3351⟩,⟨⟨(R u21 Z1105 21),Z4903,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2024 u101 101),Z6004,(R Z2024 u101 101),(R Z2024 u101 101)⟩,Z2795,Z3564⟩⟩,⟨⟨⟨Z289,Z3826,Z289,Z289⟩,⟨(R u21 Z1480 21),Z5247,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2217,Z6552,Z2217,Z2217⟩,Z3035⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,⟨(R u96 Z1646 96),Z5565,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2360 48),(R (R Z7145 u37 37) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3205⟩,⟨⟨Z744,Z4607,Z744,Z744⟩,⟨Z1852,Z5810,Z1852,Z1852⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R Z7710 u37 37) u89 89) u101 101),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,Z3397⟩,⟨⟨(R u83 Z1193 83),Z5059,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u48 Z2050 48),Z6092,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z2834 u115 115),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3697,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5101,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2121,Z6276,Z2121,Z2121⟩,Z2890⟩,⟨⟨Z340,Z3863,Z340,Z340⟩,⟨(R u32 Z1535 32),Z5304,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2241,(R (R Z6624 u37 37) u101 101),Z2241,Z2241⟩,Z3077⟩,⟨⟨(R Z564 u67 67),Z4239,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1712,Z5686,Z1712,Z1712⟩,⟨(R u48 Z2407 48),(R (R Z7404 u77 77) u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3262⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4707,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1962,Z5862,Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R (R Z7799 u37 37) u101 101),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3460⟩⟩,⟨⟨⟨Z187,Z3738,Z187,Z187⟩,⟨Z1383,Z5146,Z1383,Z1383⟩,⟨(R Z2159 u10 10),(R Z6340 u77 77),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z377,Z3883,Z377,Z377⟩,⟨(R u32 Z1579 32),Z5414,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2280 112),Z6698,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3132⟩,⟨⟨Z627,Z4375,Z627,Z627⟩,⟨(R Z1787 u3 3),Z5733,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2457 48),(R Z7471 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3323⟩,⟨⟨(R u83 Z1025 83),Z4779,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1996,Z5930,Z1996,Z1996⟩,Z2769,Z3524⟩⟩,⟨⟨⟨Z263,Z3793,Z263,Z263⟩,⟨(R u96 Z1444 96),Z5191,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2182 74),(R Z6516 u89 89),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3005⟩,⟨⟨(R u74 Z491 74),Z4043,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 Z1629 32),Z5507,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2342 u101 101),(R (R Z6993 u37 37) u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3167⟩,⟨⟨(R u74 Z715 74),Z4547,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1827,Z5780,Z1827,Z1827⟩,⟨(R u112 Z2479 112),(R (R (R Z7544 u37 37) u82 82) u101 101),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3357⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4926,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2028,Z6018,Z2028,Z2028⟩,(R (R Z2808 u51 51) u53 53),Z3613⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3830,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1485,Z5259,Z1485,Z1485⟩,⟨Z2224,(R (R Z6570 u37 37) u101 101),Z2224,Z2224⟩,Z3044⟩,⟨⟨Z531,Z4171,Z531,Z531⟩,⟨(R u96 Z1650 96),Z5586,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2364 48),(R Z7300 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3210⟩,⟨⟨Z768,Z4619,Z768,Z768⟩,⟨Z1858,Z5816,Z1858,Z1858⟩,⟨Z2647,(R (R Z7741 u37 37) u101 101),Z2647,Z2647⟩,Z3425⟩,⟨⟨(R u32 Z1210 32),Z5063,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2065 112),Z6144,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z2839 u115 115),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3704,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1309,Z5122,Z1309,Z1309⟩,⟨Z2131,Z6288,Z2131,Z2131⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z348 u67 67),Z3869,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1556 96),Z5311,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2249 48),Z6644,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3099⟩,⟨⟨(R Z588 u10 10),Z4251,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1734,Z5701,Z1734,Z1734⟩,⟨(R u48 Z2411 48),(R (R (R Z7445 u37 37) u77 77) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u83 Z967 83),Z4719,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1968,Z5866,Z1968,Z1968⟩,⟨Z2748,(R (R Z7803 u37 37) u101 101),Z2748,Z2748⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3759,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u83 Z1403 83),Z5160,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u74 Z2166 74),(R (R (R Z6370 u37 37) u82 82) u101 101),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z2979⟩,⟨⟨Z386,Z3975,Z386,Z386⟩,⟨(R u96 Z1599 96),Z5430,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,(R (R (R Z6785 u37 37) u77 77) u101 101),Z2295,Z2295⟩,Z3150⟩,⟨⟨Z634,Z4455,Z634,Z634⟩,⟨Z1796,Z5745,Z1796,Z1796⟩,⟨(R u48 Z2465 48),(R Z7481 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3327⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4854,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R Z2001 u37 37),Z5951,(R Z2001 u37 37),(R Z2001 u37 37)⟩,Z2776,Z3542⟩⟩,⟨⟨⟨Z275,Z3799,Z275,Z275⟩,⟨(R u96 Z1451 96),Z5211,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2200,Z6536,Z2200,Z2200⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨(R u74 Z498 74),Z4119,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1636 32),Z5540,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z7011 u37 37) u101 101),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3180⟩,⟨⟨Z736,Z4568,Z736,Z736⟩,⟨Z1843,Z5785,Z1843,Z1843⟩,⟨(R u112 Z2483 112),(R Z7696 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3378⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5020,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u48 Z2035 48),Z6032,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2815,Z3617⟩⟩,⟨⟨⟨Z308,Z3848,Z308,Z308⟩,⟨(R (R Z1515 u77 77) u89 89),Z5263,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2229,Z6584,Z2229,Z2229⟩,(R Z3050 u115 115)⟩,⟨⟨Z539,Z4184,Z539,Z539⟩,⟨(R u96 Z1654 96),Z5624,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z7345 u37 37) u89 89) u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3228⟩,⟨⟨Z775,Z4643,Z775,Z775⟩,⟨Z1865,Z5836,Z1865,Z1865⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7745 u37 37) u101 101),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3432⟩,⟨⟨(R u32 Z1218 32),Z5067,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),Z6156,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2852,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1235 96),Z5072,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2105 u9 9),Z6166,(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z2867⟩,⟨⟨(R Z322 u3 3),Z3856,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1521 32),Z5272,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2234,(R (R Z6604 u37 37) u101 101),Z2234,Z2234⟩,Z3056⟩,⟨⟨Z548,Z4216,Z548,Z548⟩,⟨Z1659,Z5651,Z1659,Z1659⟩,⟨(R u112 Z2390 112),(R (R Z7373 u37 37) u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3248⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4667,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1941,Z5849,Z1941,Z1941⟩,⟨Z2674,(R (R Z7771 u37 37) u101 101),Z2674,Z2674⟩,Z3439⟩⟩,⟨⟨⟨Z160,Z3715,Z160,Z160⟩,⟨(R Z1333 u10 10),Z5139,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2138,(R (R (R Z6317 u37 37) u77 77) u101 101),Z2138,Z2138⟩,(R Z2942 u89 89)⟩,⟨⟨Z354,Z3876,Z354,Z354⟩,⟨(R u96 Z1561 96),Z5372,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2260 48),Z6668,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3108⟩,⟨⟨(R u74 Z605 74),Z4291,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1759 u114 114),Z5715,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2432 112),(R (R (R Z7462 u37 37) u77 77) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1005,Z4731,Z1005,Z1005⟩,⟨(R Z1973 u101 101),Z5871,(R Z1973 u101 101),(R Z1973 u101 101)⟩,(R (R Z2756 u50 50) u53 53),Z3496⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3764,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1420 32),Z5178,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2171 74),(R Z6390 u82 82),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z2991⟩,⟨⟨Z405,Z4015,Z405,Z405⟩,⟨(R u96 Z1604 96),Z5484,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2311,(R (R Z6856 u37 37) u101 101),Z2311,Z2311⟩,Z3155⟩,⟨⟨Z671,Z4511,Z671,Z671⟩,⟨Z1818,Z5751,Z1818,Z1818⟩,⟨(R u112 Z2472 112),(R (R (R Z7523 u37 37) u82 82) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3337⟩,⟨⟨(R u21 Z1100 21),Z4888,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2021,Z5996,Z2021,Z2021⟩,(R Z2785 u114 114),Z3559⟩⟩,⟨⟨⟨Z283,Z3821,Z283,Z283⟩,⟨Z1466,Z5236,Z1466,Z1466⟩,⟨Z2208,Z6542,Z2208,Z2208⟩,Z3029⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4147,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1643 96),Z5558,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z7120 u37 37) u89 89) u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3190⟩,⟨⟨Z741,Z4587,Z741,Z741⟩,⟨Z1848,Z5801,Z1848,Z1848⟩,⟨(R u113 Z2515 113),(R (R (R Z7707 u37 37) u89 89) u101 101),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3393⟩,⟨⟨(R u83 Z1180 83),Z5056,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u48 Z2045 48),Z6076,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2827,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1244 96),Z5091,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,Z6270,Z2110,Z2110⟩,Z2879⟩,⟨⟨Z330,Z3860,Z330,Z330⟩,⟨(R u32 Z1532 32),Z5297,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2238,(R (R Z6612 u37 37) u101 101),Z2238,Z2238⟩,Z3068⟩,⟨⟨(R Z560 u67 67),Z4232,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5662,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2404 48),(R (R (R Z7400 u77 77) u82 82) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3258⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4692,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1947 u37 37),Z5857,(R Z1947 u37 37),(R Z1947 u37 37)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7775 u37 37) u101 101),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3454⟩⟩,⟨⟨⟨Z184,Z3733,Z184,Z184⟩,⟨Z1360,Z5143,Z1360,Z1360⟩,⟨Z2150,(R Z6324 u77 77),Z2150,Z2150⟩,Z2962⟩,⟨⟨Z360,Z3880,Z360,Z360⟩,⟨(R u32 Z1575 32),Z5410,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2274 112),Z6684,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨Z621,Z4307,Z621,Z621⟩,⟨Z1765,Z5727,Z1765,Z1765⟩,⟨(R u112 Z2436 112),(R (R (R Z7466 u37 37) u77 77) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3320⟩,⟨⟨(R u83 Z1022 83),Z4763,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1977,Z5883,Z1977,Z1977⟩,Z2763,Z3519⟩⟩,⟨⟨⟨Z259,Z3771,Z259,Z259⟩,⟨(R u32 Z1431 32),Z5185,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,(R (R (R Z6503 u37 37) u89 89) u101 101),Z2179,Z2179⟩,(R Z2997 u114 114)⟩,⟨⟨(R u74 Z486 74),Z4031,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u96 Z1608 96),Z5502,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2319 u37 37),(R (R Z6862 u37 37) u101 101),(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3163⟩,⟨⟨Z695,Z4536,Z695,Z695⟩,⟨Z1822,Z5767,Z1822,Z1822⟩,⟨(R u112 Z2476 112),(R (R (R Z7541 u37 37) u82 82) u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3352⟩,⟨⟨Z1114,Z4904,Z1114,Z1114⟩,⟨(R Z2025 u101 101),Z6008,(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z2796,Z3566⟩⟩,⟨⟨⟨Z293,Z3827,Z293,Z293⟩,⟨Z1482,Z5253,Z1482,Z1482⟩,⟨Z2218,Z6560,Z2218,Z2218⟩,Z3037⟩,⟨⟨Z518,Z4160,Z518,Z518⟩,⟨(R u96 Z1647 96),Z5581,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2361 48),(R (R Z7146 u37 37) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3206⟩,⟨⟨Z747,Z4611,Z747,Z747⟩,⟨Z1854,Z5813,Z1854,Z1854⟩,⟨Z2628,(R (R (R Z7711 u37 37) u89 89) u101 101),Z2628,Z2628⟩,Z3399⟩,⟨⟨(R Z1198 u85 85),Z5060,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2058 112),(R Z6116 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z2835 u115 115),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3699,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5104,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2125,Z6278,Z2125,Z2125⟩,Z2891⟩,⟨⟨Z341,Z3864,Z341,Z341⟩,⟨(R u96 Z1546 96),Z5305,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2243 48),(R (R Z6628 u37 37) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3078⟩,⟨⟨Z565,Z4243,Z565,Z565⟩,⟨Z1723,Z5692,Z1723,Z1723⟩,⟨(R u48 Z2408 48),(R (R Z7434 u77 77) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3264⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4711,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1963,Z5863,Z1963,Z1963⟩,⟨(R u113 Z2718 113),(R (R Z7800 u37 37) u101 101),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3462⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3741,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1385 u19 19),Z5147,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R Z2162 u10 10),(R Z6344 u77 77),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z378,Z3884,Z378,Z378⟩,⟨(R u32 Z1580 32),Z5417,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2285 112),Z6708,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3133⟩,⟨⟨Z628,Z4411,Z628,Z628⟩,⟨(R (R Z1788 u3 3) u51 51),Z5738,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2458 48),(R Z7472 u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3324⟩,⟨⟨(R Z1041 u82 82),Z4812,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1997,Z5934,Z1997,Z1997⟩,Z2770,Z3525⟩⟩,⟨⟨⟨Z267,Z3794,Z267,Z267⟩,⟨(R u96 Z1445 96),Z5192,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2183,(R Z6524 u89 89),Z2183,Z2183⟩,Z3006⟩,⟨⟨(R u74 Z492 74),Z4044,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u32 Z1631 32),Z5508,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R Z7001 u37 37) u101 101),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3175⟩,⟨⟨(R Z721 u77 77),Z4548,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1828,Z5781,Z1828,Z1828⟩,⟨(R u112 Z2480 112),(R (R (R Z7545 u37 37) u82 82) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3359⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4932,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z2029 u101 101),Z6020,(R Z2029 u101 101),(R Z2029 u101 101)⟩,(R (R Z2809 u51 51) u53 53),Z3614⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3831,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u21 Z1486 21),Z5260,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2226,(R (R Z6572 u37 37) u101 101),Z2226,Z2226⟩,(R Z3046 u115 115)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4172,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1651 96),Z5597,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z7312 u37 37) u82 82) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3211⟩,⟨⟨(R Z772 u77 77),Z4620,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1859,Z5831,Z1859,Z1859⟩,⟨Z2648,(R (R Z7742 u37 37) u101 101),Z2648,Z2648⟩,Z3427⟩,⟨⟨(R u32 Z1212 32),Z5064,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2067 112),Z6148,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2840,Z3651⟩⟩⟩,⟨⟨⟨⟨Z141,Z3706,Z141,Z141⟩,⟨Z1312,Z5127,Z1312,Z1312⟩,⟨Z2133,Z6290,Z2133,Z2133⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z349 u67 67),Z3872,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1557 96),Z5312,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2253 48),Z6648,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3101⟩,⟨⟨Z590,Z4259,Z590,Z590⟩,⟨(R Z1735 u50 50),Z5704,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u112 Z2428 112),(R Z7452 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4720,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1969,Z5867,Z1969,Z1969⟩,⟨Z2749,(R (R Z7805 u37 37) u101 101),Z2749,Z2749⟩,Z3489⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3760,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u83 Z1404 83),Z5164,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2167,(R (R (R Z6372 u37 37) u82 82) u101 101),Z2167,Z2167⟩,Z2982⟩,⟨⟨Z400,Z3983,Z400,Z400⟩,⟨(R u96 Z1600 96),Z5453,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2302,(R (R (R Z6798 u37 37) u82 82) u101 101),Z2302,Z2302⟩,Z3151⟩,⟨⟨Z638,Z4463,Z638,Z638⟩,⟨(R Z1812 u115 115),Z5746,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2466 48),(R Z7487 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3328⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4863,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z2002,Z5956,Z2002,Z2002⟩,Z2780,Z3543⟩⟩,⟨⟨⟨Z276,Z3800,Z276,Z276⟩,⟨(R u96 Z1452 96),Z5217,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2201,(R (R Z6537 u37 37) u101 101),Z2201,Z2201⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R u74 Z501 74),Z4123,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1638 32),Z5541,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R Z7013 u37 37) u101 101),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3181⟩,⟨⟨Z737,Z4575,Z737,Z737⟩,⟨Z1844,Z5786,Z1844,Z1844⟩,⟨(R u112 Z2484 112),(R (R (R Z7697 u37 37) u89 89) u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3382⟩,⟨⟨(R Z1147 u82 82),Z5028,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u48 Z2038 48),Z6040,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2817,Z3618⟩⟩,⟨⟨⟨Z309,Z3850,Z309,Z309⟩,⟨(R (R Z1516 u77 77) u85 85),Z5264,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2230,Z6592,Z2230,Z2230⟩,(R Z3051 u115 115)⟩,⟨⟨Z541,Z4207,Z541,Z541⟩,⟨(R u96 Z1655 96),Z5637,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2385 112),(R (R Z7354 u37 37) u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3233⟩,⟨⟨Z777,Z4647,Z777,Z777⟩,⟨Z1866,Z5837,Z1866,Z1866⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7746 u37 37) u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3433⟩,⟨⟨(R u32 Z1219 32),Z5068,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),Z6158,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2862,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3677,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R u96 Z1236 96),Z5077,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6240 u82 82),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z2869⟩,⟨⟨(R Z323 u3 3),Z3857,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1522 32),Z5280,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2235,(R (R Z6606 u37 37) u101 101),Z2235,Z2235⟩,Z3060⟩,⟨⟨Z550,Z4220,Z550,Z550⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5652,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2401,(R (R Z7374 u37 37) u101 101),Z2401,Z2401⟩,Z3249⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4668,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1943,Z5850,Z1943,Z1943⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7772 u37 37) u101 101),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3447⟩⟩,⟨⟨⟨Z161,Z3716,Z161,Z161⟩,⟨(R u74 Z1349 74),Z5140,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2141,(R (R (R Z6318 u37 37) u77 77) u101 101),Z2141,Z2141⟩,Z2946⟩,⟨⟨Z356,Z3877,Z356,Z356⟩,⟨Z1572,Z5381,Z1572,Z1572⟩,⟨(R u48 Z2261 48),Z6670,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3109⟩,⟨⟨(R u74 Z606 74),Z4295,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5716,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2433 112),(R (R (R Z7463 u37 37) u77 77) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3317⟩,⟨⟨(R Z1014 u19 19),Z4732,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R Z1974 u101 101),Z5872,(R Z1974 u101 101),(R Z1974 u101 101)⟩,(R (R Z2757 u50 50) u53 53),Z3510⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3765,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1425 32),Z5182,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2172 74),(R Z6392 u82 82),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R Z2993 u114 114)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4019,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1605 96),Z5487,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2314,(R (R Z6858 u37 37) u101 101),Z2314,Z2314⟩,Z3156⟩,⟨⟨Z679,Z4512,Z679,Z679⟩,⟨Z1819,Z5752,Z1819,Z1819⟩,⟨(R u112 Z2473 112),(R (R (R Z7531 u37 37) u82 82) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3339⟩,⟨⟨(R u21 Z1101 21),Z4900,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2022,(R (R Z5998 u37 37) u101 101),Z2022,Z2022⟩,(R Z2786 u114 114),Z3560⟩⟩,⟨⟨⟨Z287,Z3823,Z287,Z287⟩,⟨(R u21 Z1474 21),Z5242,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2209,Z6544,Z2209,Z2209⟩,Z3031⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4148,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1644 96),Z5563,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2352 48),(R (R Z7129 u37 37) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3201⟩,⟨⟨Z742,Z4588,Z742,Z742⟩,⟨Z1850,Z5807,Z1850,Z1850⟩,⟨(R u113 Z2516 113),(R (R (R Z7708 u37 37) u89 89) u101 101),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3394⟩,⟨⟨(R u83 Z1191 83),Z5057,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u48 Z2047 48),Z6084,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2828,Z3639⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3686,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R u96 Z1245 96),Z5097,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2112,Z6272,Z2112,Z2112⟩,Z2887⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨(R u32 Z1533 32),Z5298,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2239,(R (R Z6616 u37 37) u101 101),Z2239,Z2239⟩,Z3074⟩,⟨⟨(R Z562 u67 67),Z4235,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5671,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2405 48),(R (R Z7402 u77 77) u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3260⟩,⟨⟨Z900,Z4699,Z900,Z900⟩,⟨(R Z1948 u37 37),Z5859,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R Z2679 u115 115),(R (R Z7797 u37 37) u101 101),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3455⟩⟩,⟨⟨⟨Z185,Z3735,Z185,Z185⟩,⟨Z1372,Z5144,Z1372,Z1372⟩,⟨Z2157,(R Z6328 u77 77),Z2157,Z2157⟩,Z2965⟩,⟨⟨Z366,Z3881,Z366,Z366⟩,⟨(R u32 Z1576 32),Z5411,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2275 112),Z6686,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z622,Z4359,Z622,Z622⟩,⟨Z1770,Z5728,Z1770,Z1770⟩,⟨(R u112 Z2437 112),(R (R (R Z7467 u37 37) u77 77) u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3321⟩,⟨⟨(R u83 Z1023 83),Z4767,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1994,(R (R Z5922 u37 37) u101 101),Z1994,Z1994⟩,Z2764,Z3521⟩⟩,⟨⟨⟨Z261,Z3773,Z261,Z261⟩,⟨(R u32 Z1432 32),Z5186,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2180 74),(R (R (R Z6504 u37 37) u89 89) u101 101),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R Z2998 u114 114)⟩,⟨⟨(R u74 Z488 74),Z4035,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 Z1627 32),Z5505,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2327,(R (R (R Z6938 u37 37) u77 77) u101 101),Z2327,Z2327⟩,Z3165⟩,⟨⟨(R Z697 u10 10),Z4539,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1824,Z5773,Z1824,Z1824⟩,⟨(R u112 Z2477 112),(R (R (R Z7542 u37 37) u82 82) u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3353⟩,⟨⟨Z1137,Z4910,Z1137,Z1137⟩,⟨(R Z2026 u101 101),Z6012,(R Z2026 u101 101),(R Z2026 u101 101)⟩,Z2797,Z3572⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3828,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u21 Z1483 21),Z5257,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2219,Z6566,Z2219,Z2219⟩,Z3038⟩,⟨⟨Z519,Z4164,Z519,Z519⟩,⟨(R u96 Z1648 96),Z5583,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2362 48),(R (R Z7293 u77 77) u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3207⟩,⟨⟨Z748,Z4615,Z748,Z748⟩,⟨Z1856,Z5814,Z1856,Z1856⟩,⟨Z2645,(R Z7717 u89 89),Z2645,Z2645⟩,Z3422⟩,⟨⟨Z1201,Z5061,Z1201,Z1201⟩,⟨(R u112 Z2061 112),Z6132,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z2836 u115 115),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3701,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5110,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2128,Z6282,Z2128,Z2128⟩,Z2892⟩,⟨⟨Z342,Z3866,Z342,Z342⟩,⟨(R u96 Z1547 96),Z5306,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2247 48),Z6632,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3080⟩,⟨⟨Z574,Z4247,Z574,Z574⟩,⟨Z1727,Z5697,Z1727,Z1727⟩,⟨(R u48 Z2409 48),(R (R Z7435 u77 77) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4715,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1966,Z5864,Z1966,Z1966⟩,⟨(R (R Z2731 u85 85) u101 101),(R (R Z7801 u37 37) u101 101),(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3756,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u83 Z1394 83),Z5152,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2164,(R Z6348 u77 77),Z2164,Z2164⟩,Z2973⟩,⟨⟨Z379,Z3885,Z379,Z379⟩,⟨(R u32 Z1581 32),Z5423,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2286 112),Z6710,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3139⟩,⟨⟨Z632,Z4415,Z632,Z632⟩,⟨(R (R Z1789 u3 3) u51 51),Z5743,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2461 48),(R Z7473 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3325⟩,⟨⟨(R u21 Z1044 21),Z4837,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1998 u37 37),Z5942,(R Z1998 u37 37),(R Z1998 u37 37)⟩,Z2774,Z3536⟩⟩,⟨⟨⟨Z269,Z3795,Z269,Z269⟩,⟨(R u96 Z1446 96),Z5197,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,(R Z6528 u89 89),Z2189,Z2189⟩,Z3009⟩,⟨⟨(R u74 Z495 74),Z4047,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u32 Z1632 32),Z5534,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2344 u77 77),(R (R Z7009 u37 37) u101 101),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3176⟩,⟨⟨Z724,Z4551,Z724,Z724⟩,⟨Z1834,Z5782,Z1834,Z1834⟩,⟨(R u112 Z2481 112),(R Z7550 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3373⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5001,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2030,Z6022,Z2030,Z2030⟩,(R (R Z2810 u51 51) u53 53),Z3615⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3832,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5261,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2227,Z6580,Z2227,Z2227⟩,(R Z3047 u115 115)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4175,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1652 96),Z5603,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2376 112),(R Z7313 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3222⟩,⟨⟨(R Z773 u77 77),Z4628,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1860,Z5832,Z1860,Z1860⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7743 u37 37) u101 101),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3428⟩,⟨⟨(R u32 Z1215 32),Z5065,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2070 112),Z6150,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2841,Z3653⟩⟩⟩,⟨⟨⟨⟨Z152,Z3707,Z152,Z152⟩,⟨Z1316,Z5133,Z1316,Z1316⟩,⟨Z2134,(R (R Z6296 u77 77) u82 82),Z2134,Z2134⟩,(R u113 Z2930 113)⟩,⟨⟨(R Z351 u67 67),Z3873,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1558 96),Z5362,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2254 48),Z6650,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3103⟩,⟨⟨(R Z591 u10 10),Z4275,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R Z1736 u50 50),Z5706,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u112 Z2429 112),(R (R (R Z7453 u37 37) u77 77) u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z4723,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1970,Z5868,Z1970,Z1970⟩,⟨Z2750,(R (R Z7807 u37 37) u101 101),Z2750,Z2750⟩,Z3491⟩⟩,⟨⟨⟨Z194,Z3761,Z194,Z194⟩,⟨(R u83 Z1406 83),Z5167,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2168,(R Z6376 u82 82),Z2168,Z2168⟩,Z2984⟩,⟨⟨Z401,Z3987,Z401,Z401⟩,⟨(R u96 Z1601 96),Z5459,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2305,(R (R (R Z6831 u37 37) u89 89) u101 101),Z2305,Z2305⟩,Z3152⟩,⟨⟨(R Z640 u9 9),Z4471,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5748,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2467 48),(R (R Z7513 u82 82) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3331⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4867,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z2009,Z5966,Z2009,Z2009⟩,(R Z2781 u114 114),Z3553⟩⟩,⟨⟨⟨Z277,Z3810,Z277,Z277⟩,⟨(R u96 Z1456 96),Z5221,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2203,(R (R Z6538 u37 37) u101 101),Z2203,Z2203⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R u74 Z504 74),Z4124,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1639 32),Z5543,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2348,Z7021,Z2348,Z2348⟩,Z3182⟩,⟨⟨Z738,Z4579,Z738,Z738⟩,⟨Z1845,Z5787,Z1845,Z1845⟩,⟨(R u112 Z2485 112),(R Z7704 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3385⟩,⟨⟨Z1148,Z5041,Z1148,Z1148⟩,⟨(R u48 Z2039 48),(R Z6046 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2821,Z3619⟩⟩,⟨⟨⟨Z310,Z3852,Z310,Z310⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5265,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2231,(R (R Z6601 u37 37) u101 101),Z2231,Z2231⟩,Z3052⟩,⟨⟨Z542,Z4211,Z542,Z542⟩,⟨(R u96 Z1656 96),Z5642,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2386 112),(R (R Z7362 u37 37) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3234⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4652,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1869,Z5842,Z1869,Z1869⟩,⟨Z2671,(R (R Z7747 u37 37) u101 101),Z2671,Z2671⟩,Z3434⟩,⟨⟨(R u32 Z1221 32),Z5069,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),Z6160,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2864,Z3671⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31010 ok31010)
