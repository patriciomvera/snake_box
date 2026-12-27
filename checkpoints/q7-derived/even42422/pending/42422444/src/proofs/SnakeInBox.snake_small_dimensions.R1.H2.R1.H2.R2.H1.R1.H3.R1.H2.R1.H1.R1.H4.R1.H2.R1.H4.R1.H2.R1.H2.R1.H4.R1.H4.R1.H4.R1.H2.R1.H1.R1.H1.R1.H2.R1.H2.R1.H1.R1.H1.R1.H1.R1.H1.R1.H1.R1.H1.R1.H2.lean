import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31230 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473791) (lf 1126008766681628708) (lf 90117)) (node (lf 61026049777679) (lf 981897979403911246) (lf 61026049777679) (lf 61026049777679)) (node (lf 1522266157712302146) (lf 837764093523214380) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 2039929) (lf 76968364376076) (lf 2039929) (lf 2039929))) (node (node (lf 9961593105863934074890) (lf 711654507528044572) (lf 15570108466) (lf 9961593105863934074890)) (node (lf 3825655861) (lf 954842291477479440) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 954863185017077814) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138711704186097745982) (lf 882783596853886990) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 100615985488019) (lf 878304193193394216) (lf 135255903092846) (lf 100615985488019)) (node (lf 4228309023) (lf 6862945485923151052828) (lf 4228309023) (lf 4228309023)) (node (lf 8523604059) (lf 294945) (lf 8523604059) (lf 8523604059)) (node (lf 3162407) (lf 82466727837718) (lf 3162407) (lf 3162407))) (node (node (lf 1319065) (lf 963869287243235380) (lf 1319065) (lf 1319065)) (node (lf 57730333745223) (lf 8043618172535514284062) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906480301) (lf 9224047651573859532808) (lf 15906480301) (lf 15906480301)) (node (lf 3227987) (lf 137447141064730) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1122313) (lf 756694357259911184) (lf 108856349179942) (lf 1122313)) (node (lf 3288670225) (lf 1117010366271782998) (lf 3288670225) (lf 3288670225)) (node (lf 12544308436063486623812) (lf 8043708252224643252268) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1121531563521933528) (lf 1062926485121548300) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1187857) (lf 954852741669879836) (lf 9224263857341322543172) (lf 1187857)) (node (lf 16711622837) (lf 6641539518842936737816) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 9298140900131284402234) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 891790796242960398) (lf 3350935) (lf 3350935))) (node (node (lf 12416393353) (lf 810742501865848876) (lf 12416393353) (lf 12416393353)) (node (lf 499769) (lf 837755297430192156) (lf 499769) (lf 499769)) (node (lf 778329) (lf 137447141163041) (lf 778329) (lf 778329)) (node (lf 3309867) (lf 1125982378402398230) (lf 3309867) (lf 3309867))) (node (node (lf 26940786663461) (lf 981884785264377910) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 774711503340535848) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040730801) (lf 891787497707978760) (lf 16040730801) (lf 16040730801)) (node (lf 3473761) (lf 1107994367903711258) (lf 3473761) (lf 3473761)))) (node (node (node (lf 122891) (lf 963877532305375248) (lf 1126008766681628710) (lf 122891)) (node (lf 1482805) (lf 5829855753602429288464) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 918829989951537198) (lf 16443416773) (lf 16443416773)) (node (lf 139105067032763) (lf 9224263826554996965388) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7674638256168252850312) (lf 810737553727979550) (lf 9224444001326417690692) (lf 7674638256168252850312)) (node (lf 12752224443) (lf 7527082313574408159256) (lf 12752224443) (lf 12752224443)) (node (lf 138003542139091) (lf 10805673996) (lf 138003542139091) (lf 138003542139091)) (node (lf 3211543) (lf 130851414065166) (lf 3211543) (lf 3211543))) (node (node (lf 51129237069837) (lf 1116987276527599660) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515681) (lf 9150566931048665137180) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 630578717038575624) (lf 1810649) (lf 1810649)) (node (lf 3522871) (lf 130851950936086) (lf 3522871) (lf 3522871))) (node (node (lf 127555161366664) (lf 102265521160250) (lf 127555161366664) (lf 127555161366664)) (node (lf 12322848423588720590862) (lf 954855485617012776) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 2007157) (lf 9076680864566774104072) (lf 2007157) (lf 2007157)) (node (lf 3482023) (lf 1126034055449444378) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112711552966797) (lf 810737553325326360) (lf 891820483057057842) (lf 112711552966797)) (node (lf 34638307680279) (lf 6346391609265000529936) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804250415315) (lf 8043708256622689763380) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245805) (lf 9224470992137856385036) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 116560313417874) (lf 963877533244899358) (lf 9224480031222948347974) (lf 116560313417874)) (node (lf 12685107381) (lf 6198817663272125448220) (lf 12685107381) (lf 12685107381)) (node (lf 6241755165) (lf 82465788272662) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 1062931982679490582) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614550765582) (lf 963877534318641198) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 13691822274) (lf 7527055295275178770462) (lf 13691822274) (lf 13691822274)) (node (lf 66527500509225) (lf 8559928836122088685576) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211591) (lf 108856349065242) (lf 3211591) (lf 3211591))) (node (node (lf 7315234829) (lf 13087260744) (lf 7315234829) (lf 7315234829)) (node (lf 1712209) (lf 981877086199955496) (lf 1712209) (lf 1712209)) (node (lf 1117027414004367540) (lf 639588116256112652) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 3187075) (lf 134148203626532) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 95668450910254) (lf 15972810788) (lf 1204363)) (node (lf 104465417232526) (lf 963886879429279828) (lf 104465417232526) (lf 104465417232526)) (node (lf 133605361377491) (lf 7896044227642150830124) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445145505848) (lf 9395535884) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 113809185431691) (lf 783715955829489692) (lf 16509747250) (lf 113809185431691)) (node (lf 3825639465) (lf 8043708236831480463376) (lf 3825639465) (lf 3825639465)) (node (lf 9076798001593970114710) (lf 963872580610621498) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056889) (lf 1062927584633061390) (lf 1056889) (lf 1056889))) (node (node (lf 963870386017198226) (lf 918841537642201128) (lf 9003083080138081812562) (lf 963870386017198226)) (node (lf 8523341855) (lf 6862963500321660567580) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 135247849357345) (lf 6376054815) (lf 6376054815)) (node (lf 3309863) (lf 945838390623125526) (lf 3309863) (lf 3309863))) (node (node (lf 29139809902597) (lf 1135006073083625524) (lf 29139809902597) (lf 29139809902597)) (node (lf 99135164195684672269221896) (lf 963857187447832606) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 69826438094895) (lf 1044909887320178696) (lf 69826438094895) (lf 69826438094895)) (node (lf 3375445) (lf 129749620244506) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40134926016521) (lf 819744752043212816) (lf 129749620244518) (lf 40134926016521)) (node (lf 1450159) (lf 117660831432790) (lf 1450159) (lf 1450159)) (node (lf 121510330785989) (lf 8043744281021662281772) (lf 121510330785989) (lf 121510330785989)) (node (lf 1121530463204868280) (lf 107761535320076) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 82209907429036952849072140) (lf 981870486714081308) (lf 130855037943876) (lf 82209907429036952849072140)) (node (lf 9150418326558640242840) (lf 8043492068447412797464) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368537) (lf 9298113888429124780108) (lf 14564368537) (lf 14564368537)) (node (lf 3514795) (lf 1107963581577969678) (lf 3514795) (lf 3514795))) (node (node (lf 50029859676187) (lf 94568939323436) (lf 50029859676187) (lf 50029859676187)) (node (lf 466977) (lf 9150422815860589019164) (lf 466977) (lf 466977)) (node (lf 761937) (lf 13154656324) (lf 761937) (lf 761937)) (node (lf 3522863) (lf 9076680872263355498518) (lf 3522863) (lf 3522863))) (node (node (lf 26940786663433) (lf 100066497904694) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 783718702595293224) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638077617) (lf 1107960283042988040) (lf 15638077617) (lf 15638077617)) (node (lf 3162467) (lf 15972810778) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1155085) (lf 89619862372368) (lf 15972810790) (lf 1155085)) (node (lf 64325524299827) (lf 7600743184681767469072) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106587159) (lf 819754096684089396) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135045111048782010) (lf 134149814779916) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 14161207443) (lf 837759151492251678) (lf 129755660517446) (lf 14161207443)) (node (lf 16778772667) (lf 7822239225953552613400) (lf 16778772667) (lf 16778772667)) (node (lf 137453853442267) (lf 675618011645919246) (lf 137453853442267) (lf 137453853442267)) (node (lf 3326231) (lf 9076743918260092289038) (lf 3326231) (lf 3326231))) (node (node (lf 12684861581) (lf 810743601377476654) (lf 12684861581) (lf 12684861581)) (node (lf 565315) (lf 6641584558137745408030) (lf 565315) (lf 565315)) (node (lf 1777825) (lf 76974940848136) (lf 1777825) (lf 1777825)) (node (lf 3408193) (lf 8560235088593331830806) (lf 3408193) (lf 3408193))) (node (node (lf 3959791627) (lf 113262784528456) (lf 3959791627) (lf 3959791627)) (node (lf 114912858267791) (lf 92367433039912) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727329169461) (lf 129751499767816) (lf 68727329169461) (lf 68727329169461)) (node (lf 3162487) (lf 108856349081636) (lf 3162487) (lf 3162487)))) (node (node (node (lf 918828892453707914) (lf 89620398800920) (lf 1062957271447273522) (lf 918828892453707914)) (node (lf 65424633159703) (lf 711647910793822224) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 981883683269722164) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067180221) (lf 82472901722126) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 47830836387863) (lf 1116979577060089886) (lf 134154512400466) (lf 47830836387863)) (node (lf 12685058221) (lf 6715326497336932417564) (lf 12685058221) (lf 12685058221)) (node (lf 16980353243) (lf 1107967979624341526) (lf 16980353243) (lf 16980353243)) (node (lf 3359007) (lf 1125982378402201622) (lf 3359007) (lf 3359007))) (node (node (lf 855771900802154638) (lf 95668451393582) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 47834058006599) (lf 810734799177547806) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960235) (lf 675614712641273864) (lf 16040960235) (lf 16040960235)) (node (lf 3424585) (lf 130849265975322) (lf 3424585) (lf 3424585))) (node (node (lf 103365905588364) (lf 963882481382768716) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436448841) (lf 6862999537914772619308) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511223) (lf 9076437672385918910476) (lf 69827109511223) (lf 69827109511223)) (node (lf 3342715) (lf 13153894436) (lf 3342715) (lf 3342715))))) (node (node (node (node (lf 1597587) (lf 117658683621443) (lf 1071972167417741348) (lf 1597587)) (node (lf 1071961176731410574) (lf 1117009266760155220) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8929206032956583854226) (lf 963864884029227052) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775554745) (lf 1125976880844144652) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 96217938911371) (lf 837755297094647836) (lf 1126015363751493682) (lf 96217938911371)) (node (lf 8120639529) (lf 6862891440528599253016) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 7896125300132025040954) (lf 8120901719) (lf 8120901719)) (node (lf 3219847) (lf 882783596853903374) (lf 3219847) (lf 3219847))) (node (node (lf 48929945346057) (lf 963862690173468712) (lf 9224480053213180903534) (lf 48929945346057)) (node (lf 12819292335) (lf 774704906270769180) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 1056806) (lf 14967070935) (lf 14967070935)) (node (lf 3424553) (lf 1107967979624382486) (lf 3424553) (lf 3424553))) (node (node (lf 1315079681179164676) (lf 100066497462326) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 59928820162629) (lf 8043744273325080887326) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 891787497707962376) (lf 16040943791) (lf 16040943791)) (node (lf 3424599) (lf 13153894426) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10201727113) (lf 107212047974416) (lf 1071964470836232230) (lf 10201727113)) (node (lf 11879653521) (lf 119857707204698) (lf 11879653521) (lf 11879653521)) (node (lf 14295916741) (lf 8043591159733843034158) (lf 14295916741) (lf 14295916741)) (node (lf 68727731871803) (lf 9002893890470824935436) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 97316511015053) (lf 89620667678748) (lf 8560235113882099269700) (lf 97316511015053)) (node (lf 4228341811) (lf 6715389545532692463640) (lf 4228341811) (lf 4228341811)) (node (lf 51133398278171) (lf 1071945231127920648) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293455) (lf 9076680867865308987406) (lf 3293455) (lf 3293455))) (node (node (lf 50029859659787) (lf 927836092177694764) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564861) (lf 7600977378459460927516) (lf 1564861) (lf 1564861)) (node (lf 729121) (lf 1107993268392067105) (lf 729121) (lf 729121)) (node (lf 3277107) (lf 8560181045397803286550) (lf 3277107) (lf 3277107))) (node (node (lf 57727649128457) (lf 918836589504331834) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062963875027648652) (lf 810740300359565352) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 130857454665904) (lf 9127215112) (lf 130857454665904) (lf 130857454665904)) (node (lf 3309923) (lf 1071972167417741338) (lf 3309923) (lf 3309923)))) (node (node (node (lf 42333143932933) (lf 734173610880778264) (lf 1108000964973576230) (lf 42333143932933)) (node (lf 11363716799950966136868) (lf 6198808649475800924176) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 52232641470487) (lf 8043618184630142189620) (lf 52232641470487) (lf 52232641470487)) (node (lf 2072701) (lf 8707809035685718540300) (lf 2072701) (lf 2072701))) (node (node (lf 12147990675) (lf 107212987498526) (lf 137452242026566) (lf 12147990675)) (node (lf 4094124061) (lf 7896044216647034552344) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 78073982910478) (lf 6241869909) (lf 6241869909)) (node (lf 3473689) (lf 9076861011850404134926) (lf 3473689) (lf 3473689))) (node (node (lf 1302559) (lf 95668450951214) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 6641602572536254922782) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 5534662808028219293704) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 9076861016248450646038) (lf 3522881) (lf 3522881))) (node (node (lf 163830319906826) (lf 117660831105096) (lf 163830319906826) (lf 163830319906826)) (node (lf 131405532684431) (lf 8043699242826365239336) (lf 131405532684431) (lf 131405532684431)) (node (lf 1675407238955171892) (lf 9224317867551502254088) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3309943) (lf 134148203528228) (lf 3309943) (lf 3309943)))) (node (node (node (lf 25840603766799) (lf 954852741401444376) (lf 13288128562) (lf 25840603766799)) (node (lf 135802505322647) (lf 9297870661063897497616) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116164807) (lf 7896044233139708969014) (lf 135804116164807) (lf 135804116164807)) (node (lf 1139548161054572732) (lf 78067875921934) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1252047977422454807) (lf 89620801896478) (lf 130857453863016) (lf 1252047977422454807)) (node (lf 16980091053) (lf 7600770212876601507868) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 8657453082) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 10066624534) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627843072142) (lf 98966985834548) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117661570228418) (lf 819741998432305182) (lf 117661570228418) (lf 117661570228418)) (node (lf 68726792233005) (lf 7231799291609604079624) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391821) (lf 3355754522) (lf 3391821) (lf 3391821))) (node (node (lf 1433647) (lf 1117004868713644108) (lf 1433647) (lf 1433647)) (node (lf 1712335) (lf 8043591158634331406380) (lf 1712335) (lf 1712335)) (node (lf 1684415537855774774) (lf 76969169600524) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3441021) (lf 1071964470836232228) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 4630585349) (lf 878285499884830736) (lf 1108013059601661988) (lf 4630585349)) (node (lf 3288719401) (lf 116559172321364) (lf 3288719401) (lf 3288719401)) (node (lf 51132995625029) (lf 7822338316140471222316) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641238745) (lf 1107962482066243596) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 927828394321764490) (lf 918823944650850332) (lf 8560181070686570725444) (lf 927828394321764490)) (node (lf 12416639129) (lf 702645113209454616) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 954865384040333370) (lf 5973385241) (lf 5973385241)) (node (lf 3285391) (lf 1062927584633077774) (lf 3285391) (lf 3285391))) (node (node (lf 10268893321) (lf 1134999476013858856) (lf 10268893321) (lf 10268893321)) (node (lf 516153) (lf 7527082315773431414812) (lf 516153) (lf 516153)) (node (lf 14967038111) (lf 409633) (lf 14967038111) (lf 14967038111)) (node (lf 3162411) (lf 945838390623223830) (lf 3162411) (lf 3162411))) (node (node (lf 161631296618535) (lf 927841589735833654) (lf 161631296618535) (lf 161631296618535)) (node (lf 12249124504285802504260) (lf 6862963506918730334248) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040960209) (lf 1107960283042971656) (lf 16040960209) (lf 16040960209)) (node (lf 3318163) (lf 1107993268392067098) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 927831143100301328) (lf 945864778902454310) (lf 1138699)) (node (lf 1378133375436881971) (lf 136347898544195) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16443449557) (lf 8043618181331607306286) (lf 16443449557) (lf 16443449557)) (node (lf 1702429936633724986) (lf 8560181039900245147660) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 97316510998665) (lf 774708756708950046) (lf 8781713136357328388164) (lf 97316510998665)) (node (lf 8254873651) (lf 7822203197156533583896) (lf 8254873651) (lf 8254873651)) (node (lf 67626072694811) (lf 675616912134291468) (lf 67626072694811) (lf 67626072694811)) (node (lf 3457297) (lf 9224263827654508593166) (lf 3457297) (lf 3457297))) (node (node (lf 10404369013426501156891) (lf 963864889196724268) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548473) (lf 918820094346887196) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 1126015366369067090) (lf 1827037) (lf 1827037)) (node (lf 3424565) (lf 9224263832052555104278) (lf 3424565) (lf 3424565))) (node (node (lf 128104984289417) (lf 981886984287633466) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695823) (lf 837761894499958824) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 1107960283043086344) (lf 16443662547) (lf 16443662547)) (node (lf 3211631) (lf 1126029657402867738) (lf 3211631) (lf 3211631)))) (node (node (node (lf 95118293049483) (lf 774708756306296856) (lf 1108015258624950310) (lf 95118293049483)) (node (lf 1499191) (lf 7895909104260166680592) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 7600977391653600460852) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792889672658419772) (lf 8781713105571002810380) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14295670941) (lf 954852741804097566) (lf 9224416980828165046342) (lf 14295670941)) (node (lf 8389107765) (lf 963853888912949272) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 891790796242821134) (lf 6241820749) (lf 6241820749)) (node (lf 3277083) (lf 82465922433046) (lf 3277083) (lf 3277083))) (node (node (lf 52228882915343) (lf 927837191689322542) (lf 52228882915343) (lf 52228882915343)) (node (lf 42336097181701) (lf 7822194193255813709854) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990819) (lf 639585917232857096) (lf 1990819) (lf 1990819)) (node (lf 3260741) (lf 9076897045045469675542) (lf 3260741) (lf 3260741))) (node (node (lf 3288703013) (lf 138549404860488) (lf 3288703013) (lf 3288703013)) (node (lf 1071971074416623758) (lf 8043735271623384268840) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 136905641074869) (lf 9076842994153359736840) (lf 136905641074869) (lf 136905641074869)) (node (lf 3449251) (lf 409636) (lf 3449251) (lf 3449251)))) (node (node (node (lf 43432789794827) (lf 1134996726496591896) (lf 1071965570347876402) (lf 43432789794827)) (node (lf 135252279746710) (lf 7822203192758487072784) (lf 135252279746710) (lf 135252279746710)) (node (lf 122609976533143) (lf 963870381587365942) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827243728991) (lf 1071934784021938190) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 100615582834835) (lf 878300894658461736) (lf 134156257230956) (lf 100615582834835)) (node (lf 4228341807) (lf 9150296715071022415900) (lf 4228341807) (lf 4228341807)) (node (lf 9298154428528259072156) (lf 1056794) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3227941) (lf 1071939182068531222) (lf 3227941) (lf 3227941))) (node (node (lf 270361) (lf 927840490224205876) (lf 270361) (lf 270361)) (node (lf 44535120453701) (lf 7527109338470707314718) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639757) (lf 8559964864919107715080) (lf 139104127639757) (lf 139104127639757)) (node (lf 3440975) (lf 129749620146202) (lf 3440975) (lf 3440975))) (node (node (lf 3154436111) (lf 112158642372675) (lf 3154436111) (lf 3154436111)) (node (lf 1712273) (lf 7527091331768779194412) (lf 1712273) (lf 1712273)) (node (lf 136356019716310) (lf 945832893064888332) (lf 136356019716310) (lf 136356019716310)) (node (lf 3359103) (lf 1044943972181000228) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 14093533220) (lf 548869)) (node (lf 91277957943850287122137102) (lf 1135020366734786638) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1522266157846519874) (lf 7527109346167288709164) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 66528440393833) (lf 76969169682444) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9961593105864873598986) (lf 878288799225069596) (lf 15838576690) (lf 9961593105864873598986)) (node (lf 3825655849) (lf 981863889644355600) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571222) (lf 8043744286519220420662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457138711701987074490430) (lf 891790796242845710) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 118209782210711) (lf 92369916067880) (lf 137454926381166) (lf 118209782210711)) (node (lf 8523341879) (lf 7527028272577902870556) (lf 8523341879) (lf 8523341879)) (node (lf 6376087583) (lf 1318948) (lf 6376087583) (lf 6376087583)) (node (lf 3211559) (lf 882787994900414486) (lf 3211559) (lf 3211559))) (node (node (lf 1319057) (lf 981883685752750132) (lf 1319057) (lf 1319057)) (node (lf 57729259986953) (lf 9150422816960100646942) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127393965) (lf 74770146344968) (lf 139104127393965) (lf 139104127393965)) (node (lf 3277139) (lf 107756703334426) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13745036271621) (lf 774708755769425936) (lf 409638) (lf 13745036271621)) (node (lf 11879702701) (lf 1135024764781297750) (lf 11879702701) (lf 11879702701)) (node (lf 12544308438262509879364) (lf 7896161321232462676012) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1121531563521933496) (lf 1098955282677383180) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 9346855575561) (lf 954870333855924252) (lf 115461874925636) (lf 9346855575561)) (node (lf 12416524441) (lf 6862900447727854010392) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 981886981804605498) (lf 16711885015) (lf 16711885015)) (node (lf 3416479) (lf 9529868302) (lf 3416479) (lf 3416479))) (node (node (lf 14563877001) (lf 819749701120606252) (lf 14563877001) (lf 14563877001)) (node (lf 499761) (lf 7527109337371195686940) (lf 499761) (lf 499761)) (node (lf 778321) (lf 891820483057057825) (lf 778321) (lf 778321)) (node (lf 3326251) (lf 7305793441184017317910) (lf 3326251) (lf 3326251))) (node (node (lf 31338833174565) (lf 981891933365026870) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323533) (lf 7527055300772736909352) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906709713) (lf 1044909887320277000) (lf 15906709713) (lf 15906709713)) (node (lf 3490145) (lf 14093533210) (lf 3490145) (lf 3490145)))) (node (node (node (lf 221195) (lf 981874338628845584) (lf 14093533222) (lf 221195)) (node (lf 31339638579237) (lf 6346364587667236257808) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406084) (lf 6863008549512073887796) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 138004481663163) (lf 115458116829196) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 7674638256168252833928) (lf 810734798842003486) (lf 9224480030123436720196) (lf 7674638256168252833928)) (node (lf 137451705696443) (lf 7822230218754297856024) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003676356819) (lf 945832893064945676) (lf 138003676356819) (lf 138003676356819)) (node (lf 3227927) (lf 134149948997646) (lf 3227927) (lf 3227927))) (node (node (lf 10478164998020239958042) (lf 1135001675037114412) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1450145) (lf 9298140883638609985564) (lf 1450145) (lf 1450145)) (node (lf 1810641) (lf 630578717172793352) (lf 1810641) (lf 1810641)) (node (lf 3391803) (lf 134150485868566) (lf 3391803) (lf 3391803))) (node (node (lf 127555698237576) (lf 112161125400648) (lf 127555698237576) (lf 127555698237576)) (node (lf 12322920488879407095822) (lf 963862685005971496) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 68727597867093) (lf 8560181037701221892104) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178869) (lf 1126035154961088538) (lf 3178869) (lf 3178869)))) (node (node (node (lf 774704907479523466) (lf 819744752580083736) (lf 13153894450) (lf 774704907479523466)) (node (lf 30239992635415) (lf 6420178585559972954128) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 954862085505450036) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067245789) (lf 675618011981463566) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 116560313417880) (lf 981874339568369694) (lf 127557442535506) (lf 116560313417880)) (node (lf 12685107373) (lf 6346391615862070296604) (lf 12685107373) (lf 12685107373)) (node (lf 8389369885) (lf 882787994900373526) (lf 8389369885) (lf 8389369885)) (node (lf 3473693) (lf 1071939182068449302) (lf 3473693) (lf 3473693))) (node (node (lf 105014031999119) (lf 981891932828155950) (lf 105014031999119) (lf 105014031999119)) (node (lf 14228693186) (lf 7822203200455068467230) (lf 14228693186) (lf 14228693186)) (node (lf 1621361843598065704) (lf 8707502788712033533960) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3227975) (lf 294938) (lf 3227975) (lf 3227975))) (node (node (lf 59926403915789) (lf 927853684363739212) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465229) (lf 6862972516317008347180) (lf 5436465229) (lf 5436465229)) (node (lf 1135041812513849524) (lf 78074720927756) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 3219847) (lf 135247849472036) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335435) (lf 98966985793588) (lf 16375513124) (lf 1335435)) (node (lf 130854635831471) (lf 963886881576763476) (lf 130854635831471) (lf 130854635831471)) (node (lf 8929206034056162730178) (lf 8043618180232095678508) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 113643749955257345633878072) (lf 1062926485121433612) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 96217938927759) (lf 810737553593761820) (lf 16778215474) (lf 96217938927759)) (node (lf 3825639449) (lf 5829873772398985314328) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 981886979388538938) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 1071934784022020110) (lf 3162371) (lf 3162371))) (node (node (lf 963870386419859607) (lf 927833893154439208) (lf 9076870056433054236754) (lf 963870386419859607)) (node (lf 12819325111) (lf 7527046286976412385308) (lf 12819325111) (lf 12819325111)) (node (lf 8523604047) (lf 107756703236129) (lf 8523604047) (lf 8523604047)) (node (lf 3326247) (lf 1044917583901671446) (lf 3326247) (lf 3326247))) (node (node (lf 29140078338053) (lf 98966986276916) (lf 29140078338053) (lf 29140078338053)) (node (lf 99135754527527676485877768) (lf 981871586225750046) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 201218077605934) (lf 74769341120520) (lf 201218077605934) (lf 201218077605934)) (node (lf 3391829) (lf 134148203626522) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40134926082057) (lf 837759150552727568) (lf 130849266090022) (lf 40134926082057)) (node (lf 11879686313) (lf 1117012565295038554) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206611) (lf 963864886713696300) (lf 134705007206611) (lf 134705007206611)) (node (lf 2056315) (lf 8560172032700990390284) (lf 2056315) (lf 2056315))) (node (node (lf 82209907429036952849072136) (lf 981891931620196380) (lf 134153572876356) (lf 82209907429036952849072136)) (node (lf 1531963) (lf 6715371531134182948888) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 88520082333708) (lf 16711884953) (lf 16711884953)) (node (lf 3547567) (lf 7305793436785970806798) (lf 3547567) (lf 3547567))) (node (node (lf 50029725442059) (lf 107213927022636) (lf 50029725442059) (lf 50029725442059)) (node (lf 1056825) (lf 9297996768450533867548) (lf 1056825) (lf 1056825)) (node (lf 761889) (lf 13154394180) (lf 761889) (lf 761889)) (node (lf 3162419) (lf 9224254824853300346902) (lf 3162419) (lf 3162419))) (node (node (lf 31338833174537) (lf 100064014393398) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960629901) (lf 810740296735686696) (lf 130306960629901) (lf 130306960629901)) (node (lf 130857723298000) (lf 1125974681820905480) (lf 130857723298000) (lf 130857723298000)) (node (lf 3195235) (lf 16375513114) (lf 3195235) (lf 3195235)))) (node (node (node (lf 24740957921293) (lf 79173293465616) (lf 16375513126) (lf 24740957921293)) (node (lf 64324987412517) (lf 7822104113566684741648) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 837768491569725492) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135045110511911098) (lf 135249326424076) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 10537345171) (lf 837756396606275614) (lf 130855172161606) (lf 10537345171)) (node (lf 1548349) (lf 7896026202248525037592) (lf 1548349) (lf 1548349)) (node (lf 137453719216338) (lf 78067540377614) (lf 137453719216338) (lf 137453719216338)) (node (lf 3375385) (lf 8781695092272004923406) (lf 3375385) (lf 3375385))) (node (node (lf 14832345229) (lf 819750800632234030) (lf 14832345229) (lf 14832345229)) (node (lf 581699) (lf 6862945487022662680606) (lf 581699) (lf 581699)) (node (lf 1712289) (lf 8559919828922833928200) (lf 1712289) (lf 1712289)) (node (lf 3440961) (lf 8707809041183276679190) (lf 3440961) (lf 3440961))) (node (node (lf 3959808011) (lf 116559171977288) (lf 3959808011) (lf 3959808011)) (node (lf 131405666967695) (lf 7600977385056530694184) (lf 131405666967695) (lf 131405666967695)) (node (lf 1675407239156768852) (lf 130851011411976) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3211639) (lf 311332) (lf 3211639) (lf 3211639)))) (node (node (node (lf 918828892453732493) (lf 918823944382414872) (lf 1071964470836232242) (lf 918828892453732493)) (node (lf 93696104730989123407855654) (lf 7526983229984559317008) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976631495) (lf 837769591081353270) (lf 122609976631495) (lf 122609976631495)) (node (lf 139104664527069) (lf 8781325797102559870990) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 47832447000599) (lf 1134996726899245086) (lf 135254024044626) (lf 47832447000599)) (node (lf 12685058205) (lf 6862900449926877265948) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 1107967980363235350) (lf 14832853149) (lf 14832853149)) (node (lf 3408159) (lf 82465922514966) (lf 3408159) (lf 3408159))) (node (node (lf 999887088878010510) (lf 819754099167117364) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1468216364308684866) (lf 7896017198347805163550) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 16846266603) (lf 675614713312362504) (lf 16846266603) (lf 16846266603)) (node (lf 3457353) (lf 134148203511834) (lf 3457353) (lf 3457353))) (node (node (lf 129754989985965) (lf 963882483530252364) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436448785) (lf 810742495758942252) (lf 5436448785) (lf 5436448785)) (node (lf 66528440148023) (lf 7231799293808627335180) (lf 66528440148023) (lf 66528440148023)) (node (lf 3375485) (lf 945863679390810148) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 106663500726410) (lf 10939777091) (lf 1108000964973576228) (lf 106663500726410)) (node (lf 130854635823246) (lf 1117009263874179139) (lf 130854635823246) (lf 130854635823246)) (node (lf 8929206034056095482002) (lf 981879282807144492) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456473) (lf 891789696731234316) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 113810124955787) (lf 878304192388087836) (lf 1126029657402867762) (lf 113810124955787)) (node (lf 8120639513) (lf 7600761203478323494936) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 8043699252721969889338) (lf 5973401625) (lf 5973401625)) (node (lf 3227907) (lf 9529769998) (lf 3227907) (lf 3227907))) (node (node (lf 10330573028833030774806) (lf 981877088682983464) (lf 9224480056511715786868) (lf 10330573028833030774806)) (node (lf 12819292319) (lf 6862972507520915324956) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 130849265991713) (lf 14967070927) (lf 14967070927)) (node (lf 3457321) (lf 882787994900512790) (lf 3457321) (lf 3457321))) (node (node (lf 1315079681447600132) (lf 107214598111286) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 44535388872717) (lf 9150566932148176764958) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040714415) (lf 9127100424) (lf 16040714415) (lf 16040714415)) (node (lf 3359067) (lf 945863679390810138) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11275468937) (lf 918823943845543952) (lf 1098986069003108390) (lf 11275468937)) (node (lf 1450153) (lf 119859854688346) (lf 1450153) (lf 1450153)) (node (lf 16443416787) (lf 810743598894448686) (lf 16443416787) (lf 16443416787)) (node (lf 69827243499579) (lf 9076680866765797359628) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 114908697059469) (lf 756694358199435294) (lf 9076743947946906239044) (lf 114908697059469)) (node (lf 4228341787) (lf 7822194189957278826520) (lf 4228341787) (lf 4228341787)) (node (lf 67626206978075) (lf 1098966828892192776) (lf 67626206978075) (lf 67626206978075)) (node (lf 3375377) (lf 9224254820455253835790) (lf 3375377) (lf 3375377))) (node (node (lf 50031738740763) (lf 927848737165393964) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564857) (lf 7822338307344378200092) (lf 1564857) (lf 1564857)) (node (lf 1056849) (lf 1126008766681628705) (lf 1056849) (lf 1056849)) (node (lf 3309875) (lf 8707754997987748134934) (lf 3309875) (lf 3309875))) (node (node (lf 89464347826477860678582308) (lf 927843788759089210) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1062970472298815628) (lf 6863008542915004121128) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 129757943038128) (lf 945830694041829384) (lf 129757943038128) (lf 129757943038128)) (node (lf 3342691) (lf 1126015363751493658) (lf 3342691) (lf 3342691)))) (node (node (node (lf 42334217805837) (lf 878288798956634136) (lf 1126015363751493670) (lf 42334217805837)) (node (lf 16443187381) (lf 6346382602065745772560) (lf 16443187381) (lf 16443187381)) (node (lf 65426781003847) (lf 837768495193604148) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727732084845) (lf 8707908114877520871436) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12147990681) (lf 918823944785068062) (lf 8781596043866528170054) (lf 12147990681)) (node (lf 8389107771) (lf 8043618169236979400728) (lf 8389107771) (lf 8389107771)) (node (lf 6241869901) (lf 78073982926862) (lf 6241869901) (lf 6241869901)) (node (lf 3490073) (lf 9224434964440348983310) (lf 3490073) (lf 3490073))) (node (node (lf 17044242358287) (lf 107214061240366) (lf 17044242358287) (lf 17044242358287)) (node (lf 1728707) (lf 6862963501421172195358) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 639585915622244360) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 9003083047152732979222) (lf 3547567) (lf 3547567))) (node (node (lf 163831125213194) (lf 119857706909768) (lf 163831125213194) (lf 163831125213194)) (node (lf 131406606491791) (lf 918826691416653864) (lf 131406606491791) (lf 131406606491791)) (node (lf 139104933028083) (lf 8707908112678497615880) (lf 139104933028083) (lf 139104933028083)) (node (lf 3342711) (lf 135247849373732) (lf 3342711) (lf 3342711)))) (node (node (node (lf 43432789811215) (lf 963859940656201752) (lf 945864778902454322) (lf 43432789811215)) (node (lf 104465954168982) (lf 8043537100045640073232) (lf 104465954168982) (lf 104465954168982)) (node (lf 118211661586583) (lf 8043618185729653817398) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548160517701820) (lf 9529671694) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1252047979033067543) (lf 774711505823563816) (lf 134155988795496) (lf 1252047979033067543)) (node (lf 16980091037) (lf 7822131141761518780444) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 108856349040666) (lf 16980353229) (lf 16980353229)) (node (lf 3522847) (lf 945838390623109142) (lf 3522847) (lf 3522847))) (node (node (lf 1318945) (lf 107214463893556) (lf 1318945) (lf 1318945)) (node (lf 13826056386) (lf 7896026205547059920926) (lf 13826056386) (lf 13826056386)) (node (lf 16980484331) (lf 7305586267904576503816) (lf 16980484331) (lf 16980484331)) (node (lf 3440973) (lf 108856349081626) (lf 3440973) (lf 3440973))) (node (node (lf 3288719399) (lf 1135019267223158860) (lf 3288719399) (lf 3288719399)) (node (lf 14027448465) (lf 810742499382820908) (lf 14027448465) (lf 14027448465)) (node (lf 136905775538391) (lf 882782497342177292) (lf 136905775538391) (lf 136905775538391)) (node (lf 3473789) (lf 1126007667169984548) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 2483134469) (lf 734172510832263184) (lf 1126029657402867748) (lf 2483134469)) (node (lf 3288719377) (lf 116556688949315) (lf 3288719377) (lf 3288719377)) (node (lf 64327135158341) (lf 7896125292435443646508) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641238713) (lf 882782497342373900) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 927837190414786698) (lf 918841536836894748) (lf 8707755023276515573828) (lf 927837190414786698)) (node (lf 16711622839) (lf 6198817661073102192664) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 8043744288718243676218) (lf 8120901705) (lf 8120901705)) (node (lf 3293443) (lf 1071934784022036494) (lf 3293443) (lf 3293443))) (node (node (lf 12416393367) (lf 92369916510248) (lf 12416393367) (lf 12416393367)) (node (lf 516145) (lf 8043591149838238384156) (lf 516145) (lf 516145)) (node (lf 14966972575) (lf 1056818) (lf 14966972575) (lf 14966972575)) (node (lf 3195179) (lf 1062931982679687190) (lf 3195179) (lf 3195179))) (node (node (lf 161631833489447) (lf 954863187500105782) (lf 161631833489447) (lf 161631833489447)) (node (lf 12249124504285802504204) (lf 7527046293573482151976) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16040960177) (lf 1125974681820889096) (lf 16040960177) (lf 16040960177)) (node (lf 3375457) (lf 1126007667169984538) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1812045835) (lf 927820693310562320) (lf 1071965570347876390) (lf 1812045835)) (node (lf 168228903354419) (lf 138549404876924) (lf 168228903354419) (lf 168228903354419)) (node (lf 134705007206597) (lf 9297996778346138517550) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105067229403) (lf 8707754992490189996044) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 114908697043081) (lf 774706001822973982) (lf 9224434994127162933316) (lf 114908697043081)) (node (lf 67623924949019) (lf 6715425574329711493144) (lf 67623924949019) (lf 67623924949019)) (node (lf 12765696389844770185298) (lf 76968230133772) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3490065) (lf 115458251046926) (lf 3490065) (lf 3490065))) (node (node (lf 10404369013426366930954) (lf 963877534184423468) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1548465) (lf 8043708243428550230044) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 1126029660020228204) (lf 1827033) (lf 1827033)) (node (lf 3506485) (lf 115458787917846) (lf 3506485) (lf 3506485))) (node (node (lf 128105521160329) (lf 981891933633462330) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028331806735) (lf 7527109343968265453608) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846348531) (lf 107761266884616) (lf 16846348531) (lf 16846348531)) (node (lf 3244399) (lf 1099009158747635738) (lf 3244399) (lf 3244399)))) (node (node (node (lf 112710479093899) (lf 878296495538143256) (lf 1126029657402867750) (lf 112710479093899)) (node (lf 31339772796967) (lf 8043483056850111528976) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 7896125296833490157620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658288700) (lf 9003074034455920082956) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 98966516727954) (lf 954849988058832926) (lf 8781713137456840015942) (lf 98966516727954)) (node (lf 4094009373) (lf 981868287690866712) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 9529729038) (lf 8389369941) (lf 8389369941)) (node (lf 3293467) (lf 82466727739414) (lf 3293467) (lf 3293467))) (node (node (lf 52228882882575) (lf 927848737299611694) (lf 52228882882575) (lf 52228882882575)) (node (lf 46734143692805) (lf 8043555122140730982430) (lf 46734143692805) (lf 46734143692805)) (node (lf 1597603) (lf 7231763262812585050120) (lf 1597603) (lf 1597603)) (node (lf 3293509) (lf 9224480004834669281302) (lf 3293509) (lf 3293509))) (node (node (lf 4094009381) (lf 138551552344136) (lf 4094009381) (lf 4094009381)) (node (lf 1071978771065200782) (lf 954855488435683368) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 139104664330421) (lf 9003083039456151584776) (lf 139104664330421) (lf 139104664330421)) (node (lf 3473785) (lf 115454224252964) (lf 3473785) (lf 3473785)))) (node (node (node (lf 43433863667727) (lf 89620399243288) (lf 1107994367903711282) (lf 43433863667727)) (node (lf 1107989974287310998) (lf 8043591143241168617488) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804653068439) (lf 981884780365283382) (lf 135804653068439) (lf 135804653068439)) (node (lf 115457138711704186634747998) (lf 1125977980355690510) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 100615985504407) (lf 819747502097350696) (lf 135255768875116) (lf 100615985504407)) (node (lf 4228341791) (lf 9297870667660967264284) (lf 4228341791) (lf 4228341791)) (node (lf 1826911) (lf 3355738145) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 1098960780235407382) (lf 3260709) (lf 3260709))) (node (node (lf 270353) (lf 927848737702264884) (lf 270353) (lf 270353)) (node (lf 48933166964805) (lf 7600896314765679738910) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307900154029) (lf 8781325793804024987656) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457359) (lf 130849265991706) (lf 3457359) (lf 3457359))) (node (node (lf 7449468967) (lf 954876383787122766) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 7822239236948668891180) (lf 1728595) (lf 1728595)) (node (lf 136356019716278) (lf 1062926485121351692) (lf 136356019716278) (lf 136356019716278)) (node (lf 3383707) (lf 1062958370958917668) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548875) (lf 3539327) (lf 15570108452) (lf 548875)) (node (lf 131403519221903) (lf 1135020368882270286) (lf 131403519221903) (lf 131403519221903)) (node (lf 120410953392339) (lf 7600896322462261133356) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440393817) (lf 882782497342259212) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 87420906365067) (lf 756694358065217564) (lf 15972810802) (lf 87420906365067)) (node (lf 3825655833) (lf 8043699229632225706000) (lf 3825655833) (lf 3825655833)) (node (lf 9076770979996205891734) (lf 963870384271835190) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1056895) (lf 9529753614) (lf 1056895) (lf 1056895))) (node (node (lf 819742003801809042) (lf 107213658587176) (lf 135256305746036) (lf 819742003801809042)) (node (lf 4228243487) (lf 8043537106642709839900) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 115454224138273) (lf 6376054863) (lf 6376054863)) (node (lf 3227943) (lf 891795194289373206) (lf 3227943) (lf 3227943))) (node (node (lf 29140078370853) (lf 981891933230809140) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259970569) (lf 9297996769550045495326) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135037413930401964) (lf 882780298318921736) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3293523) (lf 409626) (lf 3293523) (lf 3293523)))) (node (node (node (lf 22541666230281) (lf 783715955024183312) (lf 115454224252966) (lf 22541666230281)) (node (lf 11879702697) (lf 1135024766928781398) (lf 11879702697) (lf 11879702697)) (node (lf 12544308438262711230532) (lf 8043735273822407524396) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1121531563521802424) (lf 1107962482066341900) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 82208726765350394861289480) (lf 963859940924637212) (lf 127556503011396) (lf 82208726765350394861289480)) (node (lf 16711622825) (lf 7600770210677578252312) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 1135024762163740744) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 1062927584633176078) (lf 3449251) (lf 3449251))) (node (node (lf 7969822190145161576584) (lf 837764099630121004) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 499745) (lf 7600896313666168111132) (lf 499745) (lf 499745)) (node (lf 778273) (lf 891820487016497220) (lf 778273) (lf 778273)) (node (lf 3359023) (lf 107762206408726) (lf 3359023) (lf 3359023))) (node (node (lf 22542605918217) (lf 1116992774085738550) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629957) (lf 7822203205952626606120) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906709681) (lf 1071931485487153160) (lf 15906709681) (lf 15906709681)) (node (lf 3514795) (lf 15570108442) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597722763) (lf 1116982327450206224) (lf 15570108454) (lf 9597722763)) (node (lf 64325255864371) (lf 6420151563962208682000) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 819754093060210740) (lf 1761367) (lf 1761367)) (node (lf 1135045111048913114) (lf 127552744914956) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 1237139) (lf 878300893987373086) (lf 115462009143366) (lf 1237139)) (node (lf 137451705696443) (lf 7896017195049270280216) (lf 137451705696443) (lf 137451705696443)) (node (lf 122060556427474) (lf 1062926485121409036) (lf 122060556427474) (lf 122060556427474)) (node (lf 3277079) (lf 135249460641806) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663781805736280076) (lf 94568939765804) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 855787295642878112) (lf 981870489130188828) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1810593) (lf 630578717978099720) (lf 1810593) (lf 1810593)) (node (lf 3350935) (lf 135249997512726) (lf 3350935) (lf 3350935))) (node (node (lf 3959808045) (lf 112163272884296) (lf 3959808045) (lf 3959808045)) (node (lf 100949364644900102929432590) (lf 981877083783888936) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867061) (lf 115457848393736) (lf 68727597867061) (lf 68727597867061)) (node (lf 3277173) (lf 3355754532) (lf 3277173) (lf 3277173)))) (node (node (node (lf 918820095555379338) (lf 837759151089598488) (lf 945863679390810162) (lf 918820095555379338)) (node (lf 65424633258023) (lf 6641539514444890226704) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 8043744285419708792884) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067245757) (lf 675618012786769934) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1237015) (lf 981891931754414110) (lf 129756465823826) (lf 1237015)) (node (lf 12685107357) (lf 6420178592157042720796) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 10066599958) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 1098960780235325462) (lf 3490077) (lf 3490077))) (node (node (lf 122606218043535) (lf 1116988376039227438) (lf 122606218043535) (lf 122606218043535)) (node (lf 116561924366530) (lf 8043564129339985739806) (lf 116561924366530) (lf 116561924366530)) (node (lf 16712016041) (lf 9002650693891923230728) (lf 16712016041) (lf 16712016041)) (node (lf 3293511) (lf 115454224138266) (lf 3293511) (lf 3293511))) (node (node (lf 130304007577741) (lf 927853686511222860) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465225) (lf 7527055302971760164908) (lf 5436465225) (lf 5436465225)) (node (lf 2023543) (lf 8707502790911056789516) (lf 2023543) (lf 2023543)) (node (lf 3244411) (lf 137447141163044) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 1597579) (lf 100066497421366) (lf 16509747236) (lf 1597579)) (node (lf 130853696299150) (lf 981901277938794580) (lf 130853696299150) (lf 130853696299150)) (node (lf 8043744303020015894674) (lf 837764097147093036) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775554793) (lf 1071933684510392332) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 113810124972175) (lf 819744752848519196) (lf 1062964968028782642) (lf 113810124972175)) (node (lf 8120639541) (lf 6346382606463792283672) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 102263037689914) (lf 5973401685) (lf 5973401685)) (node (lf 3187075) (lf 1107963581577854990) (lf 3187075) (lf 3187075))) (node (node (lf 963870386419851410) (lf 954855490918711336) (lf 9224444021117626990696) (lf 963870386419851410)) (node (lf 12819325103) (lf 8043555121041219354652) (lf 12819325103) (lf 12819325103)) (node (lf 6375989279) (lf 108856349081633) (lf 6375989279) (lf 6375989279)) (node (lf 3375401) (lf 1071939182068547606) (lf 3375401) (lf 3375401))) (node (node (lf 1315079681447624741) (lf 107214464335924) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 99135754527527676485861384) (lf 8043699237328807100446) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1648386740299874350) (lf 74770146426888) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3424597) (lf 137447141163034) (lf 3424597) (lf 3424597)))) (node (node (node (lf 92919001391241) (lf 89619861930000) (lf 891820483057057830) (lf 92919001391241)) (node (lf 11879686289) (lf 1117012562409111619) (lf 11879686289) (lf 11879686289)) (node (lf 14832804051) (lf 9298140892434703007788) (lf 14832804051) (lf 14832804051)) (node (lf 69827377979483) (lf 8707745985290935238668) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 82209907429036952849055752) (lf 1116982328255512604) (lf 135253084520516) (lf 82209907429036952849055752)) (node (lf 33539064487963) (lf 7895963151853741735960) (lf 33539064487963) (lf 33539064487963)) (node (lf 1794139) (lf 137449759055994) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 107761669537806) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 918828892922937388) (lf 50031738724379) (lf 50031738724379)) (node (lf 401441) (lf 837755301054070812) (lf 401441) (lf 401441)) (node (lf 729169) (lf 945863682545041476) (lf 729169) (lf 729169)) (node (lf 3195187) (lf 108861718052886) (lf 3195187) (lf 3195187))) (node (node (lf 57727112241161) (lf 102265520717882) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472298815684) (lf 7527082322370501181480) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 130857723297968) (lf 882780298319118344) (lf 130857723297968) (lf 130857723297968)) (node (lf 3228003) (lf 16509747226) (lf 3228003) (lf 3228003)))) (node (node (node (lf 42333143965709) (lf 734172511369134104) (lf 16509747238) (lf 42333143965709)) (node (lf 11363464596172608782372) (lf 7895891089861657165840) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 65426915254295) (lf 7527109350565335220276) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298289549712696230074) (lf 137448349712396) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12147957907) (lf 878304192522305566) (lf 134153707094086) (lf 12147957907)) (node (lf 4094124085) (lf 8043600154838469885976) (lf 4094124085) (lf 4094124085)) (node (lf 137453853434066) (lf 78073982828558) (lf 137453853434066) (lf 137453853434066)) (node (lf 3408153) (lf 9224416950041839468558) (lf 3408153) (lf 3408153))) (node (node (lf 14832607389) (lf 878301994572759086) (lf 14832607389) (lf 14832607389)) (node (lf 680003) (lf 756691603649003550) (lf 680003) (lf 680003)) (node (lf 999920078052524192) (lf 8707493781512778776584) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3473729) (lf 8781596017478249103382) (lf 3473729) (lf 3473729))) (node (node (lf 1342104577880981514) (lf 116561319460936) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 131406606491847) (lf 7822338313941447966760) (lf 131406606491847) (lf 131406606491847)) (node (lf 1675407239156768820) (lf 134149546344456) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3252619) (lf 115454224154660) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1171471) (lf 927831143637172248) (lf 1107993268392067122) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 7822131135164449013776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653068499) (lf 7527109351664846848054) (lf 135804653068499) (lf 135804653068499)) (node (lf 139104664527037) (lf 9076473702282449567758) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 47832447049751) (lf 1134993975838007326) (lf 137453047332946) (lf 47832447049751)) (node (lf 16980091061) (lf 711654507863588892) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 1125988427595989014) (lf 14832804045) (lf 14832804045)) (node (lf 3440927) (lf 82466727821334) (lf 3440927) (lf 3440927))) (node (node (lf 999903581619609750) (lf 837768497676632116) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1468220762355195970) (lf 8043591150937750011934) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16846282987) (lf 675614713446580232) (lf 16846282987) (lf 16846282987)) (node (lf 3490121) (lf 135247849357338) (lf 3490121) (lf 3490121))) (node (node (lf 129754184654988) (lf 981896879892283468) (lf 129754184654988) (lf 129754184654988)) (node (lf 5436416017) (lf 7527082324569524437036) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 82472767504396) (lf 69826975031351) (lf 69826975031351)) (node (lf 3391869) (lf 1044942872669356068) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 872488965) (lf 734170311808974864) (lf 1126015363751493668) (lf 872488965)) (node (lf 1450033) (lf 1135023665269669972) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 94566456295468) (lf 1744981) (lf 1744981)) (node (lf 136905775456441) (lf 9395552268) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 113811198828687) (lf 89620667236380) (lf 1108019656671526962) (lf 113811198828687)) (node (lf 12416639157) (lf 8043483061248158040088) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 918836587021303866) (lf 5973385289) (lf 5973385289)) (node (lf 3252619) (lf 945833992576614414) (lf 3252619) (lf 3252619))) (node (node (lf 84628054252200188107210760) (lf 981891932425502760) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819226783) (lf 8043564128240474112028) (lf 12819226783) (lf 12819226783)) (node (lf 14967070879) (lf 107762944606258) (lf 14967070879) (lf 14967070879)) (node (lf 3506473) (lf 891795194289471510) (lf 3506473) (lf 3506473))) (node (node (lf 30239724216359) (lf 918834390481076278) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551661581) (lf 9298140884738121613342) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344681134) (lf 1044909887320260616) (lf 131407344681134) (lf 131407344681134)) (node (lf 3391835) (lf 1062957271447273498) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11275534473) (lf 918813493921603600) (lf 1107993268392067110) (lf 11275534473)) (node (lf 1450129) (lf 1135043456478969976) (lf 1450129) (lf 1450129)) (node (lf 134704738771141) (lf 7822239238048180518958) (lf 134704738771141) (lf 134704738771141)) (node (lf 1702429936701104186) (lf 9224254819355742208012) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 97316511015049) (lf 756691603313459230) (lf 8707908145663846449220) (lf 97316511015049)) (node (lf 8254906427) (lf 7895981166252251250712) (lf 8254906427) (lf 8254906427)) (node (lf 67626341195859) (lf 1107974028146950152) (lf 67626341195859) (lf 67626341195859)) (node (lf 3408145) (lf 108861181181966) (lf 3408145) (lf 3408145))) (node (node (lf 50031738707979) (lf 954857689941966892) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564849) (lf 8043699236229295472668) (lf 1564849) (lf 1564849)) (node (lf 663585) (lf 1126008767151816774) (lf 663585) (lf 663585)) (node (lf 3326259) (lf 9002902903167637831702) (lf 3326259) (lf 3326259))) (node (node (lf 89464347826477860678582280) (lf 954865386523361338) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1062970472097415308) (lf 819747495990444072) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577896691) (lf 1044909887320375304) (lf 16577896691) (lf 16577896691)) (node (lf 3211625) (lf 1071986461069115418) (lf 3211625) (lf 3211625)))) (node (node (node (lf 86321394720907) (lf 756694357796782104) (lf 1071984262045827110) (lf 86321394720907)) (node (lf 16443220149) (lf 6641530507245635469328) (lf 16443220149) (lf 16443220149)) (node (lf 47834326425623) (lf 963869282075738164) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329366077) (lf 9003056020057410568204) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14295474329) (lf 918841536971112478) (lf 9076743949046417866822) (lf 14295474329)) (node (lf 4094074925) (lf 837753102030815256) (lf 4094074925) (lf 4094074925)) (node (lf 8389369947) (lf 78068681285646) (lf 8389369947) (lf 8389369947)) (node (lf 3522841) (lf 9003083042754686468110) (lf 3522841) (lf 3522841))) (node (node (lf 34636696870935) (lf 918829992434565166) (lf 34636696870935) (lf 34636696870935)) (node (lf 1613893) (lf 774706002158518302) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 639585916293333000) (lf 1925283) (lf 1925283)) (node (lf 3178821) (lf 9076870023447705403414) (lf 3178821) (lf 3178821))) (node (node (lf 163831125229578) (lf 136350381572168) (lf 163831125229578) (lf 163831125229578)) (node (lf 1071978771065200838) (lf 8043708250025619996712) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 139104933028053) (lf 8781695088973470040072) (lf 139104933028053) (lf 139104933028053)) (node (lf 3408249) (lf 107756703334436) (lf 3408249) (lf 3408249)))) (node (node (node (lf 43433863553039) (lf 981874339165716504) (lf 1044943972181000242) (lf 43433863553039)) (node (lf 135252682408119) (lf 6862963493724590800912) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804116164759) (lf 837769594705231926) (lf 135804116164759) (lf 135804116164759)) (node (lf 1139544861982818492) (lf 1044913185855062030) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10256777044239291973655) (lf 783718705078321192) (lf 135255500439656) (lf 10256777044239291973655)) (node (lf 1564735) (lf 7895918118056491204636) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 270362) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 1044917583901655062) (lf 3178789) (lf 3178789))) (node (node (lf 270367) (lf 918833290969448500) (lf 270367) (lf 270367)) (node (lf 14362927298) (lf 8043600158137004769310) (lf 14362927298) (lf 14362927298)) (node (lf 15906726093) (lf 82472499068936) (lf 15906726093) (lf 15906726093)) (node (lf 3457357) (lf 311322) (lf 3457357) (lf 3457357))) (node (node (lf 3288719375) (lf 1135019269370642508) (lf 3288719375) (lf 3288719375)) (node (lf 1712333) (lf 6863008545114027376684) (lf 1712333) (lf 1712333)) (node (lf 136905775538359) (lf 891789696731136012) (lf 136905775538359) (lf 136905775538359)) (node (lf 3506557) (lf 13288128548) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 4630618117) (lf 734173610343907344) (lf 1108016358136594468) (lf 4630618117)) (node (lf 3288703017) (lf 981902377450422358) (lf 3288703017) (lf 3288703017)) (node (lf 12544200349672429731908) (lf 8043699245025388494892) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905641107641) (lf 891789696731332620) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 927837191354318991) (lf 927831143905607708) (lf 9002902928456405270596) (lf 927837191354318991)) (node (lf 12416622761) (lf 6346391613663047041048) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 963872583295090746) (lf 5973286937) (lf 5973286937)) (node (lf 3318163) (lf 1098956382188912654) (lf 3318163) (lf 3318163))) (node (node (lf 14563877015) (lf 107213659029544) (lf 14563877015) (lf 14563877015)) (node (lf 516129) (lf 6863008536317934354460) (lf 516129) (lf 516129)) (node (lf 1004422578034032798) (lf 115454224252961) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244331) (lf 1071939182068645910) (lf 3244331) (lf 3244331))) (node (node (lf 161631833538599) (lf 963870386754863158) (lf 161631833538599) (lf 161631833538599)) (node (lf 100344827939109294114897932) (lf 7895981175048344272936) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040927441) (lf 74770146443272) (lf 16040927441) (lf 16040927441)) (node (lf 3408225) (lf 13288128538) (lf 3408225) (lf 3408225)))) (node (node (node (lf 106507) (lf 954842291477438480) (lf 1098987168514752550) (lf 106507)) (node (lf 168229171789875) (lf 138551552360572) (lf 168229171789875) (lf 168229171789875)) (node (lf 14832804037) (lf 837765196658720814) (lf 14832804037) (lf 14832804037)) (node (lf 139105067229371) (lf 9002902897670079692812) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 6493974569610265067656) (lf 878296495940796446) (lf 9003083072441500418116) (lf 6493974569610265067656)) (node (lf 8254873627) (lf 6862999526919656341528) (lf 8254873627) (lf 8254873627)) (node (lf 12765570287955625000986) (lf 88520081571852) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3522833) (lf 127552879132686) (lf 3522833) (lf 3522833))) (node (node (lf 10404369013426501148682) (lf 981879287706239020) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548449) (lf 8043735265026314502172) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 1126030756914511905) (lf 1827025) (lf 1827025)) (node (lf 3359031) (lf 127553416003606) (lf 3359031) (lf 3359031))) (node (node (lf 101166882300040) (lf 1116994973108994106) (lf 101166882300040) (lf 101166882300040)) (node (lf 61028197523471) (lf 8043618178033072422952) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880275) (lf 8560172030501967134728) (lf 16577880275) (lf 16577880275)) (node (lf 3285391) (lf 1108016358136594458) (lf 3285391) (lf 3285391)))) (node (node (node (lf 95118293082253) (lf 783715955561054232) (lf 1108016358136594470) (lf 95118293082253)) (node (lf 31339772796951) (lf 702640715162943504) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215052822) (lf 8043699249423435006004) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672121417788) (lf 9224434963340837355532) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 116558702772370) (lf 954870333990141982) (lf 9224434995226674561094) (lf 116558702772370)) (node (lf 8389107757) (lf 7896134288639582126104) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 1071934784021995534) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 10066542614) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572614550798358) (lf 954858789453594670) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11953868501719538221060) (lf 6715398556030482104350) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 133056612024482) (lf 7305550239107557474312) (lf 133056612024482) (lf 133056612024482)) (node (lf 3342661) (lf 2550431770) (lf 3342661) (lf 3342661))) (node (node (lf 3020201997) (lf 10939777096) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092566125265038) (lf 8043744278822639026216) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135043461982863572) (lf 639588115316588556) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3506553) (lf 127550328553508) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9961448981879765196810) (lf 83571339976728) (lf 1126008766681628722) (lf 9961448981879765196810)) (node (lf 135252682399894) (lf 7527109330774125920272) (lf 135252682399894) (lf 135252682399894)) (node (lf 135804116066455) (lf 100064014434358) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457138711704186634747966) (lf 78067876003854) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 118208171548823) (lf 878301994170105896) (lf 137454792163436) (lf 118208171548823)) (node (lf 8523341883) (lf 711654511487467548) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 8657453092) (lf 6376087639) (lf 6376087639)) (node (lf 3309861) (lf 1107967979624366102) (lf 3309861) (lf 3309861))) (node (node (lf 1319071) (lf 954862087988478004) (lf 1319071) (lf 1319071)) (node (lf 57729259987013) (lf 7822257243650597011486) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484301) (lf 9002686722688942260232) (lf 16980484301) (lf 16980484301)) (node (lf 3162451) (lf 134148203528218) (lf 3162451) (lf 3162451))) (node (node (lf 7449600047) (lf 963883580894396494) (lf 7449600047) (lf 7449600047)) (node (lf 50033618231379) (lf 8043600165833586163756) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117028513516011702) (lf 1071933684510310412) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 3408255) (lf 1071965570347876388) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 141841429250052) (lf 94568939282476) (lf 15838576676) (lf 141841429250052)) (node (lf 131404458745999) (lf 113260637438030) (lf 131404458745999) (lf 131404458745999)) (node (lf 133605092925651) (lf 7822257251347178405932) (lf 133605092925651) (lf 133605092925651)) (node (lf 113643749955258445950812216) (lf 891789696731217932) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 96216999387275) (lf 774708756574732316) (lf 16375513138) (lf 96216999387275)) (node (lf 8120639543) (lf 918813497277120528) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061472918) (lf 981884782781349942) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056893) (lf 1044913185855143950) (lf 1056893) (lf 1056893))) (node (node (lf 963857191877664914) (lf 918826693899681832) (lf 137455463252086) (lf 963857191877664914)) (node (lf 8523341871) (lf 6641602571436743295004) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 129749620129825) (lf 8523604055) (lf 8523604055)) (node (lf 3260711) (lf 10066640918) (lf 3260711) (lf 3260711))) (node (node (lf 24741763391493) (lf 1116991674574110772) (lf 24741763391493) (lf 24741763391493)) (node (lf 99135754527527676485877828) (lf 837756400565698590) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1957999) (lf 9127018504) (lf 1957999) (lf 1957999)) (node (lf 3342675) (lf 115454224252954) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40133852274697) (lf 810737552788455440) (lf 127550328553510) (lf 40133852274697)) (node (lf 11879702673) (lf 117658683949142) (lf 11879702673) (lf 11879702673)) (node (lf 14564368595) (lf 954857687458938924) (lf 14564368595) (lf 14564368595)) (node (lf 1121531562716496056) (lf 1125976880844259340) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 82209907356971112272592904) (lf 981874339434151964) (lf 129755526299716) (lf 82209907356971112272592904)) (node (lf 16711622809) (lf 7895918115857467949080) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 8043735291414593568844) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 1071934784022134798) (lf 3482023) (lf 3482023))) (node (node (lf 32437673631771) (lf 878304193461829676) (lf 32437673631771) (lf 32437673631771)) (node (lf 466993) (lf 8043618171436002656284) (lf 466993) (lf 466993)) (node (lf 761945) (lf 13153894433) (lf 761945) (lf 761945)) (node (lf 3457327) (lf 8781532967083465801750) (lf 3457327) (lf 3457327))) (node (node (lf 57727112241189) (lf 1135007172595253302) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793800333) (lf 8043564134837543878696) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906513073) (lf 1098953083654029320) (lf 15906513073) (lf 15906513073)) (node (lf 3539297) (lf 15838576666) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9530605707) (lf 1134996725959720976) (lf 15838576678) (lf 9530605707)) (node (lf 33538661834789) (lf 6862873421732043227152) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106587207) (lf 7896026217641687826484) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135045111048913082) (lf 129751768203276) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 1728659) (lf 819744752982736926) (lf 127556637229126) (lf 1728659)) (node (lf 16778756283) (lf 810731504266543128) (lf 16778756283) (lf 16778756283)) (node (lf 1126021967399051474) (lf 1098966829160628236) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3293463) (lf 137448483930126) (lf 3293463) (lf 3293463))) (node (node (lf 10478164998020239958028) (lf 107213927465004) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1597507) (lf 6346436652957855711262) (lf 1597507) (lf 1597507)) (node (lf 1777873) (lf 7231754255613330292744) (lf 1777873) (lf 1777873)) (node (lf 3375425) (lf 137449020801046) (lf 3375425) (lf 3375425))) (node (node (lf 3154485259) (lf 113260637044808) (lf 3154485259) (lf 3154485259)) (node (lf 131405666967751) (lf 1116985074618269736) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528305913909) (lf 127552476479496) (lf 66528305913909) (lf 66528305913909)) (node (lf 3309941) (lf 107756703236132) (lf 3309941) (lf 3309941)))) (node (node (node (lf 918828891648401546) (lf 878304192119652376) (lf 1044942872669356082) (lf 918828891648401546)) (node (lf 65424633258007) (lf 6862900443329807499280) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441649815) (lf 963869284760207412) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067180253) (lf 7231799294908138962958) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 30238650343447) (lf 1116982328389730334) (lf 130855977467986) (lf 30238650343447)) (node (lf 16980091067) (lf 6641539521041959993372) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 945838390623084566) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 1107967979624284182) (lf 3522845) (lf 3522845))) (node (node (lf 122608365592719) (lf 1135002774548742190) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 6715425577628246376478) (lf 1630279) (lf 1630279)) (node (lf 16644907176) (lf 9076437670186895654920) (lf 16644907176) (lf 16644907176)) (node (lf 3342663) (lf 129749620129818) (lf 3342663) (lf 3342663))) (node (node (lf 130304812884109) (lf 954875282128011340) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465169) (lf 783720901618548780) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511255) (lf 8781289767206029213708) (lf 69827109511255) (lf 69827109511255)) (node (lf 3277179) (lf 891820483057057828) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 1335443) (lf 102265520676922) (lf 16778215460) (lf 1335443)) (node (lf 1071961176731410574) (lf 981901280086278228) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8929188018558074372242) (lf 954857684640268332) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775554777) (lf 1107962482066227212) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 113811198713999) (lf 837759151358033948) (lf 1108000964973576242) (lf 113811198713999)) (node (lf 3825541145) (lf 6420169582758764707864) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 7600977394952135344186) (lf 5973401673) (lf 5973401673)) (node (lf 3195139) (lf 78068681326606) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 954870334661230632) (lf 9076897093423981297774) (lf 1253401)) (node (lf 12819325087) (lf 9297933718055750565916) (lf 12819325087) (lf 12819325087)) (node (lf 8523603999) (lf 311329) (lf 8523603999) (lf 8523603999)) (node (lf 3408169) (lf 1098960780235423766) (lf 3408169) (lf 3408169))) (node (node (lf 1315075283132653572) (lf 837769597188259894) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1679437) (lf 8043708244528061857822) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 882780298319003656) (lf 16040943823) (lf 16040943823)) (node (lf 3359063) (lf 891820483057057818) (lf 3359063) (lf 3359063)))) (node (node (node (lf 92369178460297) (lf 79169669586960) (lf 13153894438) (lf 92369178460297)) (node (lf 1450157) (lf 1135026963804553306) (lf 1450157) (lf 1450157)) (node (lf 134704470319301) (lf 981879285223211052) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827377979451) (lf 8781532961585907662860) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 79724190736521) (lf 1134996726765027356) (lf 137452107808836) (lf 79724190736521)) (node (lf 67624059232283) (lf 756688308737998872) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626206978131) (lf 725162012505718792) (lf 67626206978131) (lf 67626206978131)) (node (lf 3260687) (lf 8781532962685419290638) (lf 3260687) (lf 3260687))) (node (node (lf 32437673615371) (lf 918841537910636588) (lf 32437673615371) (lf 32437673615371)) (node (lf 96718788214909369626001440) (lf 981870486714122268) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056857) (lf 1062957271447273505) (lf 1056857) (lf 1056857)) (node (lf 3227955) (lf 7748524306153106620438) (lf 3227955) (lf 3227955))) (node (node (lf 57727112224777) (lf 107214866546746) (lf 57727112224777) (lf 57727112224777)) (node (lf 990906280989720716) (lf 8043591156435308150824) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 130857723101360) (lf 891787497708077064) (lf 130857723101360) (lf 130857723101360)) (node (lf 3260771) (lf 16778215450) (lf 3260771) (lf 3260771)))) (node (node (node (lf 42334217707533) (lf 878287699444989976) (lf 16778215462) (lf 42334217707533)) (node (lf 11363716799950966136882) (lf 5829873768000938803216) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 52232641470535) (lf 7896044232040197341236) (lf 52232641470535) (lf 52232641470535)) (node (lf 1130536563082215610) (lf 8560235083095773691916) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 14295441555) (lf 89620801454110) (lf 135253218738246) (lf 14295441555)) (node (lf 4094124077) (lf 819738703521300504) (lf 4094124077) (lf 4094124077)) (node (lf 1810525) (lf 78067741761550) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 8781713106670514438158) (lf 3424537) (lf 3424537))) (node (node (lf 990895282853224588) (lf 837765199141748782) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1614019) (lf 8043537107742221467678) (lf 1614019) (lf 1614019)) (node (lf 2900034) (lf 9076428662987640897544) (lf 2900034) (lf 2900034)) (node (lf 3506497) (lf 9076743922658138800150) (lf 3506497) (lf 3506497))) (node (node (lf 163831125229612) (lf 117658683621448) (lf 163831125229612) (lf 163831125229612)) (node (lf 122609439662223) (lf 7896125290236420390952) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675405039931916340) (lf 135249057988616) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3277175) (lf 130849265991716) (lf 3277175) (lf 3277175)))) (node (node (node (lf 17043571204107) (lf 927848735823216664) (lf 1126007667169984562) (lf 17043571204107)) (node (lf 135802102669463) (lf 8043492064049366286352) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976631447) (lf 7822257256844736544822) (lf 122609976631447) (lf 122609976631447)) (node (lf 1139548161054703804) (lf 78067741704206) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1252030385236410391) (lf 1135014319085289502) (lf 129757942218856) (lf 1252030385236410391)) (node (lf 12684992669) (lf 7526983236581629083676) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 2416189466) (lf 16980353237) (lf 16980353237)) (node (lf 3473695) (lf 891795194289356822) (lf 3473695) (lf 3473695))) (node (node (lf 999903581619609742) (lf 878304193998700596) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1468220762757849154) (lf 6863008537417445982238) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1941613) (lf 675614714251886600) (lf 1941613) (lf 1941613)) (node (lf 3539273) (lf 137447141048346) (lf 3539273) (lf 3539273))) (node (node (lf 129754989961356) (lf 981896882039767116) (lf 129754989961356) (lf 129754989961356)) (node (lf 14027448525) (lf 7896017206044386557996) (lf 14027448525) (lf 14027448525)) (node (lf 1684412239320891446) (lf 8707538819708075819020) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3416479) (lf 1062957271447273508) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 2483101701) (lf 684626312694005776) (lf 1071984262045827108) (lf 2483101701)) (node (lf 3288719405) (lf 1135023667417153620) (lf 3288719405) (lf 3288719405)) (node (lf 48933972369477) (lf 7600977387255553949740) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775325369) (lf 1062926485121449996) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 783713206245908618) (lf 107212853280796) (lf 108864805060676) (lf 783713206245908618)) (node (lf 12416639145) (lf 9297861658262689251352) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 8043708259921224646714) (lf 8120901717) (lf 8120901717)) (node (lf 3260675) (lf 1044913185855160334) (lf 3260675) (lf 3260675))) (node (node (lf 10330573028833030774792) (lf 1116985077504344104) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 516157) (lf 783712105525526556) (lf 516157) (lf 516157)) (node (lf 14967038159) (lf 108856349179937) (lf 14967038159) (lf 14967038159)) (node (lf 3522857) (lf 10066739222) (lf 3522857) (lf 3522857))) (node (node (lf 1324087980348211239) (lf 918841538581725238) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 59929625468941) (lf 981871588641816606) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040960233) (lf 1071931485487136776) (lf 16040960233) (lf 16040960233)) (node (lf 3539291) (lf 1071964470836232218) (lf 3539291) (lf 3539291)))) (node (node (node (lf 92369178460297) (lf 918841536031588368) (lf 13288128550) (lf 92369178460297)) (node (lf 32439284441139) (lf 136350381621368) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564368581) (lf 819750798149206062) (lf 14564368581) (lf 14564368581)) (node (lf 1702428837122097210) (lf 108861046964236) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 114908697059465) (lf 878294296917508126) (lf 9224416979728653418564) (lf 114908697059465)) (node (lf 3959840795) (lf 7600842268271616311320) (lf 3959840795) (lf 3959840795)) (node (lf 52232909905947) (lf 1125988426656464904) (lf 52232909905947) (lf 52232909905947)) (node (lf 3440913) (lf 9076689875064563744782) (lf 3440913) (lf 3440913))) (node (node (lf 10404224882845128286218) (lf 954870334929666092) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564833) (lf 9298077833243826683932) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 14093918290) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391797) (lf 9076689879462610255894) (lf 3391797) (lf 3391797))) (node (node (lf 89464347826477860678565896) (lf 963872585778118714) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8707854109071898083468) (lf 7896026211044618059816) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846332147) (lf 1071931485487251464) (lf 16846332147) (lf 16846332147)) (node (lf 3309929) (lf 1099008059235991578) (lf 3309929) (lf 3309929)))) (node (node (node (lf 112709673787531) (lf 878294296514854936) (lf 1108013059601661990) (lf 112709673787531)) (node (lf 134153036562613) (lf 6862891436130552741904) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426781003799) (lf 98964502806580) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792889672658419804) (lf 9076842996352382992396) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14295670937) (lf 927831144039825438) (lf 9076843028238220197958) (lf 14295670937)) (node (lf 4094074909) (lf 954846689523990552) (lf 4094074909) (lf 4094074909)) (node (lf 6241869853) (lf 882783596853862414) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 82465788215318) (lf 3244315) (lf 3244315))) (node (node (lf 52228882915351) (lf 918841538044854318) (lf 52228882915351) (lf 52228882915351)) (node (lf 46734412161093) (lf 7527046288075924013086) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 639585916427550728) (lf 1990851) (lf 1990851)) (node (lf 3195205) (lf 9224443976037650251798) (lf 3195205) (lf 3195205))) (node (node (lf 1417261) (lf 136347495497795) (lf 1417261) (lf 1417261)) (node (lf 999913480378695822) (lf 7896161319033439420456) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104933028021) (lf 9003056017858387312648) (lf 139104933028021) (lf 139104933028021)) (node (lf 3424633) (lf 108856349179940) (lf 3424633) (lf 3424633)))) (node (node (node (lf 25840603750411) (lf 1116982327987077144) (lf 1062958370958917682) (lf 25840603750411)) (node (lf 1107989974287310998) (lf 774698309201002512) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804653068487) (lf 954863182198407222) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243729007) (lf 1062927584632979470) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1252047979033116695) (lf 810740302842593320) (lf 130857722298476) (lf 1252047979033116695)) (node (lf 4228341815) (lf 8043492070646436053020) (lf 4228341815) (lf 4228341815)) (node (lf 16980353181) (lf 1318938) (lf 16980353181) (lf 16980353181)) (node (lf 3195173) (lf 1062931982679572502) (lf 3195173) (lf 3195173))) (node (node (lf 270365) (lf 918841538447507508) (lf 270365) (lf 270365)) (node (lf 117661570228418) (lf 837756396941819934) (lf 117661570228418) (lf 117661570228418)) (node (lf 15906726061) (lf 7748308125674411048968) (lf 15906726061) (lf 15906726061)) (node (lf 3359055) (lf 115454224154650) (lf 3359055) (lf 3359055))) (node (node (lf 4228243495) (lf 112161125810252) (lf 4228243495) (lf 4228243495)) (node (lf 14027432081) (lf 819749695013699628) (lf 14027432081) (lf 14027432081)) (node (lf 136905775308983) (lf 9395453964) (lf 136905775308983) (lf 136905775308983)) (node (lf 3539325) (lf 945864778902454308) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 4630814725) (lf 878288798419763216) (lf 107756703334438) (lf 4630814725)) (node (lf 3288702993) (lf 981902379597906006) (lf 3288702993) (lf 3288702993)) (node (lf 12544308438262711230546) (lf 918828890439909420) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136904835801273) (lf 9395650572) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 927837191354310794) (lf 927848736091652124) (lf 9076689904751377694788) (lf 927837191354310794)) (node (lf 12416622745) (lf 6420178589958019465240) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 9150566947541339553850) (lf 8120901657) (lf 8120901657)) (node (lf 3326211) (lf 882783596854001678) (lf 3326211) (lf 3326211))) (node (node (lf 101715094462601) (lf 783720904101576748) (lf 101715094462601) (lf 101715094462601)) (node (lf 1056831) (lf 8043600157037493141532) (lf 1056831) (lf 1056831)) (node (lf 778333) (lf 135247849472033) (lf 778333) (lf 778333)) (node (lf 3260715) (lf 1107967979624480790) (lf 3260715) (lf 3260715))) (node (node (lf 1384489) (lf 963877534855512118) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 8043555127638289121320) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040927409) (lf 882780298319020040) (lf 16040927409) (lf 16040927409)) (node (lf 3440993) (lf 945864778902454298) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1812062219) (lf 963859940119330832) (lf 1107994367903711270) (lf 1812062219)) (node (lf 168229171806259) (lf 5756068777307456864272) (lf 168229171806259) (lf 168229171806259)) (node (lf 16443482325) (lf 954858784151896110) (lf 16443482325) (lf 16443482325)) (node (lf 139105067163867) (lf 9076689873965052117004) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 7674638256168252850316) (lf 783715955963707422) (lf 9076870048736472842308) (lf 7674638256168252850316)) (node (lf 94905178124558541550665754) (lf 810731500642664472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696389844770185242) (lf 882782497342234636) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3162391) (lf 129751902421006) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 981891932693938220) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 9298113862040845713436) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 1108019656671526945) (lf 1826977) (lf 1826977)) (node (lf 3506487) (lf 129752439291926) (lf 3506487) (lf 3506487))) (node (node (lf 127555698294953) (lf 1135009371618508858) (lf 127555698294953) (lf 127555698294953)) (node (lf 12322920488879407095878) (lf 837761898123837480) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 16846315731) (lf 8781532959386884407304) (lf 16846315731) (lf 16846315731)) (node (lf 3342703) (lf 1126030756914511898) (lf 3342703) (lf 3342703)))) (node (node (node (lf 112710479126669) (lf 878297595049787416) (lf 1108019656671526950) (lf 112710479126669)) (node (lf 34638307680295) (lf 6198817656675055681552) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748167) (lf 918833288486420532) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792886373586534460) (lf 9076897039547911536652) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 116560313385106) (lf 963859941058854942) (lf 9076870049835984470086) (lf 116560313385106)) (node (lf 8389107741) (lf 1116976278928293912) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 1071934785297694734) (lf 8389369933) (lf 8389369933)) (node (lf 3391773) (lf 945838390623027222) (lf 3391773) (lf 3391773))) (node (node (lf 86441664369572614550798350) (lf 963865988708352046) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11953868503918561476612) (lf 6862972508620426952734) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1908841) (lf 78074452492296) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 3355738138) (lf 3162439) (lf 3162439))) (node (node (lf 7315234853) (lf 8456306755) (lf 7315234853) (lf 7315234853)) (node (lf 1071978770998018190) (lf 963862687690440744) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135043461982863540) (lf 639588115450806284) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3539321) (lf 129749620244516) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9961593097067841052682) (lf 734173611149213724) (lf 14093533234) (lf 9961593097067841052682)) (node (lf 1515577) (lf 8043618164838932889616) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 918834387998048310) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711704186634616894) (lf 78068681310222) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 118209782161559) (lf 837761900606865448) (lf 134156391448686) (lf 118209782161559)) (node (lf 4228309039) (lf 6346436651858344083484) (lf 4228309039) (lf 4228309039)) (node (lf 6376087631) (lf 107756703219745) (lf 6376087631) (lf 6376087631)) (node (lf 3326245) (lf 1125982378402283542) (lf 3326245) (lf 3326245))) (node (node (lf 1319069) (lf 954870335466537012) (lf 1319069) (lf 1319069)) (node (lf 40136939708425) (lf 7896044219945569435678) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980484269) (lf 9076473698983914684424) (lf 16980484269) (lf 16980484269)) (node (lf 3195219) (lf 135247849373722) (lf 3195219) (lf 3195219))) (node (node (lf 7449468943) (lf 963883583041880142) (lf 7449468943) (lf 7449468943)) (node (lf 1522263958689046594) (lf 819749698637578284) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 135805928128694) (lf 1125976880844062732) (lf 135805928128694) (lf 135805928128694)) (node (lf 3441023) (lf 1107994367903711268) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p31230 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a62938c19d0d37001c34d8708a4df153c003869b0f611d861a5836f000e1d843f1868e8d331a64201526d84c6450a2c6c6770b1946068c381d48f731f8c3dc513fa302067231cc5ed0c7144b6021913c985b302c3178c2c86d7153c896836a8d5b054c0418007227e1ab2935c027043e012c90c5269845a02fa933c12101bd49961fc82350181498e1798672a4c30a842eb8624a4bf0b7c32e525d8ad2165292dc565006549661ab83e9073948c629b923102c10e2624a83570711495e0bb82d1025a050a92ac49301d2044a0a3c17b009a13840a3525382ee0b6c0258146a4a31a1c26d85c90cbd493e2dc8353018e10cc20846b98526127c29b86b902251c2e385819aa49b459c0cd47b38f66153a35dc7a50d7548d62719235168a197a925c4e305be197c0a18b458fea1b963d286e4965b16d42ae46f38de62d14596813315f91bce9258b870252328a355c6ab0de5492e0968127172d2c4615e81d294bb2c4452e805314ed2c46026804f162149263f886a58d4a1e3420f524785be138c922c177028d490e1468177093e044a389c7c10e2548b60bc922ca483088490c523f865e04543a586cf8fb21b3a91ec74b065d47de8fb832ea43305e490c523b8d9e1f6435b47418d561d0239ec7fb0e7948e63ee86d38f4a1b4a91bc0ff024948d616f8146a467031c20752158b8a4852354c6a902f21b4c08b52318dd21e6a917c5370d731b3c3ec879e8d4f1a9c35c46e98ff61ba2905d20b0f190d961a783648d1b1a3437a522d822e1b7c0a3522b8e5a1f2e3f187caa4530aec8a15227a2ba08ea3aac75506b91a3634687a88d2f1a5c0035225823203140845221869e4882911c4b9241148862208364a43f0d7c90ed20d03211af635586bca43744b42a751b782ee46da3d4c7a90a9d1b7e36f87ef0d991dae3e0876a8e2f1aac38b40cd819a004a351c6a30ee20e6a90cc0ad0d6e1a943678116a42f44ec3af521585b2197a909c2df09c6182c32f92118faa1fb63f787eca41f170c24b84db0c16107c3c587d48e031c040cd520d8dfa1d6e3cc875aa4171f643f846d58d561b523aac54f0eaa1f843d452098572457a903c4030f07001c3c187bd0d2d45fe8b3819c8e171c2c8bf836ca40b098c348520388e60dc2900c4eb029d47fe187816ea3fb159431451fb89ae13f48e751f9845606f2587d1f905a60b3c58751f996120b7459551f78fae1d2a8e7d1cf028d47d619c91a8a39314dc8e48424a3e314dc8f8867ea3e714dc8cc91f18ff21e6a8f7c35309011cde351873704a147b618891eb844a08228f4d1bd2335479e0bf82e523cb0c2c1a251e3862209ca8f0d1d70989477e19f83330411477603a8073153d476e2db855ca3b30b841604ab789ca139c1b24aa5954a01c455b47498e920cba88fc54f223e07428ebc40d081e16fc2644363869e0d8a8ded1bd065d05ae0be816aa3ab0d4400951d38b7617e256fc6850d122b7a8e8c6ab0f4d1f5e35287d6a39f14dc36f87ef0f39472e26884fd2395093617b824ca39b05fc27a8061029d472e24683fd0a6e10748e4c79d0f171fbc3c547a38d521e8c29b51c78a760f5a8e2c1c5026d470e14085ed065e46648dec7470ff31fec3fc46c18fc61b02126c2cd050208dc19791bd049947063f78736a37f094419791bd8e6e1fbc3a451bb827a1e0436bc7cd0dad46e62b58584a36f051c12886e10e731f6439c51b58b7615728d9c2e904ad46c614e80da82d305f40b451af8ad615728d6c6e5065e1aa43a751ab8a2a13128d4c30b05811c7638e86c08e3f1ef438f51a7869e004a092c18102491c0e38e8702a34b467c3b1519785be465a8d1c08323431c148cfc7cd0d591a0e34285070d054676063801286e30d441b8519b8d0a142c34151998d0a1a0a8cbc68709c60cbc0a38749232b1fbc36f51938f0246463e687e48f1f1fec3c747778ff61dda34ec7850ba21a743e3518fa2ce06623d5c7ab0a9d463638386c58f7a1b123b2c7990ec9462e021918722611a4e3498006a31301040fc81d4a24344848984701a29a1c02391c119090d1a863508722a30f1c848c2c0070d371a7434d51838d421c2a8c0c70b06de45fe3508766a2f30d348bc46918d2206728abc26522ae45428bec7650f321c228bdc34d08a645e61b7840322ef1d8438ec7e30efd1be600f81928d2b1c740c786950df145d61a6841b22c51bfe35086fe88030d342004719a29a1c628b9d13b0ef91a2e003868b032545c6132845322bd45be3cc8784a2db1ef43c1516b83f607428b4c2b72285459e2a787030fc61eaa8b2c0c50025458e20086998f061a643d751618582191a8afc34d080608fc8aec7850f321cca8adc2010339456613291438a9e450c11f46918e061a44396823ea2af06748aad1170e59454e39686910e06066a8a8c265047d1ebe3d7854ea29f1cac8a6c7e10de903460688012a297451c8a4d1430a9d451e125823ca28b153c11e91438f5e45063de8730a27f1f34349513da242074a89dc7e10ea944e615b823ea26f0114057809aa26b0644003868b8dea1f843455133808a004a898c04303a944be2a7836f225b1eac895c7e30ec144a62a7911f03a9449e3e6871ca24b1eb42a75123a22a44862a7911f8e3a44763e687ac876700c405783b2a23707ec88a819d22331c6c88bc7e30e05445602181fb03a9) (ReplayFast.packedGroup 6 0x2d4a9bac405098945862aa855922c14dce0578030a6e31b940a1536f835a06629b6c26304754dae35081d2a6d31d6c1ae53679942049c5a15345807e4d129b2c47308254d8e0d3918ea6c345340c8535f803e4d76346819087b30f642c6535b8f5e450411d533781960192906c35d241a4cda9acc15103e2027a9abd16722b54d5600f918681071ac40414b7f96fe2dbc0758aa2970f18b45c353538866103a9a8c2b9228548561339214a69f179433f513f84ca44fa9a6c01f06bd4d2e0d38198a69345cc1ff532fa65e08f29a3c5690ab94d160a9808286d70df41b553438e6608fa9a0c20103314cfe01f9184a67b1fb43a7533b8992104a8bfc1fb22fd4ce60fd819ca66f007c0c7533586be1d6c999c3490a9d4cc63fc9198a65f4574200532d8d36066a88fc1fb223d4cae1d48360a6531adc993c6cf022d1aa6354832ea64b15ac32253238ef62002990c1dd0f661bfc91a531f8196004a98ec29b0c4d4c6e0bd879d0f361a9c36780ab064e045a98cc14f05d6037a98bc4f105ca053a98ac4e509914c4e18a816ea6230c44987c29904e94af615b92bca61b1fb43a4530b84ca066a984c30f05814c1e134819a9ccb09a4732530584ce08fa966c3530ada4b32981c64f0c8e13a49714d159d3e34541038344832f09940cb53018836174297fc26504754bf61fa85b2a5f708bc2d752f98c02159a97bc11901bd4bd608c80308c93115c32452f387e20dca978d1bd0d014bbe1ff92ed888a0dd2975c44506dd4ba615b8730a5cf11cc1ba52e5a2821a5a971c2ed0ce94b8614d8624a5bf0f1c1b952dd8292036a96dc71f047909f64ce827984fa0ccc13c52d9856e45428b4d1691ec94b5e2178362a5ab031c2168410885310a41d352d384ca35ba968c43106c54b3e26084c30a994b362df855ca59716fc209425384a61782964c56d23b54b1e1fa85aea58b0fc42d746b18d621c82325c2672555192613480f68aa3192c2a88648a587005c8c252c184d2067295fc6c101ed4af61328730a5771bc419752b983f2067295bc77b0f394ad63d5854f225645bc1ff918506b60db2959d21b06d94ac61b18361094213b42a652af89461892956c01f002e367a955c24b04754aa60f58944a54f09d4952c299020d4a8e20a8362a5430d442ae528da51a0d8a94fc1f903a14a761be836ca537478c3405299815e00ca94bc38306d947768ee854ea52b0db48bbd17707fd4a4e3628696a52300648c2528fa30a1ccc11d528d882a0ffa945c4ab01bd4a263ea87ed0cb54a1e3cf872a874f0e9c1b2526b8e6a08ea934c2410479499612085e0a4bf0dfc1b6525988a6115c777525585e219d2913d22707fd492e11d914fa29e064a3ddc2b70f7548d600d818ea42b1eac3e5c7cb0bdd484e20d83fea41f0d3c2ae51fb823203728f1c7a3100547768b783fea3af172411e51cf880612b432751c3823200d28dbc3032385465e0bb91ce954b05dc8fd47fb87da49aa35cc1790d711fbe0bb92348fc70b5c8db47e18d0e484a3ecc29723c51f161a991d68f8705dc92547c18d0e483a3ded1dd15491ed60bb919687130fa41c447b182f249523d2c4d924b11e66343925e8edb1a2490a4753852e09ca1afc34906bd182e344860a8c131a24304414582ee05120a1c177028519fe342867e8d031a14340467b8d0a19ea33ec6850cf902960bd80a4814f05ec053435d86920d72303c6890c0d1966343865886db0d2c1b640ad82f602b2054c17b0151045e0bc8116822705e4089411582f2045232dc6870cb5197e343865e8caf1a1c32b465d8d0e1972394c7530e511b9e3a986e68e8b1e943b646f18f4a1bc2003c745000d1cd63a287348d931d1436446db8f321b6a363c7990d8d1dee3e0877a8eeb1f043ba47278f821c9a3c8c7d90f211e363ec878c8ed31f643b447958fde1e523b8c7ef0ee11d0e3f787428f271fec3c947a78f7a1f1236cc7bd0db11e863f187b48f3f1f843e1454f8f62153a29bc7a70a6d1e763d085368f371e7c29b474f8f3a14da3a6c79b0a6d0cbe3a7832e8d3f1d3419740078d3e001a347c68f000d0ffe1a683fe88070d342015257869e44ca0aec17502b9057e0ba815e815705ec055436f86960dba0b0c17502c149460c19268a4670b64928520189ae495a8ffc35324652ade1a78ab6a3a305fc90051cd82fa47fa88ec29d2365030e0c180c2817b060c05e40c18306030205fc183017d053e0bf814e82e305f40b8416d82fa05b2207c353081d10361a9840c88170d4c205437586a20dd21b9c35106e510461a9841088270d4c209416f82fa05ba3f2c18324c90d861a783608f9b0bbc8e6474b836a0cbc3a587118fb21c423ddc23f0e3e074a3a8c32f0a6e47443a847ad8e02063a3a3c747065d1e1619787530ea11cc611f81d50e3f1c7c398437786a20f441bb46398a9e450c3d887ad0f321f343c287e50c72100a1efc0af012d0f662a7911d0f75084e1ef853d07b10836106833504251ab601f86ac8e170d2c38547258ff61c92942d12b0ded4a0e0648276a5030d2c90d51a3a346067293fc24b031949f612c8445227d1ac63cc86b0a4ef007c93b527b8c0617ba3e7c7bd0f9d1f9e3de87e6a4f30d2c1b7912b0e3549de34681928ec70d2c1b7858b24ea1d8a89fc34b227d49d63e687ba8deb1f8437a818ea4e7445c3ab46998972)) (q (ReplayFast.packedGroup 6 0x15dc32a8133025a2d7c589817d02fe220c43f854b068616bc5b28afb09aa1a1c0c18a4f03022a2c61681730a6e1b54576802716f62be49fe80370aa232da5bdc17d030205fc5458293022d2d7e0be818102fe2a2c24e8aec962719540be8577026604b40bf8183149e0fb457646558aee30b40c1817d02e605fc19e854b0a8a0d0c97d8655119a2bac53388c9280a2c4c98d82931a76148c1f38b7b0b5e164c9c285870de62d7c595830704360b7c9784d3b82fa060c32a8a670aee4bec0bf8aeb16264c6c149849f280a135c0b986f30a0214dc69d80230256232c9375367804649ba69dc6d5022d2c4ea02817d0caa15dc0bf8d3b26ce2c4c9c1c5010de54d9e0be86550aee4bec24e8b769a7705f40c18a6716870fb45bb4b138aee05f40bf865515d6135c0c18a6725f605cc29b86d527fa2d2c5bb828f280d224e0138b208cab05f40bf86f30d0a2d0c0c185770252295c449888f0a064bec616854b068606042d785b30b0e157c5b28681165615443ff8803100a135469d87d70caa4c6c9fe93ff160119560c1817f14ae05cc149849f0c161e8c32a83e70f0a2c9410d859316252d0e0bf817d23c515de0be817f0aee2e048f1817f0aee2c9c0be8b81137626e42a583430b5e2d949b382df09c6161c0c08ad31686327c24f8293280a060c53f8c2d02e61bcc2878681100620143d1878507ce086c64b859318714dee287937aa5134a243054b65867a15149c14b43a80a15dc0c08ad316ca0a3c5a1540582fa05fc5c7c6850de52d962bb940316ca2e3c0c08ad3030629fc0b9832f1726322aa01c17d170205fc8f1c3090de52d960bf8577164e05f45c0833d0a8a0b5c16f8c5116ca4d9a5c9c6d3093a501a5c7c18314fe08845a1d3fd177915de0be8aa91686049c2bb849d171515de0be8b43024e05fc2bb8b4f171e1bca354c28f0d512e3e554828f030605f40938a6f05a205cc34282fd0d5115de0be8b43024e2aa42bb829317252d962eb86748aef0acc5a18127280a060c0be8a6f185a05cc0bf833d0a9615141a19403043e086c5a98b650aee16bc2c3859317162e3c37993a907da142c33986811876478aa01c1731686049ca0282d1247a1b3c5549403022d501e0138116a80b05f43448b93a7fa2e4aa01cb4302fa049c554818314de009c5c553cf8bae175407146a9804a08843544b4382fe4f3c5a1817f0a8a0cf433986751156229c2a58343259216ba9e7c651155215449e754018bb22cf29e7cc2d02fe060c52d93cf196e2cbe0138b2ea7ff00dc0128cb6a63705f40bf8b8302522ca2595c17d02fe2caa97dc17d02fe0604548812915452d065a08127172530ee09384e317292aa60be817f03022aa40938a94985b151419e862b0ce6060c0be817f0a960d0c0c086f30d0a4fdc5c28b8114fe32845938ad30a1e138c9ff821f0442086c6168bbd18764bec2d985650b26327c6458c97093e009c1f6807326354ffe0bf8b270a8a0cf431586731942138c16f817d1702143c184818115a6060c53f868502e64ffc64583ed093a1d429ffc18115a60a3c1498bbd193e4ff62a583430aca16ca9fdc5870b5d4fe60738285257605829fbc17d02fe18cc3178c3c970b05f40bf862d16572cac5c253f583f64af29f9c1dd031d4a7e020929ea7e305dc0ba8aeca7df144424053ed82f205d422a80f0a5670d2c1be92b2a7d707fc2c5439d8036007c1ce4d099a3e092c68453e9891e141429b443b806a030221ac435087615329f3c1df229e074a9f2c043000d4f8e38c8192a7c3054c07753df85e2088c0f453dd8b7615ac3274083810607529edc56b0b6e198432653d987e216c29ebc72f0f0208f42008241082a03829eac1ed12594f4e2388370a32710048c98636a2c70d348b1523583c648d29e8c20b012d4f3e0c1818100614f3622b915ea7971154131915ea793067c2b3514f8002453c11e4cc18c1a177a36fc03d19810c5e18b83190dbe49129e3c50f0612057a9e2c2df0cb54f0e972823ea6eb0d248c2523b89ca14449ba41ef8972100a0f6c1ed067607ba244c293093e045491d80aa890b122429d8484a7830d4c1a8851707ae151c23f53bf80e20c140b053bd8526181a9ddc349212d4ee625c8400a76f12841ba517387fe45cc1ae53b58b624ece1fc8032a76311541ff53af9d4642141de9070a75b105406f53ab89d219ca9d4c5510c9e16dc33a44bd8f2612f29d3c595274b08a42d953a3853209ca989c519262541d683a837f20cd0ed61f783da87630ed42a183b0a74317ec2ff84a30c514e7e289851708254e7698e85f50ab9040e18981030a3205c29cdc51b0b294e6611582e306894e5e3c383fea72b0104003539383060604017539187e2164c11485b08f6f1d943db538f8a3205aa9c6c30f0a2a05b2906c01f24194cb6131932ca5c34b842fa91aea71717dc97053898946189a241c4a1080a120a9c3c0c908ea16f420745918a32040c189816c8aef15dc2c885aea70b16bc9c1c6730ada476c33a538188fa0dc236fc6df02254dfe2558628a6fb139c2768410859315040a5842d01c2037414f8124858f0b1c19882c8987b4d9c5ca4b2b82522caa61dcc3b187a18b461c47c7a2de1f1a90ec01f243a0d728f8c50f061247c29bdc3090d014de628783090ea14dde3fc868096b72cd45c6812719252d4e5718b5b025a) (ReplayFast.packedGroup 6 0x6040bf8141152a060c52d8157164e33dc0be8af7025e083e4548023230a05fc0a088a90a9d055e0aa852f02fe0504593817d15ee0bec0c18a5b0aee15241a0817301561aec0ab820f16821894299926127b62c6c65682cd065d083e0bf81830282296c297817d15ee060454a8341066e122407280e704ee2c7a0abc17f0306050452d852f01561acc3fc86bb164e05f457b82fb03022a5467b85e5041e2d0424481570cfe1bca107c15502fe0504593817d15ee0bec0b985330fbe0cbc166820e8fbf05fc67b817d171d14ce0c0817f02822a54145820f862e2c6a0aac52f02fe05045938cf702fa2bdc17d818314b6055428f85330de6083c54180ab0d661f7c3fc934e950706040bf8a9503062cbc52d47df8a6605fc0a08b2716de0b4c343817d15ee0bec0c08a950aee15bc2a4834102e61ad435d87ed065e196414985c10c4a2d02107c17d02fe050457b818314b60d0c19b806d00e22c54107814102fe05f457b818314b601cc59d80710b262c52299c17f02822c9c15e8cf682ab05fc0a08b2716de05f467b81550a651b8e0be817f19ee2dbc0a08155164d14ce0bf8141164e0b4c343852f02fa2bdc17d8181152a33dc2bb856f0a920d040b9865d0fd61fd43fb87f90f0a0a4c1458b4116361bcc287867f0f46179424c94010c4914be0bf8141164e05f457b82fb03022a540c18a5b114e22ac67b85770ade15240b985330a520fac5ad85810aea15f45b78b0f0a5e19743fb8785051e0a141498b05163e2d042b2939c8a5f33dc0be817f02ab18bc379414199ee050429786e305660552371c18302fa33dc0a0812714de15dc0bf8687172a15f42bf8b8d00d60134655452f830605f467b8141024e29bc2bb817f043e2d4c2c08b8d0afe30ec5b782d10ade2d7c3cc87f50dca051a0aac17d19ee05040938aa90aee15bc0bf8155050a0a4c1458b7516822db4379831716de30ec2a893f70f321fac3fc852f0a0e2e442fb8a828a5f050433f85e515050c5e2bb8549067a151493085d727ba19c20aac18302fa33dc0a0812714de0b445548173065e2e4c5c5414199ee15dc1a0818302fa05cc0bf854b06860cdc0c089bb13722e045698a7f27fa055418b852f16821a2424f86e30de60c2428787df0abe16c42b48141192e4e4461c8b2d043601c49fc8275163905060b98cf702fa2e040c18a7f03022b4c2978b410d12127c18b93fd02fe15dc37983090a1e05542b783e700e6050410f8c0b0afe2dbc27187a30fea197a0a0c69f0ea21a9c0a080a88dc705f45c08cf702fe478c37147e18b7646ba371c52f16821a2418b815527fa060c53f85770ade05cc0bf87e10f0a1b8c3fb8c0b0096331c035857d16de1fee271865e8fc30604569852f1682127c344815527fa060c53f817d170233dc2bb856f02e605fc10f8c0b27fe16045b78c930de6138c32f83eb0a1e4cf23efc6890ade1f843058ca10fbe15fc3c2821f181514be0aa818314fe06045698549068214bc8fe8bbd006e0094659452f82fa05fc67b8577137226ec9ed93270de50c5e0aa93fd030629fc0c08ad302fa33dc2bb856f02fe0cac149828b1682314418b85d716de1fbc025804d181616045ad431783022b4c1498b41051e2ef42a4834123f905560c08ad3137226ec2bb8549067a15142e08155194219c418b828505262c749708b40862f060c53f94071816087c9fe8cf702e60c5c297852724a61b94a01832e862f060c53f94071816060456987fb191505560c18a7f280e302c025821f03022b4c0be8b8119ee138ca048b41093e0a4c3da8155062d50262e0818314fe501c605821f0d0e4ff40c08ad319ee15241a08173280647f45de8c8b051e2e4c19754078b824ff40c18a7f03022b4c0be8b8119ee15dc2a4834127fe2dbc34384e30dc60c9c1108bbd23fa16045a08c93093e0fac0269245232e1b840ab94058d9e044a371c18314fe05f45c085770a7e152c2c08c9307d6013437186a7015201b403880731872325c2c983da8dc7060c53f85770b02324c9fe86e3028d4ffe2bf8576a7fb15dc16d82df181615fc65053cf8cbe0fac99e538582fe060c52d8577043e15fc58653838afa2e12351c3eb009a1a8c3a7513f99ee4dc42bb93db0b8215bc0be817f03021bcc9e7817d02fe2bac18485030306295c97d8549068206045958b8509aa195c3f587f90cfe1a042f285870c4e159489f8b00a6e315dc9ed85c119ee15bc2a48341030605f40bf8181025a04cc5278a8b0de618cc28082fd196a2bec16986590fd61fe433f86810bca161c3138565227e2b8265ac18102fe4f3a5a7c17d02fe33dc3798af705f62aa42e08173055e4fdc15d85d716360a2c3a491c1049d2a0e0be817f19ee1bcc2a483410c4e2aa42bb81830302165c2b28037169e32d4012802b15052d3e0be817f160a049c5a75327993e15241a08627030629fc0c08ad30aee165c2b28bbd227f00dc0128cb5996e32d433b8cb0993f152c1a185b50c1a4d1c2d84c3d8ad22cb25a0ccf71682327a5b7ccf702fa05fc61e4b4182fa05fc5a04b1d99ee05f40bf8c7316de04a458e469d84961a741ff4d3b8b7a11c42094c2d8ae615725cbc6770be12e1e26a8631097d2dee229913e96cb1b949004b5f96be18c43178b9696bf2e1c5c04b13a6e20cba2bbc57719ed1956993879a8aef15dc0be817f2706))) (q (q (ReplayFast.packedGroup 6 0x1fbe12587df857612e499747c3845208223ccc41b0de51d4e22a93e5272d1cf634293788de70d348ee46e38d0a46da0abc49902ad1a7e0bc869e8d5305ec35440838082020a35ec17523e11ae602192bc82b30a0c0ac410b82f6042a351c04327e919561f293e88c7b007c99a45f58d121ae22f9c2df0fdd15ee1a4921e8aef006c9f945498696001a299c56d236914be34387c28423175c1084141893e0502294c4e32789070e22083628383070c19f81c08a07127c9de44d581924d92241c511090513362dd85fe8997138c3cc44b3854a47f21eec34b27750d06153937e8647128c9c5431989ee498a18bc019070a0d72157c335067e09ca147c4cd0a72132a108c2ed054219c42a08628841f088c104417d85ce18f43384159860e124c07585ed032a055608a826d0e7a1b2a0a0c2930c11008e0be817f19ee008c379410b859e087c3c24023821633dc0a08023025a05f40c0817f02662a2c149849f0306293c34485770ade05cc319850105fa055457d84d505a619743fa87f70f461e141f5821f15de16045a941558046050467b812d02fa05fc099857702b2134c0aa41598aee33dc0a08023025a04cc0ac82fd0a0218cc085817d030205fc5458293093e22040c18a4f026a1a241a08173066e1d3429b87f90daa19fc2f285e915d24d9c08a80e504ed05660bf818302fa293c1f581558afa2bba011c14102fa05fc67b8577004604a437985010306299c26b810b25f6127c344856f02e61a8c0a08cf7004604a40be817f0aee060c533812b09ae042c97d8293093e2de40aa820e82af045c212878b0d9905560be88cb03064d9c5334023828233dc0be817f15d6060c52b92fb02aa008c098889124dd05560be817f19ee15dc0aa86f302822bac281818314ae170408592fb0526127c344856f02e605640ab8323043e2c242c0857f16464f3c595415782fe05cc97d818314ae05f457585030612055c1f5821127062c8a0acccf70aee05549ed8141096612c49278d3882ab050467b81550252140c08592fb093e1a242bb8173051e056429b86d5030605fc52b92fb0526127c449811682b3050467b8155025205fc0c18a5702164bec14986890aee05f41f58b230b022c2410f86f306120564108428f82fe13542698b2b0afa2c8a0abc1570a6e1af40554211830605fc52b856f02e614a41f58b230b0215f45878b2b0f0a1fdc32e420f8b022d4c16d804b245905560a0817d02fe2bac26b818314ce042c67b92fb0526127c34481730de614040aa8b7682b30cf42a2862b0ce22e120aac02707da1952085c14119ee15241a0817d02aa04a40968b83021647f42e0815519ee0504096812902fa2e0c65a8b2b05be135c2bb856f0cbe1fac3fc817f0de62e14280810b0a920d040ac83190cfe17942b2862682b317040aa8cf7028204b4094817d170632d459582df09ae15dc2b7865f0fea05f40c08aa30306299c5c98b768217050467b8155025205f40968b8303022a8c0c18a670aee05fc5a5802502164f6c65a86f3170a4e4c65b410b99ee05040aa812d030205f40948aa30306299c01282211706233446485770a920d040bf862516860564056804b009a2d4c5bc85830af6157459585f50be616ec5af8b7f021633b20acc17d0306299c0c08aa3004a0a3c35b86cf055e2dda0aac14119ee15dc0c1817f041e44fc0ac815504224bec52b83dd062e0fb45904317830605fc52b8b01004a088418b80aa87bb060c0bf8a57160200940be8aeb06821524314806d02a601cc592853f0306152c0c08597006e0f74657832188fa0dd218bc18302fe295c5808025051e1adc3678b21055f127408b4211868215240a0913f0c52157c67b8577030605f40bf81810266293c5458ae1051e08840128597006e2bb4658849d07da0abc38a81b504224ca4055421182fa05fc1a1833700da08041088ae4855f05fc0c1817d149e0fb40c08a8b093a14fc2a586bb0e8a02ac1c5806d06ce0ef41ee8af0841f05f40bf931b02662be20acc1410a920d0489f862482ab05042a4834102fe0554594913f23f905560a08cf70a920d040be817f02662be49b891fc828315dc2a48341030605fc0a088ab114e296c0aa8221160a05645a091fd0aca327c3134159828205540bf818314b62a0c1108b05064e05f457b8181152a0cdc24f8159022a03940738753163d05660a08155270a2dbc0bf818314b6087c58685770b022cd426f83230ade1b343f686e30cb9055e0a98159245e04520aac17d02fe050457b8181152a2c9c67b815502ae054c1078321059a2c6c18b8b41093e044c0bf814102ae01b40be8af70306296c0388b15164e33dc37982af02b20bec36587f90a5d083e0be817f19ee05040aa815715ee1bcc34282af02b2054c59382fb03022a542a4834102e6083c34f8b410a661d1c91e87f90d9e19fc08a85e5093218942ea8b3c8d3f127c149923e841f05fc0a0817d15ee060c52d8cf7164e04bc0c0820f152914be1a183370d02161c10842af82fe060c0a08a5b02fa2bdc0ab8cf702a60554593812f05f6060454a88a902e60cf42a2862b055e19c43798685169e2d0424f8293247a1b3c9b3811482af0554297817f02822c9c67b817d15ee04bc17d8181152a060c52d88a902e60cf42a281570c560abc33886f30d0a2d3c5a082930d3e1a9c9b380aa82af) (ReplayFast.packedGroup 6 0x3c008855d0b6a3eac20d8b0084db091413685691f521f847d7873f1ee94bbe12e87508e7f098c39f4cad88364bba39fc2b927d109b69ed8fa6848b519400f8ef3018a4cf4a328001003a007c0078011195a15742dd85b5048a51ac00780110aba16ec7a342458bca3b5c655841b1dfe0aec25c87df277246ec12287810f0e1b5c39a813b047e0c04136873f0dca491c8c94cada8ca4cf46569455003e3bfca35c2bb097251a600f801d00020d2489287af228645d48b186d72282096c20c813b0fc608f2a2ad465003e5152656d465003e4f6c2b58caca8cf1e3c22e47ef88361fbaa32cb6d26791f86008800f0fc150b615c80412859518e15c8ee8a8c308b45c951f7a3ee181a0e8c1fb03be010c0e8545f84ce50d2a15c26304ce41429edd3db282e50aa9edd3db1f095176125935a9f63031c7d8545b818e03147a753f3a7e61922a25c03f02a6512c34b47bb83be010c3dd5215a6b6485420a9264a30f4f3c0219186a7b74f6c1a4942b225a50ac00f834903be516c1b991f11f520f44739545b83f644943d587a9224e445c8a681cf033a08dc0c953dba7b63dd2a06c03f02a6503434b53dba7b650aaa2cc60d0ace08cc9624b4b8f56445c5a5545788ae099c3d791430d8a45b43248133080551560628eeaa50f00749435453818a3d02a28c0c51e89513e0628f10a89b031477352658c024992a25c6c501ed2e5e3d787cf172d512615c8d9aa88f115c5bf9304a88b16d4a1e542ba8563f2aa21d19928830584a1fc6ab100950f630685e09dff031477f542ba69a3d8ca158fd8a87718342fc543987a20dcaa1bc2b91f0150d677382631efd50c63289430a867099c9a854318482178a88dc2b704c6446a938c26324e150be23e8376a84b069ca12542da30e4622947c263251d50ae1a493fea787098c9e1410b8506042a1d5c3a3075550a60ef81d0a84f007c1a48a5aa6c3067c9b054258d364d02a11c3cf07921532a10c33503d5507e0fc934aa83b459c95c541b88ee0f341b84b45968a132a5b6c04316d9506601e8df6a3e301048c291f0993f0fbc64f54178086505600f8b6ca82702bc03254118cb62d14923540fa7ca500aa06c6d90279502e1e89136a22b0adc88a540986220822a03c153237746ec20054038f0e4bbaa00c4570de54ffe15b926ca7fb098c8ad53f9856e48129fbc1f90d210efe95b83bea7eb007c1a48cb4a7e704c420153e983f61a429edc34922594f3e0ef8ee4a78b099c5cb51b7869246da9dec4c50c9d4eee187816ca653031c9945397818a3c5a9c9c0c720fd4e2e3bb83c2a70b031479e53838ed21dca8afd15f047d3dde0638f76a6ff077c15b8ee50e3f1c7c8a34f49818e3d229bcc72504054dc615c81d49dcb010c7725239828248e408a5327818e4c9a9b6c0c7018a3cea9b3c0c51e854d960e4823ca69f010c90f4ef3818e3bca7a5c0c7018a3d2a9a6c0c51de14d2600f801d1c114cfe0639002a67b031476e5337818e3e8a99ac1e103a548fe0a9923e9e9303147a44ef3818a3bca997c01b007a07743455329818a3c62993c0c51dbd4c6e28d816ca5d70ee497552fb834e15da970c41b27614afe01d8006a57b007401e921ea2ef115420d9177188d4ad61a5854ea50f00ec8c2407f80fe467c892515595ee45546765281818e4192931c13d0db61cca902c1f9240949861a583bd04021ab291fc45901ed487e1a5926ea43b0ef40ff81530105485e13191fd834a1c0638081908143028401951b7803e46da8f8c721253d1d8e0ff83bd0ec5478e1a5933ea25b077c15b912ca0df3e6c15b906ea36f01049374ced834e33b28afd2bf0e5944fe8c686489df702bc0174ef7a502322a69cc0011a713b9615b81d29dc3067c9854ed7818a3b5a69cc45506964ad267bc7991ed533b6131819a998f03147724cb7a6924d3265ac03f24dd03c607880f7050a045a659c0c51dc132c61be8d94995f3f740d68fc4995b031477b469d88361a72655c0c51df532863bf915f0d8204bc07b469988aa1a6264fc00901764cdc05d80308fd31cd43f44c978a72150c1ea4c93844e0d12645c45506dd314618a816c988f11541b64c3b8a72150424043ab875615325dec51326291d5600f83490ea92e56117823500cd2e4e17481ea9723095c17580dc971f129406e805500612e360bf818300c52e16170825697070a7c06e473d82ea1cf25c0c14b01b92dfe8ae83fe96ef0dfc90e4b75874602ec0334b6f8756052c0344b6d869249ba5b5c04324dd2d9e15b88ca96bf0b9c8d44b5b988e2d9c0748aba96a714540b54b4f969e2dac0738ac4969f03b40758aa09153031c2168759829603820f3c75d0eb21cd43d3823b1152173a0f2c1e703ca0d1258ac4a11629174694385d08d3b092c00f83ff0d3a1df48a6913b032615c49a64b4b83f64b025a1c1fb26952d0615e9114965f114c3794b2b824200d2594c4a70c412c9612592fe964303242318427884e103a58fc01f163b0d249f24b15894a037a587c35d242e0db2580cb0106e9063e0d3801f06924d8c3d9926f0dfe071c0c74b01888a1bca57dc6c101e52bde125936c95df49cc1ae4aed888a4aca574c5490f652b4e00f926e955311549594a838572232a52dc043056e4b948a348cb83be4f8c9f348ab84b217fa454c2590c0217f2449c38f269922461bf81a52439)) (q (ReplayFast.packedGroup 6 0x9b67fa81390692007ca1390cd230e4324330826d082a3ed2136c56b04d911262dd84650c2617e2136c60d0b76198412e82410892007c11d924b0e66075c3ad88930b0907f628b85fe827304e41a481fd1dd2413a0fec01f201d04e615d84b9027209b40fe860d0b6a0aec9dc87870e6a08fc224c2590bf507f620a81fc86bf054c472426d889209b420d835f209509b615d93b904da1e1c39a823f04c650e474944499fea1fbc86641398272440c09c90cb20920d7e13192ed244509b615d84b9007e501a09ccb1d0272106c20a834909720aec936904b03fb16d4a1e8fb50482194411e87e90c6d04e657d84450abe04e40fe801f06ea40020fec349281e114422483491a6a34cc02182b727ca1e1c3ae840106be0d7425883e90f3a1dac1c5826d0e421ccc7729131047e08f416a821703fa4bba09cc451089212e415d93b90fbe464c3c0877d0f0e1a1c16c86d722761cd411f80ed1e6e04e258ed11b209d04e68dd81390002138c1af835d07d2465a57dc34923b909762da8cc080f301e412e933c8f2f19848dc46d584ca4ae2362c41b25291aae19a82c08833007c8b944178b6e51ca18fc0c51e59097603c8b6d003e4d3203cc0791a722c72078c11715f501e658e84551e66097431583490de61ebc2a7926f0832105c362916d0eca4fb42018c8b188e13fc1f2837f097e1e5c3c986d50d561d34078831f00f2057a79cc2630f5649bc8a191170396067258ecb1d1f3a3cce7998d3916d93cce5b6801f163a3fd277fc6c5026603da650c4551942100a76bc04328d914de2f185dd0482180411d922b0bdd113e15b944686f30df40d3870a84bb0de412e8fae86f309741bc801f089e3b5a25ac3490a9e1d94229836d06b61bca227c379003e097458e8d391ec103be0ba817901dd0de612e933d04ba3e14227845504ba0d2415c93510a9e44943d986f304c21d94363916f23224e5420c8417188e4fb4201837f06f212d431a85370daa1aac0af80f08c6b1a1434386349957159c39dc2330b5d113e58e8f9d04bb1cec12e844f003e3bfa31cc45307fd113e31c825d163a113c39dccab1a721cea655c6390e752ba61a4801f00862ba239dc25d163a1cec00f90008e77097458e907d06923ba482046998eca45bc623835b2761113e0628f3884bb3ccc12e844f272d18e6021834915d1113e1a4869884bb3ccc655825d089e0d2425c82bb0c723d74a27444f9e6632ac12e94170b820aec25c834928d249bc8b187af228632d401d84190db245048b687e704b6097c11e81ef0c6e1f8c22782d9027209440b086f10e7532ae79984b904ba45d4a0b8caa84bb010c15d84b9069211542019209240e1e0412e8261003a1b5c8939191027644c45888637042e1ed279bc349003a4afa79ac16501313cce7998b1d1ff93cce79980c5163a0af477784b9163a002481b804306923ba4131801d00321cc411f81f103f21ccc36d813d1c0e3644741815107bd3cce7ef82bd06922c7400f87ef1e6a031458e8011001e0d2481e8f05225a45647998c3d1e6d40f600f8b1d06923ba481b4f35818a3cd27efcb1d1fbe3ff6a0b8fd69fbf505c0628fde9ebb16d47ae91629fbf2c747778fc90e7e3ff27dac5b50c1a177279acf351dd240f27aec4150f5e45043f3823d286218da779c26727992c460218b109a3712e48684b1d87f62c725bfcb7f23092c761228ef31eba2c749ed80430692346c99991250db645bc8c88fb508ae42243f0908b057a4ee425c813b0c6e106c66385f2963b4f6c1a487b3163a007c7ef471d8e3a0ffa7dac1ef07fe422c20d9477210d3d761228f849de709149cb4cc786924a1a325c3491dd10916122801f198e0d243258ee91de5192e122864b003e331c1a48043056e51e4a19464b8c963dda122c245198e099c325834922d13bce3259336848b192c1229012998f192c1a493271de6007c5b54b7f88ae2dfa659c29704e92dfe363916f27e5192e5bf801f1eba0d246598ee906924f6c7ae8b7f1966331c325826326a251345a58fb4a89b3ebca2a8faa998f3d746598b7f003e0d246638ee9808633de15b93c2998f09147d64cb396fe007c7ae834919ee09945b593db069232cc9a88ee928ee51746634cf796fe007c122834916d651325bfcf5d048a0d249a6900d28ae3d74122900d269a115c13193db1ece0d249a88f6f28ee33da325c45708362dfc325547b806a00c411881bea8db115c1338697240e1b148a080f702664c12a2ac011001e4b22a00c04306922b4c7e94f5da8aa3d74a0082b728da50cc13384572446413c9ed904b28ee411aa19c245209948562db9214a8033d74a2a824527b60adc806826708ae4c14911873322de0ffc20d9007201e51dc8054f5da8aa09149ed83491eba3dfc7bc94011efa51dca198f80a803106ca32864a9f6b3ed47dd94771f7d4856a00826708ae4852a3cd2e5260951de008800f0ad6476a774c0c51dd151d63308644a8e30adca3854738cc2178a5aec15304022d728adc26522b551c613293f6a2bb0aec9dc915d22a13cfe0628f3ea67f13140115291807e3aea136c349252109161368245003e4cfaa37c15302790916a37826d056e010c12283492786410aa37c26d266d51b620d914728cb1cd4a01426d848a09b4a32801f056e0d249368fcaa8cb2db4136c26d28c951ae0ff81d4a8cb) (ReplayFast.packedGroup 6 0x1740f4405981a201640bc817b02ea290454e805d016a22d2068c0ef02f205d40a480d310a2214c068414981de01640bc817b02ea05240578b8714810526077805904a2032c06a88b7016e052439c48b782f605d440e881f00251ce60ba83651176154439c835711a62354009473991ba23640094551919e2344009425181de05d40bc8ffd1546071454f8aa110a621448b287d922762a6a077c05902f205cc0bd8175001201140778251148202d40438a9f038a2a8c1728f6120f909460ba80ef00b209440438299016a479c02280b702921ce401681d70232034c06a836504e60cc48e8814f09ee154413c88b711760d5c5a685bd25a922ee65f81dd19fd22de5be81c516c51ce65b081c516f109460778059008a05ec0ba88b705ca0bcc1758a7104a20c960ef81e1197509460ba817b14ce07145318a6506520c9408c80d50fb229b452f85c9246606143f8873904a122de298852b02f605d40a780d301aa13d427b8a6514da29ac53885710b9248cc3f8878d084a0d5c53440ef80b201140bc817b02ea03bc5208a6105de29ba077c059008a02d407788b585de07a2077c17902ea2a7401680ee829313d41d780d506c503be0ba8179153a00e412c80ef02323392077c175168e22ec5ad8d0102ea05e454e818901a62d4202cc17504b2457c02c8149005a046406980d5116e00e402a80ef11762d545ac88b506ca2d5c1ab8cbf19c633fc00d8b5a916b0fdc58f833b017d03be0ba80ef03ba32e445a8b491186061c5ad48b582ea06140c588b516b503be0bb817b02ea33bc6678ce11a1603ba45bc05922be052401680d301aa032c08c817504b222f44668347069e237445b88d1118a06146778ce119fe010c1ad8b5a919b05d402c915f0292032c45e802d01a6046414c8013118222cc157818523ce33bc67d82b7081922f645c88bd0025103646488cd0025102e206840b0b7a4a0a0a4c14902f605d402c8a6122be096408c80d301aa45a48f68a63038a299c172814f19ae13d4535516982ea05ec5328a6102f205dc52f818519de333c670804327c2342e361919f0dae471403e414982ea05ec0a48ffd14cd335e0bd817514da0e3c534836506ae335c0fc8d0a829301640bd817514c2457c14c8173038a298c0a487e880b3457c177910314de01645c3c17b02ea207c40e931e94df05ec0ba91d1029e034c06a8a6f09ee29945368a71170e46a45334b878b9214ac19483250a4a18c432d87eb0fe21e4c39c824f056e2e1a8afc17902f605d4520915f22070bbc02e91030a86053a8afc17b02ea05e45208a9d1ffa2a8c0e28a9f0622089c104513b830a33bc15b8cfaa2730b94160510380ba494283ed31701bd2c7e02f8b1ea08b02bc822504f805e0a5c7ef5045862605a45c5c10100252da6908860a969b2da45aa8b4d208a2e2a449c3f9112541160c28d02a07b0c4c6594fdf85de0d141158fde9ffb0b948d44fdf845a00ba5add29301dd1fbe21587ee952f0a645ad4a9582f205dc54a8a970c5a2a627b5c299246d0dae1a5836a9ec30a548f24f5d856e4b6c7724f37869a4612799c6611dff15ac3234ed7a5b2010c972476b88661fbc2dc840f288a14443b584869c03036c06f84f1029d2d6e2529236969f2d3c5ad4d39807e51ba69acf911a67428c25c90ae9a073d8c67bd00f0972400a3dcd043209e12e47ba458d8f721632660cf670ca63daa650c3730909311e04b931b01352e3e1668b1c96ff0fe42d84b6d89ee053a3a0c74110092c7e27a814e963b0a243a347298e52201257dc119020d224e11a80be8fdf16e420847e9862208a41a247df8ada19123c0c4e5094214442a6476ba51617823aec14b09f11d6e2b38753846606f2387c61d09560424083870b862609d2371c29d0542159a35ec97112f20da44c0469986fe0694385464b8a0e1b8a2f9c34b230915ee2508b8e89630d3490344518d0a1af2164c0c705910ab634385f28357007c2bd41a9835606a48df4135853e095a078c2ad15520ab407881352089113e01c926e88930d4489942ad96da006400f8349055a4ffc6c542ad96da007c156801d08923f2c131911b27f20adc34890091d0a07c4a05444986924ffc70042ad96da007c7fa426d8a76131209cc2e3058104d62af813901e204d45b6801f096a3f4a078c34901e204c209ac1391a7204d2078c019003e115413186990e121ccc0ce819b047e08ec10c82ad051206dc38a870f0da6470412892e122ee1dfc1bd80f0826b04e41a4826d0b6a010c3a982b7230a10543999269287904c622a82630892328409a813122bd112613184550d2e481c77f93c284db0d2409c845108361d4a09cc139069209b4224844f08ae099c91184b1242a413a258c34928ad113e00f900c889304e41a48ed7089104be22b8b7f28da1ccc982812f026a1b043bf84028893192c826426d827209b420d84490962007c2278cad0f0e1cd489c82631fa512c6136841b02720d242278ee920991126136841b0272112400f844f1ffd1126136841b02720d242278ee9207d04be324812f28d909b609c8349220a515c8254139827209b42588fcb0eb6105420d900b1f6a198433184490c26340c96f941b0a991d6e15b826328ca08fa309d45906e512c600f85bb06922c7ca01841508361144a1e8fb5048219847748b67208d11460218cf72095)))) (q (q (q (ReplayFast.packedGroup 6 0x152e011854c868b008c1a245458c924d649604329a5461bca18ec685060648f20c0c34f0a6505fe41481951049008e01181810651008e2a5854502fe0ebc1d6831d0e1a1b0c01145318b7e46ba0c1c34d24dd05fe69486df003e007465e818302fe14c236fc349030605fc18e806b0dbe49ba38ac3b90ec11c360058b8c8d8700345c64181818e06020c6c1a703191abe1a586438d36066219bc337231114fe00f81908a630c74035418182fe060421880dc8a4b005c0d29134887b106c5bb44378ad62cb21e2c445244d0d0e32191da867b0cf463c80e916e10cf607580e717110cde88c92b8865314fc19e8545066e0f1218ec32906860cf40f481eb030605fc032800b001a008e011856b0aba008c29f85450b7e131418e40238a7e15142648022878b0b0499f41ab81ba090420a81aa871b08dc0ce438b8b761f7a196c02b1495008e011833d066e0b12194c33d068616040f5431d867a0cdc160802284f710dc21e854c84ef129c945424f8706158c3db836c836b0df4587417380961f8a09bc4a50952103a080c231018503e62d88c3d0b6503d615e82b91ebd03be25084ef0a9903362b5856d25890246189810902d50226084816c810f0a0411b824e80ff3e7468d90c480b31e5425f405580b20a6402a807d862603ba02ac07d00b201540bb817b02ea293c441887f00fe021c00980f906224e8a03fc17700aa05d402c817b149e00b4570807d016e02d4057887f27e2220c03685350a620cb4194852500422b940668779012204042f280f500fe2bc4044801301f209e207ac87f110601b414c838b0ede1c5c0da81fb078a2bc4044801301f209ec198830b01962bac0e28ae281230a642af80f5012216c457a8af10b0e040e1b483c4820303343ff817502ee0154010805900fa4fc40bd8a4f015e00b45708ae510fe220c44085350a620cb4194831d0a4a09640808af10112004c07c80cf15e6040c1c6807906b6031c6618ce7007a2d6a080c0cd0ffe01540bb817515ca01640bd8a4f005a2b849f885350a620cb4194831d0a4a008409b87db0c122be408081038ede1c5c0814101871604041b485f715e904de3898103836a07ec8cc8afc819b05d40bb80550042016403e93f102f6293c05b802d15c202d40668af102062bf2066c17702ea21fc441817b149e022400980cf15e60334048c87f11060242066c78d0ed21c440bb817510fe220c29a85310a560cb419481b7071a01e406680c7083e2b9c1258d1c82071da43eb805502ee05d4572805902f6293c0168ae100fa4fc403682990a6a14c4194831d0a4a00842c481010bca4664400877b078a0da457a80f50bee182457c410180fe0e2c2af856115f212ac98e407f86d22bd407f827880fb01540bb817b02ea01f40b98893149d01f602c807d00fe0c4c07d851b02e101fe03e805900aa05dc0bd8175149e220c9f8887f005a02ec05c8ae100fe02462af856115f216c4255858f273901fe0bb805502ea01640bd8a4f005a02e49f8807d004201fca048ae503f2336a03fc17702ea2b8429a8531065a0ca40da870d0e2a1c943a2838b06ce084c0bb817511020ee4196831d02f6161c2c98ae50406010403f407d80fa05dc0ba805500b205ec081810115ea03fc05c809081eb157c2b08af90bee4e22048c17502ee05e412c940915ca02446658cc9008603d436186d7026e0adc66a4103949e040c52c407d888a0dc402a817702ea05cc9f88af106d233640bd817502ee09dc020807d0d5e1b646798d17056e04da13bc1f91a1905ce02c8101862603ec0b4405980aa05e40bb817515160c4c02c816902ee05e402a884d109e05d4545810100b2004c01c825919b633d404892e91a3102460fc8d0e80b305dc0bc8055109a05ec51f81751516213c0428b8b02ee05e402a817b147e05d4545808b151e016454681c515220c4c05a817301220d14173938d015e09dc19282c70b764c92048c17702f201540bd8a3f02ea2a2c0458a8f00b22a340e291f5152101660bb817902f6015451f80af00b20ce442f405982ee05e402a817515160c4c0bd8a3f016a05cc1a282e305e202bc13b81ed02da05dc0bc8175151605ec51f808d1526022c547851527ba2a6454a925d0b1234f202ac05906260154048810102da14e40a7833904e5024602c831300aa02441758173052a0d1439c80b502de14e40a7473990b60164175817902f63ff41898173052a0d1445d8fdf116d024642d80551c0222f4429886710b60164189817902f60b9413987391032205445b809122c91ce6433885b0e72016245ec86710b6015402c831302f205ec45e833b05ca502445b80bf0a7a05ba45ec85b00aa380245dc225005d214e42d829700691ce6045808502f2094439c8853002522de5228a43038a291a433c85b00aa0164189817305de3f7c42fc33f03d1216e42d8058864b0c9468381dd1989216e07d8299062609ca02ac0590626015414c80ef81f609ca02ac059062605e40bd8055015e011440c802f102a004c080816d0a361f6489b405580b203bc7fe805500ba02e4189817902d20404a0482510e724114429c859038a217239cc85b038a217a128c86510ce004a077c059062605e40b9817b209e00bc52191ed148a07147fe8a4681a30c4464940cb845a07a202cc0ef01a201640ba80cb117a22dc177822d0293) (ReplayFast.packedGroup 6 0xb8414885f5001601a43cd805114ca07845318a4a94cb26fc2b889b094c7077c15c8e0294b3194c4da4a4b83be38424dac65b0572388a028c79b0bea0a44005806902560e44120892d128624d402889b506ae24a24dace310ca638d2028c92d072a0144857906315063fa23cdc5550bea0a442c28391001e037414f825705c21e6c4968935124a24a41ab90bb057241a23cdc5550bea0a442c2800b00d20e44095800f01ba0a7c12b82e106760cc42a0879b136226d40298e5b1c5a388470b87c108361894728938704e637bc131898e8f37150c29c82870096014c41980c302660464093816d11a50a1e72e82b91c4104ae0858391001e037414f825705c20a442fa800b0aaa221c45388a1111e139c0348585117a0a1c0958132850f2adc26088cd1cb638b420d8e5082671e6c7b3412b919a397415d8e2082170e4400780dd053e095c17082cb06760cc414885f50a8614e4267855900161554256841109f21934095856f16de0e946818d35050e221c45788a1111e296434386310266197443f87f702da046407d81bd01862234442881b05ee042a143c5590722003c25684110aaa0a7c12b82e1052219342a0800b0a721ee468185f516de15bc19d83311496293c4928a5902520a1c206862502da03f407d85fe94b33eac20d81dd1bf1293e096875d08361de2525ca15136a48043188b448257003c1c880dd053e095c17084ad0aaa1564148864d06760cc42fa8539149e04ac49a8a15136a04b43188a3e82570a7c2aa825705c2156414884ad0c9a17d40958943137e04b4525412b853e155412b82e10ab20a44256864d0722003c208833b066217d429c800b14b224944078a63025604a4206816d023203ec0de898f11fe340c3dc8187032a4602531ca3f14c318b44e04a598ab2003c2568411025a1d74318877908360d8c7cd4a4f801e12b42aa85590c9a104406e8887115e22844478631147e04cc43f816d023203f40de88a5110a0ff48299015034a3742525ca3f148f18cc51d4a3f9f72077c7b747c1937e26f42e189b48ebb04b47e082b91f150a1e007800b025204b4206816d023203f407d81bd137e26f44da89b7131e23fc1fe8287034e1f02370c1df1f6d0a461c8800f05da13dc1488b8304ad0a4627484f30ab20e44007841109ee17d412084cf0b82175c33586630eba002c0348365058e340c3dc8d350dc21e6c148884d11290a4616d812d136226f44da8053092e0a4492246e18dc2221a465c92d06ae24d2426c8a106ae2262370c9351282249424b920105230a44370479b83ba077c6fd42918fae0d249af8291034e182a3aec93d145628344f688a705b6125c02992450dc21e34212835713a51a96025804d125917d635285f509e613dc335884c8d4b0ba41c8800f23660cfc14f8b8103d117d617483910bea12b4352875d0df51a961178581172517d635285f509ea139c45345f585d20e442e085f5099e1bec0a588cb114222642b7879b11291a9617483910b8217d4267813f0d4a28bc50a84e713e61bec465856f13b21e6e24a83570f4a10943c687728d4b17d4156856f045e2e4a2fac2e900921bea2e7c4fd07fa1234352879a872317d41c880490b9e0ba437dc22f03d10e461c8843f0df50e4627884ed0ade0e44426c8cb03d91bee06b84e50df613c427784ed0aaa002c0078a3f0b0a0ba48d9911d066609fc1508295109a292c523887510f2491c37287f5099618ac31882c304a1292e5158a35248e1b943fa84cb0c5618c416189bc948f133c2ac8555093e291c48c8a4b05821932525ca2f058626fc68187b905a206949164a478a72133c16f9247245a1b8437286cf0fea044c26580e50c560b0c0b68a471342039c4714a478c5618c468187b9034a23fa426c4cf114e22bc4268885115a291c52587f10cba0b4c160888e9497127c367811700562252523c62b0c620b0c4474a3f89e213b472388cb80160194a3080688df7156496a45f58a8614e413d45cf8aaa13bc2768585072228fc496900709e2221c02884e5127a105412084cf208e420c853839303261bf437d916f22821e9c21f90f9085a035c57b90e510b2173c2fa84fd07fd1a762ac85551c52387c9a48a8311963934155864c872313c451f888709de250c16f868709ca24f4276892d001601a412085430a7210fc13d842d01ae21645238e091c9238a47218e1f0d3a0e442498aa4948f15642aa839500a2418c7f490ab1196194c155864d215d28fe00584f109da01a42778a3f03c2290e0ef8e08947f15542c2800b00d2271672388cd83ba401a461c1dd1a0522f64578571113122ee18791d89107003c9db8375094612942338465128224a442c82791246220c01a8031046222de0df829d24cd220e0e088f30ac200ac440cda31bb209946da4867894e038a42fc26310b706748c680f690a7031457d484f88a61ccc8b7928c905343e412590068fd3361c6e48d931b9a4dfc6d847df9bae36541258db48fb716ec2b6864e8f6f145c1b083ef0d851e062078bbd08251a5634a81d28a630d4c29847799f660ae47c3408383f2020a3a2c19922fa0dba068c9c3138a1572011c02301a109ee011827a81df008c077473980461fa2392c0230f011c5e0118f608757008c1d5470d8046508a0f2c02303c910d601184348dbf008c9cc46c380464ac22a6c023259d)) (q (ReplayFast.packedGroup 6 0x272c15184ed037a270c0168147105913e60858051099e222c14388af09f2157c2b288ad112a126c1c844f982160144119800f074f06fc15180da87230a343b685c516d1042e028800f021613bc07042b385e215fc148c22f03d50a1e27786e68217042c37384e5034507de19d82c0834715642aa812a82171b9c272829100a215642aa864d034623dc48c888511fe244c09686311f1a092c08541a3801613942aa85590c9a13b402881a1034607dc2c28069050e06141c88924850f25b449081dd050d07de0d181a109ca014426781f71312222c4b682df074e0ac415941f789da13940d081a303120e444df888f137226c416c81f704963e144078b6a83ef05dc3438543099e003c005865f055a14bc3fb8049009a04a43c2882b081a07dc928808b129d0e4627285550ab2193426782cd0566092c15b82b9087e3f02159c5550ab2193415983910d0e0e9c45386310cba348498643a78d0e05dc3a487ed232a132c15e8142872322bc5178177025a480467891ac856b0f8c1e142b385660ad47c64133874a0d92085c919110a042c15682b70092077447f813311e50a4602882910d3a0e4421f904a8723411c2aa862f0b0a408c0eb8051056e092c1c8896d009204ca148c0510ab2155414883a709f21bec17186e709ca19347c08f710572092c4b646e780a21a7600780e08c5f01442fac00f075513e6028855509f20774490894304961724814893509da161227cc051001e155470b8585075713b407043a79ef201242a0853900160eac03481d71ee20e4602884cf0496262444582df248a1b943fa84cb0572453c38f81d28523014400780e1087e3df2099c2e30df501462ac855505220e44273864500a1042e48c852f110901462fa869d057a0e44273862f0bea1a74318810b114e13e41d380510b8204cc2b7852e82670124099469d8722139c1d382c709f2003c2ac937d0dcd04ce0f081328beb0e9c27c800f0722139c163855926fa17d434e86e7918626e234ec1dd056e3f92317c4f902160e4427382c7074e0a4445789bf145e04b451d86330beb07747b744f982160e4427382c7052213e445789bf145e04b452385f489f313e4007810b0722139c16383a70ab24df42a08539111e229c31885f50caa0eac68182b703be424a2fac391074e150429c8a3f075637fa27cc4f90722139c2fa86310c5e28c22fac39109ce0b1c53089b889f30e9c16e80510b82133ca0843a78722139c08580510b820a442fa8943074e0a441c884e70ab2155432243a7874e0b1c49243a7927a221c318852916ca1fd21c8c2910bea0e442aa83650b0a0e9c27c892d124a1a743739083056e3e9a373c39520c61b8615b8f908d3b17d414884f91286042c44382df074e2494005806900a2170426786550c5650421c4c3690711195632a8e27056e37fa32ac2bd057237c227cc3a70aaa17d414885850016042c03484f9115e27cc4df805314861a7409944f9874e042c267824107220a4402885c1001617d403485550b0a13e425686548d3b0adc710465585ba15642aa86470caa054437085710cbe1fd4372869d0dce22c44e08053050d1b9e2b882dd0c5e223c02981451c4208f402192628d3b1a7472e8053111d1b864d889f70c5e1a740f08a4a8d3b1a7414346dd828a078434ec1dd2035195632a8899136227dc469862f024e28fa32ac2dd0ae204cc32f87eb0fea1fe43728655116221fc447850f05fa18bc9bd867f20b61a8c849465580a649121d3c2c705c215542fa82910b0a042c02885c10a8618ac1608335061e0e9c4a18887128a22e429487eb0ff24fec9bd43a7852215542fa8585074e078446643a785c20a4408582c1061e0cd417a862b00a215542fa8585001601a42e08543099e391c45e82db248a1b7437287f90fea0e9c29489f2874f15c451d88eb0b5e143c2c386808217156414883910bea09042aa84f509d6052c085812b8c8a0b1a085c5550b0a1564326810b124a29944e2410b8ab2003c20885550b0a0d9408589430caa04aa085c5550b0a1564007841106ca0e9c085812a874f1564007841106ca201c49e8d0324ee34d2028c2910bea0e4412084cf0ab2003c2aa805105d613d4275814b01a6095c2c28411066609fc150829d058219341d38943127a216449a8925128223cc3dc8d030c62126416985c3034e4a221d3c5550ab21934007841106ca0e9c095810b0cab28bc46681e31a0504ae1438a4b025628bc34e8d02825715c409543a794ca1f044668e5a8217042c466412b8c6227b2085c1e30ae2340c4f6405185220e442ac800f0aaa037414f825705c2191c095810b0722003c06e829f04ae0b84165833b06620a442fa84cf00a22adc1d38365074a28bc49e89b90d0e1e6c421804b24a60a1c3728a4b0fea2962028c12b02ee042c1c8800f01ba0a7c12b82e105960cec19882910bea150429c84cf0ab2002c028937d09ce28bc49e8a0d13721a1c3da80490756018c92286e70caa238c0938779147e3304370841b0ca63e5232ac539099e05b40b7808d01fa280450e865513a51ed63438539099e1e6c421804b043e494c37287f5136a298c09388e302da046407d81bd1342244c17b82830f69298e6f9841b1bf11e6e0bb85430a72133c0618119005a09cc0b689131342238c10e82f70506049c58940518722003c06e829f04ae) (ReplayFast.packedGroup 6 0x36446588d8e8113202c6c6408782f221143ac86110c3618742e0800f054a0a8414d82a704fe0ce419980df086617540448087119a0cf44c8897113b220b43438221100e210e16089ac900f210c126433d919a014400780db01be0dcc2ac8555093a22f4160814f00920cf43268807105626cc1f39240900f229c15b8807034e362219ec0510a9610542ac800f0aaa1c9428a81090ef2191c6c08d7f1aee35a48ae8d6c810f23ec47b89031232208424e82d9004e045c36691c1010e0b0447f4089801e037c21983730a7a11fc08480890ef20cf46ba88cd1216240c1b48910919b0094015882c908b1d64308861b001e0a94150829b054e0ce419f833301be036c22085d506e623341fc85590aaa030c02e82c10c8e2112466c86310c22154007800b06e621a445e88c3846e0b0412848bd90ee22144054845858621144b588f712da25c401588071016229c0d388ad84ca3762453c2b91b55211642288fb120623fc11b888b910a36b46d7837d1b69221683a8383070a418243bcd8d1fae0e0c7ee4845908a24944c789ad030a00ac6c688479b3209946c54845908a1f040158237125206146574845900e06144918843846e202e6ce81a71b69201ea248d8c8fc723d40c2891e8fab0da403f47c191f600ac4c847b58a3211fa3b6c8fb01d6244219ec4850ef21db419e47798ef2267407388de8f37003c082837306c2218c434886b10e221cc436885106ae0da40768f228ef303a407588c68edb3c8c79883851ae50cf6242833d1206273c38f8eef034a35ca3aec895114a0da444e4759854a0a9c01a4749811e477a38fcf051e22114c78446e790aa065442e46b59246017444646af85a20b6c16b8be88d1b06143f1462f97ae13645e742b18562143c31746538466014425282a30a9618c62ce81be8c5f0adc15c85f582ba50fc33f45df8a12143c51345c58b8e0a34303453986164c3a213c559001e109a297c11d0a9513e600f876089e3118c0b644e584ea126e14a80de887f15642aa857d0c890eae028837506e6145c1d4c3c70a950e461d48364845b003c0839311021907b62ac800f081e144420841e38ab2003c23583710a26104a0a6c1a5002e1aba0a5c3eb09be02a432e87ed0d69051e1fe8d2d239504ae1f780668217003c09180dc812302440b7405182160142056c9c10b12253a028c051085a02b2085c55500a213bc2728559025502b62aa805109de139405685590c9a042c0a389b880a30144007814d00a2003c07080ad09ea0d947f4814b0aaa13d405690070b0a08bc1c888b48297156400784eb082213d402885e3015a402c801841b13ce0e441ca8e08828f03d47f282b71edd042e2ac85550c9a340a056c0510ab2002c2aa80ad0ade051c0a5810b03be24840f681e309ca13b42788065045a07ac171896d0c9a0a1e15b827b85723eba0f1c0ad0ade052c02881df12420e440f6410b829602b42b7805109e6042c0f6892103c6290a0a5c051001e052c05681470496150c29c8287087e0eac13d90aa87570d248968faa850f0a1c1c8c051001e1d62143c0ad03be051c125856f00a215649ea828707220d942f18e49072a42aa1c8c56f27aa0e441ca843f1c910e461b0843f21550a1e028800f0345051e028800f028e068e277814d89ee03820a5c4f50755042e00584f700d20194178810a828f02b4028800f028e03840a5814d09ea1bec1b281a320c60e5470f41a383be24b20a3c14709ca02b421f842d210e194c517907f09723e120a3c0ad09ca10b483f81df0ab215541a6908b0c9a0aac89e80431f09042e11681ea815b155405684f509ee042c2c2822f029622d2099c7210db604ea085c0ad0ab213c402884f70bc6051c0568051029607b449081dd1c8d02b6028800f01c2042c27c828700a202b427281a3130626242ac855512da193409686311f71042e143810b00a2156409984e50466068c1c885df054a0e9e2b281be8723014405684f9050e155409984ed021616140eb84e513062624405819f0ab225b4326812d0c621d747c6868d24fd04ce27c828700a202b44c4810b0a8215642f1813312fa14bc115849b03d20e9c1988339037e0e444ba84b30b2e261c4b8820b0b860d5c4a4903303f642f21c8c0510ab2003c9be84e70721126e028897d0ab2178c4c48541009212cc24d452f80a202b44be855909f20a1c2f189890216150449084b303ba126e4c385c305590e9e115839b85c607a21c8c9830ab215544b6864d149e34d20a3c8292105051601681bc815b13e4143810b046602b40a282a3037a06fc4ec802d0abe159451a849b051a211c16b84cf0722182c3ea9195248a051c929804913e6250c2c081ec8723211c005824b0b8e285427689f300ca013470f414580a2040600780da815b042c1198051001e02b42af83a6815b042c1198051001e0e9c085823309f201442b2839113aa02b40a287f10fe61b3c3ba81010bea27c2080c543099e0fa41cd8049009a21140808021005a21dc1cec28b022d051691984cb142218ac2728145145502b627c82d70216067c2a184cf0a5a123c24a849d1442284443b872509da0a8c51589f1037a00840168845015a132c31581458c620b1c4de40ad809a1fcc3fa86a70eea1b9405380ad073a0514020821f025a1a521c8c2d7099e1db41c887f50936127c24b86e510d2))) (q (q (ReplayFast.packedGroup 6 0x14430f854b0c2a06cc2ac800f0016155414d8339066605fc04c851902ca14541b882c10826193c6ba86e7133226444ce87d513411b9e49e82691b7105fe0fe829b23be05fc14d81fd23be1b9c15382a50c3600bc2af81b300c20a8413f8339067e0f9c421896b129601d46b28d5504963562421c221117a06544a8849d022e486436880490e2607a43f181b68dcf26640ca89588c371b9c43141b384c207f402882a7108a152c0d9861b0e2321dc40a461b84c20144422854b036623340fe431d859a0b644df41b38c3607f4152829b054e0ce419981b3010e0c7401587c1046e210a18ec00f00160ce419988c310c506ce27d833f04c20084060806d0c3607f4030805100160a9414d82a704fe0ce4199855f114e218c436887b0d0a0c0c43a809f10a2082c0ba85870b2e19d40f5887910b20b640c2821d063a1d1c38887f90dd206cc8cd826902c121d62ac800f0aaa146428a808b0582104c43a86e70c9e1ee2453c615067e098401080c10c3607f403082a5053605e401587c1114e03ac07389cf0a32233a453c9dd06061a141b984fb0ab2003c00588a7013e254428c81650a2a06544e784130e3d229e0368051001e002c13f8339067e0ccc105808b0b2e154433a81eb02c2276449486e905b208743a3461b83fa0a84153861a84c3229c130461b90c200ac4b8426187f20a9c15082a5006a186c4308971093a25e414d896b0a8e0f840fe806104fe0cfc1998827117a08848ef820b00da161c2ce80ab0c42022435986b70bca1fe4367811504c2466c4c548bd904e25e400589490136065403a8d56914f0a9c0fe88a710d200a41fc8814914f0fe4466476da0aa06bc7e7474b8f82218a30dc76d03fa0a6c19f83330c361d2c4b4859d04151db603086a903fa065414d861b13511aa63548d9c8e9726a419c8333011208dc16089c08c3701840fe861b0fbe022445e86a99b4e092c6c5461b8d0a01840fe829b054e09fc19f83330abe167410589b50c3625644cc886d05fe08640ca81791b3a369c124874a8c371a140fe806100a20a6c15383390b1221744a5830307f2168c41289510cea12744b382d90d5107f603082a505420a9c19f833311ee186c45389e70c4207f4485876d0b3a00d410588f5123616244dacd97136a36da3b6c2a503fa01844f3861b054e0a8447b829b00a209fc19f854b09f6215447d803512061db424e8519022e246c45989830d960c0c073843b0dd201b40b041fd93ce0a8415288f700c20a6c15381fc93cf186c15082a511ee018414d82a7094600d43b648a785420a9447b82a700c20a6c30b88a703fb0fc40fe48a7854e0a9401a88a70c2e186c15082a511ee0184028800f05360a9c19f876d01be036c1fc854b018611b402f89c386c2110a4dac24b1bb5229e15286170c2a186c15088f700c2014414d82a7005e1f7c3b689830a32152c1fa836106e6240c19e88a7049637324c1c821005e242c42a88fb001e002c08288b30132039c0398d508edb215400781090eda22b66b58d6f049635f230dc2a5054e215430d890307f222b230dc2a1054a23dc1538855053623ec030800f0c36260c08489110eda0b0c2f6891a9313099478a84531e31260e4228061054a0a9c14d82a111ee07f4028854b09f6215447d833f0666146445980e70602240c459890b0042002c01383e510421f94036809f02c2082c37785870ef60f0a30dc2a705360a9403082a111ee21140fe80510a9613ec010885511f6002c19f83330bca186c28c891b1166240c18180e7004e2084060806d013e058410586f10b0e200c8cc461b8ab217fa0fec0510a9615640fe861a908b003c15082768c37215447d8051001e152c28d8517123604143bc8911079f17b4161cf1f1dfa092c7ac406180a215640078555054a0a6c1538339066618743088061079e186c47d8855108a260c2a585130a36145c4898413020a22cc3bc89110bda3c7c7a782b107fa23fc48682c30baa19124c1c3f31287208449ac0271205211615282a70c360f3c03087590c221874028829b126a21142a5493590aa23ec007851b0a2e04143bc89110bda35fa30dc0610eb2184430d861d054a0a6c15383f1126924f613382631b5124d6028800f0a96146c28b8105126a218c428887301da197a49ac0510a96145c28d87790cbe1f04440c9351af1197e32f8881126b35ac0d38d6c8cbf021c32f8eeb108f06bc785465f834a197a1e7c0610eb2184430d861d054a0a6c153891b108a01442ac800f0a96144c28d851710f626a408284130ef2289c1e7871f13ba00ac04482651afd0f3e28d88f1067e0ccc1e683cf041603044b48849032a01c40128d56908b0fc4030465f835a099480c4087995e06940d7902680c3003c15082a706720cfc4228087102a21b41f3865f10d6211c42c81e900c2036a43bc02910d1211e1538087108a205415288550542218414d88630eb2184430d818506e621a4014884710ed197e15382a510aa0a84430829b10c61704007865f0baa037a32fc815044205ec13f8339067e21e434382d909be075c42c81eb03d215bc024865f0fe61fdc353878501520bfc03691df10b9075e1c7800b0aaa075c0c2804f0ae2019c2c28e0a917b069c6c940878386021a456c0271041229e6d6837d1b5d202e45e833d100e22b46d14807834e367c1be8da0867b) (ReplayFast.packedGroup 6 0x8dc67e824c8a5705e45678ac7155e2b540c2823719f50ffe55883ff0a5614d432585ed1a1234fa325c17915562b24566818507fa341229ac2d50a0e1a1429a821d0c9618bc6398c6d18de0fa41ab91ca8c5f1a1417e9377171d14d634285350d02200c4028785042e18bc3a5c74b09a613645ec474b97a213445e6462f8d0a1e8c43a83e917964e445d1453585fa0c0c5d9452b8a0e1a143a58681100614ac3178baf175a134c1f487a28a5705e4295853515762b04561835715f518be10e85070e961a0440286850f0a0b3c55e802b0c5d1d2e17e8303188518be28386850d021ffc40286cf0f0a045416780eb18850ffe342862f043a0ffc6328c5b158a313c28084d307d205e417e82cf0ea118be3428bb7179e18bc5568bdd06060fa40bc874a87ff0b5410e818507fe31c46418acb05fa14040bc88bc87ff1a1418183ff19363244568850109a60fa40bc875087ff08dc7ea8fe11fb6106c1ff87c70b952ac63428ab118f2315456c8c89178605e410e818504992ac63428507156231146258bab157e0c0c167821d02f24bc2558cab117722ed45e08af517892ac616a821d030a2b6c5588c7715f22b5a56dcc7b15b62be60bc864a9563141c1fe90131a0a17b463582fd11790e761ce8ab0956700ac08b4ab197fe2fcc6178c2b183e303460a8c27046e0ff41ab9064873b0e745fb8c0f17d630446008af518250e763428ab1156a308c5ce8c1b18522fbc0bc802b09b20fa4280922f07392ac6342850715f20fa455983e90d0a0d5c26c8afb15622ff40bc91ca95f7141c34283030bda34c48f94af9983230745fc8c0317da2bd61fe85ed046e423a559cbfb1566309418185ed02f2134c8f94af38d0a141c2f691f295e319c433985d3268d15e627985790ce5175e15085d704ad2bae184867e95cf14f42a3848095cb0fd42a54ae38abe180c0d3862103822f1a570c5130a2a027a55bc5b70ad651d221ac36307ea10d238ec65122da45042b685bb0716191c25682ab23ae10021e6c11902090ea61e683a88c93115c38e8648954b16d430685fa954715b42ca8aa18452502254fd27b01ee1b2636487d2953b117c2a54a9b8a22132254cc26910b52a5602194189527151c8e34a9182a211140864a8f843a0b541974a8d850a03ac0894a8b8252050a36fc30d0dbd1c5e17087169507144c1f7854a94e30d343474a6f8a2e1b0a536c47106e929ae198833b04111876020946a88731f6c3dc42538b6e187421c825294d30dd43db837294cf092c00d81dd2495299614a82750662095a531c231017902fe11880be94b3046452c4a618232104c42980850a2a024252cc09110a5293e08c80df01ba0bac12b829d0069292e5c880de948f0cec19f8256947f069c29f4a35946a3d1423990ce946b11c423a8f2c945f4c6406e4a2b894a0372500c5b926a51b4628386d08c2b141c30a49e78dd2057249ec233052e0d12456c5010d0a05dc16888ac918708cc259856501f1040e1f28102917b1a1416688ad8c664bc23a0c50f00f61624a214729a3321ca4101426b8cfe1d0413548a7860214340b046b78022146c28b810686571adc35386cf0f3a0cac08a4879854a0d1243bc5b9086647fa3fdc2df0ff521d628583e50f45218624a8357239121161798b1e904f175431447df81fa05b2026c04d232d0f5623283d48fab0ae4850474b8a024a6a3a4c6190a951c4e17d815e8e2315f42d746d18bce19fa354c5d50c4917162e286a91666134459a46a989a6136459e45c589ba138426b8ca6892f125c2e246378a1a48c230fc2a70956049230bc4ab054e189230ac5ed0cfd040e2828102887f10fc7fd81e11c0d10fe0ef81dd1c750f3e924865a84c316f4236841283fb0b840dbc30d0689030e8a0916d0fce08f420085c90c6d030600c801d1a81018615282a105360a9c007855900c207f406181b70a7a14ec289851b0a2e210c20982610e9615642ff80c10ef2214407688728183030421f802510c221ec1e78872887f212441f83cf104d03060108051067e1d24060870d087e06940ca8efd12d217b44af443f8e3e3bac7808f0f04962602130c1b700c20a6c06185590a2e17fc15388430a360a94150803504c21b9c3548b4f1ad90986431896b0ef222b20dbc0c300a221140d9c3f10a9505fe4668710811324f404440c383fa0144007829b054e09840d980c302fe1d6404481b70a96185c251893d021222020dbc1b3018607f43ac808902fe0184150829b054e210c440837304c61aa46d088610d7a039c28c88c082ff06cc03082a505420a6c153896b10ea0a9c152803505362664150896b101a030c0d9826103fa0184028800f054e0cfc3ef8089034e037c13b854b10860dcc4c88d91067a4d441b483610862366c4ce93ef087e16ca061c1b304c207f4028800f054a0a8414d82a704fe0cfc2af861f0c2a152c0bf88430faa00d406186e710c625ac4c8849d01b6045c09f86d10d6a1c4c0c2821d036d1b9e37392d31afd1f560d98061054a0a8414d82a70faa25ac43ac0350d511f560bf826100a2187c2a5861503660a9414d82a7067e00d43ea4843801e041428c81088fab003c0608d9d127a35b40b2810482ff0984028861f0a9618540d981fd00c2002c15282a105360a9c017817f1b3a1aa44b588bd127a477c79a8d6c82ff0a9c152802f04c2)) (q (ReplayFast.packedGroup 6 0x199e026834f06a61844311c4ef002201541a080de89df175427784428ba713cc311429b8c220bdc043804d06a20d3c02a857f0cce19bc14d86290cda08d401984fc85370a9c14d85d28cdb18442d9866b0a96198433685b1009a015404382f70afe19bc1a985530ce61ce42ca85131a0627bc1ab8a0e8ce70bdc0d190048aff08bc2bf85b28cdf199c337818512fe0d5c4bb466f926e0d5c4974667921e0d5c484464b869e0d441c183851fcd174e1a78351006a13f42e988f88347184432586670a96021c02a804d034619cc1a98325051e19ba339c5570aa6193c28985110b2a17fc313833f0b61199e043861100aa0134274866f064a198c33386210fb616aa192c353069e0d4433941a38c96021c02686110022015411485b1064a068c2a5432580221a0c18c832501bd1a0e1a9834f0aae0d442ff85110fb619bc339cd3506fa01fa337c985137608dc4d1464b809a021c1a886110aae18ec01a803306820c6411a8b7f0b6619ac2ff854b0a2e49740f890810cde192c7eb466f869e0df4831464b86a20d1c9b190208c770d3c1a8888a810f013402a8973135e18ec4c9823705ee25cc4c98905010e192c2d9857f125606147ec464b920a08a411a8953006606546ce463b809a184402a8973135e0b3414d931d0c52278417e863b045e08a449581c512a518ee026805512e60bdc48282890bee27444f085070b8217942d985b10afe161c4959199030a1cdc3fe42f784660bda308c04d0022015413b45d3869e0d4427e833d0ba6215a2ebc34f06a224dc2e6890e8ba70d3c1a888850056240411b88fc80fb03e427e404d809a015617685d6809b013403080510ab2003c13b8627104e152c06f80550a3201f42ff405580c2003c13b80510a96209c07084fb01be18a42e085d306c601544be898b12e2230434281750422188c4ba405580a2152c030862705e6209c0f684fb0c52184428b851300aa188e2be83ac80ab15642ff82f300a2155402a85b30ce61aac9d440558b8201842bc82b30cc2166c2b982710c3e015431d8623123624344818633120d18ee51889ed141a274c319c685042118460f684fb0b8217942bc82b30ab214d492e857d0cc2166c39c85730bfe0c3428886110c4628c44f68a0d11c6274c34281750421188e69a8d03030a232c494461192362434481890b0e96244c459890711fe12541f1863308a1174e00780e105e6002c2d885ab0afa2e545b645cf931625e44608949060b0c143a045cd830a13f22e2c10f1286260a2bcc233037d15ce2d9866d068914d62aa93a70b5514ae1f286850a1605f227ec40b067a0e141bf8ff88817363c7f681ad1f8d0ffe1ab84d902ad0e766a08d4b034e350a196c68525e10c962ea8b28863312ac153862685ef0a940df42c58d0a0c1c283875084230fa426c886082fb136424a879d0eea1e920b9c173065a2a020b9c029004a2b5a0a3c037187e2e9455c8c3516c629e401480e71ae635e41be8d70825b3a040d28d5a81f3038c3b68da481c706940d38dd480d71e7c2e6404d828e01342dd806b06760cfc07186290a8230b433a40e3809a051c33085330b5501ae02681470a6616c2026c147042201342da834100d60ce417988670c5101ae1a082110ce213bc27b80e280b30c0c341404d809a30b42d9833b0cdd013610881470bca170430785d50c2203e4461855d066a085419d822f045208d42b985790b560c649d585870b1e01ac0be8685009a01645f28bed16162e6c60b830702ee0b5c14491e880b317142f28173058a016409641738b8a2cd462e8bd102e62a1202cc05905ed04b66268bbb164605cc53e40598d0a0bf4319919b0ffa1fe48ca812d1606016458c42f797962cc462c8c8f05120bf4456404d80d617142f282c5009a0c9417b412d859e04b436e4325849a014c0278a5714aa29443198185201d0bde17b832505fa0c1c61c43258d0a466c3fe8325232a2c9c9298a7e85ef2a2459d8c6117aa013c17b432590021a9c3fc83e3073a01645828a73064a2e9a1cec3e3163629ec618832580a601d40544059864a2e3a026c6850bca01345868c0b17e22e7c610817705fa142c9988b8e809b1794280804d0bee0ffc1ce805887ff29d46028bf517322f8c03a8303032a1ca202cc50105fa18cc02c404d8a021a1402682fd0c660e7402cd19900b21ff2026cc0914ea2c24603848d07d61abc026439d8a0218cc0968b0715fe294c0bd862e82fb01ac2e2817d0bee102c1ce8bd316720ffc62f439d94ba09341ce43ff950e307c0b9c289030a05ca1ceca77185e30ac613817b07d60ff469b85ce85ef0a24346424d9486391a0bec2c5049a05f463a8bff038a30da0bec17d17422efc0e28ba882fb01ac2e2817d192a307c0e28c4082fb0a0452e817d17ce1a3458b424d80d62ec462f8c49186629740bec1951c29051e0a386270c4615042e9855d0ae616cc2d5833b0ada2bc20a3c6510c020cfc19c827f054e0a84152829b0b6616c42b9857d0afe161c2ae85d30c42150424584a3094e19c40be83650c5616fc31d839d07fe14ac0a38c531762315c62f8c691892318c63382cf05ee08741f484d306ae13f41fe8d2d0ea1051e29a824d18fa31fc6438c81028e321229acbd317c22f6c5e48bdf028f0fa41ab8146849b08740c2824d193232346518c9d192a0ff41ab8fea849b) (q (ReplayFast.packedGroup 6 0x9b419a813884db0a842db8717156e17fc313854104d90a6e11785b0810f02a4043830f027109ae28794410cf9021e01b85b70cc2105c2ee80a900220ba42b785c10c560b048d4833503d22adc02480870f9a0e8c06e835b0bfe0c62043c35300220d4424c826b02ea128c9f7810501a6021c14d8a17147a27d434286198a1e084214dc2ad11460a6c44d40378b6e198420b85dd054202a41a9835105d215bc2e0862b1f6a18642c0822f0aca0d140f48527061e1c5c1868ab7006e09ac288847e806f12640088445021a00da24cc8dd11de2354468829b892a0d5c24c4037806e254c48289e1132617b40ca80ed1e2100de2848175006e285c51e863313e900de247850902ea012415685d712ae226c484899701a6017414d819501da00dc6b645d78d0e0fa426f874f0fda195a135c8e113d6289450589d1145205d4287826a8a4f16dc799426b8d0e084212ac7490b6102a63cb80a906a609ac12a43cf813605ba135cab709ce46aa12ac5b70cc217743cb856b07ea02a41ad8011082e0a8413582550c8e0c2c139426b87ea15ac33085b7021a191c17087170b4a09aa1adc4a3156e0a0e27385110a95095620b85b70cc21774150879701520d6c141825486b70d4c2b586610b6e2adc323821f001a027c04c822703f90a0e1a9835109464fbc55b425584aa02a41a98797156e139c262426b8b3618ea12ac6610b6e177420b82a104aa14ec2ff862684ab02a41a98011069e0d441a3856b0cc216dc2ee8417054215bc2e0862b1f6a165c2d28213156e12b432382ab03fa0f3c12a8f070b8a3dd4a06815311a2237447788e1091e0d6c24c42558c8e0aac256835104aa39a413593af1d5245ec750426b9de64f2c75b42558c8e07f415584ad06a209541358ef304c64f2c4a681ff21bd09ae1a88213275e07e44ad4255895a191c155828281531e5c2b5866107ea16dc2ee8417054218ac0548647156e0aac17084ad09ce09547da85970c3215942d291af1506152c1b185d728ee07f41a2800b06e613ec28a851105ea027c086852701a609ac14186112112440488d8fac8c23115c134899c85073cb47a291711e2d09ae08685c51eea3c1c69c81530dae231c46f88f111664f5c14185ed04d517167388e8f1cc603c474845278016027c01a843b0a5a186c2938e928a5b1de42e2817f1ade35fc6b48d7b0d4635b2293c7bd1492290403d8a448933136c212920b0cad09563cb8ab7082e19842b585b70c8e0b8405483fb04a902a655b85b70ad602a42229477081e1e5c33084170c8e0b84160821f2352095418783710bfe165c08690eb08463c647a68edf0d463c22211c45921a641cc7cf911b207109561fa82c1043e18ec186925c843f139c28984c481532adc308848b082e09543cb856b0cc20fd42db856f09ce152c28880a914121572054c3f50916139c2a585110a2a2a0c29685270b6e170431584950932329432b87f10fe61fd43c686a70dca108c1aa83af0092491c31180d3163e2ad45538add149a01cc10f80a88c4722942ae46118c461e5c2b5866107ea16dc2ee85c10c562adc273854b0946184231dc6ab0b61188e55b856b0cc216dc2e0862b0a2218462ae8a091446184449c43cf801a027c086862313a224ec5128a0b05ba136c24a83ce8c47188c247863b06d24ebc8698f9f2072446c797463b940a27ec30889328c4727344ed892b091a184616e84db079d175e2b586610b6e191c17091a88ba310cc06f45cd9bba078474445ab856e092c2e891468b1b37d471e8e1d1c764dfc703458b8c3a07fc2c6871a8aff01040ff93708ae716f420944f7803e3baa274c045015e311a205c04128510fae1de934104021c1493a858a87070264628809a864b0d4c2de934685ef1ffc3c8845c80b317b402c42c5858a0bdc26d84dd166d0bde1628b3309c632a2162c4d909be138459f41a386a202341eb4167801a0f4c0b38207013d021e44b82ad13b5013602a804d002209dc04381a3058d0a6e014802b1031068e0d184fb009a0d3c1a984ef05ee021c2e980550afe154c3158641053619849d285b30b564e9c9cd8215067e08d42c385170c4e00cc2f28325058a175c4e642c58066155c2a984e9070624ac068890512a620c44f089d105aa0a240bd83eb091a0b121c1c49508160e0c1f483ed106d13a626c84d113dd102e1a78351123a17344a343838d0a19ec2288803103e05ec3d1432592e625fc4bb898d118a12541f484d908a10a6e026834f06a6188a0d1c04d069e152c27b835309de004402a80e0810f01341a785d300aa15fc1a9861105ee13bc14d8667010e152c274866b0cc616cc69a8235130a245449f8033030a102a043c667009a0d3c2e983530c2213bc14d82f70afe01541c18033046a16cc330808720ce3fb485b82b9124e25bc0c28900810f199c30882f7009a0d3c1c18033046a16cc330866d16fe15cc1a984ef010e174c2bf80550aa6068c18883130b2a144c1928963130a24544f7893f141e2394519821905aa0a241f484d9092a1cf21c1c6110cce1704026834f0ba60d4c277829b05ee021c1a8863b0cde096485283830c960cf21c1c4fb069e0d1c1c19143056e36121c1c34f06a206bc1c1890f1212348c69282108cdf01341a785d306a61844277829b05ee068c852466d809a0d3c1a9861109de015400882a701bd) (ReplayFast.packedGroup 6 0x17fc2f28051001e155431586470c8a0c2c13980e5020e12ac03e8a8302e644e405e81d7028e276451188eb1406123c1b482f715d5075e43f88a5017a1d7444a8aeb091e0bda05ec51f0179051e0b980510aaa156432291d3001e17fc0308647061609cc08384ab00fa2a0c2f2862b09c6051c05ec5230a0e142c05e89ce828f474c2aa85590c8e19142ff830b001e01841398107095601f40288a8309c60b7c0bb81730d0a03942f2862b028e0c2457587fd10061fb4378865d02c201b455182c1067615bc963414791be235c0a388ce82e701442aa85590c8a474c00785ff00c2191c1858273020e12ac03e8a8301ca179451388f11476281c28481750d0e0b0417288b109c627740a3c48f06d20f94a33874c80fb15642ff85550c8e0c2c0fb807c8153177c18485f480fb01f42c385550ab2191c32285ff061604e42c283810ab217fc2aa8647061601f42c3820b0e2e474c03091e70c8a04e40078273020e12ac31580a90a9902f64fe88d703ae281a054c00b00d2039403085e510a606f405483f3013e02f2054c37507c2002c2c380970426173c0ac8147068602a40b9858913fa235c0ebc48f08a105ce48d89451476075c424415991a627dc4aa830513c502a62c3800b012e084c1a18173013b07ec749407d8aaa474c03085590c8e19142ff830b027216140078273020e12ac07285e5001601f404e80a90a9a0b041ba833b05c20b9403484950c524b4442981bd0b3a082c0ac800b012e0d0c109817304a90d0e47a8949123e20940eb896682e705cc038807511ad09567678de7072a3aba0b9c81d10920c144e3415987e6271c46789dd060a2542054d1d30aaa156432385ff06160184139813900fa02742c2800f020e002c054815928760b0419d85b307e20fe404c8aa282b301842aa85590c8e191409c84ab00a218a40ac8b85058216742a589cb125227644b8851305ca225402985710b920d0a0acc051138502a62aa85590c8e17fc185813900fa027416085550b0a002c17280691252276444a80530ae2396204ec5590aaa034203ed1d30ab217fc03085550c8e0c2c13985e50c56027405485c12876095403e841711a501f609c82c10b820dd41b085550b0a002c19d82e5037e01a40a3815902e6214c03e88b2892b003c50040a9813a0dd41b0855523a601842ac86470c8a17fc18581390b0a003c1398107095603942f28051001618ac24a84430a9a214c06a80d7058201a419d82cb041606f405483f10b9e26d425990b920d63fc485e937f1f2d12ce1bf90db072a163224ac00f0ab217fc2aa86470616027432281390b0a103c0fb838180a216bc29e84c4813b0d842aa91d300c2156432386450bfe0c2c09c8585001e09cc08384ab0bca0144005862b07020274306859f068a479c38b82cb00d212cc2ce8159015215341f48357028e110c46c845114310e061b091d300c215542ac86470c8a17fc185800f04e6041c25582550c52167c38b859d0a9a479c255805108861a72162c3cb0a9509568e980610aaa156432385ff061604e40078273020e1794a1d85c106ea0d842aa85590c8e18ac3cb8255082e0b142478a23127215c484d83812169105e4fb89f326f61ff43f6852922722262162c17309b2137c0a380d5142909561b088b911d6237c47888d30ae2123c2838d2f0bad02768e9800f0ab217fc03085550c8e0c2c1398107095618a42e083750bca002c315809d068a06fc8f3871705960b8c3cb80690152051c0ac8173117221fc475843f00a615c41be8e5282e70fa40ba85df08a2251451d85710bad05661ba837b091e10fc49c414789be138445740a991a627dc4838975125a05d42ef830905120874196409d8ab217fc2aa8647061607da043c00f01b900de2db85c10c5615bc33084170ad6177415080a905d200dc2c0822f068a0bd41d18527156e0c3c38b809d0a260fc4a3b855d03d20d94028804904aa152c2c385970956128c307870f037e037401a837500ba021c4c88903139e21a4075865e810f125416287fd010e24340a38a09133621c40b98158892b246c4d4817f10150b16340937b0a0e237a043c7ed0ee2021c3d289f2813b105c054822f0b6e19842ee82a1006e0ba41a285270e2e0c3c04e83f903862adc2b583a30b0215bc2e0855d24ba07a40288b7f0092017412a8fb5058a14441a188951142222444e88b1111a229442683e5092a162457d434382ee0ab450a89d9140627cc2958a3a813b16dc330856b082e02a417485dd054208bc1a283a3013a0d0c01b85810ade06fc311855d0a5a07a21a1c41701520ba42db86610bba08bc01b8527156e16042b78565068615060f486230a5b241c485890d1206246c024852a87470c34323409da4ba02740cf85b70cc2177420b80a905d21604325800b001e1bec1b9803300ca034c0bf81050a5a128c1d1848703da12121d1c00f020a002c054858106ca16dc330856b1f6a220432382ab07460cf42a8899101ce21a219ec807067914b60078105033e00cc3cd87790a5a3ed42a0464b8b6e00dc8d745c58b8a3a52319c5152399188e0ba817b14bd186e18582748a8305fc440453784ce14da24ccead00f23aea1d1cdc31baa362490e8d6086b70544222877901da218a136c8b111120c1444e408789b6195a01bc417015216dc33085dd06a600dc77f8087088a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c065824385ee0432065c2ab028602f42ef807d0c5609e44d48aeb10061bc40a380cb278e4fdc7bf40cb828601f413c80bd133a0d6c06b896b01963f4c125905f0866110482880f12069032e05e815300fa09e44d483090bbe05d4315804322361a440f881f3019507a612182470659032e13c880d047e4f0c39691170336002c1448189065a3a3416582d705aa025c49186b50195051e2ef827913522bac40186f106123c440b0806d03f205dc4a54143817a177c0ba807d001e0964180810d0286289c0768f1119d63bf412d82d103d225140ec82e303b60b0c3a3832f13161ba4369814703f20582171cefd03be0764675862b0b820bec51d82dd261a19620f4cf1100160b8c09c8333066a0c340f48969032a07e448d8e6d07be06f217dcefd05ce19841608f51066a077c95442d185fa27020a1c4150bbe15642aa862b15d61ff43ff91950fae050c7888efd01520b4412d82b10c8e26dc32885ab1eb217544de84910c0d050e20a80e701da098c4398fd301ae2604125824720be10cc22080d5285640d445280f1196e13840a142d18556177c57588030de21ffc36788050d0a0c040ba8f111dfa02a40b0825b008601b40fc814702ee20244a482c3048e1e1422081d91e524d540e64177861a29ac160414785c2035c160830d12be1ec442e40bd80fa18ac46f88f105f609e446383030c2a1ffc36780bd10a2124c54640bd80fa23c405e88d905f6051c1a188df0c5609e446383030c2a20142f6868501ae2304168826302ee0dd481f42d184f2231c1408ce91e223bf4123878503e607640d088bf117222cc15186de82ef237c13c88c70bda098c22a8fd305a2092c21981768687237c13c88c70bda42220a3c8df0c5623c403e82fb04f2231c1818615100a17b405e88d90d0a1564007800b0aaa191c20683430ef2214406b88c1059a0a0411b8d1f1fc61e140ec81468687003c005840d1e3e0bf615b8ee685f701f42ac800f00161554116810d020e22fc14c861b0c8e10340e28147856622e205ec8f111be01f42ac800f0aaa10542078147017a193c47183fd05a209e417bd2a50c350b4646f800f021a231c2f6908f20a2098c7a7414791e2237c03e8559001e1554315864711d6051c030861b021a231c18185ed0c2a1ff43ff87ed0d9e0b442e085c9170a2302168c61b118e23ac24684150ab205dc2f1852910fe034c5468850828f23ac20a88df0ab2003c2ee88e70b86179c0a381770a7204320bbd09520be09e47ac8263118d051e007810710a209e43bc8f58817b003c46f848d11e21a14283807d001618ac320840d05fa02f447385e70da21ff43ff8803232a1e2c3eb86cf092e23040a3810710a209e43bc82930225051e1768051053e034c12b887f0b8219840bb82d109ba1e8c922842507c201241c98355076e234a05ec8f1001e002c320840d11be01f403081470bda02f4463414780aa2304007800b0c8210342ac8415081e237c03e8147021a231c11b8f1f211e11541ba907a828f003c0058641081a018403e80bd84f209d4116810706620cd445f86170cc207ac0e288b880fb02f48e980610ab217fc028800f028e0c441398107095601f428981b280fb15642ff807d028e0c442aa864f02e70b9c1604147817a474c03e80610ab217fc028800f0aaa051c19882e704e6193c0838513095606ca0a3d1d300fa02f417b85590bfe0144005855506ea05cc04b83f305f6183c0a3854a85f702f4005837523a601f417b8173012e0fcc02a85590bfe0144007867523524f7428982770a950bde02883f1009a18342cb8674828f144c0a34173842602f20a3d1a90c9d02f603e85590bfe155405e8b5f0c9d02f68e9807d00aa15642ff85e5001e002c2aa862b0c8202f417a8331066a09c41888595013e051c20688df11e2235c46088bf0a0e16240b988b3043218bc66e81f91a2505ce03083a6828f01841d385df02ea15542ca8055028e289c40989c1140e262c48d8969059a0a2410c807b02e62e3c3c2832f0dd21dbc35d871302c2049c07488b110f6474430f80d50092008450c80a5109221144ee838913ed05ce6688cd319be06140e5911e828f05d43428aeb10061fe4378814704da01ec2c481731d163a6c753896d11fe091c0d082430e8d09b64a488f505f60874159891e82e701ec2c48713056e3a9a0a3c9b312f2242c4ac8219171d02f603e864123a6015403085590bfe1794315827301ca02f40a381750bbe05cc17b868506122bac40187f90de205840368aa3041a09b42e782f3068a085417d830513662e3c48542fb929e2e3c47a42f7938222c417982b30e7207da0b9c14700fa474c030862b02e6270445882f3068a08ac11281f7928a075e0e2896882e7177c2ac85ff00c209cc07285e506122bac40186f102c201b48f6826d05e624f20a3d1d300fa015403085e5001e002c315840d11be23c443f88c105fa141c179867f068a1fe40a388b30456089445c81c5117d051e10a868505fa2e3c0bd8235103902f62ac85ff23a6018413980e500fa19042f2862b017a289c47889c1140e277428482fb024e0da4247815d08ba1e4437640bd817a075c0a389ad02e6233a0ebc8df136e05ce09380a8828f003c005848f028e103446b82fd06d20bdc33f4147891e02a457581270ffe26cc3c8836908b901f68e980610ab2) (ReplayFast.packedGroup 6 0x2654253899107d205f44cd40d384f2252c0e282b31245032e03b80a9017a177c03e8559001e155431580e5045a043408382990c3609d432382f506620cd4065866103d6034c18c812703ee01540eb896c83ef049c0ba824103ae253c492821705aa07dc9bd832d10060a2437888ff277e06f4016882a83ef161c05692c51365075e3428175056e057437486f110061a040eb856504d9075e2c381c50b124b14498412783ee2702069c26b01a6179c0eb89c081a726f40e28964819701f4007810d020e0a6413a833505ea186c11680e500ee02a405e85df02ea185c532828d10a606f406986850bce26f44b28917056e032a069c175138225a451b891b056e1a24065c21913ce2e3a03bc0a9017a177c0ba807d001e18ac03b80cb08a6034c116810d020e096414c861b04ea0cc419a824304fa2994093885305010a364c585e7130d0a068128fdb037a36cc14081a51235049e007807d017a02a403b80cb01a6043413e8a65020e0a6413a83310ab2186c0ba85df045a096419a82430c56103c20a885325a203540de828d1f8a3d7c14089c1024e22c2146c34b051a4ab46ce901f0a9e0dfc9b4428d82ea0a044e088b11236049c0d28d828503179c4de8965122e261c0fd81f30c5d09f603e80bd02ea177c05480770196034c116800f020e043412c82990c3609d41988335048615542ac864708a619840f5826b001e09f4500908c84fb003c0ef8a011fb509ae4a285e71281090e2aa85590c8e114c1a5800f0c5612ac30b80550d521984207908d03d63f6c81281df128a249448f892103f607cc317924c81a7114c22c8559001e09e478c81e9081e051c253806114021892065c077015202f403e80d306ea032a0f4c5e70bd626a20a3ca370bda2692065c2790ab2003c78a80cb08ae0d6c4d490730bce103c4d280d706321dac30b40d380ee02a403e8559001e1554116810d020e0a6430d82750c8e0cc419a83751fae034c4b485e712ca185c330907703d6077c48f40d3a04201442aa81fb03f241e4750859507a60f2c2974077815201f42ac800f0aaa01dc069813b845a0434083895f0532186c32389b7038a0acc49c40d384f226741ba80cb9e2a09a48104077944e02a405e807d001e01dc065811d020d032e13c899d0bd22884255887301ce3c5a03bc0a900fa032c03b822d04f226740698e651d1d034e03b807d045a3c5c03e8077045a09e44ce80a9017a09a40a98f7080ef032c51380a9017a177c03e862b12be04ec03b80d282770c2474781fb26f6200c378816101ca09a413e40d380fa02f405480cb12be0d9c0288559001e155403d807113fa1d8441f821307e6152c28986450c9e104c1218a2700a209e44ce85e91442018431386a90b2e034c1b183ac8197032c03680bd144e0c2405485df00fa15642aa862b00864f1c37586f10e86200c3408587027608b413c899d0bd22884114820b061a0e8c4db8055057e0b344c0413b817a289c18485df0c5601b49e386f110061a042c386eb0f2a01442ac800b0aaa027c04b83f30a96144c11a92c50c8a28742be89e909a612fa065c0cb015201f4005813b028e1c5404f4147817a289c1848685102202a42ef817500fa15642aa862b03e208b413c899d0bd2288403086250b82051c2b78661006e191c51183a30bb244e44c088a505020b5c3fd87eb0fee1fe43c28681042a161c1054147a04609a43498f1b224e50a209dc81100163f143478761222e0ee404f81f1045a4b0477640cb9022032c8974129853a2e12065c05100fa02a4065854b144e002c1dc809f0132147411682270a9a09e44ce85e91442018431286270252014406981c3075904a62ac85550cc2165c1d1820a81a7273c1b089e906b23c4c80f861120c9032e00580cb07720fe404c40cb8016273c4fe836f07de0fcc3b3836113d2025c8c1835903e208b478992c1203d02a603e9089017a01f400780a9019609ac12182ab001e156420785df0c5609e40a389a9133a2bac40186f101a64f1c094845506ea4fdc81f4129a7ee4142069c5df0c5609e44d48aeb0ffa46543f68309133a051c1ad899b0556003c2ac840f02ea01442ad855502a604ec82890131d92446c348910b03e207cc2ca81e907a625ac8f080d3134204a4446413b80860aac31583fd047e2684399872f0c821b6c89389a70276136c16f84cb266a4912135c00f00fa09640868f4504c641320fac0430305032e00780bd00fa032c12c810d286a3d140a1c0ed056e26da065c5550ab2191c32880a900fa032c80681f504761cac3cf814321f619848828a672602392c1c890ac8287050c80641f580fa4034054824b220a00dc87d81438f763eb2065c00f0ab2103c87540a9817a177c03e85590aaa18ac0a180cb0c8e02a44d4899d15d61ffc40188050ff21f5c378898f05620d6c06b896b059a0c243428175056e4f1c036826b04fe0a8c8ef878503ea09b2135c0d712d612a435489a509220a347b6824b0c0d02a62aa85590196193c25686470286105405e807d001e18ac13c80e5045a041c14c84a904ea1aa417a8331066a02a416182b71382253c0fd81f904d50b0e3288fd3056e16ac82f866120b207ac0ef89248153177c0ba80a902ba289c4b489c1146e1bb4374868909221f5c3c8845b08021e1c39a823b059a0a343a3860703e6092c7e940cb80fa)) (q (ReplayFast.packedGroup 6 0x191a16cc02900a200dc3cb84a115c90b5e6c581dd1a850b466c681dd1a890b0e131826524710afe4d28561132109b691d864e82e7176c06e40d1809e290c0684171a71e00a209cc591005103e61e4837280ef003c16082e505c2036a014c07702e203e401480510a9604e40b98559001e17fc8e980fb094e09b20b9c00f0e1605ca09cc0770ab203e42aa93bb0c9e00a402881390a950ad64cc894b0b1226a2140c17b02f22052136c60f149509ae11a8b7e82e7047408440f980ee15642aa851501f21914187817282ff05fc410893510a905c603b8339261203e401480510a96109c028807706724c2407c85590aaa4ef209cc427098903e62ac85550a2a193a014c051001e002c1f883f507f205c409c80290672018413582910cea019c146804b236200c41ba8567050205fc1ce402987f204e4018802902e20fd400583f106ea06f415a826d0566019c07c828d050223340258d4884db0ad42aa853d00a21564007826c856b04e40b8855500ee156400782b50c8e0c3c5c2913901b50ad6028800f0cea4b8c0a3c2f301b504e6014817107ea0fe41f8853d00ee014400582bf058604e4159867506620bcc02581470b3a082c1e7414787ea002c1fc806707e20dd42ac857906824ecc14085f903d2051c72b8d4f035e383a09cc2c3057e05c41fc83f507e20dd403b8559001615543238645056a0c3c5c2913902724e342ce8065009603ec1a0858d0bfe051c35e8e251c1e092c72f42c38aaa14f40288559001e0b0c136c26d0c890b0e15f802902e20fe41fa807700160acc33282c300ce0a32014c22900510b0e1fa83f90522012c00580670aaa0fc41ba8559068a0c4c18a85ff0b2a026c2d682c3033e15940a391011c3238fc1f58de88587003c2b380550baa038215fc17107f20fd41f8837500a21564005833f0672018414c82a303d617e40a3856700ce0a041358675051a012c7078e19034e395a135c339066645820b8c00b07e20fe429e80770b4e166413582bf0666082c04d811b02e10afe2d1807707e20fe42cc82b50cc209ac1a085590bf207a40a383f500160acc03386690b4e15541a2830f0c9e47440258e4a84d701dc1f883f90b3209ac15ac5590aaa191c18782b484d70fe42cc85a707e214f403b800f001609ac199820b01360242135c00b07f219a42d383f10a7a01dc007834506260c54084809b02d503e6135886c81c703e40718fcf035a405a15ac5590016155432386450c664c2404d833b04150ac6198942080a738340ef8e588097012c029892c851b01442ac8555029e1994172864684db280426241e986264c3a0a3c1e9028e28820f4c1e9144e17a44ce40e39b2e038c6d2426b90e621a41358858828b009424440538096014c443404b84da012c0a2426d9036013c44c414580a620ca068ce171c1606946a640538d4a014c411407584620512014c00b07f20fc404d83f506c215541ba8559172a08bc2d382330b5209b49d98281005224a406889c700ea2542014c02909fa201c6e34281922223cc485826b120509f6114820a84ef0a8c01881c080eb013c03a8a431bc909b641f8823107220b4135c369087d090e15a84d3256d08e61e5800b07f2026a09dc13b1cc5088e11188bf00ea2072111c07b00e620920fbc06103ed08561fc80612766496c2bc41f78aca15e2044c8c7117e02240ca8fd3035e415a0ebc00b012e0fcc04f41c9803e3ce20bec71f02fa115c22c903882fb43ac22a903e82bb26247a2413b83f639aa093c00b04160834113809881a7220406981a5108d034e4408eeb035a3bd205ec0bd035a06bc73e40bd9d0e069474b40a9817a02a474740bd83f207fc81540a983f63a9a03eced904ca3b9a03bc07d015201dc05e80d304f2267413382651e0d034e05e807d0ab2003c2aa813a819727042f389bc817b01dc05480bd0bbe01f4065827903d2051c06981270bda0574120817d0b82072432085d51342266c24683fd09a2075c3c4841e83af18ac3c984ba839309e40f48147024e17b40ae824102fa170418482ab0bbe15642aa862b0c8a178c4d38375094e0b640eb85c1001e28040e441d78dd61bc43f688030a52196432d8681111a15bc26f85872272265419a92c68393105425685ed061209e431581d70fda458c0e4844d08963cba0ebc2790a52223406a835b0e3e0cdc0b041c98bda0c2434281750c561ff4366868103921d3c271888d01aa218c14587b08393161c02883e10a96144c4cc8423077605820aec5ed06120aac0f4814700c2177c2ac800f0c5625ac11c8b8500aa176439785c1134e103c4cd912706ea05743fe86eb0d02161c30e816108ae108a0aec48d09b61fb43c58657083e4f9c92c412784f207a40a380610ab2003c4d4826504ce05744c58b850bb2103c093415d9dd6003c1258f0f1402049e1ba871e81a702a403e80cb04f207a40a380770ab21554323805501a626a44e082371315034e054807d019609e40f481470aaa15641ba864700aa01dc05e85df02ea003c3158685061217b4406898f12d60adc0698127124607240be85c10cc21754207899b02ba1a042c3820d03ae01b410a822502be23ec3748b8e82bb12343fe88030f161bc40ae845708b210845698ff683af264410892c7132905f6030800f04ee1892093c06127be0bc4111804903d615bc33085830c4a) (ReplayFast.packedGroup 6 0x3c1f7854b094212940b8931902e2003c014804b0a2e01441f7854b094a128402f8a4b00c6002c199833f27a207620b8c00f0052012c28b805107de05c20ecc0290a2e0ed2043c4a1094a021a025c063005201442ac800f00161554025820d024e0264199830d00ca193c1fc854b0e4a0ac20acc1fb1d5d02a6054824b02b105ce10f8e8a82b307ac76a404b8016018c04f802900a2003c025806502b2088c1fc87e5046a152c2d884a1094612942b381bb149505660058063013e05641b9822e82b3012c0058063013e01740ac8173042a247c45f8959129614341808175059e0adc7388e6f199a057c12d81d92575085615b81fb1ce105ce407894f03f63a748a58e7c82b339e47458ed5056e092c11e880f22910406176864680cb00a42ac85550a22193a025c06300ba00a408080650016027c0ac80691126088c0258de282b30144007800b05ca0b040a7833300ce2e141fc806b962a152a032c10100ca002c031809f00ba00a42228051001e14ec17482b505ce19d4160856f06662e140b9862503ee0dcc1b085e508f611b4117844301c2053c02481590b8a01ac0ff87630fc63f220acc26303f6056445f895912ba25a44a881750a5505ce005853d0c760ad404f80510ab217ec0b9814f00ce1f9410a811910850856005809f06e608bc0f28215005a159a10ac21503fe1d8c45f885d01ce3c1210ac00b013e3a4a0f2c26504c63d120b9c00b013e01a4449822300960b8a080c05102020ba4173810b8afa19d2080c02900a2003c1fa854b0942129417e810105220b02080c00f05c24b72077c4a3094a17ec0828ca080cb01940058063013e00a40288ec104460fdc07782e90a960bf425084a500be021a077c00b013e0dcc1178ec120120b9c1608333170a0794035c94912f201ec46040658016018c04f805d005205cc080864100ca01a4449810a80cb014432882c106662e1419a800b06e60d841ee809f045e0aac007814f00ce1f941fc8b7f00d6128422180ef08de0984032406b8ab2003c20880df00ea04642b38601042a01ac7f88ef9202203c47b442159ea63eec85e80f1221101ae8a3824b00d61caa080c00b0aaa05cc1608333170a017401480510ab2003c174864524761a740a780df00ce12940804173801e0b9c17082e502e60382032d10100ca3a2c8a58ed48217088c0258de680cb0194059c26504ce3c32032c8c7133201ec4a5405d842a019405980bb00ba00a402882b305d2152c250810a845f4ebc0548958816708bc0328277042a02cc02e802900a21564007855505660ba4322854b0e4a28aa117c0650fca0854032805d00c600a4028800f0016075c04f851702e3152c038c4a114550196014800f00e2151c25084a3094a00c4032817105350196014807109461294018826d0ace12842a382150ab2003c0058555056608bc2d985dd0b02191c032913905230ccc52542778ab2155410782b3074509b60e091f90b2e0ce41484071856601c210fc1fb1cf907ae0fd8e9c83cb092c87f414b81320f4c162409ba6f619f447385e9118d01c610a804900c60144005862b05d2152c1fa8b9507e2019404c82ef03d615bc2cc85a3041a026c1998277276a038c160807081c7002c04c820d01c6087c05e80b51aaa069c6ab40719166208447a8919120e23fc10d807105a6052a04dc21500160144174854b07ea0194177809b07e22e540f585990b4608540058b95037e4ed403282ef03d607940318099041a155401485590c8a191c185923b0bf60d04071821f017a09b46ac8d670d46355a1a0c2150016019417781eb0ade018c2a0409b80a20ba42a5821500160fd45ca81eb0b461554014855900c218a404d8036863315642aa91390c8d0c3e232854a85fb1b0c1d742e9805215642aa85110c890856159822f0df60e6c45a82e90aaa1564326800f042a00a2111c22311ae20e4038895885f7152c07782b1894a292a146c8c9105601c44a7426d9ce2354c0d28e6e843f088c0ff8958842b48ec07040b5817a3582031c063005214640288101005202d410a851900a24e3c23184c4842b02d401485190ab215540b7830f0c9d04e6028814e816b018c10a80b5005204e42528035011a155404585950a8e128400785b10b5e06ec01b8a4a842b018c04685550116165401481390a8e129425184a1001e08d42d8817185ee037a09cc06300521464028810187f2152a031c13900521464028855900c603f4252854b020205c407c85fb090d05c6014806301fa05c2080c0290a32014403184a50a9603f410a861e80c715642aa806304da036410f80550201087e018826d05ee018c175800b043e0ccc19a8257006e0a3415892fd00cd087e018826d05ee018c17580290a3201442ac800b0aaa22ec0a786470c9e0bec2a584f105be0acc29a821f00cd0bee00583f50566019a17bc6e30eb50bc66ca8dbd1ba6007c5b38d8885c7377c6f082651bd10b7e00582b30afa019a136c029001e037c16f85590aaa09b216fc30f00ed05ce01485590aaa026e91d864480c7003c06d800b0136018c0328051001e0b7c2c1817324a9040645d8646813700a40288559001e155408088bb145e026c91d864c813700a428c8051001e04041718a2f0942152c17692e304ae0ccc0b7800b07e2166413e809a85c70404007817302020b7e45d85590aaa))) (q (q (ReplayFast.packedGroup 6 0x18c0f8810b013e01bc01480510226152c2888065043e046c014804b0a222adc02e800b0b5e2e5491080528237012c55b86ab258d044e005806303e2042c04f806f0096017429e82d907ea002c08983f900cd044e1b08052821701bc0f8804f00960174031802900a2002c28b854b05b2075c1f983ef00ce0d84029802907de0d841f9803300ba002c033806303ae012c28b82d9078e04060708ebf00ba077c4798d5f034a3a4a070ce810b9a3a0c6aa837f125101be0f88063005201442aa806f00ee152c1f883f9044501de28b859480df07fc070404f809600a403b806f009d03e676080e183f24122027c063009e07c4028854b03ae012c02e82d900ee002c1fa83f107f20d84111806700a705cc029892d013a0952027c077009600a4027806f8a7a144455b873a809f017407080770096018c028854b05b20fe40eb88bf123e013c1da82231d0a014e0ef8ebe809f2094404891f033e002c0338955009e014c1b0804f148637947058e171c5a01bc9a0801f0d35038603b804b00c600a40288559001615541068225037a082c199830d074606fc03286610a9603e405b80310132516439140778052014403b80b18a2e06ca044c2b7230101de031805100ee021e2a5808900c901de2aa859500a2002c069859d23be15e2035c17502f22142025c087020201ac02580630052155407080770162145c08d4101866205c2070c06b0052012c02880e10cea165c0e084a1001e08cc45b40e180521294250806b0ab2003c2aa86470252037a06ec061255d02c6028800b0aaa152c06980b101c5034e1fc814a81630c348f540898052155428b8138810f01ac0438129001e036c03582a3009600a404480b10a22194a058c04b00a215642aa864505ce46a433a859727410226028804b005201ac15180890ab21554058864505ce0b0433a83350b2e06fa058c4830e4a04642ce81c08113003c06e80e1053e2e12043c029001e01c403bc06500d6012c028854b045e0cec19c863080d715642aa80b100d6095c5c2810080d702c414f8035001e018c035810500960184136827f0b0e18ac03b8521010e22cc47388f1118e21442f483030cfa1ffc3678ab3119d021e14f850f123626a443d80e70dc6197a03bc0b100ee0144014829f006a003c0258333148e1554044806d041216543f283f10dc6152c2d984a1010e0c6416f9318811318ac0258587016201ac13f8061053e022409a807700a200d40078063020a0ce4199805d0ab21554160822f2606152c2cb848b0216246c4d4887b01ce034a085c17506124dec0b087ff0d9e042c07387c1022d042e42a885910ca0874167832c811302c40288029053e00d4007806300d60414025806104da09fc2c3805d0ab218ac45c88b311ce23c44638851043a17a41818179093e0cb48cc82dd059e0b6c3ff88eb119221fc36792e30c82036408985970822042c04441358dda1bc4367880326f628dc4d4887b01ce127c0894077809600a42aa851700ca087c2ca8135061a01da09cc21f0237165418682c08163012c0148051001e02c419d833f0236166c33a82e903b1046e05885a1009502c609c80b100521294025833100a2087c2a58063001615541fc83f1029608242ca40b1805204e4252804b00a215540588345023606dc2a5411b80961554117830d01c70fc42ca40b1816204e408d80e2845f012c02885590aaa191c2cc867481c7012c01484a5075608bc199806104da038c243426d8ab217ea117c04b005215541178345036f145c032830d0b2904e6058804b00c600a40078555020a04e452584a1045e145c032821f036e1652117c04b005201442ac83ab0a96121c2ce93a0843f0ba4173806482e30bcc18c413980c20aa2085c593194102c6025802900a21564007855501620ccc188830b0c8e165403283f105f502c6014800f02162a5c05880de821700d48e193a2816300a42508051001e3dac06d810b0886101409c827504f211bc2a5802906463dac1f8804b0162159c031805100160fe40bf814b1b76477c1118d611aaa355c6b28d5d1ace0df4571413980960e2c3ed82f30581042e028836106320bcc08540b1875611942338278815300d43f2404b81620cfc0258297015200a419185670b61038e1608064815302c419f83330416012c14c829700d600a41918063006a159c0eb83f907e205fc11180e31aaa23dc05488f4816300a4025806b00a2003c09c833506760abc13a847b01fe11a42a585a70cea02c209cc04b005201442ac800f0aaa04e41a2830b00ca191c327867505f6087c9798170843f151c035805d00520144007800b080a292c070814f16ea3daa0b8c54715ce09c423f41478a1e058209cc04b00d600a4007833104e603fc0a3804b066200a413980ff00d6003c058c31901b501ae2ac8555148e0a5438b810104ad012e02e802900a2003c005804b0a2e05c409c806707e6152c25084a500d6037c5258a47053a10ea035c13900a200a4025851700ba002c0b8806707e6152c25293730162128c03582f727b101ae025805d001605c409c8067001e00a428b805107e601aa10ac08f041904e609c80290096145c0288087036506f611281bd0666082a09cc04b02e201742aa821502720bcc2c292c4842b014419d814e83d7145c1ea854a83b3152c25082b082e300a4025851700a2) (ReplayFast.packedGroup 6 0x42b42398f2508d60ad4222854b05c242ac2d190a506e61c3416c8ead153e054c7c842e585a60d242d190a50b320b8e1698349215e42ac167824f08e242b415a90a90cee157c301862114710b861a482d3049e10cc01b82df85a60d24857906305be0d24169824f056a0b3c235854b08e242b41dc870d078e3ab485482b90b150b7e1b982ce85bb42a433b89aa85b716e4215866b0a6e418a16cc34904ce418a16bc84b0cee42a2169c2cf056a0d841d2839f0a96145c1b942cf859e0d2c1a690c485a30d2c1a48431212d0b3e1a58349058b4b4484b42bf81e61b242f742b589420d8c1a6834907ba117c85142b1868e4d1a157c4670a950aa62df854b0a9a11bc209429f869a462a0e3d18f0f52071c37a429ba0de0af415c8f8285230ae490240158522006c00a8d8e8523381400b8d4685133a7c0fc901e84ef069429f426d85260452115c22b10f106c624f87d70d9e05040d881168317062c8a2425582a607e442d42539fb23d8c80180f11de1093e1a690a2849b475401c87831959044e0899285252d08d690d925e835f06bc127416f84964d72042c11925ea00d41188085037e0ccc0b7422f8692459a113c2f316d908961bf86c484470ef493c861c843f054c54c421d84024ff48d0934481ef115407b4211803e0d2437f8735000e4d9437c41fd804614ca0f0c01f26e907661d08364836f14643ef4125891e2bca016c2a3005a04920d4c35123dd068e15c8ea483230104947417f808207e43214177965e3f4a0b9c2af281105ae9cd816a82e3102c358934482b34e3c0b5851b06e1055e83f84b92115051e363814682ab098c3dd413984ca04e20a3c45704ce03da09fc2b71a7104e68a992aa826b0f141ba413382660564748413383f207fc818413180460d442db9346825f11f49c08853023204a628d80908237005c8fe4113835e005c0c8410b860e1ca2080c179065503861428154816b031c3b5407d816a01f2068c289151d03061a6812e817b0d2c09840b581ca517a058c4d7151502a6004857a81370c240a3408787ea1c42038c4a709dd01be28d81a280d716d4a1d4067894e1aa2032c01f0181018e00f835c80bb06940d4405386c210d4306853d1955013e0218fa4809717fc2fd8c3b15ce1464251854a80530c5418881048047014c011804b0ab200a402784a30942178402e853b05b2151c25280630062164c10a406385ee4e92029c04b0052013c02e853b05b2151c361805100a6018c1d6895480c700a402784a100a6257426c895106ae129442e84a312ca0a4c02585c104a6055c010802b0ea623d2029c02300961564014804f094612842ee866500c6129403585e100ba14ec16c85470d86122c2e08051001e18ac029829d0ea601c4010803128f608c42af92c5068a161c17a806700de01941858087125a234c4f889f71362085c9bd86890151021e04389dd146e026c50c40878d0a021c467892913aa26b49bd821701530a4c16791bc810f021c47388d901370a4c1ff40878d0a143c9bd82110ffe28443eb82930c1501be035885110d221c456f887b0c3221aa033c05f076d019603281170d961b4c3fc87dd0136182c51b4065850a0a4c4d2405380a6013c014846508ce09e402e84a30ace220c252853b00a200d42ac804b0942178412082d90a8e1b0c00585b3046a0eb40bf806705a20b5c17886e7057e23ea029c029009e128c2b380230096017429d82d90a8e018c00585b3046a025c549402380961564014804f094612842f0805d0a760b64252806300a6019403680a900460174027804b0a760b642a385550b2a1cea011c029009e151c031805d009614ec16c84a30ab212842f085dd0cca014c032806d04821b0c252800f0aaa07c48ef8227004607f421d81050c9e01c40cf84ad027e02c40438fa71ec601bc7c840b181623e0c7c4806f1ebd02c67ec908303be01bc45c81531e2501be20587190a7d0196014806300ba013c025853b05b2128c2ac84a10bc21774332805306e609042a386c3094a003c2aa80650ace1b8c119873b068a01c409f859503e21ce40fe820704da193c25683dd00de39cc1a2820703e2010c0438d151cfe007c0ef868a810f010c15b8133226101be7528e991da21ae473b406580ca00d414e947a80cb002c3f293a5013d014e1b9853b0a8e1b0c25284a30016026401882f7038205fc0298223016a358c0ef8d5480a7128c17b85472749013e025805d00c6002c029806f009e1e5c03283f900ce021c4e281e10499021e45c893100e6208a032c04b00ba013c3cb806f00a601b4031802900a215542a5806502ee01dc11182350b5d013e037804f009600a402883f50506152c1748ab70ba614d41b185d50acd01be01480510161014e01480510162021c029804f009601740318051001602f42a582d907f24ecc1fa8099041a01ba05ec087009600a429e851100ca087c55b86ab0b5d021e02880bd07ea021a05ec00b00c602f404f820700a2052c1fc854b00ca087c16040bd809e00a40288555017a152c032817700ed02f6025805d0f2e002c9d983f90b3a0dcc1b0806701c202d40ee81df1bc902d64798929016a02f419e406f8016019c47a891f12aa03444124053809e012c02e806300520144005855503e201bc085809f00a601dc2a582d927660fe41fa837306c2019c08040538016)) (q (ReplayFast.packedGroup 6 0x3e40ac938f02d226dc189898f0096098c0ae40f980460b1c16d89b9005203ac4e0855901fa03ec4db85ff131e17b47d69107097243aa075c559001e04ec07e84128053008c163855501d600a42ca82871366253c05680f885b7008c0288515099100a600780290f850b6601182c702e70b644d940eb80460b1c007800b01d60a1c128817300460b1c4d9800f001604ec20682d9929e01ec2aa8595015a3b020b9c00f0016008c163813b081a07c40b9898f01ce3b74001815700863bc404492d1003e3c9216bc157056e055c011946285a3008c0288a9a827715640078b53271e104a075c55505924e3c0b48313062a1654143828300460b1c007800b04a226dc4c7894f01d607e409d42c98506008c1478157058e003c00582871372103416482cf09723cec1488eba859f3b1c0a98f4685930a0c0ab8edd240a39ca143c15700460a1a141c023051e055c16387b913720adca1b421580162b820dec5670b2606f410a803083db129c30784ab1495078e25c89b883b3008c02885130991055e0ec802300a241c40ab81e309920b220ecc1d90772008c0288559001e055c3c084450a2e13247ec84110942152c1f783611f0a418c02184f883b307b40abc023051e0b1c7c281d902ae26e20f6c1ed05060b2601182c70ab2003c811907103b2135469d8f1704f24224134898e85070a0c0ecc1d9057a3e12150c003003e1ecc9f28f848507156400781ed082210547ec828300460b1c4d989b90006408c27f81d90f5e449431e87550fce449c1f184d306f618d468c8f850e9a46245a0938a83db0a0c0ec8023058e0144264851103c607b420a8f851fb241c415e89b3136e0da43aa4283a0c6008c14181d900460b1c7c282bd13724b440ab4283a5a20a3a127c091020d0766011908a82b7115c004912b0d82445c1b783b90a89030e00180c30f5d0016a0e800386920b3c8318349059e40bc001800506920b3c0ad87310696425c1328263215a0c84792415b86920b3c370409d83fe0272001c1d900060d9421882df02b507661a4815b03f640ba0adc349059e42a40ad8ead03f240ba0adc349069650e484b411180464b32001c111069a000c1a583752189000e1fa82d100050446968800386920d2c84b800306e902fea3890ac8007000c1f781d880070d241a690a3018e0d2c84b84731e4a056c1d8845f08e2000c75683ad050613cc27688a90fde0a848558f9102b202fa001c349069604441f7824f05ae425c16c815b000611cc1d883ad25320b2216cc34906960b5c1ba909685af4b44127c34d069643141a4824f02220fbc1688374822304441a6834b06e64312088c11108620d8c088c349068e0d2c84b906327a642b416b815b08e60ec4792804504ce04448ce42d786920d2c1b8909685a7152c25184a70f8902fe0a980be85a329bc1b98363069a0d2c16890c4822309e4406400385d20b841ee815b000604442a194390e7504461ee845f0e1a076205fc2db11b5028e05b803080070b840cf815b0692111400182e907ba429c714847308e23c9485680a3021e0b6407982e50d7d028e00182d7017e0b8417483dd08d6117c16b854b069211c485684731e4a000c714815b07623ab416990af05b20bbc33c80a3006236ea051c4cf0692349c695834d0146205c41a882f02220fa43a7842d0f16107441e42ef85d20d2417083dd08e242b40018e2902b6429c0cf84450be21f24172d14d246a3fa216bc2e906920b841ee8471215a11cc79280031c52056c1d88ead05a642bc8538d271a560f841728dbb14c6028c40b883502220e5c16b8587078e20ec177867910950bbe1a583be85af0d2485682d305ae42ba172c1d907e600c20ecc37307b9000e17083490696000c238846d08c2425c16881d905c9000e00182e9a5a20b82001c2e1033e056c1a483dd215a429c7f484731e4a40bc001826903be1eb2172c4290a950b8e53490c485c30d341a590c506e60d243db824e85bf0d340fd904285a70d24169824f059f29a416742d38b7e0ba416942db91d2170c47642d3859e117c235854b25e60b3a150c2a1255d0afe23b830e856b09a412a42b18046476a0adc2d3059e0ad42b78349068e0d2c127846b08e242b40ad82db21560b7c85782e50a96133c02882bf214a0ac49509347215215d433b89f913be21f41f483990c2e1dcc51c87690c0a0e1a15fc445059e0b4c1a4824f08e63c9423890ad02b60b6c855860305b20afa16fc349049e0b76011853085b70b3c1a482d3049e11c423982db006e120c55b42db86920b4c12785b9059e11c485684731e4a111483182df085619ac29b415b85a60d24167824f08e242b42398f25088a0b8416d82e100a2133c1698349059e093c23890ad0ade0d1c1a5815b214a14c485782b125424d1c85485750cee27e44ef83e9093a0e649c1838685630b4c1a490af21560b3c1278471215a11cc792906304ce0ac4191859705b90ac61a482d3059e093c2398f2508e242b48318267080e42bc2228597215219dc9e28a3914361f4c2e3926a82b70d2416990ab05c2133c167824f08e242b42398f25056a0d34222855f0c0618844eb849d05de0b8ca1c8ead0562101c2049063142628b41338a9f083a054c0ad84bd0f110ac6170805105610bbe17082d30692093c176c5bf05d3130496a42e185a60d24167824f08e2) (q (ReplayFast.packedGroup 6 0x1cc4e085ed1366021c0ab800f00160434206807d060a448206ac02901d2059407540738bca009c03a80290ab217fc074831304fa008c1638029004e270403a89b713661414036894f015a0c1c8cc88010ef6040c4d6402780ea156401385ff00460b1c013898f010e01d44db800f138217b4039851b021a3d12039c023058e01d44db8027131e27042f6807300a206cc01182c7131e021c03a815700a2156400784ab094e0424207807d1eb63d3c26381e280e7008c1638027137a01d44db898f0bd600a40078073021a02544a7807500461564007878101f20a0a055c6890496091c8fb40738006008c1638075136e009c4c785eb010e055c03e8f1122463d52013c08700460b1c03a89b70052055c007800b00e60254046831301d6253c41580fb043627041288685060e009c13a8cb300c20a5447f802f137a032c4b680250d3e091c6cc402780460b1c03a89b70016003c03980eb01f609442498029012a253c4e083070a0e0234415821b0a36021c03680510bca26b41f6802701561acc08087f90f1e19fc22d83fb095e131c4dc407384b2021c01182c700ea26dc014806d02ae1564007800b081a142403989c10612026c378880301aa17948cc878127d20a0a06ac00f254e09e2039c023058e01d44db800f001610342848087005201b42ac82f506620ccc19a831102c2253c0eb86e901aa09e40838073082626e408e802900460144386828300fe03e40fd845321cd03564e0868502ea008c02885590bf24f640fb806b11fe095c338821912da0c7458e408780460b1c03a89b70052055c0288559001e03940438263131e09e407580d501d20a640ec87810bf209cc4dc84ab06221c344a7807f03f6115487340eb84f2156418985f900c209ca074c00b013e0c4409340dd80c207b2043c023058e01d44db802900a21564007800b05061e0420984c905b60854206812701da0c444c740758052055c01182c7001e002c03a894f01d214f429d85170a221464206812701320cd4188898f0b62021c07280e704c62194141802d04c2159c92780dc810f03a4043828308de3c1a043c023058e03a44e0802900da003c0058519081a026c37888030dde1dec37587710a2e01d44a78127066a14f44d985af0ade0c444c78685061205d428889b909f6055c132867f0c5a26fc04389b107c6134c1e083990c6e0dec4d640e980a203a42a583f900460b1c0758075129e00a400583830132058c13e40eb80a206cc074c023058e01d44a784a5094603a40de939081d3008c163800b001e129412889c101d2263c18180e10ab2128c2fd84a100a23284264841081d3008c1638075129e0c440754075805201b401182c7001e002c0f880750b22270420680d7091612942518251137a0a4c074827901ca026ca0286ec81d301d401481f10016164404f81d701d103ae25084a5001e03ac24d827281d71284252800f08d21392074c05103d501d60f8802900460b1c02880e910ca129403a80d70a3203ac2a540d780a2002c04f81d70a2e152a03ac023058e03a4432898f03e200a40ab800b04c6065406b88ff01fa0a8c03a809681d3008c163898f05fe00a40ab80510ab2003c0878179050a03a4082884302c6270434280e10a9603ac2648265032a26e447f850101f211d42fd8d0303f607cc8cc88050f0a0b2c0ed822b124903e60fd910081c303940ab8023058e0144245846708d2118c25084a3098e0d8c4de89ad137217a4070812901f23e6486184b9216504a67d090e10972435207cc28506fe0df416140e181c240d41bf903e81d3008c163898f02ae0144007800b01d2039c1318267081a146414180eb0a961284230836300fa500481a40eb80460b1c0f89049015a0fc44d940e982ae035c0758eeb021e055c1258f0f01d20a0a075c003228903a600782410ba1035e22281fb0006008c7ab8ef91dc6010ca0a854f1e4e45bc0f792d11e990356007800b01d20942014c13b01aa00a4028800f01d6035c14180f9026e04a408341378a2e0abc1eb40d78052008c0288559001e035c3c08a9d07ad03e601182c70052035407580f902ae098c143800f001609444c78279026e145c28d80e9936e03a4206413780a20f5c15f837481f3008c16382d7129e07e473440eb87e200a206ac02901aa146c09b40d581f239cc09d8023058e03544a78029051a07e41f9828301ae03aa06ac0f901a904ee1068593005103e601480f9026f0fc407540f980460b1c0ab82b70052144c4dc80d70a2e156414180f909723aeca3893f7115643aa07cc02901ae0a0c007800b00460b1c0ab82b70a36103428b82cf021a09649fb8ec681d701442a583d7094a0dd2039c51300e5035e2ac800f273d0356011827b02ad00a6143802880e7008c0288559001e131c09b854a8053008c1638559001e002c075840d00520b444db89c100e62a844c785ff021a03b4058c5ed1e8901ce011800f00160b1c0758173081900a60148023058e26e44d9800f001603ac206850d00a215644e082d90612083453591df1542161c4c780670ffa200c8ca86f100e60b24208924f01ae0354338896d111e0c74058406780460b1c4dc81570ab2003c34091990c5a179413285e9137e1ee44de8067082101ce07291df00460b1c04d807310561f9403a91c281d7008c163802902ae156416d80eb0506) (ReplayFast.packedGroup 6 0x3d8a03ac00b06a6459408c8a610061018e99b807d1b0e3e8c2de808f081e105403e8f851f4616f47b1808f00ea3e7443b92d11f563e4412581e700c501f67d1807d1ec63e147d68f7501ba09940708fab0496007c380819f01d2470c76e40e980060722073c51510a503867d1808f10ed03766c380dd1f0a023c7d188771f56092c08d406386fe018a06ec2651f09035e0d792650225035612580ac81a73ea45cb8fae81a303242188a4e811f03440478fa500ea2bb47ce408f811e03467c892d11f45032e001917e8163445c9e4819a811f000c7b18f751f46023c7d684751dba07247c2408f811e3dd2056c00326b5026e92f928504ed024e0018234811f000c2228f8504ca1ecc3d791830f9e066c2f7819f25f102360019350811705bc7d54087862e49cc9b740759f0a01d47b1407fa6a23eba03acfa306ea01d403ed2d11f2101d62398f75000601ce00f8f391db9019e00b921680c300d430b856680b7000c227405988fa4e04097809310a50146001911e805b16ec330860d1e6609742d287170bf500a600187ae804f002c21b402583360df4577402389ea016c0a7400f8006463a005c28700460b1c02c898f004a1794013858700521564007800b138217fc2fd8685005a0c0c030894f040a081c1a282cb00a2022c0db8095105609444d9919b03ee23fc1408285100a08843c2405180460b1c4e0802d129e01642ac80250bf617fc251898f060617940138587005201b40ab8051001e002c206814b01a6143c047854b233226cc23688030de20a0c13188a680b300942f280270b0e00a40368023058e003c005806706360c9c02c89bd00e616444e0840d005a143c4a79199040e1ffc40186f10136039413987d9053223fc0d8825080b3008c1638059138101ce01285590c0217e2033c023058e270401285e5004e161c014806d02ae008c1638559001e002c342802d129e081c02c89bd0bf2164420681750a1e0c248cc87ff10061fe43eb86f101360394139827f05320a543a3825112da09242814059804e00a401182c7005a253c10380250bca161c036800f001601842fb8273136e0394283805902ca1034184944280b3008c0288559001e4cec014802706ee008c16389b700a2131c4dc807f00b2152c1e589b306d226b202cc061004a003c0f6402d804a179401385870052008c1638051001e15540f88307047216541e981d90a9626e428091990ffe1f5c06e8023058e009c01481d9137201441e9854b07a200942f28559001e002c4de85f9094a1b0c23089ad04a234d403f837d02810096013802902ae008c16380510ab2003c2aa8025138200b44a7939b04721654183854b011a122c0ec882b137205ec10d8059131e164438589b70f0209fc03082951a0626f406580ab12d9016601182c7004a27040138555005a165401481d9137214044a7808d1056086c0bd8051273608e42a5848b060e1a142c3815700b2099412d8195233223fc3ff880503ee08cc3eb8785137a1824303855f049206fc14e896c80b3008c16380251382009c2aa802d0b2a00a40ec89b90a02253c046882b043608e49cd858700da0144007810b050617a416989bc805b0094013802902ae008c1638559001e0c5401680e504f205b44c785190a2a098c4db8377082605f2016c023058e009401480951366022c41583e700da003c005802d03d21c2c81e825100c223fc4de8221028900b601182c7004a00a404a89b301162704013858700da0144005898f005a0e0c033854b135a01cc4db80592646040a039c023058e00944e08303001e002c07e80e104a1019e01182c7004a27041818029012a26cc045882b07ce05ec28580270d0a161c03683f5135a26c416d89b909a6090c092849d136e03f4432402d80460b1c01289c1005214640b280b1136d009601182c71382003c0058023058e10340138587005201b4028850f061200b4033898f04f2039404d86ed0dde1bc4367872710061a04012894f013e075c1e981d90a9626e431689bf0566249410b820300e626dc08384ab019501ce028802700520f4c2a5848b00460b1c0ec89b907a203944c7800f0016111407f84a308c6094436189bd1a0601fc14981150d3234d2012c00f0016008c163840d005201b40168067131e09e4072809b0dda1b3c37883090d0a05d40138311045a081413a8cb301fe0ce4030829511fe09444de896d093e09b40689243004a249444781491055019e007800b00460b1c20683090a1e009c2c3802900da055c02882670bda17a404d89b7137a1bc425180611006034c2a5851100cd00b6001800f0016008c163840d0612143c0138587005201b40ab80512332200c378809b02be039413c898f01ce098c0a188651fa6129402180d7029607c4016918111fe061c0c48f5c804f00a401182c7001e01d44db8087004e01cc4e0807d01d2263c08680b080fb008c1638073138201d44db807d019617b4030870b131d01f6001815100e6008c01382c7136600a40ab807d02c602b47de9111203a010ca0a854f229642fc36d910f25ae04f425c910a815b09f4056407d80e6008c03e82c7004e26cc0438f5502da0c54056407d80e6009c0438023058e01d44db802902ae156400780d5131e27042f680eb0a2a059420989b900fa3d6c25c8f4e81d7000c01182c700ea26dc01380d5131e))))) (q (q (q (ReplayFast.packedGroup 6 0x3aea019c37306ea00cc28b80bb07b500b601b802d1d7e010c0ef8f370e423b947514037805a15ac75a835100860ac40ba8ea3006e3b0c7628ead08365194592402d805a04c41a8803f1e6e1c8412e9083222a051487b813721f104c601f816101830adc0fc81bc805b00b4060803f1e6e1c8438481f92696420488a814521e204c487940c1848e431a016c02d14d215ac1a88175056200fc089916d1e6e1ccc06080cda5b2051488240c1a0c632b4843402d807e3cdc399907125b20514867802d219900de1408ec51d46030473480371d86092c09c80cd033e470c6af42818b76032a13fc1a726150686132915b2616454497f85f1034218ba13ec26302ad09ee0d2801704ef000c06f4135877a04d43df93ea844b00f413b40ad815a06240474223807a0892041c3bd04462a4404141c7856e071a08ec5bb023909de00e80de82e30ee40b84275808609c212fc2b704bd00ee00d803b243d09c615b818a84db4a8c31c4025804a061e0c380508473116411c4261856e15dc0ee825f847e06540e641e7807e079a119c187046509760fc840a84b7077c1194161a0ee077c0b08ea084af07ec007425180860adc0ed424d8086037a124c01f2501091e0d3817e8487005c0d281e783ce4d0209dc1a7027508e61348156846b069c0ec423383d64a7a118c0c9055108b60818720800b0994002422b8572062a113c2670119089600d80de8317017406f86a10316074a0ffc1ff0381088609a805c84330ae40e042158072004a102c045018e004a101c7cb020903fe1a780fe83ef445c895856d0336066412c81f1099a4bac2ca41f39bfa050c73c41ed83be4dac02e41e983d239ea0f5c6a100b907a60a18dfe83cf040c38441e3834e003a0edc1fb0381071e0fd81bc8007000c0e341d980064c820c5c003031505fe001817e83af000c8b3419180060642044c0030111002e00591a68393002c19241c1800644a20dfc00326ad06f600191808303002c0c041b980063b5a0dac00b089106c60019270835f000c947417b800649b20bac00b236905ce00193c282df000c774416580062d2a0b0c00323e1057e001942482bb000c8964159800650b20abc0032895053e0018cb48297000c914414980064cba0a2c00314b5050e00591328283002c9a3413b80064cb209bc00b259104d600193948253002c8d7412780060f62092c00325850476005920e8237000c347411580061a4a089c0030d2d043600187a88217000c89241078006153a082c0030f55040e00191848203000c35640ff80162cb207ec00b23a903e600592568027002c00940ed8006450a075c00322b1038630085ca81bf000c93740dd968644648b540d780160d4c8da8433249e18fc7da408788e201aa042c087079a489428c808481a71c2496040cd80061492065c00b069e46ba058c00b22c902ae001914a81170994065407383e21652033c265011d00de220803680c70414989810880af114c194402380160d3c08c9165018a11041b291fb01be0bac01140079ec6001c7ba806306c629a420a8f9d1f0a01cc7d5824b00ae3b7422a8263244d015e7b18f8500e63eac1258067000e0d841a791c3033e002c001916525ea00e402b9135003637da03fc0031e71019e7b18f8500ce361a039c1c3000d019e0018007002e3dd40d281c30115017600187b2805f015c97a4025877a08043a240079eea01740338f911ec6001c7ce80251f5600bc06a8f84805f09640128fab003e018c7c2824b04c63b74912844524261df49b091c2804b018c7c2801f00f201fc0568241005e3e940d38379004a115420a92f71db900be0318f8500fe02b4120860d288a105401780731db900be12e807902322a9406d827104de0bcc1138345017206e4017407f80c63e1400f807904b2098c76e8119244a11145528fa5036a4a7420a875f01be45341208a3e80e702c43bf93b0800f3e447c2800b0006018c0398fab003e01e48ea803900b23b749478a71000e090488b940319da1054a228fa480e7002c001801f00c601e412640679f5a3dd47c282651f22018c7b1807300ce3eac20d824b026901ce0018f911f5a3dd47c2826500c6017403c8f9d015a0904039807f013704649d6407f8c721dfc88b8ee12385019e00580031f223d8c00f8fad1eea3e14031805d00f2019c7d281a723aa00e49968edd00fe021e97a809b238501fe03c808680cf000c13280670b6e01fa04dc231052e06fa043c00b23aa48941e68479010901f630080b080cf002c001837506e64a8422287af0f9e17bc30085670372163c06680d280bb018c7c2805d1b0e3e447ba8f63034a01f47d5824b087a019c7ce83211db901f67c88f631eea361c0d28f8500ba01f40e0808f1b0e3e4403e8fa5070a16d40d280630bca0fec67a825904c6097c12d8edd06423e74043841501ae11141fe8bc5099a0a3a043c385034a224418b8087083248343ab8447042e1e84055856280fb361c0d2807d011f000c926407d8c1a16d4031825904c617f476e844508fa3e741bf809b0832090420a944480bb3e446c380631f5a3e1402e8fab083601f40478f9c80bb3dd46c380030b82099467a8cf926b6450c3d582cd222e4c2c0ce82f900b9023e580806280fb114c112407580161572031d3371f46023c03e80630b7a4b447c880751dba3dd40018f850392) (ReplayFast.packedGroup 6 0x4340478237038a45340c6406183f2047202dc45304ca041403e8202806f069c13b4033a5a24312017c3510ad60b740ba90ea805b431416e90c88047001c01180c7005a008c0198037005e126475e80c11d4500be008802f00b6018487190e7018a07f479d90eb04c602fa030c02f003e024c030801128a607f4a2881bd04d9016e01783bd040208749c2934b0e0a449c88a402f802200bc8409393272e07f40d38153017900de019803700c6016c75d4063802202040c281fd018a018a040c03f022a467c06881e7077a08040cf80a1010100ce05a801f017600cc24c8ebd018303140e18e6922aa3b0a019c01f019a004406080ed02a600cc07281fd28aa046c67691550e12051c882411b94d24292072d0f1215245540e190fe80670394865803303fa1c240a390ce81db0044a29938503fa069ca28945502724d9a066d0e3214603140e18f3b22aa43a2060c2010182098c9fe8707228208ec0c4800e8183078c9c240bda11244fc98340bba0e229a483140b5806e02d40628134816b004401f81030e6602d40c281fd28aa033205ac03f038d00de05d8ea2805b008c0638023005a00dc75d80b5000209c475140b59d46016e05e80c51cd100de01b8017003e016c83f90a31b8a03141b18f3b0386033c13190e9006a2bdc0cf915280b700dc00f83670022016c04980b50ada04dc0fe80c101ca054c22a8263090a09e442f8b7303e205aa060d36728a2213c59240b5816a0184a2940b5877a080410e8b7b28a21f8412d8f3e81270314792806188aa098c12a405b8022418c017939706c607f40a984150c924222017d08527264e5c1de802e805b008c012802d1d5a29a475a402d804a004401f802d0042069412181250e12016c534907121964c2c0fe90ce80b70044060906303fa4c2c856402d804a18ac016801b00b629a41239071063e0554864405b804a00446dd909720c638a41b98375193e145c1ed813703fa42ac8568061033e04e2016c03f02061ccc0168a6920e20c7c0e18af7219900b601f81030fa21ccc38490a3212e349c8318375088a12c413e84b71e4a068423e90ac804b01e4862824520fd008e011801701da00b40128ea300b60514761405ba5a23ab443b84450125008e011801f005a00949688eac8047008c076802d004a016c1a982150235016e1b38e691d46016c02181ae80b7090412580b51d85008e016802500b6007c6af80231d59016e012835300b602c209ac043023739a475e813b1d4503b601282ed005a3ad4071c37306ea11ac22f81b281af0994042c2b701d900b6012802d010a007c00b92d11b7502160428025007e045489382dd04ba420a068c24302be371a060cdbb048642a2048c56d01c5021601f80c080c700fc08d911700c608e467690f480c73cf413f8f4480673cb467690c6805b00cc012802d003e02149688062810b00b400f8033004a0b1415b947127ee098c51a8374805b00cc01f8025023602440168135030a02140b8816103ed00b601f8115224e00b40b880d701a20b7412e882882e300fc0fc947103623d12048c03f02261b642df802d0122111413e9471146905860d38f3d03f206c2080c35303f903460a281911e8502462098375095a04fc7964033804a00cc00f92d120c500ce0128033005a3c5c9308111210902161a98084806700cc01280d10122007c53482dd06e60a24789817120d10346019801f004a4b4483040918b7e024205dc03f0236445c0bf409189aa11cc08c804709860242023c47310a5008e01180d08067009405d92e706e60dd41dc845f05da03f41d480470066067c0fc810103ce3c7205dc2dd02c100b617685bf06a602c45908047046202ec97a4025805a00940ffc00104e104be15b80aa804b009475140a98c1a01ac93e85fa804b009401680171b8a04bc012802d003e428c17182b706ce4fdc12c82631e7602a404190e6825f009483f411d8466003a05fcced231a48fa017c201268a46946454025805a04bc05f8367002e0094017856d28e20adc9fb825904c604740548dcf0b7603fc06587e8823b0d3c0fe8f44815315b41a78013244a0f3402380a9023a1ed2017c01700020adc017825f03fe372a12fd3f704b2008c041823d815643fa017d3f704c600040ff8f40804b00b409780bf004a00bc2b6811d211100be016812f017e005c22982b51b620d3c00d8e1f1e2e004c0178360804b00b409780171b6200948428455088a07e400083bd1e2e214c912815104b2468a012d0850002009205fc23d002e007c6dd806386ce02fc15b93f704b2098c79281190106489403190a908f615b42ca83f107ad08f600f9062837b1e1c39a877f222e4c2c0c492fe825f04bc01681bd06a207f412f41bd803e15b484b811d050104be016825f002e006c00f8001025e091c0de81df14d208f2097d0632152425c6dd911b025e3c9212fc25f00590a06867947120e1097e00d801f017e091c12d81bc848f29a49958e36817f02fc831423d80a2432a0e6ce45265642920ded0c914d2429a042c085016100b69a7802c830b091c878417fa83e42020a7d41520c5038607091d2826309645484037a3c61ccc390803f006e09740bf908304be0adc0c2823c806f478c3998721007e07e409a817f006e165c842814521fd00de2db8f33055607340c2823d0b2e4212016c14f005a)) (q (ReplayFast.packedGroup 6 0x594842404f804650e4027807f00b6001a027c04f00ff01fc783808f209901fe0888a6900fe022c7808f1d1db6010c0ed82bd1e42002c776408b80fe421403f808b014642240fd822f258102ce021800681470594836408ba04601fe03f808b1e1a3d5406b8ee2811701fc0458ee704a23c42045c08b1db2028c126407f819601fc7de905d010b0adc0bd407f81660214067807f004601b41fd8351001603347f840cf811a03ac15b8fbe819b007406b8fb103e502160428f7a819703340658165011f099c047808d1f01033617680e28197413488d873f1f8502fe0b483130bfd008e5348022808f3fcc00e8e108047008c7518041029e3f62011c0070046011c74281111d8e010c1154047817e011c9738ef0818304646c94047817e0d9c003803f008e030415d92e71e0e040c3999151228e28d443b8f42818302fc06092e7015903069738f46817f02fc7e580c10522403a060c111004502fe00380bf14da0aec01f80cb020603049a140cb803e089c85640bf804602fc53680c125da055a060c03f02261b64133813f028a12b49279104817f007c08890ae80eb00fc15d817280a316f403a402780ba1a842bf4023804640247ec8fcb14da030400340238046009c811908b210a3a8c1008a6d2112049c02883b924063c5a028c269037d009e01180bf008e08847498ec714da001c02e8ec50576009a023c01f002e3c946dd8051008d02fe01180bf1d263b1c39f8ec0817f008c11080bf003e42a439f90ae817b4d24714801b1fd1008e0638022815b3bc40058f06804729b497380ad1d26008c74240ad815a001c06592ed0179032e77880231e0d02f60ab80bd209a099c81140ad94da4b9c05640c18d464032056c0b704f202fc00590091fb23bc40f280ad000e08345ae40bf9f96007c81740bd801640248068ef10402087a05bcead003e3a1205ac2b7038102b69c78b532595011e2398047244a40f48e140a389ee3c0a047c2670109022613280ac80e703d40e0406f803638ca032c2b901d50166000805880a30314028401580ca0052033c0c50799018e1f9806e80a7010c044404f84ca0214003403380163f62013c73522a100961a982048017018c027801b003e00cc012800b0046009c1a9805325a2019a029c0c7004f006c00f8053004e3d22031c04f00c600ca027c08f001601cc027408f801601cc863802521c600cc53690f50372001a039c0bd0046023c0518073016a0d4c0588a9501bd02d60d38f2d036a07646f64073804a01cc05e90c480e7008c012808f014600cc0da8e43034e00f40ee92fb01ba1bdc8739117016a15b41e88073032d02d679d90eb21ce07dca1790c48147023c0d38033004a4c9c15b80430d2a03ac0ef945b0fc23d2a047c07f006501f6126800680cf050c715404f809e487a029ce4f01f242c2012c02500fa002c02981a700ce098c6768707228208fc043c2b7000d019e12b80ec80a7014c00d802500fa01e4005938504c6001c3dd81cd21dd014e012807d010e01fc0d38011267a019c029945103fa514a043c02500fa002c03f938480c7069c000806280b3069c001405180b203f2013c2630159002e013800b002200cc0288087011e001c15b823d223602ac9b3408f822207f4875408780a200cc00580d7266d014601980270016021c003801100f2014415b8053047a07f4882824b26fe052487d932b1c95014685590ad049616ec0fe81292152429c0ef805d00a21bfc0008192810f00cc013800b010e001c534808f109e4b62047c12f2199021e132807901aa42aa019c00b272600960058033004a008c0438007018207d2043c36106c613b484485bb0196033c05183b280a7010c04781828067002c05f9392804b002c9c9800b004a29a4011907106c6105431c877f02b64e5a012c5e5001602d41248025019a044483f4025a0e2009416e908327b6418a013c053001600440198087026e0d8c217802721d5021e05b80530016004409b8087000d00ce005805300664cdc0638ae92145021e06386a321cd00ce029808714d200ca043c053016e002c0088137004a032400380d1010e035c02d40d1a196446c796405ba202446c7a24053801602dc06881c300b5009e013805280b701e400881372152016c8568027214e042c0829127222e074499c82632679034603c8011026e034401380530c26425a068c011026e034453490cb219e1a8c7ce40d180f2004409b90a9011642b205bc00b016e4e4a066cf85210a010c994908903f617cc0694025804a428a060c0171b6102fe05a800a816f002c0e180b580f2418a03bc1bb165500b603b81a88017002c03e8007004600b4968800b002e007c6dd80230016007c00d800700fa00b41a98143016e37ac70d911b022238ba016c01b005a0d3c0a18e42805b007c0ff9064801700b4968802d00fa001c011834f0016050c01c81030dfa1c843998e43016a41fa05bc2ed0b7e2c8405b8230805b00b405ed34f000d02de05b92f4816301140584081833e4a62017c22d1dc900b6040807d000e008c02181b902061c8488a93cf005a50e401790f68103020483140bb86ee28d479d942f21d50206a0b800680fb001c04081ff00f902d602182608143010c0ed407d8046020400f801b00f9024e021814e811f061c12b408183ea001a03ed06301f2387a031c18b001e) (ReplayFast.packedGroup 6 0x154c01680472736214a023c01114b100b61a8847b01fa0f5a007c047000e018c02f803f06a2154c783806901ea3a4c5498153001e00b403f400f8aae003c1a9835104e60c2c1f883d70a2610e4472407f8aae17fa034c00700c6017c2c3803f06a60d440248021090a09e40be896100fe01b4057806880ff0d441a9817d090a3c1c2a98e9302a605ac4704047800e018c02f803f06a60d441998339058201fc78384e91d2605a40a98047090a0202023c35306a202542898047051d02561a98439020901fe08f810300ef1adc00893732782093a034c35306a212140be8841133e086c05282ff26f21aca031c1f100c600fc1a78007205e0d4c821902301e20adc021873100fe3c1a031c351001a0c5403180950a36083c09583d680bf00fc1a9855706a200342a9805f023204840918069015e01dc04e83b901320c541058273067605b40db82c10a2a193c2ff87b90211027601f835300be0464783835120863bdc81b4077815e0d4c2ab8351001a154c89b8097192e146c24080f5277613140be864f0f72287a034c3511d26084c106806912b60274824405f807e0d440108077006202e40578e93006a067c02f8069a06e0ef4824405f800a04341068351042600444e4886f12b605e424e805f071e0d5c4fd806901b64b744bd9103068a0a2c49982f5022e0b5410b86d31a220cba034c00d0092036403491b3172617042ed856f0215017e00889e500be06ac06d410d869e40ba085c89f055a281203bc03100ee09aa084c17d143d04167498f0702d20d7a081c55704de1d642fd408182fa238201fc081007e040608c93728103001c02180ed020e041415b80be80af155c02781030bf5013e15282a71df500fe01f80bf000e02cc15b8105020d00fe01f80ed0016001c02784e903e202fc05982b70e621ae402b404f801603b405180af06a6155c0068553040e059c04b93bb0c9e013c262403f810203d400280ed007d03d61a9855706a2003405784e9012e0404025403f817e0d4c1478007007e0b1c15b8109137500fe1a9834f007e4a4407a8ea282130d4c1a794151a6502060f8808101da001c05f8043056e44c40828720810307c400380bf01660adc0ea80810e3504160038353069e0a3c16389bb19ee0784699410385320a5c77d4101801a0c44189809681bb037406f40ff9d460574002402f83be00bc05f40fd87e64bd2076c00b0009039601980e481cf3f9c00590a0803b007c00e40e1896a037a049cff90016436202cc059045602fa00ec005003a024a06ec0411d6902fe05f82a11fb1030e00281431c21020688b80810331030623a806a816f02dc9c3847501ce4c5201ec03d1c5101461a98050817f00cc83140b5808239a2056c03d003a1522023c09107ad00ce0568033008d02b60238007015a002c014914125b24032056c04700160402023d2d1008d026e01e8dec808f026c02380b320fe08ac87640a9846a436204dc04701364cac014916d06c6105400393b904463932045c0410115006e125801a8137026c872802922da026c1b18415000e4ee487e409b808e077c02e86a10136001c9e78b112121026e023802922da01743508363082a001c9e793b92115022e03080de80e7010475f405784c63bf2023d00f1a06070c8018007057a3f64061900a8037006c045400381da011a000c001000500167428fcb000a3fd402b900901363f6202bc05706a2001c7ec947103fa4032007d38f017d001605a90031f963f6402b80050b6e028c2b6800f201a099436a93f70e120aac8b780dc801f015c00281f90b6e028c00790050c1a02a42fd83b91545003e0518057000a51542b680ff1fd207e4051836b15520ee40568aa32566003c22281ad0182042202bc0fd1fb1001605a900301c201cc0028fc51f8e3f4420d81771fa2028c7e3841b00ad03867ec8073000a402c7f4841b01c2403431c87030da90386805841b0146015e01486f30f4e1c7422280e0800b02d480180050206015a002c0051fb1040e0808072800b001403941018302028a002c0a30302001207ed00f011f010404740b5814601cc08080fc80e701047e581f900e6086405a8f6e81fb3f2c0028fd880e701cc7f24005800a403207cc2b903d903d673480f11d5902ee36c91410175022e04581dd27c502ee8b682bb097207bc05d823e81db007c00d8e3480df007c03740e5803e005c6dd40e384ea001a06ec453239d035e03c8fe881ab0ae4064402f808600ba045c2b9011503260f5808b807a022a05bc0c9016d034e0fd829e81a301ac80240cfa88a402a00ac143002903361a980b0819707ec8ab40bb826204f2051c0a3201102de23a857281473f647e5809b84a2001a02bc0571fa5024e0a18e0680b7016c00340898112037a047c1f90431022e0ee81d280b729a402d8fd900b6024a03fc25900cd016e01183510116016c122805d049a1a8403f405b80b63fa2045cfcb00b7505c02d800b053602cc0c5405ba05e022c9fa8023048a016c74981b51c2a07747ae824101362c02045c05b01e23c1a03fc0bd056e46240a180b680b729a4011907f2146016c82190030046007c00590ed057603ac011836702de056405d8eba80b7008c873907f04a2410a027c04509ce13aca094023a5ce29b40279089009e3c5c02d94390045016e03f804f00b501fe027902280b7))) (q (q (ReplayFast.packedGroup 5 0xf401c80171cea00ae030802a80733b2c01f910c802700ec0518353002600e402292d1011201bc06f403b807a003c051806708ea001c1a9804710ee00ec00586550156395402c8e6080930334033403d86a600f4051801f00ea487a01ec00f0066028c0058077007a0d4c00a8049218207ec0298f9a8093019c03b803d01460ae405580c9009203040668e3080930ae413d8dbf0196012203bc03d0146003c03b80331ab604cc0968001029901de051804f8116003a01ec00f007a019c051800b006604cc14d80b70d2209641328eb1009e42fa01ec00f0066028c007800b001a019c01e829b011203240558e33018238c203ac039002501a60118353008e3902031c0230faa018a033c067001e021c0bd406780ce35d4007827b1de1019e0118f2d25a2003c034800501da019c795803f1ccd01a6006805d013602f42a44067816a505200dd0cd00364342018c0230061018e81683371d55007666392b48013002400e405f8012030a02bc009017500560048014809f0024041404b801207a2023c00902850036004800c80270024009403f811e02fa01ac1b9017d00ae0ac80be8013003c0eb8021007e098c0ce81fb004200fc13180330012011c03c802b01ce052c7c7402b820e00cc01580d7008d00ae8b7800b008e008403c83fb007e016c69a80070806111407290af21520ddc03a84988013008401f826303ae06740cd8107033e07c401f804708aa0084131807900121d94363836d191603dc07983b902a201ec087802b013e00d46ad4047818e011a024d2d11b81011e0258047009209d47bb404b9f9a0126023803f010a00cc023803f1f2603a47b24047817e409201fc0c5007e3c9403c936c807f00cc783401785760282008c017002100c605f9020805b00cc0074021817e003a008c24d1ee5003e81180e31f9500360a1855300be003c006806d0b2a08a41049409062a019c007855700420d4c006806d0aa6017c2ca8229281217fc0088209062a03bc186803f06a23c1c9f780070fb6054c3dc88e4801b00fc749802d001e00340578099008e03ec018404780be003c0579137040e003404c80210aae17fc2fd81b7009e496c2bc8efa805b017c0079137040e0034057809900420d4c2ab835100ae09cc0254021801e017c2c3803f06a60d440248021005a01b40578047090a05f44ff884107ce029c35987771452142c1e14047820200b601f83531d26003c02f83510aa61654114940904120c5403380071e0e12140be815311c1003e007802d023201da016c00f00c6003401680af012e058c02381b726e5011e00680af012e155c2ff80fb26e500b6007806300be) (ReplayFast.packedGroup 4 0x24011801321764af486e401381aa02fa004c013005a0b7401180170012428484c8fe700b240b2004c017002600c416e802306a6002400d803b001e009c01b8092804f0ae402c80eb21ad006e011801700260d4c0048ff5002600c416e80230036003c06a80a88037004c01882dd0046006c01c9041007a3a4c01381c9207500f602480308073008c16e8013007208840348eb88073004c0118059218d006e7098e4100b238e200bc0130062019c16e8023002e00e423a81c900d6028c00d8e368073004c011801700620b7401c803b9f9240040328ffe8073008c16e8013006200e482080d51c2500e6009803105ba008c1118e4100ca38fa00bc0130062019c01682dd00460d4c00b8fe7205a00e484f82650162018a01cc013005a008c01882dd0faa019c23a806b0156427200bc0130062019c1a980b10046004c1a980090026008c06e40138042004c01682dd001e3fa4059805d015a019c0028353243e005402f80b1016e0ae40758e0e8027003c05f8013001e005c01c805d282a460c10881cb071900e601682dd0535005e07580ab002e15a416e8353028201442dc9112802f0d4c15c80ab039205042dc80eb2209004e007802d002e0164007802d002e0b74009818f01163aca00bc03d00260b7400b90b7236e3b3200bc2dd0026)) (q (ReplayFast.packedGroup 3 0xa2001c009000636840088fc88013000c7fa80e500f9000e0168003001240b47498041282a3f22004c003000a00b4004801f01b9002600280e700563aaa001c021001e003471b8ff5001603548684001801e004c045800f0012004c000800301da03fc73d40098006002400780ed0026005c7528ed3034601cc0c54017809e004e0028003805a006c0098017001e002c012806d06a60004001802f009500060ef80bf057203e4046805d00021a840ca81ce8037088c00bc0251c1200b41128fe88027003c01980090026008c7fd80251c163fbc00e8f668027004c0168025001238b400f824d1bf5004e016800f0016) (q (ReplayFast.packedGroup 2 0x14c00c9349001a364a009d175201645e41b5844501a10046000800b0006001c02180e1201a00242dd80a3000a1f6c1c582e7058246a410384cd0bf60244222805500e201343cc80ce8013000400380bf04a6010c004900e8017001c00080bf056e00141a8825300b600540698035201250bc806400980ae) (ReplayFast.packedGroup 1 0x2101c600b400780030002400a001cfe9017e001400580030146001c02180e1201a00242b68011095a004c1dc859503e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31230 : (runProg 6 (evenMask 217) (s31230,get4 s31230 0) p31230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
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
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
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
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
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
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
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
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h82 h83 h85 h89 h100 h101 h114 h115 h120 h127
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
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u120 (R u112 (R u96 Z3310 96) 112) 120)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s31230 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R Z7538 u82 82),(R u1 Z4 1)⟩,⟨Z1167,Z4630,Z1167,Z1167⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z5454 u100 100),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3052,(R (R Z6946 u82 82) u83 83),Z3052,Z3052⟩⟩,⟨⟨(R Z323 u3 3),Z4123,(R (R (R Z7706 u37 37) u89 89) u101 101),(R Z323 u3 3)⟩,⟨(R u32 Z1414 32),(R Z4861 u100 100),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2237,(R Z5692 u127 127),Z2237,Z2237⟩,⟨Z3235,(R Z7085 u82 82),Z3235,Z3235⟩⟩,⟨⟨Z550,Z4272,(R (R Z7813 u37 37) u101 101),Z550⟩,⟨(R u32 Z1578 32),Z5077,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2404 48),(R (R (R Z6369 u37 37) u82 82) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3498,(R (R Z7321 u83 83) u89 89),Z3498,Z3498⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4446,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1826,Z5263,Z1826,Z1826⟩,⟨(R u120 Z2776 120),Z6778,(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3701,(R (R Z7422 u77 77) u83 83),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z141,Z3986,(R (R Z7579 u83 83) u89 89),Z141⟩,⟨(R u32 Z1218 32),Z4682,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2160 u10 10),Z5483,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R Z3099 u128 128),(R Z6987 u89 89),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z353,Z4162,Z7740,Z353⟩,⟨(R u96 Z1452 96),Z4924,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),Z5745,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3328,(R Z7119 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R u74 Z605 74),Z4318,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1632 32),(R Z5138 u100 100),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2457 48),(R Z6529 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3524,(R Z7352 u89 89),Z3524,Z3524⟩⟩,⟨⟨Z990,Z4494,Z990,Z990⟩,⟨Z1963,(R Z5326 u127 127),Z1963,Z1963⟩,⟨(R u120 Z2876 120),(R Z6809 u83 83),(R u120 Z2876 120),(R u120 Z2876 120)⟩,⟨Z3761,(R Z7459 u77 77),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4028,(R Z7604 u83 83),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1307,Z4734,Z1307,Z1307⟩,⟨(R u74 Z2182 74),(R Z5558 u127 127),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3141,Z7008,Z3141,Z3141⟩⟩,⟨⟨Z404,Z4202,Z7765,Z404⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4982,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2327,(R (R Z6070 u37 37) u101 101),Z2327,Z2327⟩,⟨Z3424,(R (R Z7148 u37 37) u101 101),Z3424,Z3424⟩⟩,⟨⟨Z680,Z4358,Z680,Z680⟩,⟨(R u96 Z1653 96),Z5184,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),(R Z6717 u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3579,(R (R Z7373 u37 37) u101 101),Z3579,Z3579⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R Z4550 u127 127),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R Z1999 u37 37),(R Z5375 u100 100),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2946,Z6846,Z2946,Z2946⟩,⟨Z3830,(R Z7487 u77 77),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z293,Z4070,(R Z7688 u89 89),Z293⟩,⟨Z1372,Z4769,Z1372,Z1372⟩,⟨Z2218,Z5627,Z2218,Z2218⟩,⟨Z3189,Z7035,Z3189,Z3189⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4232,Z7796,(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1546 96),Z5057,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2363 48),(R Z6237 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3454,(R Z7302 u77 77),Z3454,Z3454⟩⟩,⟨⟨Z749,Z4400,Z749,Z749⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),Z5226,(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨Z2648,Z6742,Z2648,Z2648⟩,⟨Z3644,(R (R Z7402 u77 77) u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u21 Z1105 21),(R (R Z4588 u100 100) u127 127),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2030,(R Z5411 u127 127),Z2030,Z2030⟩,⟨(R Z2996 u114 114),(R Z6890 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3866,(R (R Z7519 u82 82) u89 89),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3919,(R (R (R Z7542 u37 37) u82 82) u101 101),(R u65 Z28 65)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4650,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2121,Z5458,Z2121,Z2121⟩,⟨Z3077,(R (R (R Z6951 u37 37) u82 82) u101 101),Z3077,Z3077⟩⟩,⟨⟨Z330,Z4134,(R (R (R Z7710 u37 37) u89 89) u101 101),Z330⟩,⟨(R u32 Z1424 32),Z4878,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2241,(R Z5711 u100 100),Z2241,Z2241⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7090 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z562 u67 67),Z4280,Z7827,(R Z562 u67 67)⟩,⟨(R u32 Z1582 32),Z5091,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2408 48),(R Z6393 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3505,(R Z7325 u83 83),Z3505,Z3505⟩⟩,⟨⟨Z897,Z4462,Z897,Z897⟩,⟨Z1840,(R Z5271 u100 100),Z1840,Z1840⟩,⟨Z2807,(R Z6787 u77 77),Z2807,Z2807⟩,⟨Z3707,(R (R Z7439 u77 77) u89 89),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z160,Z4002,(R (R Z7583 u83 83) u89 89),Z160⟩,⟨(R u120 (R u96 Z1236 96) 120),(R Z4692 u127 127),(R u120 (R u96 Z1236 96) 120),(R u120 (R u96 Z1236 96) 120)⟩,⟨Z2167,Z5494,Z2167,Z2167⟩,⟨(R Z3104 u128 128),(R (R Z6993 u37 37) u101 101),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z377,Z4171,(R (R Z7744 u37 37) u101 101),Z377⟩,⟨Z1463,Z4932,Z1463,Z1463⟩,⟨(R u112 Z2281 112),Z5800,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3337,(R Z7126 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z622,(R Z4330 u100 100),Z622,Z622⟩,⟨(R u32 Z1637 32),Z5145,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2462 48),(R (R Z6538 u37 37) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3543,Z7360,Z3543,Z3543⟩⟩,⟨⟨Z995,(R Z4510 u127 127),Z995,Z995⟩,⟨Z1969,(R Z5339 u127 127),Z1969,Z1969⟩,⟨(R u120 Z2885 120),(R Z6816 u83 83),(R u120 Z2885 120),(R u120 Z2885 120)⟩,⟨Z3765,(R (R (R Z7464 u37 37) u77 77) u101 101),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z247,(R Z4046 u127 127),(R (R (R Z7608 u37 37) u83 83) u101 101),Z247⟩,⟨Z1314,Z4743,Z1314,Z1314⟩,⟨Z2193,(R Z5597 u127 127),Z2193,Z2193⟩,⟨(R Z3154 u127 127),(R (R Z7013 u37 37) u101 101),(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4210,(R (R Z7771 u37 37) u101 101),(R u65 Z447 65)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z4995,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6105,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3430,Z7156,Z3430,Z3430⟩⟩,⟨⟨(R u74 Z714 74),Z4370,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5195,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2483 112),(R (R Z6723 u37 37) u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3615,Z7377,Z3615,Z3615⟩⟩,⟨⟨(R u21 Z1050 21),(R Z4560 u100 100),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z2010,(R (R Z5381 u100 100) u127 127),Z2010,Z2010⟩,⟨Z2965,(R (R Z6858 u37 37) u101 101),Z2965,Z2965⟩,⟨Z3850,(R (R Z7492 u82 82) u83 83),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4082 u100 100),(R Z7692 u89 89),(R Z298 u66 66)⟩,⟨Z1380,(R Z4774 u100 100),Z1380,Z1380⟩,⟨Z2225,(R Z5646 u127 127),Z2225,Z2225⟩,⟨Z3193,(R (R Z7060 u37 37) u101 101),Z3193,Z3193⟩⟩,⟨⟨Z519,Z4243,(R (R Z7800 u37 37) u101 101),Z519⟩,⟨(R u96 Z1556 96),Z5061,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2377 112),Z6285,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3460,(R Z7306 u77 77),Z3460,Z3460⟩⟩,⟨⟨(R Z771 u77 77),(R Z4418 u127 127),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1770,(R Z5237 u100 100),Z1770,Z1770⟩,⟨(R u113 Z2708 113),(R Z6764 u77 77),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3654,(R (R Z7407 u77 77) u82 82),Z3654,Z3654⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4598,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2041 48),Z5432,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3006,Z6899,Z3006,Z3006⟩,⟨Z3872,(R (R (R Z7523 u37 37) u82 82) u101 101),Z3872,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3951,(R Z7548 u82 82),(R u65 Z32 65)⟩,⟨(R Z1199 u83 83),Z4662,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2134,(R Z5467 u100 100),Z2134,Z2134⟩,⟨Z3082,(R Z6958 u82 82),Z3082,Z3082⟩⟩,⟨⟨Z340,Z4147,(R Z7717 u89 89),Z340⟩,⟨(R u32 Z1431 32),Z4910,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),Z5719,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3320,(R Z7097 u83 83),Z3320,Z3320⟩⟩,⟨⟨Z574,Z4290,Z7851,Z574⟩,⟨(R u96 Z1603 96),(R Z5101 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z6419 u37 37) u83 83) u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3510,(R Z7330 u83 83),Z3510,Z3510⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z4474 u100 100),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1936,Z5298,Z1936,Z1936⟩,⟨(R u120 Z2817 120),(R Z6797 u82 82),(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3719,(R (R (R Z7445 u37 37) u77 77) u101 101),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R Z4012 u100 100),(R Z7593 u83 83),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R u96 Z1244 96),(R Z4706 u127 127),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2171 74),Z5516,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3115,Z6998,Z3115,Z3115⟩⟩,⟨⟨Z382,(R Z4186 u127 127),Z7748,Z382⟩,⟨(R u21 Z1477 21),Z4954,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2302,Z6014,Z2302,Z2302⟩,⟨Z3388,Z7135,Z3388,Z3388⟩⟩,⟨⟨Z633,Z4338,Z633,Z633⟩,⟨(R u96 Z1643 96),Z5157,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2467 48),Z6561,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3559,Z7364,Z3559,Z3559⟩⟩,⟨⟨Z1008,Z4518,Z1008,Z1008⟩,⟨(R Z1973 u101 101),(R Z5351 u127 127),(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨(R (R u120 Z2891 120) u128 128),(R (R (R Z6831 u37 37) u89 89) u101 101),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩,⟨Z3773,(R Z7470 u77 77),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z265,Z4054,(R Z7616 u83 83),Z265⟩,⟨(R Z1333 u10 10),Z4752,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2202,Z5603,Z2202,Z2202⟩,⟨Z3158,Z7017,Z3158,Z3158⟩⟩,⟨⟨(R u74 Z491 74),(R Z4216 u100 100),(R (R Z7775 u37 37) u101 101),(R u74 Z491 74)⟩,⟨(R u32 Z1522 32),Z5006,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2349 48),(R Z6115 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3436,Z7165,Z3436,Z3436⟩⟩,⟨⟨Z724,(R Z4382 u100 100),Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5209,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z6732,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,Z7390,Z3619,Z3619⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z4568 u100 100),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z2022,Z5385,Z2022,Z2022⟩,⟨(R (R Z2971 u50 50) u57 57),Z6868,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3856,(R (R Z7498 u82 82) u83 83),Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z308,Z4094,(R (R (R Z7697 u37 37) u89 89) u101 101),Z308⟩,⟨Z1405,Z4782,Z1405,Z1405⟩,⟨Z2229,Z5657,Z2229,Z2229⟩,⟨(R Z3207 u128 128),(R (R Z7069 u77 77) u83 83),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z4250 u127 127),(R (R Z7804 u37 37) u101 101),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),Z5065,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2387 112),(R (R Z6307 u77 77) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3465,(R (R (R Z7312 u37 37) u82 82) u101 101),Z3465,Z3465⟩⟩,⟨⟨Z775,(R Z4430 u100 100),Z775,Z775⟩,⟨(R (R Z1812 u100 100) u115 115),(R Z5248 u100 100),(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨Z2754,Z6769,Z2754,Z2754⟩,⟨Z3672,(R (R (R Z7412 u77 77) u83 83) u89 89),Z3672,Z3672⟩⟩,⟨⟨Z1148,Z4610,Z1148,Z1148⟩,⟨(R u120 (R u112 Z2064 112) 120),Z5438,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6935 u77 77) u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3876,(R Z7527 u82 82),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3976,(R Z7555 u82 82),(R u1 Z39 1)⟩,⟨(R u32 Z1206 32),(R Z4670 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2141,Z5474,Z2141,Z2141⟩,⟨Z3092,(R Z6969 u83 83),Z3092,Z3092⟩⟩,⟨⟨(R Z348 u67 67),Z4154,Z7735,(R Z348 u67 67)⟩,⟨(R u96 Z1445 96),(R Z4920 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2255 48),(R Z5737 u127 127),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3324,(R Z7102 u83 83),Z3324,Z3324⟩⟩,⟨⟨(R u74 Z593 74),Z4306,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1628 32),Z5118,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2434 112),(R (R (R Z6501 u37 37) u89 89) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3517,(R Z7346 u89 89),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4482,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1945 u37 37),Z5316,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨(R u120 Z2869 120),(R Z6804 u82 82),(R u120 Z2869 120),(R u120 Z2869 120)⟩,⟨Z3756,(R Z7451 u77 77),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z194,Z4018,(R Z7598 u83 83),Z194⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z4727 u127 127),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u74 Z2178 74),Z5537,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7003,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z391,Z4194,Z7759,Z391⟩,⟨(R u21 Z1484 21),Z4972,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2314,Z6037,Z2314,Z2314⟩,⟨Z3395,Z7144,Z3395,Z3395⟩⟩,⟨⟨(R Z641 u9 9),Z4346,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u96 Z1648 96),(R Z5164 u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),Z6650,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3566,Z7369,Z3566,Z3566⟩⟩,⟨⟨Z1034,Z4534,Z1034,Z1034⟩,⟨Z1977,(R Z5363 u100 100),Z1977,Z1977⟩,⟨(R u113 Z2927 113),(R Z6837 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3820,(R Z7482 u77 77),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z281,Z4062,(R Z7625 u83 83),Z281⟩,⟨Z1360,Z4762,Z1360,Z1360⟩,⟨Z2209,Z5617,Z2209,Z2209⟩,⟨Z3180,Z7027,Z3180,Z3180⟩⟩,⟨⟨(R u74 Z504 74),Z4226,Z7786,(R u74 Z504 74)⟩,⟨(R u32 Z1532 32),(R Z5015 u100 100),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2359 48),Z6133,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3446,(R (R Z7294 u77 77) u83 83),Z3446,Z3446⟩⟩,⟨⟨Z739,Z4390,Z739,Z739⟩,⟨Z1725,Z5215,Z1725,Z1725⟩,⟨(R u113 Z2519 113),(R Z6737 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3637,Z7395,Z3637,Z3637⟩⟩,⟨⟨(R u21 Z1096 21),(R Z4582 u100 100),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2026 u101 101),Z5398,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2988,Z6872,Z2988,Z2988⟩,⟨Z3861,(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z315,Z4114,(R Z7701 u89 89),Z315⟩,⟨(R (R Z1410 u83 83) u89 89),Z4819,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2233,(R Z5666 u100 100),Z2233,Z2233⟩,⟨Z3223,(R Z7078 u77 77),Z3223,Z3223⟩⟩,⟨⟨Z541,Z4264,(R (R Z7809 u37 37) u101 101),Z541⟩,⟨(R u32 Z1574 32),Z5070,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2399,(R (R (R Z6319 u37 37) u77 77) u101 101),Z2399,Z2399⟩,⟨Z3491,(R Z7316 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4438,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1819,Z5259,Z1819,Z1819⟩,⟨Z2768,Z6773,Z2768,Z2768⟩,⟨Z3683,(R (R Z7418 u77 77) u83 83),Z3683,Z3683⟩⟩,⟨⟨(R u21 Z1160 21),(R Z4619 u127 127),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z5445,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R (R Z3046 u115 115) u127 127),(R Z6939 u77 77),(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩,⟨Z3880,(R Z7533 u82 82),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R (R (R Z7539 u37 37) u82 82) u101 101),(R u1 Z7 1)⟩,⟨Z1173,Z4642,Z1173,Z1173⟩,⟨(R (R Z2109 u9 9) u57 57),Z5455,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3054,(R (R Z6948 u82 82) u89 89),Z3054,Z3054⟩⟩,⟨⟨(R Z326 u3 3),Z4124,(R (R (R Z7707 u37 37) u89 89) u101 101),(R Z326 u3 3)⟩,⟨(R u32 Z1418 32),(R Z4863 u100 100),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2238,Z5693,Z2238,Z2238⟩,⟨Z3236,(R Z7086 u82 82),Z3236,Z3236⟩⟩,⟨⟨Z557,(R Z4274 u100 100),(R (R Z7814 u37 37) u101 101),Z557⟩,⟨(R u32 Z1579 32),Z5079,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2405 48),(R (R (R Z6370 u37 37) u82 82) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3500,(R Z7322 u83 83),Z3500,Z3500⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4450,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1828,Z5265,Z1828,Z1828⟩,⟨Z2780,(R (R Z6782 u77 77) u89 89),Z2780,Z2780⟩,⟨Z3703,(R (R Z7434 u77 77) u89 89),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z152,Z3990,(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),Z152⟩,⟨(R u96 Z1229 96),Z4686,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2161 u10 10),Z5488,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R Z3100 u128 128),(R Z6989 u89 89),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z354,Z4164,(R (R Z7741 u37 37) u101 101),Z354⟩,⟨(R u96 Z1456 96),Z4926,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),(R Z5746 u127 127),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3331,(R (R (R Z7120 u37 37) u89 89) u101 101),Z3331,Z3331⟩⟩,⟨⟨(R u74 Z606 74),Z4322,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1633 32),Z5139,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2458 48),Z6533,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3525,Z7353,Z3525,Z3525⟩⟩,⟨⟨Z991,Z4496,Z991,Z991⟩,⟨Z1966,Z5331,Z1966,Z1966⟩,⟨(R u120 Z2878 120),(R Z6812 u83 83),(R u120 Z2878 120),(R u120 Z2878 120)⟩,⟨Z3762,(R (R (R Z7461 u37 37) u77 77) u101 101),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4030,(R (R (R Z7605 u37 37) u83 83) u101 101),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1309,Z4736,Z1309,Z1309⟩,⟨Z2183,Z5587,Z2183,Z2183⟩,⟨Z3151,(R (R Z7009 u37 37) u101 101),Z3151,Z3151⟩⟩,⟨⟨Z405,Z4203,Z7768,Z405⟩,⟨(R (R Z1514 u85 85) u89 89),Z4984,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2333,Z6073,Z2333,Z2333⟩,⟨Z3425,(R (R Z7149 u37 37) u101 101),Z3425,Z3425⟩⟩,⟨⟨(R Z694 u10 10),Z4362,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1655 96),Z5185,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2478 112),(R Z6718 u83 83),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3591,(R (R Z7374 u37 37) u101 101),Z3591,Z3591⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R Z4554 u100 100),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R Z2001 u37 37),(R Z5376 u100 100),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2958,Z6850,Z2958,Z2958⟩,⟨Z3842,(R Z7488 u77 77),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4074,(R (R (R Z7689 u37 37) u89 89) u101 101),(R Z294 u66 66)⟩,⟨Z1374,Z4770,Z1374,Z1374⟩,⟨Z2219,(R Z5637 u127 127),Z2219,Z2219⟩,⟨Z3190,(R Z7055 u83 83),Z3190,Z3190⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4234,(R (R Z7797 u37 37) u101 101),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1547 96),Z5058,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2364 48),Z6253,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3455,(R Z7303 u77 77),Z3455,Z3455⟩⟩,⟨⟨Z767,Z4404,Z767,Z767⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z5228,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6743,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3645,(R (R (R (R Z7403 u37 37) u77 77) u82 82) u101 101),Z3645,Z3645⟩⟩,⟨⟨Z1114,Z4590,Z1114,Z1114⟩,⟨(R u48 Z2032 48),Z5420,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2997 u114 114),(R (R Z6893 u37 37) u101 101),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3868,(R (R Z7520 u82 82) u89 89),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3923,(R (R (R Z7543 u37 37) u82 82) u101 101),(R u65 Z29 65)⟩,⟨(R (R Z1196 u83 83) u85 85),Z4652,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2130,Z5459,Z2130,Z2130⟩,⟨Z3078,(R Z6954 u82 82),Z3078,Z3078⟩⟩,⟨⟨Z334,Z4138,(R (R (R Z7711 u37 37) u89 89) u101 101),Z334⟩,⟨(R u32 Z1425 32),Z4904,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,(R Z5712 u100 100),Z2242,Z2242⟩,⟨Z3317,(R Z7091 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R Z563 u67 67),Z4282,Z7828,(R Z563 u67 67)⟩,⟨(R u96 Z1599 96),Z5093,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2409 48),(R Z6409 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3506,(R Z7326 u83 83),Z3506,Z3506⟩⟩,⟨⟨Z900,(R Z4466 u127 127),Z900,Z900⟩,⟨Z1843,(R Z5272 u100 100),Z1843,Z1843⟩,⟨(R (R (R Z2810 u51 51) u53 53) u56 56),(R (R Z6793 u82 82) u83 83),(R (R (R Z2810 u51 51) u53 53) u56 56),(R (R (R Z2810 u51 51) u53 53) u56 56)⟩,⟨Z3708,(R (R Z7441 u77 77) u89 89),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z161,Z4006,(R (R Z7584 u83 83) u89 89),Z161⟩,⟨(R u96 Z1238 96),Z4698,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2168,(R Z5498 u127 127),Z2168,Z2168⟩,⟨Z3105,Z6995,Z3105,Z3105⟩⟩,⟨⟨Z378,Z4172,(R (R Z7745 u37 37) u101 101),Z378⟩,⟨Z1466,Z4940,Z1466,Z1466⟩,⟨(R u112 Z2287 112),Z5879,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3339,Z7128,Z3339,Z3339⟩⟩,⟨⟨Z627,(R Z4332 u100 100),Z627,Z627⟩,⟨(R u32 Z1638 32),Z5146,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2464 48),(R (R Z6539 u37 37) u101 101),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3553,Z7361,Z3553,Z3553⟩⟩,⟨⟨Z997,(R Z4511 u127 127),Z997,Z997⟩,⟨Z1970,(R Z5342 u100 100),Z1970,Z1970⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6817 u83 83),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,⟨Z3767,(R (R (R Z7465 u37 37) u77 77) u101 101),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z261,(R Z4047 u127 127),(R (R (R Z7609 u37 37) u83 83) u101 101),Z261⟩,⟨Z1316,Z4744,Z1316,Z1316⟩,⟨Z2197,(R Z5598 u100 100),Z2197,Z2197⟩,⟨(R Z3155 u127 127),(R (R Z7014 u37 37) u101 101),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨(R u74 Z486 74),Z4211,(R (R Z7772 u37 37) u101 101),(R u74 Z486 74)⟩,⟨Z1519,Z4996,Z1519,Z1519⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z6109 u77 77),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3432,Z7159,Z3432,Z3432⟩⟩,⟨⟨(R u74 Z715 74),Z4374,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5197,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2485 112),Z6725,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3616,Z7378,Z3616,Z3616⟩⟩,⟨⟨(R u21 Z1056 21),(R Z4562 u100 100),(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z2013,Z5382,Z2013,Z2013⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6859 u37 37) u101 101),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3852,(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4086,(R Z7693 u89 89),(R Z299 u66 66)⟩,⟨Z1382,Z4775,Z1382,Z1382⟩,⟨Z2226,(R Z5653 u100 100),Z2226,Z2226⟩,⟨Z3201,Z7064,Z3201,Z3201⟩⟩,⟨⟨Z522,Z4246,(R (R Z7801 u37 37) u101 101),Z522⟩,⟨(R u96 Z1557 96),Z5062,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2378 112),Z6287,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3462,(R (R Z7307 u82 82) u83 83),Z3462,Z3462⟩⟩,⟨⟨(R Z772 u77 77),Z4422,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5241,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2712 113),(R Z6765 u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3656,(R (R Z7408 u77 77) u82 82),Z3656,Z3656⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4600,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u48 Z2045 48),(R Z5433 u100 100),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3009,Z6922,Z3009,Z3009⟩,⟨Z3873,(R Z7524 u82 82),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z3971 u127 127),(R Z7550 u82 82),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4663,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2135,(R Z5468 u100 100),Z2135,Z2135⟩,⟨Z3086,(R Z6962 u83 83),Z3086,Z3086⟩⟩,⟨⟨Z341,Z4148,(R Z7726 u89 89),Z341⟩,⟨(R u32 Z1432 32),Z4913,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z5720,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3321,(R (R (R Z7099 u37 37) u83 83) u101 101),Z3321,Z3321⟩⟩,⟨⟨(R Z588 u10 10),Z4294,Z7852,(R Z588 u10 10)⟩,⟨(R u96 Z1604 96),Z5104,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2429 112),(R Z6433 u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3512,(R Z7343 u89 89),Z3512,Z3512⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z4476 u100 100),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1937,Z5304,Z1937,Z1937⟩,⟨(R u120 Z2823 120),(R (R (R Z6798 u37 37) u82 82) u101 101),(R u120 Z2823 120),(R u120 Z2823 120)⟩,⟨Z3733,(R Z7446 u77 77),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z4014,(R Z7594 u83 83),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u120 (R u96 Z1245 96) 120),(R Z4708 u127 127),(R u120 (R u96 Z1245 96) 120),(R u120 (R u96 Z1245 96) 120)⟩,⟨(R u74 Z2172 74),(R Z5520 u127 127),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3121,Z6999,Z3121,Z3121⟩⟩,⟨⟨Z383,Z4190,Z7752,Z383⟩,⟨(R u21 Z1480 21),Z4959,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2305,Z6018,Z2305,Z2305⟩,⟨Z3392,Z7136,Z3392,Z3392⟩⟩,⟨⟨Z634,Z4340,Z634,Z634⟩,⟨(R u96 Z1644 96),Z5158,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2468 48),Z6597,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3560,Z7365,Z3560,Z3560⟩⟩,⟨⟨Z1011,Z4522,Z1011,Z1011⟩,⟨(R Z1974 u101 101),Z5352,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R (R u120 Z2892 120) u128 128),(R Z6832 u89 89),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩,⟨Z3774,(R Z7473 u77 77),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z267,Z4056,(R Z7617 u83 83),Z267⟩,⟨(R u74 Z1349 74),Z4753,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2203,(R Z5607 u127 127),Z2203,Z2203⟩,⟨Z3163,Z7022,Z3163,Z3163⟩⟩,⟨⟨(R u74 Z497 74),Z4218,Z7778,(R u74 Z497 74)⟩,⟨(R u32 Z1523 32),Z5007,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2350 48),(R Z6119 u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3437,Z7166,Z3437,Z3437⟩⟩,⟨⟨Z735,(R Z4384 u100 100),Z735,Z735⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5211,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6733 u77 77),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,Z7392,Z3620,Z3620⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z4570 u100 100),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z2023,(R Z5389 u127 127),Z2023,Z2023⟩,⟨Z2973,Z6869,Z2973,Z2973⟩,⟨Z3857,(R (R Z7499 u82 82) u83 83),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z309,Z4098,(R Z7698 u89 89),Z309⟩,⟨(R (R Z1407 u83 83) u89 89),Z4794,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2230,Z5658,Z2230,Z2230⟩,⟨(R Z3208 u128 128),(R (R (R Z7074 u37 37) u77 77) u101 101),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4254,(R (R Z7805 u37 37) u101 101),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),Z5066,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2388 112),(R Z6313 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3467,(R Z7313 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z777,(R Z4432 u100 100),Z777,Z777⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),Z5252,(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,⟨(R u120 Z2762 120),Z6770,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3674,(R (R Z7414 u77 77) u83 83),Z3674,Z3674⟩⟩,⟨⟨(R u21 Z1149 21),Z4614,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 Z2065 112),(R Z5442 u127 127),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3028,(R Z6936 u77 77),Z3028,Z3028⟩,⟨Z3877,(R Z7530 u82 82),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3978,(R Z7560 u82 82),(R u1 Z41 1)⟩,⟨(R u32 Z1209 32),(R Z4671 u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2144,Z5475,Z2144,Z2144⟩,⟨Z3093,(R Z6982 u89 89),Z3093,Z3093⟩⟩,⟨⟨(R Z349 u67 67),Z4156,Z7736,(R Z349 u67 67)⟩,⟨(R u96 Z1446 96),Z4921,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),Z5738,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3325,(R Z7103 u83 83),Z3325,Z3325⟩⟩,⟨⟨(R u74 Z594 74),(R Z4310 u127 127),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1629 32),Z5122,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2436 112),(R (R (R Z6503 u37 37) u89 89) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3519,(R Z7348 u89 89),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4486,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1948 u37 37),Z5318,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R u120 Z2870 120),(R Z6805 u82 82),(R u120 Z2870 120),(R u120 Z2870 120)⟩,⟨Z3758,(R Z7452 u77 77),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4019,(R Z7601 u83 83),(R u1 Z199 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z4730 u127 127),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2179,Z5540,Z2179,Z2179⟩,⟨Z3137,Z7004,Z3137,Z3137⟩⟩,⟨⟨Z392,Z4195,Z7762,Z392⟩,⟨Z1485,Z4979,Z1485,Z1485⟩,⟨(R Z2316 u37 37),(R Z6045 u82 82),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3397,(R (R Z7145 u37 37) u101 101),Z3397,Z3397⟩⟩,⟨⟨(R Z643 u9 9),Z4348,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1649 96),Z5167,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),Z6686,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3569,(R (R Z7370 u37 37) u101 101),Z3569,Z3569⟩⟩,⟨⟨Z1035,Z4536,Z1035,Z1035⟩,⟨Z1987,Z5364,Z1987,Z1987⟩,⟨(R u113 Z2930 113),(R (R Z6840 u37 37) u101 101),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3821,(R Z7483 u77 77),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z282,Z4064,(R Z7626 u83 83),Z282⟩,⟨Z1362,Z4763,Z1362,Z1362⟩,⟨Z2212,Z5619,Z2212,Z2212⟩,⟨Z3181,Z7028,Z3181,Z3181⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4227,Z7787,(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1533 32),(R Z5016 u100 100),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2360 48),(R (R Z6137 u37 37) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3447,(R (R Z7296 u77 77) u89 89),Z3447,Z3447⟩⟩,⟨⟨Z742,Z4392,Z742,Z742⟩,⟨Z1727,Z5217,Z1727,Z1727⟩,⟨(R u113 Z2520 113),Z6738,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3639,Z7397,Z3639,Z3639⟩⟩,⟨⟨(R u21 Z1100 21),(R Z4584 u100 100),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2027 u101 101),(R Z5402 u127 127),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2991,Z6878,Z2991,Z2991⟩,⟨Z3862,(R (R Z7515 u82 82) u89 89),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z320,(R Z4118 u127 127),(R Z7703 u89 89),Z320⟩,⟨(R Z1411 u83 83),Z4833,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2234,(R Z5667 u100 100),Z2234,Z2234⟩,⟨Z3232,(R Z7081 u77 77),Z3232,Z3232⟩⟩,⟨⟨Z544,Z4266,(R (R Z7810 u37 37) u101 101),Z544⟩,⟨(R u32 Z1575 32),Z5071,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2401,(R (R Z6357 u82 82) u89 89),Z2401,Z2401⟩,⟨Z3493,(R Z7317 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4440,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1820,Z5260,Z1820,Z1820⟩,⟨Z2770,Z6775,Z2770,Z2770⟩,⟨Z3684,(R (R Z7419 u77 77) u83 83),Z3684,Z3684⟩⟩,⟨⟨(R u21 Z1161 21),Z4624,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2083,Z5447,Z2083,Z2083⟩,⟨(R (R Z3047 u115 115) u127 127),(R Z6941 u77 77),(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩,⟨Z3881,(R Z7534 u82 82),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3886,(R (R (R Z7540 u37 37) u82 82) u101 101),(R u1 Z14 1)⟩,⟨Z1184,Z4644,Z1184,Z1184⟩,⟨Z2110,Z5456,Z2110,Z2110⟩,⟨Z3055,(R Z6949 u82 82),Z3055,Z3055⟩⟩,⟨⟨Z328,Z4126,(R (R (R Z7708 u37 37) u89 89) u101 101),Z328⟩,⟨(R u32 Z1419 32),Z4871,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2239,(R Z5697 u127 127),Z2239,Z2239⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7087 u37 37) u82 82) u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z559 u67 67),(R Z4276 u100 100),(R (R Z7815 u37 37) u101 101),(R Z559 u67 67)⟩,⟨(R u32 Z1580 32),Z5083,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2406 48),(R Z6373 u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3501,(R Z7323 u83 83),Z3501,Z3501⟩⟩,⟨⟨Z894,Z4452,Z894,Z894⟩,⟨Z1834,Z5266,Z1834,Z1834⟩,⟨(R Z2785 u114 114),(R Z6783 u77 77),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3704,(R (R (R (R Z7436 u37 37) u77 77) u89 89) u101 101),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z158,Z3994,(R (R Z7581 u83 83) u89 89),Z158⟩,⟨(R u96 Z1232 96),Z4688,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2162 u10 10),Z5489,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3101 u128 128),(R Z6990 u89 89),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z374,Z4166,(R (R Z7742 u37 37) u101 101),Z374⟩,⟨(R u96 Z1457 96),Z4929,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),(R Z5777 u100 100),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3333,(R Z7123 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z616,Z4326,Z616,Z616⟩,⟨(R u32 Z1634 32),Z5140,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2460 48),Z6535,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3536,(R (R Z7354 u37 37) u101 101),Z3536,Z3536⟩⟩,⟨⟨Z992,Z4502,Z992,Z992⟩,⟨Z1967,Z5333,Z1967,Z1967⟩,⟨(R u120 Z2879 120),(R Z6814 u83 83),(R u120 Z2879 120),(R u120 Z2879 120)⟩,⟨Z3763,(R (R (R Z7462 u37 37) u77 77) u101 101),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4038,(R (R (R Z7606 u37 37) u83 83) u101 101),(R u65 Z221 65)⟩,⟨Z1311,Z4737,Z1311,Z1311⟩,⟨Z2189,(R Z5588 u100 100),Z2189,Z2189⟩,⟨(R Z3152 u127 127),(R (R Z7010 u37 37) u101 101),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4204,(R (R Z7769 u37 37) u101 101),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1516 u77 77) u85 85),Z4985,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R (R Z2343 u77 77) u101 101),Z6081,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3427,(R (R Z7150 u37 37) u101 101),Z3427,Z3427⟩⟩,⟨⟨Z695,(R Z4366 u127 127),Z695,Z695⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5186 u127 127),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2480 112),(R Z6720 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3613,(R (R Z7375 u37 37) u101 101),Z3613,Z3613⟩⟩,⟨⟨(R u21 Z1044 21),(R Z4556 u100 100),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2002,(R Z5377 u100 100),Z2002,Z2002⟩,⟨Z2959,(R (R Z6856 u37 37) u101 101),Z2959,Z2959⟩,⟨Z3847,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4078,(R Z7690 u89 89),(R Z295 u66 66)⟩,⟨Z1375,Z4771,Z1375,Z1375⟩,⟨Z2223,Z5638,Z2223,Z2223⟩,⟨Z3191,(R Z7057 u89 89),Z3191,Z3191⟩⟩,⟨⟨Z512,Z4236,(R (R Z7798 u37 37) u101 101),Z512⟩,⟨(R u96 Z1548 96),Z5059,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2375 112),(R (R Z6261 u37 37) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3456,(R Z7304 u77 77),Z3456,Z3456⟩⟩,⟨⟨Z768,Z4410,Z768,Z768⟩,⟨(R (R Z1763 u66 66) u114 114),Z5230,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u120 Z2672 120),Z6745,(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3649,(R (R Z7404 u77 77) u82 82),Z3649,Z3649⟩⟩,⟨⟨Z1137,Z4592,Z1137,Z1137⟩,⟨(R u48 Z2035 48),Z5422,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2999,Z6896,Z2999,Z2999⟩,⟨Z3869,(R (R Z7521 u82 82) u89 89),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3927,(R (R (R Z7544 u37 37) u82 82) u101 101),(R u65 Z30 65)⟩,⟨(R (R Z1197 u83 83) u85 85),Z4654,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2131,(R Z5463 u127 127),Z2131,Z2131⟩,⟨Z3080,(R Z6955 u82 82),Z3080,Z3080⟩⟩,⟨⟨Z335,Z4142,(R Z7713 u89 89),Z335⟩,⟨(R u32 Z1426 32),Z4906,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),(R (R Z5716 u100 100) u127 127),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3318,(R Z7093 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R Z564 u67 67),Z4286,Z7839,(R Z564 u67 67)⟩,⟨(R u96 Z1600 96),Z5097,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2410 48),(R Z6413 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3508,(R Z7328 u83 83),Z3508,Z3508⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z4468 u127 127),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1844,Z5280,Z1844,Z1844⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6795 u82 82) u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3710,(R (R Z7443 u77 77) u89 89),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z184,(R Z4010 u100 100),(R Z7588 u83 83),Z184⟩,⟨(R u96 Z1241 96),Z4699,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2169 74),Z5501,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3108,Z6996,Z3108,Z3108⟩⟩,⟨⟨Z379,Z4178,(R (R Z7746 u37 37) u101 101),Z379⟩,⟨Z1472,Z4946,Z1472,Z1472⟩,⟨Z2295,Z5951,Z2295,Z2295⟩,⟨Z3385,(R (R Z7129 u37 37) u101 101),Z3385,Z3385⟩⟩,⟨⟨Z628,Z4334,Z628,Z628⟩,⟨(R u32 Z1639 32),(R Z5147 u127 127),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2465 48),Z6543,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3555,(R (R Z7362 u37 37) u101 101),Z3555,Z3555⟩⟩,⟨⟨Z999,(R Z4514 u100 100),Z999,Z999⟩,⟨(R Z1971 u101 101),Z5343,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z6829 u89 89),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩,⟨Z3769,(R (R (R Z7466 u37 37) u77 77) u101 101),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z262,Z4050,(R (R (R Z7610 u37 37) u83 83) u101 101),Z262⟩,⟨(R Z1328 u10 10),Z4745,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2199,Z5599,Z2199,Z2199⟩,⟨Z3156,(R (R Z7015 u37 37) u101 101),Z3156,Z3156⟩⟩,⟨⟨(R u74 Z488 74),Z4212,(R (R Z7773 u37 37) u101 101),(R u74 Z488 74)⟩,⟨(R u32 Z1520 32),Z4997,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6111 u77 77),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3433,Z7162,Z3433,Z3433⟩⟩,⟨⟨(R u74 Z716 74),Z4376,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5198 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R u112 Z2487 112) u128 128),Z6726,(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,⟨Z3617,Z7379,Z3617,Z3617⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z4564 u100 100),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2020,Z5383,Z2020,Z2020⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6860 u37 37) u101 101),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3854,(R (R Z7494 u82 82) u83 83),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z300,Z4090,(R Z7695 u89 89),Z300⟩,⟨Z1385,Z4777,Z1385,Z1385⟩,⟨Z2227,Z5654,Z2227,Z2227⟩,⟨Z3202,Z7066,Z3202,Z3202⟩⟩,⟨⟨Z531,Z4247,(R (R Z7802 u37 37) u101 101),Z531⟩,⟨(R u96 Z1558 96),(R Z5063 u100 100),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2385 112),Z6290,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3463,(R (R Z7309 u82 82) u89 89),Z3463,Z3463⟩⟩,⟨⟨(R Z773 u77 77),Z4426,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5242,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2718 113),(R Z6766 u83 83),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3658,(R (R Z7409 u77 77) u82 82),Z3658,Z3658⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4602,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u48 Z2048 48),Z5434,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3018,(R (R Z6924 u37 37) u101 101),Z3018,Z3018⟩,⟨Z3874,(R Z7525 u82 82),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3974,(R Z7551 u82 82),(R u1 Z36 1)⟩,⟨Z1201,Z4666,Z1201,Z1201⟩,⟨Z2136,(R (R Z5472 u100 100) u127 127),Z2136,Z2136⟩,⟨Z3087,(R (R (R Z6963 u37 37) u83 83) u101 101),Z3087,Z3087⟩⟩,⟨⟨Z346,(R Z4150 u100 100),(R Z7730 u89 89),Z346⟩,⟨(R u96 Z1440 96),Z4916,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),(R Z5724 u127 127),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3322,(R Z7100 u83 83),Z3322,Z3322⟩⟩,⟨⟨Z590,Z4296,Z590,Z590⟩,⟨(R u96 Z1606 96),Z5110,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2431 112),(R Z6494 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3514,(R Z7344 u89 89),Z3514,Z3514⟩⟩,⟨⟨Z941,Z4478,Z941,Z941⟩,⟨Z1943,Z5305,Z1943,Z1943⟩,⟨(R (R Z2839 u115 115) u127 127),(R Z6800 u82 82),(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩,⟨Z3735,(R Z7448 u77 77),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z4015,(R Z7595 u83 83),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u120 (R u96 Z1247 96) 120),Z4722,(R u120 (R u96 Z1247 96) 120),(R u120 (R u96 Z1247 96) 120)⟩,⟨Z2176,Z5525,Z2176,Z2176⟩,⟨(R (R Z3127 u53 53) u57 57),Z7000,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z385,Z4191,Z7754,Z385⟩,⟨(R u21 Z1481 21),Z4960,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2307,Z6022,Z2307,Z2307⟩,⟨Z3393,(R (R Z7137 u37 37) u101 101),Z3393,Z3393⟩⟩,⟨⟨Z638,Z4342,Z638,Z638⟩,⟨(R u96 Z1645 96),Z5160,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2469 48),Z6599,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3561,Z7367,Z3561,Z3561⟩⟩,⟨⟨Z1014,Z4526,Z1014,Z1014⟩,⟨(R Z1975 u101 101),(R Z5353 u100 100),(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R u113 Z2921 113),(R Z6833 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3794,(R Z7479 u77 77),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z275,Z4058,(R Z7619 u83 83),Z275⟩,⟨(R u74 Z1352 74),Z4755,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2204,(R Z5611 u100 100),Z2204,Z2204⟩,⟨Z3176,Z7024,Z3176,Z3176⟩⟩,⟨⟨(R u74 Z498 74),Z4220,Z7780,(R u74 Z498 74)⟩,⟨(R u32 Z1530 32),(R Z5011 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2351 48),(R Z6125 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3439,Z7167,Z3439,Z3439⟩⟩,⟨⟨Z736,Z4386,Z736,Z736⟩,⟨Z1712,(R Z5212 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2517 113),(R Z6734 u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3632,Z7393,Z3632,Z3632⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z4578 u100 100),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R Z2024 u101 101),Z5392,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2984,Z6870,Z2984,Z2984⟩,⟨Z3859,(R (R Z7512 u82 82) u89 89),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z310,Z4102,(R Z7699 u89 89),Z310⟩,⟨(R (R Z1408 u83 83) u89 89),Z4802,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2231,(R Z5662 u127 127),Z2231,Z2231⟩,⟨(R Z3210 u128 128),(R Z7076 u77 77),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z537 u3 3),Z4258,(R (R Z7806 u37 37) u101 101),(R Z537 u3 3)⟩,⟨Z1572,Z5067,Z1572,Z1572⟩,⟨(R u112 Z2389 112),(R (R (R Z6317 u37 37) u77 77) u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3488,(R Z7314 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4434,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),Z5253,(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨(R u120 Z2763 120),(R (R Z6771 u37 37) u101 101),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3675,(R (R (R (R Z7415 u37 37) u77 77) u83 83) u101 101),Z3675,Z3675⟩⟩,⟨⟨(R u21 Z1151 21),Z4616,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u120 (R u112 Z2070 112) 120),Z5443,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨Z3029,(R Z6937 u77 77),Z3029,Z3029⟩,⟨Z3878,(R (R (R Z7531 u37 37) u82 82) u101 101),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3982,(R Z7562 u82 82),(R u1 Z42 1)⟩,⟨(R u32 Z1212 32),Z4674,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2158 u10 10),Z5476,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3094,(R Z6983 u89 89),Z3094,Z3094⟩⟩,⟨⟨(R Z351 u67 67),Z4158,Z7738,(R Z351 u67 67)⟩,⟨(R u96 Z1450 96),Z4922,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),(R Z5742 u127 127),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3326,(R Z7104 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R u74 Z595 74),(R Z4312 u127 127),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1630 32),Z5127,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2453 u127 127),(R Z6505 u89 89),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3521,(R Z7349 u89 89),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4490,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1950,Z5321,Z1950,Z1950⟩,⟨(R u120 Z2872 120),(R (R Z6807 u83 83) u89 89),(R u120 Z2872 120),(R u120 Z2872 120)⟩,⟨Z3759,(R (R (R Z7453 u37 37) u77 77) u101 101),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4023,(R Z7602 u83 83),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z4732 u127 127),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2180 74),(R Z5541 u127 127),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3138,Z7006,Z3138,Z3138⟩⟩,⟨⟨Z400,Z4196,Z7763,Z400⟩,⟨(R u21 Z1486 21),Z4980,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R Z2317 u37 37),(R Z6046 u82 82),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3399,(R (R Z7146 u37 37) u101 101),Z3399,Z3399⟩⟩,⟨⟨(R Z644 u9 9),Z4350,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1650 96),Z5173,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),Z6697,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3572,(R (R Z7371 u37 37) u101 101),Z3572,Z3572⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4542,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1996,Z5368,Z1996,Z1996⟩,⟨(R u113 Z2933 113),Z6842,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3823,(R Z7484 u77 77),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z287,Z4066,(R Z7628 u83 83),Z287⟩,⟨Z1363,(R Z4767 u127 127),Z1363,Z1363⟩,⟨Z2214,Z5620,Z2214,Z2214⟩,⟨Z3182,Z7030,Z3182,Z3182⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4228,Z7790,(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1534 32),Z5030,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2361 48),Z6153,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3451,(R (R (R Z7299 u37 37) u77 77) u101 101),Z3451,Z3451⟩⟩,⟨⟨Z747,Z4394,Z747,Z747⟩,⟨(R Z1736 u50 50),Z5223,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z6739,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3641,(R (R (R Z7398 u77 77) u82 82) u83 83),Z3641,Z3641⟩⟩,⟨⟨(R u21 Z1101 21),(R (R Z4586 u100 100) u127 127),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2028,Z5403,Z2028,Z2028⟩,⟨(R Z2993 u114 114),(R Z6887 u82 82),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3863,(R (R Z7516 u82 82) u89 89),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),(R Z4119 u127 127),(R Z7704 u89 89),(R Z321 u3 3)⟩,⟨(R (R Z1412 u83 83) u89 89),Z4850,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2235,(R (R Z5671 u100 100) u127 127),Z2235,Z2235⟩,⟨Z3233,(R (R Z7082 u82 82) u83 83),Z3233,Z3233⟩⟩,⟨⟨Z545,Z4268,(R (R Z7811 u37 37) u101 101),Z545⟩,⟨(R u32 Z1576 32),(R Z5072 u127 127),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2402 48),(R (R Z6359 u82 82) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3495,(R Z7318 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4442,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1821,Z5261,Z1821,Z1821⟩,⟨(R u120 Z2774 120),Z6776,(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3697,(R (R Z7420 u77 77) u83 83),Z3697,Z3697⟩⟩,⟨⟨(R u21 Z1163 21),Z4626,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2084,Z5449,Z2084,Z2084⟩,⟨(R Z3049 u115 115),(R Z6942 u77 77),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z3882,(R Z7535 u82 82),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3915,(R (R (R Z7541 u37 37) u82 82) u101 101),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨Z1194,(R Z4646 u127 127),Z1194,Z1194⟩,⟨Z2112,Z5457,Z2112,Z2112⟩,⟨Z3075,(R Z6950 u82 82),Z3075,Z3075⟩⟩,⟨⟨Z329,Z4130,(R (R (R Z7709 u37 37) u89 89) u101 101),Z329⟩,⟨(R u32 Z1420 32),(R Z4875 u127 127),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2240,(R Z5701 u127 127),Z2240,Z2240⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7089 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z560 u67 67),Z4278,(R (R Z7817 u37 37) u101 101),(R Z560 u67 67)⟩,⟨(R u32 Z1581 32),Z5089,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2407 48),(R Z6381 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3503,(R (R (R Z7324 u37 37) u83 83) u101 101),Z3503,Z3503⟩⟩,⟨⟨Z895,Z4458,Z895,Z895⟩,⟨Z1839,(R Z5267 u127 127),Z1839,Z1839⟩,⟨Z2787,(R (R (R Z6785 u37 37) u77 77) u101 101),Z2787,Z2787⟩,⟨Z3706,(R (R Z7437 u77 77) u89 89),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z159,Z3998,(R (R Z7582 u83 83) u89 89),Z159⟩,⟨(R u96 Z1235 96),(R Z4690 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u74 Z2166 74),(R Z5493 u127 127),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3103 u128 128),(R Z6991 u89 89),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z375,Z4170,(R (R Z7743 u37 37) u101 101),Z375⟩,⟨(R u96 Z1458 96),Z4931,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),Z5797,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3335,(R Z7124 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z621,Z4328,Z621,Z621⟩,⟨(R u32 Z1636 32),Z5143,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2461 48),(R (R Z6537 u37 37) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3540,Z7358,Z3540,Z3540⟩⟩,⟨⟨Z993,Z4506,Z993,Z993⟩,⟨Z1968,Z5335,Z1968,Z1968⟩,⟨(R u120 Z2882 120),(R Z6815 u83 83),(R u120 Z2882 120),(R u120 Z2882 120)⟩,⟨Z3764,(R (R (R Z7463 u37 37) u77 77) u101 101),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z4042,(R (R (R Z7607 u37 37) u83 83) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨Z1312,Z4740,Z1312,Z1312⟩,⟨Z2191,Z5592,Z2191,Z2191⟩,⟨(R Z3153 u127 127),(R (R Z7011 u37 37) u101 101),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4206,(R (R Z7770 u37 37) u101 101),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z4990 u127 127),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R Z2344 u77 77),Z6090,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3428,(R (R Z7151 u37 37) u101 101),Z3428,Z3428⟩⟩,⟨⟨(R Z697 u10 10),(R Z4368 u127 127),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1659,Z5193,Z1659,Z1659⟩,⟨(R u112 Z2481 112),Z6721,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3614,(R (R Z7376 u37 37) u101 101),Z3614,Z3614⟩⟩,⟨⟨(R u21 Z1045 21),(R Z4558 u100 100),(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z2009,(R Z5379 u100 100),Z2009,Z2009⟩,⟨Z2962,(R (R Z6857 u37 37) u101 101),Z2962,Z2962⟩,⟨Z3848,(R (R Z7491 u82 82) u83 83),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4080,(R Z7691 u89 89),(R Z296 u66 66)⟩,⟨Z1376,Z4773,Z1376,Z1376⟩,⟨Z2224,(R Z5642 u127 127),Z2224,Z2224⟩,⟨Z3192,Z7058,Z3192,Z3192⟩⟩,⟨⟨Z518,Z4242,(R (R Z7799 u37 37) u101 101),Z518⟩,⟨(R u96 Z1549 96),Z5060,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2376 112),Z6265,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3458,(R Z7305 u77 77),Z3458,Z3458⟩⟩,⟨⟨Z770,Z4414,Z770,Z770⟩,⟨Z1765,Z5235,Z1765,Z1765⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),Z6746,(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,⟨Z3651,(R (R Z7406 u77 77) u82 82),Z3651,Z3651⟩⟩,⟨⟨Z1141,Z4594,Z1141,Z1141⟩,⟨(R u48 Z2039 48),(R Z5430 u127 127),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3005,Z6897,Z3005,Z3005⟩,⟨Z3870,(R Z7522 u82 82),Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3931,(R (R (R Z7545 u37 37) u82 82) u101 101),(R u65 Z31 65)⟩,⟨(R Z1198 u85 85),Z4656,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2133,(R Z5466 u100 100),Z2133,Z2133⟩,⟨Z3081,(R Z6957 u82 82),Z3081,Z3081⟩⟩,⟨⟨Z336,Z4146,(R Z7716 u89 89),Z336⟩,⟨(R u32 Z1430 32),Z4907,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2247 48),Z5717,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3319,(R (R Z7096 u83 83) u89 89),Z3319,Z3319⟩⟩,⟨⟨Z565,Z4288,Z7849,Z565⟩,⟨(R u96 Z1601 96),Z5100,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6417 u37 37) u83 83) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3509,(R Z7329 u83 83),Z3509,Z3509⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4470,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1924,Z5287,Z1924,Z1924⟩,⟨(R u120 Z2816 120),(R Z6796 u82 82),(R u120 Z2816 120),(R u120 Z2816 120)⟩,⟨Z3716,(R Z7444 u77 77),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z4011 u100 100),(R (R (R Z7589 u37 37) u83 83) u101 101),(R (R Z188 u66 66) u67 67)⟩,⟨(R u120 (R u96 Z1242 96) 120),Z4702,(R u120 (R u96 Z1242 96) 120),(R u120 (R u96 Z1242 96) 120)⟩,⟨Z2170,(R Z5502 u127 127),Z2170,Z2170⟩,⟨Z3109,Z6997,Z3109,Z3109⟩⟩,⟨⟨Z380,Z4182,(R (R Z7747 u37 37) u101 101),Z380⟩,⟨Z1476,(R Z4951 u127 127),Z1476,Z1476⟩,⟨Z2301,Z5966,Z2301,Z2301⟩,⟨Z3386,Z7133,Z3386,Z3386⟩⟩,⟨⟨Z632,Z4336,Z632,Z632⟩,⟨(R u32 Z1642 32),(R Z5152 u100 100),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2466 48),Z6549,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3557,Z7363,Z3557,Z3557⟩⟩,⟨⟨Z1005,(R Z4516 u100 100),Z1005,Z1005⟩,⟨(R Z1972 u101 101),Z5347,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R u120 Z2890 120) u128 128),(R Z6830 u89 89),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩,⟨Z3771,(R (R (R Z7467 u37 37) u77 77) u101 101),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z263,Z4052,(R (R (R Z7611 u37 37) u83 83) u101 101),Z263⟩,⟨(R Z1330 u10 10),Z4751,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2200,Z5602,Z2200,Z2200⟩,⟨(R Z3157 u127 127),Z7016,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4214 u100 100),(R (R Z7774 u37 37) u101 101),(R u74 Z489 74)⟩,⟨(R u32 Z1521 32),(R Z5001 u127 127),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2348,(R Z6113 u82 82),Z2348,Z2348⟩,⟨Z3434,Z7163,Z3434,Z3434⟩⟩,⟨⟨(R Z721 u77 77),Z4378,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5203,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6729,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3618,Z7381,Z3618,Z3618⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z4566 u100 100),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2021,Z5384,Z2021,Z2021⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6861 u37 37) u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3855,(R (R Z7497 u82 82) u83 83),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z302,Z4092,(R Z7696 u89 89),Z302⟩,⟨Z1396,Z4779,Z1396,Z1396⟩,⟨Z2228,Z5656,Z2228,Z2228⟩,⟨(R Z3206 u128 128),(R (R Z7068 u77 77) u82 82),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4248,(R (R Z7803 u37 37) u101 101),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),Z5064,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2386 112),(R (R Z6293 u77 77) u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3464,(R Z7311 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R Z774 u77 77),Z4428,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5247,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2734,(R Z6768 u89 89),Z2734,Z2734⟩,⟨Z3660,(R (R Z7410 u77 77) u82 82),Z3660,Z3660⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4604,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u112 Z2058 112),Z5437,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6927,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3875,(R Z7526 u82 82),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3975,(R Z7553 u82 82),(R u1 Z38 1)⟩,⟨(R u32 Z1203 32),Z4668,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2138,Z5473,Z2138,Z2138⟩,⟨Z3088,(R Z6966 u83 83),Z3088,Z3088⟩⟩,⟨⟨(R Z347 u67 67),(R Z4152 u100 100),(R (R Z7733 u37 37) u101 101),(R Z347 u67 67)⟩,⟨(R u96 Z1444 96),Z4919,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2254 48),Z5727,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3323,(R Z7101 u83 83),Z3323,Z3323⟩⟩,⟨⟨(R Z591 u10 10),Z4302,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1627 32),(R Z5114 u127 127),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2432 112),(R Z6497 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3515,(R (R (R Z7345 u37 37) u89 89) u101 101),Z3515,Z3515⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4480,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1944,(R Z5306 u127 127),Z1944,Z1944⟩,⟨(R u120 Z2867 120),(R Z6802 u82 82),(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3741,(R Z7449 u77 77),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z4016,(R (R (R Z7597 u37 37) u83 83) u101 101),(R (R Z192 u67 67) u100 100)⟩,⟨Z1255,(R Z4726 u127 127),Z1255,Z1255⟩,⟨(R u74 Z2177 74),(R Z5531 u127 127),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7001 u37 37) u101 101),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z386,Z4192,Z7758,Z386⟩,⟨(R u21 Z1483 21),Z4971,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2308,Z6026,Z2308,Z2308⟩,⟨Z3394,Z7143,Z3394,Z3394⟩⟩,⟨⟨(R Z639 u9 9),Z4344,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1646 96),Z5163,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),(R (R Z6603 u37 37) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3564,Z7368,Z3564,Z3564⟩⟩,⟨⟨Z1015,Z4530,Z1015,Z1015⟩,⟨Z1976,Z5357,Z1976,Z1976⟩,⟨(R u113 Z2924 113),(R Z6835 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3799,(R Z7480 u77 77),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z277,Z4060,(R Z7621 u83 83),Z277⟩,⟨(R (R Z1355 u82 82) u89 89),Z4757,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2205,(R (R Z5616 u100 100) u127 127),Z2205,Z2205⟩,⟨Z3179,Z7025,Z3179,Z3179⟩⟩,⟨⟨(R u74 Z501 74),Z4222,Z7785,(R u74 Z501 74)⟩,⟨(R u32 Z1531 32),(R Z5014 u100 100),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2352 48),Z6129,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3445,(R (R Z7293 u77 77) u82 82),Z3445,Z3445⟩⟩,⟨⟨Z737,Z4388,Z737,Z737⟩,⟨Z1723,Z5213,Z1723,Z1723⟩,⟨(R u113 Z2518 113),(R Z6735 u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3633,Z7394,Z3633,Z3633⟩⟩,⟨⟨Z1095,(R Z4579 u100 100),Z1095,Z1095⟩,⟨(R Z2025 u101 101),Z5397,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2985,Z6871,Z2985,Z2985⟩,⟨Z3860,(R (R Z7513 u82 82) u89 89),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z314,Z4110,(R Z7700 u89 89),Z314⟩,⟨(R Z1409 u89 89),(R Z4812 u127 127),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2232,(R Z5665 u100 100),Z2232,Z2232⟩,⟨Z3222,(R Z7077 u77 77),Z3222,Z3222⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4262,(R (R Z7808 u37 37) u101 101),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),Z5068,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2390 112),(R (R (R Z6318 u37 37) u77 77) u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3489,(R Z7315 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4436,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z5258 u100 100),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u120 Z2764 120),Z6772,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3680,(R (R Z7416 u77 77) u83 83),Z3680,Z3680⟩⟩,⟨⟨(R u21 Z1159 21),(R Z4618 u127 127),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2071 112),(R Z5444 u100 100),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3035,(R (R (R Z6938 u37 37) u77 77) u101 101),Z3035,Z3035⟩,⟨Z3879,(R Z7532 u82 82),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3984,(R (R Z7578 u83 83) u89 89),(R u1 Z45 1)⟩,⟨(R u32 Z1215 32),Z4676,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2159 u10 10),(R Z5480 u127 127),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3098,(R (R (R Z6984 u37 37) u89 89) u101 101),Z3098,Z3098⟩⟩,⟨⟨(R Z352 u67 67),Z4160,Z7739,(R Z352 u67 67)⟩,⟨(R u96 Z1451 96),Z4923,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),Z5744,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3327,(R Z7118 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z599,Z4314,Z599,Z599⟩,⟨(R u32 Z1631 32),Z5133,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2456 48),(R Z6525 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3522,(R Z7351 u89 89),Z3522,Z3522⟩⟩,⟨⟨Z989,Z4492,Z989,Z989⟩,⟨Z1962,Z5322,Z1962,Z1962⟩,⟨(R u120 Z2873 120),(R Z6808 u83 83),(R u120 Z2873 120),(R u120 Z2873 120)⟩,⟨Z3760,(R Z7454 u77 77),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4026,(R Z7603 u83 83),(R u1 Z205 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4733,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2181 74),(R Z5544 u100 100),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3139,Z7007,Z3139,Z3139⟩⟩,⟨⟨Z403,Z4198,Z7764,Z403⟩,⟨Z1489,(R Z4981 u100 100),Z1489,Z1489⟩,⟨(R Z2319 u37 37),Z6061,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3422,(R (R Z7147 u37 37) u101 101),Z3422,Z3422⟩⟩,⟨⟨Z671,Z4352,Z671,Z671⟩,⟨(R u96 Z1652 96),Z5176,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),Z6701,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3578,(R (R Z7372 u37 37) u101 101),Z3578,Z3578⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4546,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R Z1998 u37 37),(R Z5372 u127 127),(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R u113 Z2936 113),Z6844,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3825,(R Z7485 u77 77),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z288,Z4068,(R Z7630 u83 83),Z288⟩,⟨Z1371,Z4768,Z1371,Z1371⟩,⟨Z2217,(R Z5624 u127 127),Z2217,Z2217⟩,⟨Z3184,Z7034,Z3184,Z3184⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4230,Z7792,(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1535 32),(R Z5055 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),Z6155,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3452,(R Z7300 u77 77),Z3452,Z3452⟩⟩,⟨⟨Z748,Z4398,Z748,Z748⟩,⟨(R Z1737 u50 50),Z5224,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2628,(R (R Z6740 u37 37) u101 101),Z2628,Z2628⟩,⟨Z3642,(R (R (R Z7400 u77 77) u82 82) u89 89),Z3642,Z3642⟩⟩,⟨⟨(R u21 Z1102 21),(R (R Z4587 u100 100) u127 127),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2029 u101 101),(R Z5407 u127 127),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R Z2994 u114 114),(R Z6888 u83 83),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3864,(R (R Z7517 u82 82) u89 89),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4122,(R (R (R Z7705 u37 37) u89 89) u101 101),(R Z322 u3 3)⟩,⟨Z1413,Z4854,Z1413,Z1413⟩,⟨Z2236,(R Z5679 u127 127),Z2236,Z2236⟩,⟨Z3234,(R (R Z7084 u82 82) u89 89),Z3234,Z3234⟩⟩,⟨⟨Z548,Z4270,(R (R Z7812 u37 37) u101 101),Z548⟩,⟨(R u32 Z1577 32),Z5073,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2403 48),(R Z6361 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3496,(R Z7319 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4444,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1822,Z5262,Z1822,Z1822⟩,⟨(R u120 Z2775 120),Z6777,(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3699,(R (R Z7421 u77 77) u83 83),Z3699,Z3699⟩⟩,⟨⟨(R u21 Z1164 21),Z4628,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z5453 u127 127),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z3051 u115 115) u127 127),(R Z6945 u77 77),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩,⟨Z3883,(R Z7537 u82 82),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31230 ok31230)
