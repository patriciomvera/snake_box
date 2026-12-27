import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s26019 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963883580894396494) (lf 90117) (lf 90117)) (lf 16711622839) (lf 6376054815) (lf 3195205)) (node (node (lf 114358739894408) (lf 1114120) (lf 114358739894408) (lf 114358739894408)) (lf 1441185969646010416) (lf 61030076637231) (lf 3473785)) (node (node (lf 1279072875734867994) (lf 115458787917846) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 130855844044998) (lf 136905775554793) (lf 1135014318951071772)) (node (node (lf 1433647) (lf 129756465823826) (lf 1433647) (lf 1433647)) (lf 1108004270019068054) (lf 3350935) (lf 981880387217866798))) (node (node (node (lf 11275534473) (lf 1080981569252753494) (lf 11275534473) (lf 11275534473)) (lf 137451571470490) (lf 1597603) (lf 3457359)) (node (node (lf 47832447049751) (lf 9076842994153359736840) (lf 47832447049751) (lf 47832447049751)) (lf 11953832472922519257092) (lf 13577312604388730732592) (lf 3408255)) (node (node (lf 10551960982613777399822) (lf 9076689879462610255894) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1974481) (lf 69827243499579) (lf 963859941058854942)) (node (node (lf 7583703081) (lf 137455463252086) (lf 7583703081) (lf 7583703081)) (lf 14564384921) (lf 3375385) (lf 1144013272338382900))) (node (node (node (lf 81000834017453136196747268) (lf 1144052856904466556) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 12685058221) (lf 1925227) (lf 3408225)) (node (node (lf 1261056277933662216) (lf 9224254819355742208012) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 40136939708425) (lf 68727597867061) (lf 878304192119652376)) (node (node (lf 160532187676676) (lf 134150754304026) (lf 160532187676676) (lf 160532187676676)) (lf 14832804051) (lf 14020088513050675216444) (lf 927833893154439208)) (node (node (lf 466997) (lf 137452242026566) (lf 466997) (lf 466997)) (lf 120960977617050) (lf 3490079) (lf 918836589504331834))) (node (node (node (lf 13892837519) (lf 8707493781512778776584) (lf 13892837519) (lf 13892837519)) (lf 8523341871) (lf 139104396091627) (lf 3375473)) (node (node (lf 32437673615371) (lf 115458251046926) (lf 32437673615371) (lf 32437673615371)) (lf 121509793800333) (lf 66528440148023) (lf 819744752848519196)) (node (node (lf 127555698294953) (lf 130855037943876) (lf 127555698294953) (lf 127555698294953)) (lf 65426780905495) (lf 14093884494345342271550) (lf 954857689941966892)) (node (node (lf 104465954168982) (lf 9003083080138081812562) (lf 104465954168982) (lf 104465954168982)) (lf 14832853197) (lf 3162419) (lf 119857706909768)))) (node (node (node (node (lf 13020446858) (lf 1117005968225271886) (lf 13020446858) (lf 13020446858)) (lf 12416524441) (lf 778333) (lf 3162439)) (node (node (lf 12147990681) (lf 137448081276936) (lf 12147990681) (lf 12147990681)) (lf 1548473) (lf 140203907735759) (lf 3219847)) (node (node (lf 12684861595) (lf 134150485868566) (lf 12684861595) (lf 12684861595)) (lf 130855776862350) (lf 136905775456441) (lf 783715955963707422)) (node (node (lf 131403519221903) (lf 129757942218856) (lf 131403519221903) (lf 131403519221903)) (lf 5973401685) (lf 3547567) (lf 1144009973803499566))) (node (node (node (lf 1812062219) (lf 1144031964036055126) (lf 1812062219) (lf 1812062219)) (lf 4094124077) (lf 66528037642281) (lf 3277139)) (node (node (lf 100615985504407) (lf 8707538819708075819020) (lf 100615985504407) (lf 100615985504407)) (lf 14228693186) (lf 132507192074449) (lf 3539327)) (node (node (lf 105014032031887) (lf 8781695096670051434518) (lf 105014032031887) (lf 105014032031887)) (lf 1522266157712302146) (lf 140204713140443) (lf 1116982328389730334)) (node (node (lf 16174686383) (lf 129755526299716) (lf 16174686383) (lf 16174686383)) (lf 1117012018962530456) (lf 3522841) (lf 918834390481076278))) (node (node (node (lf 13758603405) (lf 9298077833243826683932) (lf 13758603405) (lf 13758603405)) (lf 16980091053) (lf 1630370142700273771) (lf 3514795)) (node (node (lf 101715094462601) (lf 8707809035685718540300) (lf 101715094462601) (lf 101715094462601)) (lf 57729259970569) (lf 1675405039931916340) (lf 954852741401444376)) (node (node (lf 19730448430) (lf 8707745992987516633114) (lf 19730448430) (lf 19730448430)) (lf 14564368581) (lf 139105067245789) (lf 1080956280485314600)) (node (node (lf 16443187381) (lf 8781695123058330501190) (lf 16443187381) (lf 16443187381)) (lf 1810525) (lf 3260709) (lf 981886984287633466))) (node (node (node (lf 927837191354310794) (lf 82472499068936) (lf 927837191354310794) (lf 927837191354310794)) (lf 12819325087) (lf 139104127393965) (lf 3178869)) (node (node (lf 10404369013426501148682) (lf 137448483930126) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 1062963875027648652) (lf 140204444672215) (lf 918823944650850332)) (node (node (lf 3288702989) (lf 129755660517446) (lf 3288702989) (lf 3288702989)) (lf 119311441748167) (lf 140204310388927) (lf 1116987276527599660)) (node (lf 1515577) (lf 16980353237) (lf 3326259) (lf 138551552344136)))) (node (node (node (node (lf 106501) (lf 963886879429279828) (lf 106501) (lf 106501)) (lf 1531963) (lf 1585318752055656528) (lf 3342663)) (node (node (lf 12080873624) (lf 127552476479496) (lf 12080873624) (lf 12080873624)) (lf 565315) (lf 140203773255855) (lf 3391869)) (node (node (lf 14832345229) (lf 107762206408726) (lf 14832345229) (lf 14832345229)) (lf 7583965263) (lf 1121531563521933528) (lf 878304192522305566)) (node (node (lf 130853696299150) (lf 130857722298476) (lf 130853696299150) (lf 130853696299150)) (lf 5973385289) (lf 3326217) (lf 918833290969448500))) (node (node (node (lf 10403045515) (lf 1135026963804553306) (lf 10403045515) (lf 10403045515)) (lf 8389107765) (lf 1621357445551554600) (lf 3424597)) (node (node (lf 100066162573463) (lf 108861046964236) (lf 100066162573463) (lf 100066162573463)) (lf 1468216364308684866) (lf 132507057856689) (lf 734172511369134104)) (node (node (lf 104464276209806) (lf 9076897045045469675542) (lf 104464276209806) (lf 104464276209806)) (lf 119860996235458) (lf 140204578660539) (lf 774711505823563816)) (node (node (lf 1450153) (lf 8781695121958818873412) (lf 1450153) (lf 1450153)) (lf 52232909905947) (lf 3440925) (lf 963877534855512118))) (node (node (node (lf 1171471) (lf 963862685005971496) (lf 1171471) (lf 1171471)) (lf 4228341815) (lf 1941613) (lf 3228003)) (node (node (lf 14563877001) (lf 82472901722126) (lf 14563877001) (lf 14563877001)) (lf 59928820162629) (lf 139104664330421) (lf 1116982327987077144)) (node (node (lf 335881) (lf 9076689881661633511450) (lf 335881) (lf 335881)) (lf 16443482325) (lf 1139548161054572732) (lf 783720904101576748)) (node (node (lf 466999) (lf 9224480031222948347974) (lf 466999) (lf 466999)) (lf 6241869853) (lf 3211559) (lf 1135009371618508858))) (node (node (node (lf 11879440521) (lf 9076473698983914684424) (lf 11879440521) (lf 11879440521)) (lf 17114325175) (lf 1135037413930401964) (lf 3211639)) (node (node (lf 120407060603019) (lf 115458251046926) (lf 120407060603019) (lf 120407060603019)) (lf 1695823) (lf 139654621749462) (lf 954852741669879836)) (node (node (lf 11068532865974057410572) (lf 1720402) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 119311441649815) (lf 140204243271870) (lf 819750800632234030)) (node (lf 8120639543) (lf 16980353181) (lf 3375425) (lf 963882481382768716)))) (node (node (node (node (lf 1188972293469052932) (lf 1135023665269669972) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 138001394393243) (lf 14765719760) (lf 3391821)) (node (node (lf 1237015) (lf 9224317867551502254088) (lf 1237015) (lf 1237015)) (lf 1630403) (lf 1144045712696787118) (lf 3506557)) (node (node (lf 17044242358287) (lf 108861718052886) (lf 17044242358287) (lf 17044242358287)) (lf 16174948559) (lf 2056315) (lf 918841536971112478)) (node (node (lf 3288719401) (lf 135255903092846) (lf 3288719401) (lf 3288719401)) (lf 5973286937) (lf 3211543) (lf 981883685752750132))) (node (node (node (lf 24740957888517) (lf 1144046257687216240) (lf 24740957888517) (lf 24740957888517)) (lf 12685107381) (lf 136355549880488) (lf 3473751)) (node (node (lf 1253401) (lf 137448349712396) (lf 1253401) (lf 1253401)) (lf 13826056386) (lf 1085498367650955440) (lf 783715955561054232)) (node (node (lf 3557105669) (lf 115459056353306) (lf 3557105669) (lf 3557105669)) (lf 64327135158341) (lf 1144052309766652090) (lf 837761900606865448)) (node (node (lf 20535754804) (lf 127556637229126) (lf 20535754804) (lf 20535754804)) (lf 121510733439131) (lf 3359007) (lf 1135007172595253302))) (node (node (node (lf 43433863667727) (lf 783720897994670124) (lf 43433863667727) (lf 43433863667727)) (lf 4228309039) (lf 68727060930637) (lf 3178857)) (node (node (lf 1269787) (lf 84671925010446) (lf 1269787) (lf 1269787)) (lf 100344827939109294114897932) (lf 138554908508340) (lf 756694358065217564)) (node (node (lf 57727649128457) (lf 9003083049351756234778) (lf 57727649128457) (lf 57727649128457)) (lf 52232641470535) (lf 69827243729007) (lf 94568939323436)) (node (node (lf 7986405399) (lf 130857722298476) (lf 7986405399) (lf 7986405399)) (lf 8389369933) (lf 3375405) (lf 112163272884296))) (node (node (node (lf 14026907785) (lf 9002704737087451774984) (lf 14026907785) (lf 14026907785)) (lf 9371806279240076607646) (lf 69826572574799) (lf 3375481)) (node (node (lf 981871590655615114) (lf 84672461881366) (lf 981871590655615114) (lf 981871590655615114)) (lf 131405666967751) (lf 2039929) (lf 981874339434151964)) (node (node (lf 129754989985965) (lf 1998964) (lf 129754989985965) (lf 129754989985965)) (lf 135804116164759) (lf 3260675) (lf 918829992434565166)) (node (lf 8120639513) (lf 8523604059) (lf 3506497) (lf 1117004868713644108))))) (node (node (node (node (node (lf 141841429250052) (lf 963883583041880142) (lf 141841429250052) (lf 141841429250052)) (lf 12416622761) (lf 8523604047) (lf 3260741)) (node (node (lf 114361021612172) (lf 115457848393736) (lf 114361021612172) (lf 114361021612172)) (lf 1564861) (lf 69826438094895) (lf 3506553)) (node (node (lf 10478164998020038606860) (lf 127553416003606) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 114363102445710) (lf 136905775554777) (lf 1144003926019784732)) (node (node (lf 4228243471) (lf 134154512400466) (lf 4228243471) (lf 4228243471)) (lf 1108004270018969750) (lf 3449251) (lf 1080959579020197934))) (node (node (node (lf 1138699) (lf 1117010366271782998) (lf 1138699) (lf 1138699)) (lf 137451705688218) (lf 15705063586) (lf 3490127)) (node (node (lf 1252030385236410391) (lf 9224416946743304585224) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 11953868501719538221060) (lf 132507192107241) (lf 3441023)) (node (node (lf 10551960982613777367054) (lf 9224263832052555104278) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1728595) (lf 67627146502203) (lf 963877533244899358)) (node (node (lf 11879702701) (lf 108864805060676) (lf 11879702701) (lf 11879702701)) (lf 16711885013) (lf 3408153) (lf 837769597188259894))) (node (node (node (lf 11610988683) (lf 6346436649659320827928) (lf 11610988683) (lf 11610988683)) (lf 12685058205) (lf 7449976939) (lf 3440993)) (node (node (lf 10268893321) (lf 115458116829196) (lf 10268893321) (lf 10268893321)) (lf 44535120453641) (lf 66528305913909) (lf 89620398800920)) (node (node (lf 3691372585) (lf 135250265948186) (lf 3691372585) (lf 3691372585)) (lf 14295916741) (lf 14020088513050138345532) (lf 954855490918711336)) (node (node (lf 499765) (lf 8560235114981610897478) (lf 499765) (lf 499765)) (lf 1126020867820241050) (lf 3522847) (lf 927843788759089210))) (node (node (node (lf 13892968591) (lf 78074452492296) (lf 13892968591) (lf 13892968591)) (lf 8523341855) (lf 139104396091597) (lf 3441009)) (node (node (lf 50029859659787) (lf 127552879132686) (lf 50029859659787) (lf 50029859659787)) (lf 130306960629901) (lf 69826975031351) (lf 837759151358033948)) (node (node (lf 127555161366664) (lf 137452107808836) (lf 127555161366664) (lf 127555161366664)) (lf 103366625961301253300994070) (lf 140204578889967) (lf 963864889196724268)) (node (node (lf 135252682408119) (lf 9076870056433054236754) (lf 135252682408119) (lf 135252682408119)) (lf 16980353243) (lf 3195187) (lf 131952334995528)))) (node (node (node (node (lf 872488965) (lf 1135020366734786638) (lf 872488965) (lf 872488965)) (lf 16711622825) (lf 778329) (lf 3211591)) (node (node (lf 14295474329) (lf 107761266884616) (lf 14295474329) (lf 14295474329)) (lf 1548465) (lf 140203907735727) (lf 3244411)) (node (node (lf 14832345243) (lf 135249997512726) (lf 14832345243) (lf 14832345243)) (lf 1712209) (lf 136905641238745) (lf 810737553727979550)) (node (node (lf 131404458745999) (lf 130857453863016) (lf 131404458745999) (lf 131404458745999)) (lf 5973401673) (lf 3178761) (lf 819754099167117364))) (node (node (node (lf 1197971795471335435) (lf 1144031966183538774) (lf 1197971795471335435) (lf 1197971795471335435)) (lf 4094124061) (lf 62129453998121) (lf 3293523)) (node (node (lf 118208171548823) (lf 9076473701182937939980) (lf 118208171548823) (lf 118208171548823)) (lf 116561924366530) (lf 132507192074417) (lf 94568939282476)) (node (node (lf 105014031999119) (lf 9076843001849941131286) (lf 105014031999119) (lf 105014031999119)) (lf 1522266157846519874) (lf 140204713140411) (lf 1134996726899245086)) (node (node (lf 11879686313) (lf 137452107808836) (lf 11879686313) (lf 11879686313)) (lf 1794139) (lf 3326235) (lf 927841589735833654))) (node (node (node (lf 13758734477) (lf 9298113862040845713436) (lf 13758734477) (lf 13758734477)) (lf 16980091037) (lf 16040960235) (lf 3539297)) (node (node (lf 119307280507017) (lf 8707908114877520871436) (lf 119307280507017) (lf 119307280507017)) (lf 99135164195684672269221896) (lf 1675407238955171892) (lf 963859940656201752)) (node (node (lf 1384489) (lf 9076680874462378754074) (lf 1384489) (lf 1384489)) (lf 16443449557) (lf 139105067245757) (lf 1116985077504344104)) (node (node (lf 16443220149) (lf 9003056051943247773766) (lf 16443220149) (lf 16443220149)) (lf 6241869909) (lf 3309861) (lf 981891933633462330))) (node (node (node (lf 9597722761) (lf 7305586267904576503816) (lf 9597722761) (lf 9597722761)) (lf 17114325179) (lf 1135039063399416012) (lf 3277173)) (node (node (lf 87421711769739) (lf 107761669537806) (lf 87421711769739) (lf 87421711769739)) (lf 1062970472298815628) (lf 140204444672183) (lf 918841536836894748)) (node (node (lf 7315267629) (lf 130855172161606) (lf 7315267629) (lf 7315267629)) (lf 135804250415315) (lf 140204511772910) (lf 1135001675037114412)) (node (lf 3825655861) (lf 14832803997) (lf 3359035) (lf 139648916504648)))) (node (node (node (node (lf 565253) (lf 963886881576763476) (lf 565253) (lf 565253)) (lf 8254906427) (lf 1810649) (lf 3424585)) (node (node (lf 14228357272) (lf 129751499767816) (lf 14228357272) (lf 14228357272)) (lf 581699) (lf 1144046262788374734) (lf 3416479)) (node (node (lf 14832607389) (lf 7748515298953851863062) (lf 14832607389) (lf 14832607389)) (lf 5436448841) (lf 1121531563521802424) (lf 89620801454110)) (node (node (lf 130854635823246) (lf 135255768875116) (lf 130854635823246) (lf 130854635823246)) (lf 8120901717) (lf 3358987) (lf 927840490224205876))) (node (node (node (lf 84671925944459) (lf 1144034163059310682) (lf 84671925944459) (lf 84671925944459)) (lf 4094009373) (lf 1621361843598065704) (lf 3359063)) (node (node (lf 117658348617879) (lf 1146892) (lf 117658348617879) (lf 117658348617879)) (lf 1468220762355195970) (lf 132506789224625) (lf 734173610880778264)) (node (node (lf 104464276177038) (lf 107762474844186) (lf 104464276177038) (lf 104464276177038)) (lf 119861130453186) (lf 1144052860663447770) (lf 783718705078321192)) (node (node (lf 16174686377) (lf 9003083072441500418116) (lf 16174686377) (lf 16174686377)) (lf 67626072694811) (lf 3473693) (lf 981884785264377910))) (node (node (node (lf 25840603750411) (lf 7822338313941447966760) (lf 25840603750411) (lf 25840603750411)) (lf 4228341807) (lf 68726792478797) (lf 3260771)) (node (node (lf 14564139161) (lf 7305586271203111387150) (lf 14564139161) (lf 14564139161)) (lf 44535388872717) (lf 138555110105300) (lf 1134996726496591896)) (node (node (lf 860201) (lf 134150754304026) (lf 860201) (lf 860201)) (lf 16443416773) (lf 1139548160517701820) (lf 810742501865848876)) (node (node (lf 516151) (lf 129756465823826) (lf 516151) (lf 516151)) (lf 6241820749) (lf 3260711) (lf 1135014320964337722))) (node (node (node (lf 14026924169) (lf 84671522357256) (lf 14026924169) (lf 14026924169)) (lf 12819226783) (lf 1957999) (lf 3252619)) (node (node (lf 120409073885339) (lf 127552879132686) (lf 120409073885339) (lf 120409073885339)) (lf 61028197523471) (lf 139654621749430) (lf 954870333855924252)) (node (node (lf 130304007577741) (lf 1900648) (lf 130304007577741) (lf 130304007577741)) (lf 135804250415255) (lf 3162371) (lf 837765199141748782)) (node (lf 3825639465) (lf 9298154428528259072156) (lf 3408193) (lf 963882483530252364)))) (node (node (node (node (lf 1188989886728839172) (lf 1135023667417153620) (lf 1188989886728839172) (lf 1188989886728839172)) (lf 138001528610971) (lf 23757406274) (lf 3440973)) (node (node (lf 30238650343447) (lf 8707908112678497615880) (lf 30238650343447) (lf 30238650343447)) (lf 1728707) (lf 1974385) (lf 3539325)) (node (node (lf 10551816850382935736334) (lf 7748524306153106620438) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1712335) (lf 69827377979483) (lf 927831144039825438)) (node (node (lf 7583703087) (lf 137454926381166) (lf 7583703087) (lf 7583703087)) (lf 8120901657) (lf 3277079) (lf 1080962877555081268))) (node (node (node (lf 42333143932933) (lf 1135043456478969976) (lf 42333143932933) (lf 42333143932933)) (lf 12685107373) (lf 16108036264) (lf 3391835)) (node (node (lf 1261056275853262856) (lf 107761535320076) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 14362927298) (lf 1085497268139327664) (lf 810737553325326360)) (node (node (lf 160532187676712) (lf 127553684439066) (lf 160532187676712) (lf 160532187676712)) (lf 12544308438262711230546) (lf 2072701) (lf 92369916067880)) (node (node (lf 20535787572) (lf 129755660517446) (lf 20535787572) (lf 20535787572)) (lf 138003542139035) (lf 3408159) (lf 1135014320695902262))) (node (node (node (lf 10671480971) (lf 963870381587365942) (lf 10671480971) (lf 10671480971)) (lf 4228309023) (lf 68727060930605) (lf 3457387)) (node (node (lf 32437673631771) (lf 107761669537806) (lf 32437673631771) (lf 32437673631771)) (lf 130306155323589) (lf 2023543) (lf 774708756574732316)) (node (node (lf 128104984289417) (lf 1605700) (lf 128104984289417) (lf 128104984289417)) (lf 65426781003847) (lf 14093884496544902529086) (lf 918828892922937388)) (node (node (lf 7986405399) (lf 134156257230956) (lf 7986405399) (lf 7986405399)) (lf 6241755165) (lf 3457325) (lf 113260637044808))) (node (node (node (lf 14027202701) (lf 9224065665972369047560) (lf 14027202701) (lf 14027202701)) (lf 516157) (lf 69826572574767) (lf 3408249)) (node (node (lf 981886983818403978) (lf 9076491721079005593622) (lf 981886983818403978) (lf 981886983818403978)) (lf 114912858267791) (lf 13872496543863466033208) (lf 1080953531236483100)) (node (node (lf 129754184654988) (lf 2015350) (lf 129754184654988) (lf 129754184654988)) (lf 135804116066455) (lf 3293443) (lf 927837191689322542)) (node (lf 12416639157) (lf 6376087583) (lf 3522881) (lf 1135019267223158860))))) (node (node (node (node (node (lf 1335435) (lf 981897979403911246) (lf 1335435) (lf 1335435)) (lf 12416622745) (lf 6375989279) (lf 3293509)) (node (node (lf 114361021612168) (lf 127552476479496) (lf 114361021612168) (lf 114361021612168)) (lf 1564857) (lf 13503521126143666798638) (lf 3539321)) (node (node (lf 1279072875734867980) (lf 129752439291926) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 130855844044942) (lf 136905775554745) (lf 756694358199435294)) (node (node (lf 7449468943) (lf 135254024044626) (lf 7449468943) (lf 7449468943)) (lf 1108003719927611542) (lf 3482023) (lf 1116988376039227438))) (node (node (node (lf 1006739467) (lf 1135024764781297750) (lf 1006739467) (lf 1006739467)) (lf 1548349) (lf 1908841) (lf 3162451)) (node (node (lf 1252047979033067543) (lf 9003083039456151584776) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 11953868503918561476612) (lf 132507192107217) (lf 3473791)) (node (node (lf 87421577519247) (lf 135249997512726) (lf 87421577519247) (lf 87421577519247)) (lf 50033618231379) (lf 13946297033705294348346) (lf 981874339568369694)) (node (node (lf 11879702697) (lf 8707755023276515573828) (lf 11879702697) (lf 11879702697)) (lf 14564368537) (lf 3424537) (lf 100066497462326))) (node (node (node (lf 13758472331) (lf 7896026202248525037592) (lf 13758472331) (lf 13758472331)) (lf 16980091061) (lf 8255283307) (lf 3473761)) (node (node (lf 12416393367) (lf 134149814779916) (lf 12416393367) (lf 12416393367)) (lf 57730333745223) (lf 68727329169461) (lf 918823944382414872)) (node (node (lf 19730382888) (lf 137449289236506) (lf 19730382888) (lf 19730382888)) (lf 16443416787) (lf 14020088509751603462204) (lf 963862690173468712)) (node (node (lf 7852236853) (lf 9076743949046417866822) (lf 7852236853) (lf 7852236853)) (lf 137453719216282) (lf 3178789) (lf 954865386523361338))) (node (node (node (lf 113810124955787) (lf 8559928836122088685576) (lf 113810124955787) (lf 113810124955787)) (lf 12819325111) (lf 139104396091565) (lf 3457393)) (node (node (lf 50031738740763) (lf 129751902421006) (lf 50031738740763) (lf 50031738740763)) (lf 1062970472298815684) (lf 1684412239320891446) (lf 89620667236380)) (node (node (lf 127555698237576) (lf 1622086) (lf 127555698237576) (lf 127555698237576)) (lf 103367511432038939215151126) (lf 140204578889919) (lf 981879287706239020)) (node (node (lf 135252279746710) (lf 9076861061328427384936) (lf 135252279746710) (lf 135252279746710)) (lf 14832853149) (lf 3277107) (lf 136350381572168)))) (node (node (node (node (lf 73733) (lf 1135020368882270286) (lf 73733) (lf 73733)) (lf 16711622809) (lf 778321) (lf 3260743)) (node (node (lf 14295670937) (lf 8560172030501967134728) (lf 14295670937) (lf 14295670937)) (lf 1515697) (lf 132507191861423) (lf 3342715)) (node (node (lf 103914386186381) (lf 137449020801046) (lf 103914386186381) (lf 103914386186381)) (lf 5436465229) (lf 136905641238713) (lf 819744752982736926)) (node (node (lf 104465417232526) (lf 135255500439656) (lf 104465417232526) (lf 104465417232526)) (lf 8120901719) (lf 3211529) (lf 837768497676632116))) (node (node (node (lf 9597722763) (lf 1080983768276009050) (lf 9597722763) (lf 9597722763)) (lf 8389107771) (lf 66527500509225) (lf 3342675)) (node (node (lf 118209782161559) (lf 84671790792716) (lf 118209782161559) (lf 118209782161559)) (lf 1630279) (lf 132507191877809) (lf 98966985793588)) (node (node (lf 87421510402190) (lf 9003083047152732979222) (lf 87421510402190) (lf 87421510402190)) (lf 120410953392339) (lf 139105067163867) (lf 1135014319085289502)) (node (node (lf 1450157) (lf 9076743947946906239044) (lf 1450157) (lf 1450157)) (lf 51133398278171) (lf 3375389) (lf 954863187500105782))) (node (node (node (lf 112711552966797) (lf 819741998432305182) (lf 112711552966797) (lf 112711552966797)) (lf 9298010295745849426076) (lf 16846266603) (lf 3162467)) (node (node (lf 119309428007063) (lf 8781713105571002810380) (lf 119309428007063) (lf 119309428007063)) (lf 99135754527527676485877768) (lf 139104933028053) (lf 981874339165716504)) (node (node (lf 401449) (lf 108861986488346) (lf 401449) (lf 401449)) (lf 134705007206597) (lf 139105067180221) (lf 1134999476013858856)) (node (node (lf 134153036562613) (lf 8781713137456840015942) (lf 134153036562613) (lf 134153036562613)) (lf 6241869901) (lf 3326245) (lf 1080966176089964602))) (node (node (node (lf 11879440525) (lf 7748308125674411048968) (lf 11879440525) (lf 11879440525)) (lf 12819292335) (lf 1135039063399415980) (lf 3309941)) (node (node (lf 102815008792731) (lf 8781532962685419290638) (lf 102815008792731) (lf 102815008792731)) (lf 1062970472097415308) (lf 136905775308983) (lf 927831143905607708)) (node (node (lf 4094009357) (lf 135253218738246) (lf 4094009357) (lf 4094009357)) (lf 119311441748119) (lf 140204511772862) (lf 1144008874291871788)) (node (lf 3825655849) (lf 16980353229) (lf 3506491) (lf 927853684363739212)))) (node (node (node (node (lf 1122313) (lf 981901277938794580) (lf 1122313) (lf 1122313)) (lf 8254873627) (lf 1810641) (lf 3457353)) (node (node (lf 14228553880) (lf 8560235080896750436360) (lf 14228553880) (lf 14228553880)) (lf 680003) (lf 1144046262788374702) (lf 3441021)) (node (node (lf 990895282651873420) (lf 8560172038198548529174) (lf 990895282651873420) (lf 990895282651873420)) (lf 7583965257) (lf 1121531562716496056) (lf 107212987498526)) (node (node (lf 1450033) (lf 137454792163436) (lf 1450033) (lf 1450033)) (lf 5973385241) (lf 3178765) (lf 954862087988478004))) (node (node (node (lf 1155085) (lf 1117024659922944112) (lf 1155085) (lf 1155085)) (lf 8389107757) (lf 136905372803241) (lf 3408215)) (node (node (lf 117659959230615) (lf 115458116829196) (lf 117659959230615) (lf 117659959230615)) (lf 1468220762757849154) (lf 1085498367919587536) (lf 756694357796782104)) (node (node (lf 3557138473) (lf 108861986488346) (lf 3557138473) (lf 3557138473)) (lf 1744981) (lf 1144052860663447738) (lf 810740302842593320)) (node (node (lf 1974449) (lf 9224480030123436720196) (lf 1974449) (lf 1974449)) (lf 12765696389844770185242) (lf 3490077) (lf 1080963977066709046))) (node (node (node (lf 43432789794827) (lf 8043699242826365239336) (lf 43432789794827) (lf 43432789794827)) (lf 4228341791) (lf 68726792478765) (lf 3309923)) (node (node (lf 119309428007049) (lf 82472901722126) (lf 119309428007049) (lf 119309428007049)) (lf 59928551661581) (lf 138555110105268) (lf 1144003925751349272)) (node (node (lf 7046766601) (lf 8707809043382299934746) (lf 7046766601) (lf 7046766601)) (lf 9003002018649834406084) (lf 1139544861982818492) (lf 819749701120606252)) (node (node (lf 450583) (lf 135254024044626) (lf 450583) (lf 450583)) (lf 8389369941) (lf 3309863) (lf 1144016570873266234))) (node (node (node (lf 14027202703) (lf 7305604282303086018568) (lf 14027202703) (lf 14027202703)) (lf 17114325167) (lf 69826572574827) (lf 3277175)) (node (node (lf 120409073901723) (lf 130851414065166) (lf 120409073901723) (lf 120409073901723)) (lf 12322920488879407095822) (lf 136356019486902) (lf 963859940924637212)) (node (node (lf 130304812884109) (lf 1933420) (lf 130304812884109) (lf 130304812884109)) (lf 135804116164807) (lf 3187075) (lf 95668450951214)) (node (lf 8120639541) (lf 6376087639) (lf 3440961) (lf 981896879892283468)))) (node (node (node (node (lf 9740205152083657170948) (lf 1144030864524427348) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 104466222637210) (lf 1925315) (lf 3457357)) (node (node (lf 47830836387863) (lf 8781695088973470040072) (lf 47830836387863) (lf 47830836387863)) (lf 1613893) (lf 62129856946281) (lf 3359103)) (node (node (lf 10551960965571011592206) (lf 8560181045397803286550) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 16174948557) (lf 69827377979451) (lf 954852741804097566)) (node (node (lf 3288703017) (lf 135256305746036) (lf 3288703017) (lf 3288703017)) (lf 14564384981) (lf 3293463) (lf 1116991674574110772))) (node (node (node (lf 42334217805837) (lf 1144050655733727352) (lf 42334217805837) (lf 42334217805837)) (lf 12685107357) (lf 16644907176) (lf 3318163)) (node (node (lf 1261056277933662230) (lf 8707745985290935238668) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 48933166964805) (lf 2007157) (lf 819744752580083736)) (node (node (lf 160531650772996) (lf 129752707727386) (lf 160531650772996) (lf 160531650772996)) (lf 12544308438262711230532) (lf 68727732084845) (lf 107213658587176)) (node (node (lf 20535787574) (lf 134153707094086) (lf 20535787574) (lf 20535787574)) (lf 138003407855771) (lf 3440927) (lf 1144014371850010678))) (node (node (node (lf 13892706443) (lf 9298113888429124780108) (lf 13892706443) (lf 13892706443)) (lf 8523341879) (lf 62129722466349) (lf 3211631)) (node (node (lf 50029859676187) (lf 108861181181966) (lf 50029859676187) (lf 50029859676187)) (lf 130306155323533) (lf 69827109511255) (lf 783715955829489692)) (node (node (lf 128105521160329) (lf 115461874925636) (lf 128105521160329) (lf 128105521160329)) (lf 47834326425623) (lf 14093884496544902398014) (lf 918841537910636588)) (node (node (lf 135802102669463) (lf 137454926381166) (lf 135802102669463) (lf 135802102669463)) (lf 8389369885) (lf 3457327) (lf 117658683621448))) (node (node (node (lf 14027202697) (lf 107761266884616) (lf 14027202697) (lf 14027202697)) (lf 516145) (lf 62129856700463) (lf 3424633)) (node (node (lf 981886983952621706) (lf 108861718052886) (lf 981886983952621706) (lf 981886983952621706)) (lf 131405666967695) (lf 13872496543862660726840) (lf 1116982328255512604)) (node (node (lf 1062952877965025420) (lf 2048122) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1108004270019068102) (lf 3318163) (lf 954858789453594670)) (node (lf 12416639145) (lf 6376054863) (lf 3547567) (lf 1135019269370642508))))) (node (node (node (node (node (lf 1597579) (lf 1080977171206242382) (lf 1597579) (lf 1597579)) (lf 16711622837) (lf 8523603999) (lf 3342661)) (node (node (lf 114361021595784) (lf 130851011411976) (lf 114361021595784) (lf 114361021595784)) (lf 1564849) (lf 132507192090831) (lf 3187075)) (node (node (lf 10537361549) (lf 130851950936086) (lf 10537361549) (lf 10537361549)) (lf 1071971074416623758) (lf 136905775456473) (lf 774708756708950046)) (node (node (lf 11142328850567662002190) (lf 137453047332946) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 1777753) (lf 3514795) (lf 1135002774548742190))) (node (node (node (lf 1812045835) (lf 1135024766928781398) (lf 1812045835) (lf 1812045835)) (lf 4094124085) (lf 66528037642313) (lf 3195219)) (node (node (lf 1252047979033116695) (lf 9076870015751124008968) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 13691822274) (lf 132507192107185) (lf 3506559)) (node (node (lf 105014032031895) (lf 9076743922658138800150) (lf 105014032031895) (lf 105014032031895)) (lf 1522263958689046594) (lf 13946306040904549089338) (lf 1080953531370700830)) (node (node (lf 1450159) (lf 115461874925636) (lf 1450159) (lf 1450159)) (lf 16711884953) (lf 3490073) (lf 107214598111286))) (node (node (node (lf 11611119757) (lf 7822338307344378200092) (lf 11611119757) (lf 11611119757)) (lf 12684992669) (lf 8255299691) (lf 3490145)) (node (node (lf 14563877015) (lf 137448349712396) (lf 14563877015) (lf 14563877015)) (lf 57729259986953) (lf 1675407239156768820) (lf 927831143637172248)) (node (node (lf 19730448424) (lf 107762474844186) (lf 19730448424) (lf 19730448424)) (lf 134704738771141) (lf 139105067245805) (lf 981877088682983464)) (node (node (lf 958517) (lf 8707908146763358076998) (lf 958517) (lf 958517)) (lf 137453652033690) (lf 3195173) (lf 963872585778118714))) (node (node (node (lf 113811198828687) (lf 8781289765007005958152) (lf 113811198828687) (lf 113811198828687)) (lf 12819325103) (lf 132507057627309) (lf 3482023)) (node (node (lf 50031738707979) (lf 130851414065166) (lf 50031738707979) (lf 50031738707979)) (lf 990906280989720716) (lf 1684415537855774774) (lf 107212853280796)) (node (node (lf 1417261) (lf 115462009143366) (lf 1417261) (lf 1417261)) (lf 103367511432038939215052822) (lf 140204578824383) (lf 1080958479508570156)) (node (node (lf 135252682399894) (lf 9076870068527682142312) (lf 135252682399894) (lf 135252682399894)) (lf 14832804045) (lf 3309875) (lf 138549404860488)))) (node (node (node (node (lf 4630585349) (lf 1144027565989544014) (lf 4630585349) (lf 4630585349)) (lf 9150418326558640242840) (lf 761945) (lf 3293511)) (node (node (lf 14295670941) (lf 8707754990291166740488) (lf 14295670941) (lf 14295670941)) (lf 104466222612656) (lf 140203773485263) (lf 3375485)) (node (node (lf 12684861581) (lf 7305793441184017317910) (lf 12684861581) (lf 12684861581)) (lf 5436465225) (lf 136905641107641) (lf 837759151492251678)) (node (node (lf 130854635831471) (lf 137454523727976) (lf 130854635831471) (lf 130854635831471)) (lf 5973401625) (lf 3293449) (lf 98966985834548))) (node (node (node (lf 10403029131) (lf 1117012565295038554) (lf 10403029131) (lf 10403029131)) (lf 4094074925) (lf 1621361844068098088) (lf 3391829)) (node (node (lf 118209782210711) (lf 107761535320076) (lf 118209782210711) (lf 118209782210711)) (lf 47834058006599) (lf 132507057856721) (lf 117658683621443)) (node (node (lf 104464276209814) (lf 9076870023447705403414) (lf 104464276209814) (lf 104464276209814)) (lf 117661972979906) (lf 139105067032763) (lf 1144003926154002462)) (node (node (lf 16174686381) (lf 8707908145663846449220) (lf 16174686381) (lf 16174686381)) (lf 67626341195859) (lf 3391773) (lf 963870386754863158))) (node (node (node (lf 918828892453707914) (lf 963857187447832606) (lf 918828892453707914) (lf 918828892453707914)) (lf 1564735) (lf 16846282987) (lf 3195235)) (node (node (lf 12416393353) (lf 9003074034455920082956) (lf 12416393353) (lf 12416393353)) (lf 1679437) (lf 139104933028021) (lf 1080953530968047640)) (node (node (lf 466985) (lf 8560181047596826542106) (lf 466985) (lf 466985)) (lf 14832804037) (lf 139104664527069) (lf 1144006675268616232)) (node (node (lf 1499191) (lf 9076870049835984470086) (lf 1499191) (lf 1499191)) (lf 8389369947) (lf 3162407) (lf 1116994973108994106))) (node (node (node (lf 14026924173) (lf 8559964864919107715080) (lf 14026924173) (lf 14026924173)) (lf 12819292319) (lf 1080994218401956012) (lf 3342709)) (node (node (lf 120407194837147) (lf 8781541969884674048014) (lf 120407194837147) (lf 120407194837147)) (lf 8707854109071898083468) (lf 140204310192311) (lf 927848736091652124)) (node (node (lf 7315234829) (lf 137452242026566) (lf 7315234829) (lf 7315234829)) (lf 135804250415303) (lf 140204511707326) (lf 810743601377476654)) (node (lf 3825655833) (lf 14832738461) (lf 3350935) (lf 954875282128011340)))) (node (node (node (node (lf 40134926082057) (lf 1117009266760155220) (lf 40134926082057) (lf 40134926082057)) (lf 11585104751533025091610) (lf 1777873) (lf 3539273)) (node (node (lf 14228553884) (lf 9002956938666584981512) (lf 14228553884) (lf 14228553884)) (lf 1614019) (lf 1080995317913600174) (lf 3473789)) (node (node (lf 1302559) (lf 9076680872263355498518) (lf 1302559) (lf 1302559)) (lf 14027448525) (lf 1121530463204868280) (lf 918823944785068062)) (node (node (lf 3288719405) (lf 134156391448686) (lf 3288719405) (lf 3288719405)) (lf 8120901705) (lf 3293453) (lf 963869287243235380))) (node (node (node (lf 42334217674763) (lf 1135039058432458864) (lf 42334217674763) (lf 42334217674763)) (lf 8389107741) (lf 16644964585) (lf 3424599)) (node (node (lf 117659959279767) (lf 129751768203276) (lf 117659959279767) (lf 117659959279767)) (lf 117661570228418) (lf 1085498367919390896) (lf 774708756306296856)) (node (node (lf 3020234757) (lf 1261594) (lf 3020234757) (lf 3020234757)) (lf 48933972369477) (lf 1135045110511911098) (lf 819747502097350696)) (node (node (lf 3959873589) (lf 115462009143366) (lf 3959873589) (lf 3959873589)) (lf 138003542139091) (lf 3522845) (lf 1116992774085738550))) (node (node (node (lf 43433863536651) (lf 8043735271623384268840) (lf 43433863536651) (lf 43433863536651)) (lf 8523341883) (lf 59930564993069) (lf 3342691)) (node (node (lf 972878684850667656) (lf 84671925010446) (lf 972878684850667656) (lf 972878684850667656)) (lf 12249124504285802504204) (lf 136355885252788) (lf 734173611149213724)) (node (node (lf 7046766601) (lf 9003074042152501477402) (lf 7046766601) (lf 7046766601)) (lf 1761367) (lf 2089087) (lf 837764099630121004)) (node (node (lf 974903) (lf 130857453863016) (lf 974903) (lf 974903)) (lf 6241820701) (lf 3326247) (lf 112161125400648))) (node (node (node (lf 11879424137) (lf 8559982879317617229832) (lf 11879424137) (lf 11879424137)) (lf 17114325151) (lf 62129856929839) (lf 3309943)) (node (node (lf 837756402579759242) (lf 137448483930126) (lf 837756402579759242) (lf 837756402579759242)) (lf 100949364644900102929432590) (lf 139654554370230) (lf 963877533110681628)) (node (node (lf 103365905588364) (lf 1949806) (lf 103365905588364) (lf 103365905588364)) (lf 118211661586583) (lf 3195139) (lf 107214061240366)) (node (lf 8120639529) (lf 6376087631) (lf 3473729) (lf 1080976071694614604)))) (node (node (node (node (lf 11342651529) (lf 981902377450422358) (lf 11342651529) (lf 11342651529)) (lf 137451705696443) (lf 1925283) (lf 3359055)) (node (node (lf 47832447000599) (lf 9003056017858387312648) (lf 47832447000599) (lf 47832447000599)) (lf 46734412161093) (lf 13577312605488242360368) (lf 3383707)) (node (node (lf 10551960982613777399830) (lf 9002902903167637831702) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1712333) (lf 68727731871803) (lf 954870333990141982)) (node (node (lf 7583703085) (lf 137455329034356) (lf 7583703085) (lf 7583703085)) (lf 16711885015) (lf 3326231) (lf 1135006073083625524))) (node (node (node (lf 9887797121270128132100) (lf 1144052854756982908) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 16980091067) (lf 136355549880488) (lf 3375457)) (node (node (lf 10330573028832560988168) (lf 9002893890470824935436) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 57729259987013) (lf 68727597867093) (lf 837759151089598488)) (node (node (lf 160532187643908) (lf 130852219371546) (lf 160532187643908) (lf 160532187643908)) (lf 14564368595) (lf 14020088513050675347548) (lf 918826693899681832)) (node (node (lf 1482805) (lf 135253218738246) (lf 1482805) (lf 1482805)) (lf 137453719216338) (lf 3473695) (lf 102265520717882))) (node (node (node (lf 11745353871) (lf 8559919828922833928200) (lf 11745353871) (lf 11745353871)) (lf 4228243487) (lf 68726792233005) (lf 3285391)) (node (node (lf 50031738724379) (lf 1163278) (lf 50031738724379) (lf 50031738724379)) (lf 130306960629957) (lf 69827109511223) (lf 810737553593761820)) (node (node (lf 101166882300040) (lf 129755526299716) (lf 101166882300040) (lf 101166882300040)) (lf 65426781003799) (lf 14093884496544365527102) (lf 927836092177694764)) (node (node (lf 135802505322647) (lf 137455463252086) (lf 135802505322647) (lf 135802505322647)) (lf 14832853205) (lf 3506479) (lf 117660831105096))) (node (node (node (lf 96766553849992) (lf 108860778528776) (lf 96766553849992) (lf 96766553849992)) (lf 466993) (lf 69826438324271) (lf 3449251)) (node (node (lf 1286173) (lf 1228822) (lf 1286173) (lf 1286173)) (lf 131405532684431) (lf 13872496542763149099064) (lf 1134996726765027356)) (node (node (lf 129754989961356) (lf 127557442535506) (lf 129754989961356) (lf 129754989961356)) (lf 972895731106496662) (lf 3326211) (lf 963865988708352046)) (node (lf 12416639129) (lf 8523604055) (lf 3178821) (lf 1144026466477916236))))))
set_option maxRecDepth 524288 in
private def p26019 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bbe061802090eb0b2443a4aeb95722baa32cc65908352bb62f381b89573086455c4aeb889e14e429b85670a960a3a572c31f01092ae610d828e95630e9c04a467b8cf61a442a042e185c229324fdc1bf03751a7e16082b28d27055c345c00d02791a262a485368d0f06e44fd81408cff0814147466b802204f2334c02f145d199e33884e48cbf030c04945dd8bba15fa32dc107009d196650683268cab00bc572464b8532294a324c399157118f60d0868a8c470f5c55842cb86260b2a16cc3d305b117f60fe81e0854b0a4415242a385220a8a150c29105410ace14982b28b6f17f42db45ef8c92188a2e0c6490b81000e2f780028bd317bc2f445ab8bde16aa2cfc5ef0b3d16462f785908b3b18f42ce45978c7a165a2c7c63d0b1d112633384488c43199c310461d8cce18722eec6670bb9176e33385da8c6f19fc31b46318cfe18c2309c67f0c2518ee349863a8c331a4c30c402b8d3e00aa322c65f0cd51636344858c8c871a1c33446418d0e1962224c65b0891106e32a841a8823192c208463f8c8a10422fcc643082117de32084108b2718fc20842818bf20a022bfc5f7050100ae2c9802a800715fc00145778aee000a193c295064d0cae14a832a95d30a5c4f742b585260ad2250c315094105f611d817c95830f4456042ab852e0aaa573c20314d9292e1018a3c865f0a6c19742bb85320aea15cc29905710cc614d833086670a6c19942a7852e0a9a523c247148d17ee1408411149617ea572c10701f517c62f8828095c70a042fe85fa95c30bfc15b4adf824a29d2569c44512e9064e0188ad28323064414381928baf0a4c2eb4add93da171a56dc32d09a529de0098a768c73188433386388ceb197c33a42b185260ac253bc1410b8b106c53b85c494330a4c50c81488c0327ac300457b800615ec2ea4ad98836000c2bd865495af049405b460b85260ad4001860b0d1215da56ac5d1028d2b4e09280688cbb1a2432e46578cae106a55cc0c1059a16a655c85a88943068421584a0819f033c04a4ad1864206d40424acf8496154a566c0ab02652b2e26883e90aa12b2611b8542958f102404e8abf023e2b162dc85a09587112c24c42d9853e0c4c16c4a9988222a6409142cb87220a7c1654ac18456037c0804abf871e027405e4abd85360d141984abb83f20e6c54bc411152e02f22ebc5d7028d2ae62fe861695370f7454d85c30a892ade0fc839b017a2a8427f4ab587ba08dc2a28ab38202170e34c85b58c9216d22c4c5890b851a2e21481f70d161282557c6950b07160c5574ab1872607e42d7c0c10b5e0402557c63106752ab611b83dd0a822a0427d4aab846e0f740824aa98186021a553c1f5154b0e6c05e45a58cfe16922fac5f5050129a65348280949329240814aa383f213ec0608aa18d06169e32485a6953f112c2494a9d815a035a54dc23702092a162608a848b0f161c2d380c0953316e431f4a978b4a19fc3214a95866a0aa2549c6610b731a7c2dc4a7b94f618c2548c0c10b5e0412338c6890ce12a3e10a89f48af315e40014a8d818602d2545c43702c12a2626a8665811e134a326c64d083516be2d786930b4516162c286648087010c00446158d02199c30a46638c2619fc3314a8793e61822542c2310a892a0e11b83dd09fe1514540c67b0d231a4c3484a7f897e0e4c1ea84ff067618bc33d4a7d8b96181631e860494f719fc34a4a798b1216a22ffc41b0bfe29de343864c94eb00c407e4a17865618a600186290cbe15e22c5c6870b15175e2eb8a17056529ce018800894e310d428b4a6f87a20fd45334a6d8356057a535c28109fa29a633e85f494cf292408240f181e20022522c411148a0cf2531c41114c61572532c4110ac2298e34e863e94c30a6c1bf4a5f84da293a52ec23d14b709941474a59865e0f0252bc28d050a06320bec1a302f9295611c821c94a700bc0044a51834a057a155c3df07c20aaa2f9c5f30501293e0d2818c85530a5c1544a4394860a02526c2970555292e2c4864a8cfb160c33e4a49882216bc3498640948f0fbc0268114948b1904317c6930c5d191e2c386470821290e2f8869d8d3e1a722ccc6890b3129062268470947f06ac1208176947b09040e64a3b8406024251cc44d084528de2b38498946b099410e4a3385320022518c091012e0e9406b4a2f852e0022516c297084517ae34f85ea9457113c2114a298ac613da15bc299056d289e2018560944b1a4c2d74a23893e1a2e14086650cce17da339c6730d1518ce34f86328c57198430fc69f0c3d15f631584cb0afa19b2327c64f083528862e9859b8cbe166a307c63d0c1d287e4fc85ce943b030c1c14a1b800615ee2be857a8b0316042eb4a198bae0ad450bc5810c21284e14a8a12942b183c31e85d494270ad4195860b0d12189a2bac5ff0aea15ce2b980029423004c0a045cd8b021732194c2950651283e4f9862493e3000c4f88140941b18f4315465388360ca43298a0b8cbe18a22e8c41b0ba21a243274a09852a0cac0de8a078c5618f42f34a05830a0522501c1d713eb106c4fa81bc940327ac2f149ff83ae06f24fec653083527ee2f089f98d0e17124fbc1c703751656343859493eb194c2f2c65f0bc927ce34385fe93e31714343857293df00b400449ed8d12182a328c651083527ae34485d093d30c540d0842b093d) (q (ReplayFast.packedGroup 6 0xb8c20c4c87820e024a642c41507ce2e52572cae5009d320e12081789903073463fc243012531f6103851698f708141d080d698df090c1208c6f0516021263cc58f0b9531de11c81cc9663081404944558222024a229c0131662114c22a4a07940e0c9a63ac2c114f931ce1718111009d31c630882b298df0c7c0274c6d850a04ca635c5630a6531a6139849891a70abc4694c67894e124a632c2730265318e088809698c3069c0424b7b827e2dec2e44c5f84ea15ba62ec5890d0905ce0ba8173051d316e0888354985b0e746164c598742008262bc56309e518960e38013064e15f431289f913e6050422f8b6c98ab0dc415d4c5386aa0e940484c51838e2cba627c36d189b0cfc1974c4b81720252616c3a101292e0e1518a870565180e0e38b828c0318041514455854a181c30185cd0c8a11540a04b3180260a444fe8657185a19142e684cb08be050222bc03f0cad114e009845708a6050459886450b9131261ab81cf09f213d2623c50709e131161678b6c98870b040a88a7c988308541d98a08985306a40c64659852a19622bac2910ae92e6e1ca8c288897112c5cd4a4987b62922607c30f181d30b600985fe953708dc54d4c2b833630b201fc2930005002e005803e975308d45d44bed873630aa0b2c3dd17d9058e0b2828d02c52fee2278bfa97cb0e6c5f24ac987ba2b22538c20b14e117f613685fc982309bc6084c3f84ee15b261ec27702652f8e1498be2973b08345ce41e7873e079a5d1c32117452f2e1358bca959f0fc45674c3b8636020a61cc4a3087130de15f82a0986b0a1c14681e085af0f4c16b4c33872e109c27e4c3183460632617c19b093d30b623e849e985707e427e4c2981820cf431785a2984f169405f4c25891215ba611c5a5017915f60e3857d064d15662ac84e69843140421b4a6b83f20e6c5354c1f8b6a2b025c3cb8705012e3e2038b8e983b19ec27f4c1b8b4e02f260cc5f90c6e0d9257fc09b03de2bfc0914c1780061844158468987c21a2260ac1d50145304e1f28114982302bc0974c0f87160ff42084c0d80420212605c1ad010d30261d28354869b00a40014347868e0d3420c445588aa132a603c249034605da602c44d0a8e14da601c3190971300619a809697ff05ec3ad4bfd888619322ffc2910bfd194e14a86528cd705bc3354bfb8ac6124a5fcc14b08792fde28084d497eb040408f85b90b592fce05e8bf18b4a17d25f7c40704c604825f6c2370a812fae280843c96332c640de4b8b87be2e2a0bfc3b3065505ee0bd828b02fd2fa614c848906320c025f3c273091615c25f2c1f909f52f8e14889a297c30ecc1944bdf873a0aea5eec27109de15c2565c24515952f6e19084b897b3151c29a4bd786ba0c9a5eac10701ed2f4e13b813097a30cd404a4bcf87c6154a5e6c31b010d2f2e298856c96a309d45a84bc984e215b25e3c49309322f160d484ba8b2307fc0f042ed8b22006a174c2ed082a0ba25e1c4f309ee0e7c28b45918b22181a5e0c20301292efe1ce8094977b09bc0578132977706ac11d828e97730d745094bb7814e0ad42cf8610976b0e7420c4bb38ac613c25aac1d516a92ec624980630929079e27681e6975f0e7c28a4bad873a0cb41c04bab86f20cba5d4c3dd007a117c08185c30a852e9e0fa84c109f52e9613884ef0ad92e8e0da80869743043c0484b9f86f60ada5cec3a70a2d2e6e2518437099e11b25ccc27509252e5e1f083e706612e5602781ad0109088e04b8093040a035a110c2210506088a5c9c025143529f600982a314fa04fa5c8c74d0e92116c3984a63880e098c5314b8f84c6157a2ffc5ff05492e3634e855e97170cb41e04b89883e14cc07a8534970f16d40804b8583f20e6c27e8681893e16143404b8383aa06e25c0c9f9027d2dfe00985c5027d0a8600982a096fb27f45bdc5e50371196e017865a96f3041c04b45d18ba228125bbc10701f12dd61a2832e96e70d4c1544a49846600f45244b71823e16242084b6f8532108a5b6c01305492dae0a98144941f283c1934a1f943e05125b4c44b08452d860098b6096cf179c0de4b65830a05125b1c02914352d862ff82a296bf1d243a7847b0e652d763c484790f052d6e34885f6807f009401f4b59802604f223ac47508352d5e2e389eb028d2d562bd814696a7169406045878b0e0a025a8c4910ae12d3e08a824301292d361ef83c4969709cc0984b49877a0cc25a3c26d168b07fc0f14b43834e021a5a0c4f909c917ce11685410d2217ca59fc1d7028d2cf6134821c96770ef41994b3983b206f259bc29b14a52cd614d8a728bdf17bc1404b338a7214d41f18b1496630ce42654b2f83ae06e2596c14b039e051a595c2c110ed2c161af8b049653290c2af4b27836a125a592c33507560ca2591c357064d2c861938b1f86ae0aea58ec35705692c6e1bb82ba963317942bc4b178a6a09c42b84b15848a15520f3c2010a2507960f3828503c92c4e1a0833086870d0c1544b11887610dc1058512961f0edc20c4b0d8392135a33fc1070caa024c04b8219043619fa2bac57505412c2e18e84b696130c6425b4b07889e28b2582c1db014d2c0e0d3818e8d1705443454b018b32029a57fc5c1050117b62e085ec95fb188431f4afb85520a9c1ce8af987ce106257bc39f0a252bd60f18af383fe02ca578c2bf0565) (ReplayFast.packedGroup 6 0x360602480929a4f0dc469384189817051450aca1505691f663eb87d90845165e0258c0a8017165c0054d7f994225d2221c443083535f60b38a40958b2b1408d4c9b9436326a2bdc2930af6051250bc295142d35ee009813e909f0a4c4274aed94362bb26bcc00d02a235de6b7813e98eb0ce463a4d75873635ce0fc84fb1837306c3414c7182a2051242dc429156d213e0018c70909b213c42d809d1099213e04f809b109d35c60af843a9adf286c2e54d6d839e342a6b5c0f9043935a6063834b01250d3e1a4834f08312ac61d18ab097070afc5c14d678a2a2ebc6b2c3a3065d358e1d083a5065d35860d880869abf0e741f484189abb09bc05a812c9ab702d40974d5989ea15b24e0c52b187d26de18b82e705d20fb4236494d929a27044db463b879a0ed62fb863b07690b3615782cc9aaf0abc17b40eb81d604c2360c6bf0d8200226aac24702ed354e1368c8e9aa30c7c1734d4f835a05da6a6c71f0e3a0022388c70f0e22002269ac0491a692a0654084fe9a9715bc2784d2d864234b26a4c1fd0041351e1378cf49a8b072c1474d43836200825ebc1ad051d2a5654a8bd69a7707fc69d4a9d83fe2a726a0c19f0bb605c252dc1fb14b534fe14a8a1a81c730141ef83c0803b163c302801d01c60a8a69ec091012a0fac08a4c9186b6324269dc3a11539287e0068151143e04fa4a3c947134f269c1d989aa9a7308140584d3785720e12541c4c1150534ce1138d329a6b0fbc08a4d3383e617c2698c061025934be06180b29a5b06d40414d2b84da06a41474c6b889e31aa5dac3df176934a615c837c9a4f0c6c15c4bff8ff62ffc22d87f69a4b0c8420c4d2382220fca690c43d1a3f10dc0d9815e9a3b09bc0f14d1b8696135a68cc2211a23087c13480f899ef0c7c20c4ced863a106266ec3df083132ae1018207087932363c78793055e1e5a625c3a50831312601081b11411311612281cc988306144b04c2b8f061d4422d8786940b00945024c17858205442eb4aff84b62bfa5e8c293182d2ce61888c2a96330d2c20c4b05840a07322cfc0a50b3e06e2580c1070121038e05c8bd08147038c0514a01853227ba051c01301462592073c23b0439028e073897314020a4464981530baa173c2c08b550b3a27e465980e1027e0cd40514a0183aa039c4b98a0103791a4e2a38532814706fc0db80a3012919d60a98cdc8a4b0cd40df809481c70a4400980e281cf004c292829101c70d740ea86750d26039c0718b008ceb07541ae8579142e344458c459f837e312a292c0130a4a0a444bd835f0cea33b42f38b390b3e039c2cc86270655167e58280e119d91496292896500260a44655859f19660cd419c897919ae33fc0df854903aa06e42f38a1b0052237c66082b88b3f004c2f4859f137b180c4bc459f85220d342f4859f1956237c0ea8003037a06e407081bf014e335c1ab835119820ada346c339038e13241938c4903711a1e00981b90d0e179c0b38605188a11c2292c97d0a4a1a3428082150132075462081bd06ae179c27a84f1141a15a45f081e1066a07ec66b468d8d1a075458f8c408d1b08544de833917c218b42f481d5037914964bb897d191a0ce419a83b3042a111c4bc8cd719fe06fc29d81bb0d1a1492646cc8d12f912162428cf69483151c5204d17894610da68ac54708d933de4f58cf70289327664e80bc9a2705741074d118b360394053469386ba1a4c1954d0f81a21062686c5eb042d342e15f81530bad281e1ad8a0713fd34261ce84f49a0f0c74682c1b3096d340e1ad83269a0316e40914cff8a02134a4e0c3b3138133f62a3846a8ceb19d450d4cfb850e15c267cc4a3087533de0a5843a8ceb0d7c33a4cf583fa078a679c2770ae119d62ce8a0d0ce933c60108cef83620582676c35f03b215e450b859b0bca029c0728b388ab3111c2ac448589361212502c57b140933462a38cd1180933ae2a384d899d3075c5024ce7805223c2672c215130d338e4be844712ed33861cd8aa296430ce45904cdf8c660d9a66ecb570279332e0d68c8294d329a427d4caf83b2332a33accaf1609046601481190af2166c053455993fa19d42ac4cdb8ac2048c66cc5890d51335e28084d699ab0d4426c4cd38a0213c2656c4f5195a13c2668c533199f09ac2b84ccd889e25da665c1d511f5330e0a98cc2999309d4248856e998f15bc27b4cc580ee0a3a58cc1d51631185627e8615059932ee0098cba85c70b741714cc38af62d92660c2fb083132fe1438178997b170c5644cbb85222b6265cc5410b862aaa65bc56f09e532d6136818c996718b45904cb180260a44547496f842a25ba657c0e3065532b6138856e99570dbc15d4ca9878214e2653c269025d32962c9863f8c3e0bd230ec61d0c7d328e48689071452242a580cb0103793286221897695432fb455080be8b2f165c2e54b1d85e22c7264fc5630a7130ee0d88c3a993b29e434d4a019402324a051c0b90145326e2ea81489933110c56c4c9782a22dea547c02915b111162228a8e96c70a4c5b14c9382a6324a580cb010bc53256149834c992707540a34a0f941e2db2648c1d70bad114e19c81c708a5282610181608c4b0ce431246938c4e28242cc80e1014d1a362f4868c88631a4c21882a0991f069c1474c8d8766111c329443188ba10c2645c35d05653226209837e85c7))) (q (q (ReplayFast.packedGroup 6 0x1d6c3b587610de222a414f8758915322fc29e88c08de3369c3ad45b1883e0b441f18471007616c43ad87610eb20a7c4af45b1883e0b441f18471000a013c01d83f30a9e024c10281cd047208941458283082616c43e087c5007a233c45e86030672144c4648bab03c222a42d9c1d50f4516c620a88b7007a020c04385b10186036406d812f0e2d16c620f87d90792001408086950b6e03dc1dc8061024a0ae43f68c89181e1fc22a7c2df07c60b4420f86db0df20f8423884559b3625d216fc03b012608140e6823905160a0c1f182d1082a001420f83ab06620fcc29b80fb0a9e31cc16f894708aa1bc437188ad01ca1b5c554812e88ab00ec1d58331083e08140e6823907c614dc209800505a211b4228828b050616c42d988ad01ba11543888c7d0a2604bc25180ab0152331a456c8ad12a516ce06f85b3115b0ce449c45b190321f14560851f1979153e002803b012608140e68239075603ec20f83e30a6e0a2c141854f0b6222b440c88990f8922b620982050a26107c0e6823907c60eac29b803b066222b43e880df127225141928521104a13a441f48ad88260814289841f039a08e41f183ab0a6e00ec198828b0506001444c88ad01ba1c4409780c30156057c3e38739064a054444148ad928a146c3ea894109d214f43e3832512a9226606f88ac8b6300141d580fb083e14dc19880930dfe1bc4371851f128a039436b812f018602ac0af86f50db20c940a888988a9f001401d8093040a073411c83ab01f60f8c2a785b10dfa1bfc25f86f08b6300ec1f182390c06107c1d5853706620894145828305a2105406f8ac10b6216d433e88ad0ed620ec40c8393128a148441f856d09b624e41928825174a1ee40f88251050213f40cf8425097620da456c51f1289180e3e887cf097e1f122a7c03b012608140e6823907c60a2c141854e8b67037c4a0454f800a0eac07d841f0a6e024c4a984550dfe1b8c28f899e88ab001406e80df0e2204bc06180ab0152057c3e887cf0f8a1f1c3d18739064a07c40a98a7e87c700ec12283f107c62cc40e643e387c600141f6803b06620fc416881bf079212f4267854f0a9211542d9860301f209a407d46039b0600140278a4d0442251c4628695115a180c37248ad8466037c3e087cf0f8a00f41c988ad0209231646286da8c071bc414f86e88b6700ec1f1833107da29342a483c905a209141f884bd099e153c0e4809308aa001410f80fb128e0a3c0ca8d83009e06fc2d986db0dfa1bc43718695072608a407286030dae04bc05486e103e209442fa45b38b6623163b087690eae0e4c56088ad8c0616c22d9c5b301be1a56456863182de24f2301c67d0522180c5bf45b384661f043e787c5007a0e4c08285b10b6619f4301873903661f3422e8d408c0707dc0a984fe88ab1d9441788150fea1be41198393007a04142d88631067a0a7c3f042d188aa0b441f683f10a9e180a22ac241007628f4146820508aa05da168c24100760b441d586951a46132234ac241082606b4641861b85c605da2c1c42b11350b462c182d107de0f8437c42d1848200ec25e82d10792132408883410de21ba4228861b0dc9160e120803b097a0b441e480ff0b0620c440c83e10ff613241a084510fce186e1c8829f05b20cf4318861a8993107c264817a8b070b4454d845119950b4612080351a9d05061fa83250712160c2fc403b883e0f9c1f4814105a200d401d817b0482132623581af02ed0b4616883510991189600a80be85a30fac1f3845105a2180e1a0817a899302341ef83eb07d20f9c20f8005099211c42358241147a292c14281e9040e07ec30186950c4a1b343698aab0b6a1a6456485190a3e087c3604695905e20ec55585b50d322b2428c851f043e1f3a312c4150792001420f839b0c4a1fec418874d0d2a14642998537043a036407c88c3118a202a34ac21f0fa208ac0a88a908c4b0f24002823715562a442d885b50b4a1a6405e8ac90132146410f80fb025e18943d9809b0e49189628f81510e71180e20a83c9000a107c37c86ff0dd21ac436c86fd0736180c31286950a8608b4371821d043e036407c853311861bb4462c06109120c12461c3f7061a18ea312c39b0b4a030400b86e48c07146428f821f0dc513261f583e7116e0d060028ccb009d050620a834e8077107c1f483e708e20b446d2875b07d61b6c01d83df0eca0cd40df83c913520b4c0a085cb0b9228342f2864506a2276c1a0808d0c06274c35b84c915760fd419342d187d6369436d83e90ed608dc1ef876507ce1d6c002804f082a0d441a78341011a1adc6d388c51176230c31282d1071e29ba6d3c2d512b5369600283eb07ce013c1f48da11b4705bc4594da1883e367e23889749b3b00f445b4d9b8dfe117c3744d99958204043ab80d914ab09a452a4d9397be0aec1cf83a106e20dbc3b487590d6e07943aa8d930042365e0d880cf82c2080c0674d95990e02026c9c1630e6210b400b8d9183ae22826c7c1f7085213f26c6c1250165362e07c823d043d28860a48a21014d174622385d09b13071c4ed489f838e227a64fc44f193d361e153831715f52d361978b4d0665361614d8a389a630e741be4d2780c20c6c698813105060a14143826f010a349c5464d8395a625f2693c31b010a020c693831b0605349e0618d270222024404983510399) (ReplayFast.packedGroup 6 0x81c01c841f01be1a2411c809301720f84299826b051e08440df82e1036a06c403b801903750ee63a6845b0e9100662f1858d075e21f40a8800d00310ebe2f089f91af605440a9843b11090b2e01d82ab07c608b426982070072107c06f868904720f84299826b051e087410882cb172e0b440df80930172001407c8117002205bc1d78981052a06ec2f185e70b322e4c4728125182a24121d7c41f036a11b206fc97d0772085406f42df894e125a06fc03907c2037c4be83b90a3e0aac37c83af000a0b7c07d82cb045a12f4318845115690ee6155803907c20b7c1d780df0772146c00280fb07c600ec11684d30dc624dc3e48035000a107c06e871117a630fc13b805f00c213a4275812f0ade125c6ad80c31745146e00280fb0e0620cc44c87d48773037c155803907c20b7c4be851d0a361f221c0c43519dd037e00282ab00720f8416f80fb07c61bfc3e8883101be0e0441f852112890e061f1803b103200e41f08831000a0aac16f80fb172e1f4437f80df12720c9441283af006a08b42698415082613a45d2856d187e0e041438aa901610ebe00282ab00720f8416f80fb05962e5c1f1803b045a134c20983c907721bfc40c87d1106208cc06f8103127215142d683af064a14842dc8825107e13a41c0856d187e0264127811f0e550ee61dc82ab00720f8416f86e30df2147c4be4545800a0aac01c83e105be03ec4a243b98772151400282ab00720f8416f80fb05960f8c01d822d09a6081c25e841503962a6c228845b0a9e1f2438780dd126d153e002851f0a3a20b4392883301b606d414784b704ea12243c08069100a016446b4545877200e41f082cb07c600ec11684d3040e12f40e58a9b08b6153c28f851d105a1514419454f855600e41f082df07c600ec11684d3040e1f243e6851b0faa151613b8455836a0a3a1dcc2cb046a08b425e83c919710b2e01c83e1055608b425e83e305a21dac1dc82ca87e7170c0b242df800a0b7a1dcc2d107c61dac15586db046e00e41f08765045a12f41e48005083e1464344853302ca08e41358699043a16d46cc80f885970014165875705bf08e468c42cb8eca1b6c28f8165183e1a6201cc3e305a200ec20f8a4d08e200e416586f112e90b2e16882ab000a013c459416b855e0b2a01cc2d107c60014155804f00721bfc3fd803d116500e616f841f05a20f8c23880050556013c11684bd037e0f2411a83f30dd21f0422a816b0a8a22dc4ca869b007208d40b4821315c6053c0e88b7a82d7115416f83f305560f2401d83e3045a0014168804f083e11c41dc823509a605bc3e088b904261ba4002816b042a1a5408180f70b6a30fc14084eb03a21ea222ac3f305561ba41e483e3045a12f4168841f08e208d428c81650d3216d44ba816f02090fce22f83e305a236821dcc41f0a6a0ee422f899507e6367438143f388be14746ce86e287731f043ff851d132a05bc45c42df883e0b441f1847105560ee422a83b904720b7c10f826b050e0f8c01d82ab07e6088407a80d9045a0014168804f097a10541e48233020216b42dc855f115a20fc2a7872a915b117c55a455f8ffe1c5c2a7cbef00a2020a1dcc23905be087c132826b050e093c1f1803b05560fcc11080f50772036411684d3083e0b4423884bd082a104c1e4875b0ed61b6c3aa876d0e0e08dc55a840708b22fd43b38099014212ec3b1850107010b7e11c841f05a20f8c238803b05560fcc11684bd082a146429883bb043a0a1c134826705be1dac36d876d0e0e1d440b2868f0d3a2e3c239847b096e1d9a16fc3e3083e0b4423882df04720f8c01d82ab07e60eec10e8269050e093c2988519045a107c1688471000a013c25e8415079222dc6cd8233020a16b42da869d0d32153c0b287fa8a9f117422f8837107e1cac25b840708e6157a155c3e300760b440df841f04860fbc1f2810b02220aac10e822104d614ca155c41f0a6e107c2388d830a9e0cc452686ab0eca29dc4a3422d87c60b4401d83c9083e0aac12183ef07ca042c0888089039a11c414281e9040e080c10e854f0ed61d9435b87610eae1da4398851f072a08b425f85b182a630722a7c8b305bf05bc4ba42ab87c60b4401d84150792107c0498205039a0a0c14582250472153c15585370a6a0f8423882df0ed61fec3e8803d12ea041422e85b5106e12dc24585630f0e078c0cb82530f72074414042df800a0b4420f803b012608140e6823907c60aac29b83e1009e0eec2a7822505160a0c20a83c905be1a642da8aab020222b401e87c101b6021c2d88716915b10543ab80db010e1c1c2d8c0c3025d0b7e20f82d107c600ec0498205039a08e4155853707c211c429a85190a9e0a2c20a8413159205942d8875b0ec2116425f87670ed20b7c25b45b1882a104c22f845b0fde1fdc25f84b70ff20b7e2b185128557153c16f803b012608140e68239044a0a2c14182d1000a16c415582e101f61d9445687c88b63153c16f803b012608140e68239044a0a2c14183e305a2104c1e480050b622e5c1f0883101f61d9440a87c9115a00d417181050b6e22f439280db127225144a083390a7a252245ec3c9025e04c403080ab100a207c60787e0915b10541e480870186007c0f0812f0e8e1ecc392819d04a207b4454c0db170d16c61688005009e16c46d185b105a20f8c002804f0076)) (q (ReplayFast.packedGroup 6 0x26c0f780be89870e4c2614c63864a0fd460c4c29880a2a6260fc20d074e035a60ac26902652e5e054812e8b2f0c7c2cb4b7f874e08342894b4789c61572598c3fd1aad2ad62748af6955f10040508bf492d325a40b788b095270e8420c4a6f955e15024f2c23904ce0a3a4edc31b1ac10806100801913b61a6a438c1d503ae21c2448c1a1033a1d9a2dac77b100e11ec407451191821af2100c20113c9142611382310fa10d4e245818e84172a4c091420194de081c106820b04021aec00b878e84170834105802114de081c284878f06421e6c21d842b112108062da820d0402082c5378a81082e0d4c1448285158214440db8ab4958312a421d4ab59582005c55a87be958300143608ab5843e0c845fd4aa9802e1dd4190847d0fc52a4636380170fb516d6106820b14de0a34142818f040216d4540c9550d7916d64608143002e1dd2284ca6f06a60a142da8a910a1215c455a8143150116d61a98a6f1522105c1a985090b692a065378201041a0a341428a8115521e2453b818e956b080454087bc9557107c254849695531ef41448285036e050c0ea87d50f12265410e8a57024a02c2540c35314de2a04548c153113d2a061a98a6f04020a341428a77031e22945408a858ef6050c3d54a81890611e4190878294ef107c2548492914b071c4524a6f84160834103873504020a2414289db13ca29bc35a831b0e821cdc15c873b07320c7c39f81b70e72087410f80d90a32230c3a3853101ea0ef427b80b106fd29be10589e513b60d4c2888a4b864210ea4f2c88f13b7081c558491585820b1c48a49a9838e24c24cac15310dd14360a889a886a70d4c28785058636223a1a9c505097a082c1038201041a07a414283530812102c4ca850d0e6a1d0420183fd07ee1d3c3a287470ada2f2c29485190e7213643a68227175a150404c8c9c8a1b143c1a98505040e0a14286879308060ff41fb87a10f2e1e642b6852909b20cb4694450d850a0834100820706a60a2428687ab036e1f0c048821d01e603b440283fb0e3514361a983fd0a19274e19684d88a1b143c00c835308320c7c19082b903d2083410082070a0a2654206841f05120a3404a84cd068a11ac1be81790a1a1f724cac0050d7a1aec363840307ee1b543668bcb036e1b024a4c4cd012925163d98799036e1f22447c0190831222610a88888b071d0439d82af0e89143628681351291143600b81530c910d4e46485050a1a143c20f820b040e08041068289051a0a1404a8091068a0d4c26682b913a6276c190831f06fa11ac05a81790b061cd439d8953128a21aa2c1c41f08d605e44ca888f13ca1ea43d287550f6a255422e8582911f0ae43c787530f2232343cd801708ba223a4f2c2b9083e292c29b821d0cb603b44f24a4b857200641e0865b01de279603f884d00a225143ac8713045e067457f49db883e021c0838047043a265466e853693a7024435e86bb0d6a001436189d3036e021c36081070439274e369841f06420c7c36786c508d6116421581d713c9265610f89950f161cd43c780171353054c6c84995932a1cdc4cfc1b70e7126564ca81350ead265609a81b70ea9257e39981350ea1255639b80170f49254e39b809f0e8925263af82af0ec525164a282af0e8204d43af49458e8a04d43b1484d870a24f4435884c927b24f43d7809b0e4124f604e809f0e1921ae487891d059221aa426c385109a1cec0a8886a920b1b9437a82af0dd9233e11580db17e92326105820d004123160318a5691831ad40a186b88b3307f42cc48bf823e33642ae48bd834217c245cc401080e20a2261c4c303ea13ea45bc265168922661ae89e28ecb001411082671b151bc661484928d370c6c20c4631818e10622e1c01905760dc466045b589522c422d6c1ff0b3309c40f1455f873a0db45a4812e8a9f1ebc15787a48a8b0c7c235451b83c611960fd809487e3006415c82f908310fbe15382db069e0aa21f5c0b3168e02da1f1c83b1032130c3cf43af81a2024a17ac1630412347a170c7490e96109c39d41a39aba04c2089c23f043d04463ea84830ee500ee61f827706f204ba01cc23b0221006601c82e10076114400c83ed022605ec6d1875280730b8400c81a300721e420d1c01905c21e7c01d845108b2117c3cd8753035e05ec0bc82470476068c1ef82f485c3006417081c7003233544bc42f58032318a170c3e907e2025a01cc3ef0071044e00283f1009e0924088c1ad02f100ee01d811106a2071c4bc41118076006420f80970222044c1f783f1099213642388d888077006420f803b012e044408983ef07e213246cf403b8032001420f83e707d20fac1ef87910dbe068c01d875308e2013c6ce41a38f321b7c3cf8005083e1e3429b80fb113100ee20f823b034614cc135803a85a308ec0bb42cb803e057a155c1f5150a1304540422d849211940d781788077087406c803a8347001468c40df861a0bd205cc1a3031d00ee00c87910f3e08dc1e4851904322ea456487530d3213242da8035020500e61f3809680330b2c01c841f045a037c344823907c600ec269820707c214cc135828f04220b440df8019017211b445b82e10376257c0d88077075d02e601c841f045a037c344823907c600ec269820707c214cc1358454803300e401d845100320aa4174401980760aac1f1822d09a6) (ReplayFast.packedGroup 6 0x1c041be86f68e031c0438ac71f0e5a1c6438a872387220a7c53d47018e021ddc39e81430f4d1c062008701103629143fe47018716100401a8a9b0bee011c37545f786260f642fb86910a7d1bde39187f310261f7c41586e7880e29121e4cceb0206090437781af0a8e134c1038177006a0a3c12784af0946119c2858cff05360a642268451097a146429b8535162e2fa41be8cf308aa0f241f284cd0dce1c8c3f988131006101452246e7899a0e2c3738a9b0fa61eec396822b01b62aba377c43b0206151c226846b09a6142c67582e385c628fa344c54709a633ac103810304821134344846b0dde1bdc38081731a9d1c06003828704d609dc0bb804d01ed1bde14b844d0a8e14d4349821b07c205cc17346ef8a8e11342698ceb040e040c12085450d1311342a381af15720a3c29b85350ace15941dd8455082e12bc28a4455998e12e2081c54709a633ac103844d08a212f428c8a4108da0c745378299052e0a6c64789e51bca2fa413b84550a6e1a241738419078200d41c3850301b203bc2b884a7051e089437381030fd2206c406882707ae0ff41878a668dcf1bcc38086f70dce1bbc1ea853f07fa0c3c5ad445593ca2904537829b1bca09dc226854708da134c6758207047211526f2c44d0a8e14d434983e101ea0f02668c26503c1323e1cf8de10d2613a41be49e599d6151c2698207148211342368a6f19a20a6c14c831d089a151c6478de70a6a27946f28301094e2ae24f2c00700d2069c4f24de7863a0a5c1f082e70536001c29883c1009203da647c0070d2630145f4823904d6323c0344d45873e0dfa668ca41089a151c236831d09a6351467f84a30a1637846684d458a8e134c67582071bd6151c2698a41089a11b46f38d449bd711342a38bc708d9379e0108d2d074e0b8a6a2c44d0a8e2b442364cfb86be076c3d74a7b87aa0cf453d853e94df290467d869307c2151c226853514de0c8c236831d1bce134a67dca41089a151c236831d09a633ac1038d4507c233ea6a2ca41089a151c236831d040e301411c826b051e129c66885031bc529be520844d0a8e11b418e84d319d6081c211801914de1a4c602826b04720a3c25384190a063342537c44d084600645378357065e29042a3846d063a134c6a285351bcf379c6f24de986c2259a6f3c0f308320e9c0494d45889a29042a3846d063a134c675820719f71064285850319f6159c2538d4499f733ec25c4de587c20f02564c30f159129be520844d0a8e11b418e8a6f070e378e20c8019084537861f0841894df2904226854708da0c7426984bd0a3237841f08419073e29ba6f0cceb039611342a3846d09a6081c25e85190d263014135828f094e15c42748a6f884620444128763046a0f545374c8b802e22360a9888c98372fb41cd8c1a980313ac5e4459589ea15940f045498a8e15241754155801a05541638c8b0c12162c00d40418b2a27cc02082a501fe300242ec6a30c6e0d9a425c413077d2126157886a908f212c42383d507ae2122423c84b108e0f7442e484b87a60f641ed884a9bbb086429a4b4b80be2d2a266c6e715361fa21f4c4cd07d20d521f6c3ed1bb9133e12284ce9bbf006455884189bbb118c1724761826a1d826edc7a10f261c2c315876e9bb3257c09a87070eda1d7c315c25f0c552f1e0d98160896b107c5e384b490b306740cc88589baf0a7c1e98b9a90bf054c42f420d874e083428a4a4586260f4c5224dd582a2374e0a98884971b0614468485782a2054c44e44c78c86131a42ac257171a34ca429c853079a0f4c42b485390aa0f2c4294dd1802e03025e7c52f179d133e10384cf03990fce131855c82070fcc0814dcf873e345a6e6c41706fd21fe43f888502c6054c15f873a9b97054c5bd4dc985362da26e3c2950c991a4e22686929b8b13cc6e1c26b0add274e29789d29b8304946dfc0c30161318618d8c609b7b140461084f3064209dc20c828f039636926ddc44f17f612640d48cb49b73099413780f690df21d4051886e9b6f2b440428db5863e11ba6d9c29b145536c61d989709b5f105c1814dad822e0d5c05b4dab874a105c20982a905cd36a60f7809f0179040606e810094b708e452d4da7862e10621bac3750575167e2cd85e50b3d36962808cd707d21352684c3a31a1118a63148326961b0a0c145818c8a1f143c1a58b0c9b470aec6c382b89b432f7c1544c6180c631826cfc1fb03c60a0c0e64d9d836201fa63ccc790035366e10081dd09e92cae15382a9062e0d3a4a7c0c31b3521e60e3887890eb21d415f8b2a90eb21d44a74d9b834634ba640cc8101292d5e0a981d716ae35ea6ccc0f9182a03ea6c4c28b051a07326b0c1531af5225e0e388969abb0d145a44b4f969e024a6abc3a10125350613b812e993b0ffc64e4b4787fe2d1a69ac0a9026534a60d981fd051d348e12580969a3f158c22784948be709542f94b31861e2cc254bc3d7152d336e0308c3c8c57101c02c848319b5082e59c805904be082a17bc31108fa2ce431582f682070f7411b81029a33096c202812299df09d42b64c0788d6301c2374cdd84ca2eea629c29b052e314c04b4ac987ba2d6c5644a4587220a7c5224cd9849634d266ac5070831332e14582830ade153425b4cc78a16106265ec2550241327626e855c991313342894c7d87da118c15482ee98e7)))) (q (q (ReplayFast.packedGroup 6 0x1c6c12b82af10ba1572206c38b09560fcc06d86a30f8618dc1578366857b13c410084f709b6006420f85190a6a14cc13281e1013202cc1d382bd1b4e1c8c20482c50eee10343f388250e56202c1c582af10ba0fca3bbc6d70dea0b1448286e507e60e2c42e440981e61c7a162c409058910363918019083e13c427b82010a6a09940f080b3074e0af46d384db0a320f743bb82c5881a0ffc20182c50fb91dde278841f0a6a13dc132820103c202cc1d382bd0032369c1ee82370e46026426d85190eee12ac13183f30d421a9c34885c102ca150c09184bd00a2145c6dd80d9043a0a2c2288b0b059610ea3bbc7210e3617dc38947238032107c29984f109ee080429a826503c202cc1d382bd1b4e026426d88290e5e20fc40784010e46087411e870307ba1fac2fbc38b055e0c3c2fb47238032369c40780f308321c0c3f5830b07ba0e2c15785f799be164a15ec4f709e2080420f853504ca078404c853309b614642fb82bd0516087406c80f30e461e9c255876d0e062ea441f47238e2e1ffc255c8b904c622fa15ec41f09e2080429a8533057a12aa22fc45d08be20da38ac7490ece04d43cd42bd89ee107c29a8265057a11cc0c784f10402297429985f703c202cc1d38715161d16d62da871996ba120c23e8838858b200438d82c5101d1c56002804f1a5e0c6c034807e858b0e2c53142bd883e13c410085350a6613dc13281e101660e9c04c84db057a0b141de8b0f043a0a2c5ba851708aa063c1e4445589521c621e4c31b0fb61c4c3f5862b0ee90b16278841f0a6a13dc132820103c214cc2fb82bd058a11c405983a708aa0f2425e8cd30e2a08741458719064212ea1e4c201083e14d429983a70032145c39183c905161c6425484188e470064259c2a706a9115615384f1083e14d427b8265040214cc2fb82bd058a115425e84b3043a1c5606c80f30eb21f9c45686e48967107c2388005047a013c3ac87e70dca00f422f88cc88ab13c420f853509ee099410081e10a6602cc1d3801906aa0f2411c823d012d0f2610081cd0eed0b1620f87d8857b13c427b8201083e14d413281e1013214cc26d85190792115425e8cd3058a0af438b88b90e450af625e841f0bee11c400284b3043a0364079804f0e020af438a87a78e0e1cac5d486d6896712f420f8471000a0a2c11e8161009e1c0415e87151a5e215c382445587920aec153841f09e2080429a853309ee09942fb847103c202cc1d3809909b6006400285190a2e12cc1aa83bd161e34bc045808d043a013c1458225031e057c22a843b0632376c45289610582273416a88b0896713c427b8201083e14d413281e101660e9c28b8533065e12cc21d82cb051636243bbc21d01e6025a259c019095612cc20c44ab80322ae41e043c9854e107c27882010a6a14cc27b82650bee11c40f080b3074e136c00c80050a321ddc1e4850109560a3c52e8a5b0e3208940278a7109520af422a8b0f06260a7c38083550e3a298c40e4777854e13c4100841f0a6a14cc27b826503c202cc1d382c50a2e12ac52d871909522c3c52e83a700321cb61aa80968e33006468f8bfb031a0bf420c44ab895610ec0d28d1e858b13c4100841f0a6a13dc13285f703c202cc04c84db19a60b122fbc23b099205cc01c42c5897a0aec153841f0a6a146452085f711721c8c38c838b104a1d8c22f89a5058a26ba391c7ff0ff6098c5c786a10d4e1a442e08165023e1ba406c871f847a087238cc71507a60f64380808b103117de383872b0e421cbc38b845f07160ffc2fb43c989e213dc100841f0a6a09940f080b3074e145c25e82bb09b6001428c83c9051e058452e8a5b044a08ec520804f08aa1c0415e87150e0e1b5c3958969007a117c15f88ca8e2b0c4c45c8a630eda20fc22f85f6857b0aec15e838b12d21d8a380c3d907b61bfa22ac7170ffe1cfc3c8875b1172098c0f9819d16510f2627884f70402107c29a826503c202cc1d38019083212b40d38d1e82070544446404d8a8e33ac22684d3020609041e4804d035e115418c842302ee006420c83a7008e024a22ac04d19d6040c0d7854709a6081c1e48241051e1c04190826b089a1bdc2118ac300321152380c44d0a8e14d42b285670e02142c2578de28e0312e420b85148def09d4133853485c709a407a8130809b151c269804d19d6040c37b850b0a8e1134171846a8def10ec02642f7855e0bda379c26503c51bae13b80688c370ff4564404d8a8e186c67584d3041a081c28a844d08d6040c5b986ef009a024a30dc547089a11ac67581030482134c281861b035a040a349c6fb120a1b9436e86ed08fa10ac4e4414187960502344c11706ae24f405086bc899b1c0c36e862b0dd90f2667581030482151c269820705361a241e486eb099a0d5c349828701cd1bbe209841705cd1a4e103828f14b609ac34984f70a2a104c1e046eb889a14dc29a83c1082610541f0851508d6158c0d784b8899b040c34484cd04d2039a266c3c90a8e33ac26981030d120a6c14c824108a212f428c821d146a0a1c1358177006a133452382dd0126323c27b820c899b0a6c14c87150dee0e7c1bf80b101121334375881b10821b9c3fe46eb95361bcc39186ea8793151c67584d3040e040c14d82990482114425e851919fe142c3778467035e10d41478177079209ac1348a5b04ce) (q (ReplayFast.packedGroup 6 0x87411e86f4820b071c4fb87970bce31dc5068201064e12fc41140e1820a0384414826307fe22e40b5841f03ae1ebc0f280b303fe1bcc29a8139026e1e5a09cc1ff0de61f1c0f280991b3e022426886f510220f5c467413782d603841ff81d70f5e079405981ff03c60a1c141841f0de614d41f5877f020a20a413188b90a3204e40e3822d02f2208424a854708f6265a070c3ff020a22e40b5841f0a32075c28981e507d602cc0ff86f303c614d429c824f05060a1c3ef85d916fe133c2a381790e0603843b7872312bd038604c81390d5a1e343a982290bda03840dc85e51a5e057c39a81370af104e604c833d03861d5c35585ed01c204e439887239a5e057a09cc19910aa04e423f8ad8867b07041178197067a17c40c28d008e071db43d08d2f02be04d43a745d981660aec04c88b90032107c401870301121e9c11385ed01b2304c697808b006a135c2aa84510ffa011c391819702e217642dc812300a236da3fec78909ba1e122f6c11f0bda085a381c803000a03dc3fe80db0e06137437e48038faa13743e747fd926a0d6c49c47df96ea1f7a3f4cd0d0be11f7e0b5851303ca0fac1ff87e909ba1e2405981ff0de61f54197841f0a6a358c64481e3050e093c08285191b3e34bc3d3815f0116089c3a787df0e051fa60b5832f0a26079405981ff083e1bcc29a8d631912078c143824f07d60ffc08285190f9e1e145ba8d9f1a5e1e9c0af808b044e1d2c37e87df833234cc06d8d0c8a270ffc0b580b70d4a18ac10087e90746144c15d87f316ea1f7a3f9c35b06be23f23f4c32f0fbe0d6c1af82bb11f91f7e48083610576259a3e9c35f1bd11e9e3d084dd0f391c8e3b684dd0ed11a9626e84e10f7918ae41e84e30f6d185e06380b28c270aa417244fb8032001434d80688957080c63b44358642124a207c2951a7e106a1ffc16b12f50cf60e081c3165104160b5872f020a1c840f2870d09c60b4e0ea890a820b041438e872f0e420ffc0b5841f0a3202641f580b701661c240e781ff074a098437985350a7232241d5872909ba0e3464e86a30cfa18dc1b283290c5a17a40dc81f5038e13ea082c72f0e4205ac20f8335065e0b4c08285390e4a0c9419e81e515e61bca19ec721016e1c3427181d5124d0b4e397872102d6107c28c85350e560b4c10086f3016e1c3412e84e3168e1a8435186910b4a0cf425e84c518ee1c2a19ec6f30e1a1cac1c48335067a13640b286d7011236a435942d38e560cd439084d30e5212fc26e82d3067a22dc05b433d83ca24c417bc1d50e190b4e05986b303ca24f449841058e420e2439783ff02d6001428c852f0e22095c17b872909ba327435086a30d4e2894317867d0b4a130c385810501661acc0f2893d03f202f2082c2450032081404481cd0dae12f42a3822b07ae191c082833d061600d4169829d05de1c5a17bc72f0e4205ac10084cf0e160bdc271870d03ca078c0598283050e2dfc2a381790e0e030c100815f026a1c1217bc4cf0e160014297871105ee06dc38642f78a321cbc39083ff000a14bc38882570aba1a942c284cf0e1608040b581e503c602641f580b305060a1c3848b7f074e151c28281790e360bdc6ec870487e7022c05942bd899e2ac20b5c16b09e20af418d83c9899e377a162c29f020505ae27882bd099e080427b84db0032107c28c816b0a7208fc132821d03c2036404c80b3074e10646a982c51bb622e4255878904be047c2dc83c90e9e0fcc1168dd887e707cc3c4825f03861f4a1e4c265051e065466e876d045e1e9a162c26503c2026414787250e420fd4391871b0e5e1c2413084830aba1a942c281b5079227a4393416b89e20af426784f709b6001428c852f058a093c14381df04da01a40b587110e421cbc38d870b0e120ffc2ae84830d4a161417b87050332215217bc20102c2109421a8b390e4d05ae20f8499040222e40b5815f02c2005421284350b6a0bdc1f986a30d4a184c2c2840f0ef61f6c4038315185d103e266877f0eea0e2c18782cc85ef22e4414880f0f121fac41c805905ed05ae45c841f0932133c20788290faa203c3d0874f0f12089c0f9819900b234cc57185b90c2e32f409180d901b6027438186d5183e022c00a881d19b21fac0b587fe881f0fcc34e840f099a18aa3d3c1c10be118ae3b787330fd206840ce8783045a1d42266c0590906239a207c7c30f261d043bd81991a650b1615e852f09e2133c10084f709b614640f08099058a103c45c87a70fbe098c1f986a70d3a170409180511b7606442668ddb04960a3c0ca87e90c561f0c69987408fd31dcc69987328fbf136c3ea87a10e061d3c12a8227049607cc3e9822d1a5637623e9c80f17f620e445e85b90246014402c81910f111e9e20782bd09e2080427b80050a321e9c407870304960a3c69481a517f616d43c480690f77016447347a7917213dc10081e10132136c13183f30d4e1704091805114be1334125877783620a3a207c4f1057a133c10084db000a146438887210e5e1b5c385825707fe092c2ae828f0d3a103c391c1b10e09103e0ca82571a650b1627b84f10402078404c82bd0a5e136c28c82c4881b103c5fa42c5858a20a439787d5101e1fac200825501b60abc1c5811f06ce18dc2de42c5858a1ddc20687bf0e461c4a3bbc7210f8e1c8e06d84aa881b00141c5840d0e22) (ReplayFast.packedGroup 6 0x4dc13a820b176625ea13dc73701421c12118c0ff06c60ffc0708231026e09d41058bb3091610dc039892b0a26058c170423181c21a2407f8363121603fc07085650ac613d40f081fd03fe10f401085130e662e34483420b8ae2063c61a84f4826f001418d806881ff0d8c1ff830b020a038420f8519013202dc059827103fe078c2b184eb01fe0ccc105853704f604dc1188725105e1e64200838d174e07d42608683155a191c37c83d501162052118c30b079e10341f983cf07ea10442fc8c630b6e19f41188ba70f2a022c36f8237020108c61e788170f3a08c404581010df91036394870b071a08c45d384c10cf5082e13885190a560c6c10543d987a20f34374420b863e2c0c190830b000a01a429f80fd07e6103410583d90e2e1c4c38d83cd0bed0f661ec87c30fda039412a83cd16e10f661ec87730ef2039431d440d800a01a441787290f0a0f6440443f3871a0e2c3f243d984be016454c88d9075a23c2105c725100a1f84416820b0f010aae34986d884f7105c185841f0a6e20c441d813707ea0e3426a827b062e0c7458182aa84f700643fd83cd18c612cc40c40ff81c202dc13880b303fe078c275836307fe041400c80050a3214a429883f3081a0c7c13d80ff01ee0f02155c72b10761f9c40588370f0e082e213820a84f7162405b80b303fe0c2c13d872b10321bfc41d87fb08020f4c1a985f90f3e19f4261427b8b1202dc05981ff07b209ec200853f0e521b5c38b831906a61c9c389870b08b2109c155427b816e02cc0ff80990616006413d80d9078109ee2698005083e09ec1a98a3d01ee11c402786950db516261c68389102d14fe20083fd0e3509ee1ec84110bf2191c2c4867d0d3209ec3948ba70e1509ee08f827b04aa180c2a043d987aa0f643f7440d803200141e0808b01ed0fce07085310a5202dc13880b303fe078c275809906c60ffc08283231756103429f83f30dae1bfc20086fd06ca18cc33c8ba7011a1b7a29fc38d01161bf2206c099061614fc11585ad0802036c12a811f0b7a18dc20683648b5b0c2c394872b071a0f7460c83fd06361c6a29fc70f0f9e1f44200838d07ba30621b1c0e109b60d8c05b85ad01650d8e26d83ff0576041407081e50a7e0c8c59d8333065e14c41b1849d06c2022c0ec870d0f461b8406d893486c7136c0eb81e50f460d8c18d87aa86c71c3412a836311a2016435543638e1a100402881230f4a16f41c582af0c6e0d8a29fc4db03ca0aec082853f0d5b1fcc48046ab8ee21a2613a8649834e063229fc2bb0d1204121ffc10501c20ffc05b853f0576223c6b185b10c921a2667d8de88c93358c0eb87a5074a0aa41d386491236244c16080d110d919263d6835b064a243c3d983390a52134c48f45b1874e13d415d85b1121517ce160873a8b6325b46b1835d130914fe15d85f30a7e0ffc2d88105093a02dc21745f387fe1af42f987b703f204141c7870d08021e9429f843d086e06cc0a580e10b62109424e86490f562d4424487710ae20c1c12f828500a2057c0918015184e16f2324c1f9055e0c3c55b81c716f60034324466583ae249a2f9c53f0032106410085ed874617662858c808b63006466a84f48a7f04141ff80190a7e08042d884190a06342464045b18402127405b8d670a2a0aec1d182a919e2058c28987370d6a1cec43881d7109a0b0448b453f820a0ffc24e80b709ea14fc2d881630e6e1d2c270890a8b630ffc27a8105093a02dc48583ff020a127405b80e1057600840d88161040616c22ddc333189a2c3a2d8c00503ae1c3435e87b70f4a1e2c0e38ab7084e1ed45ed848b09121dc403487ab00b2234a29fc3ff020a127405b814b0042144e0a88994893b1a2449e86b287ff041407083ff051a07a410081fd03fe02cc0f284db0ac610f425c849d0042375224ec7050d6a027435a874b05c2306a1ffc0e104e200640f08617083104160708105016e09c405981ff03c613ac1ff8d2102c637543a243ff9a5e04120b5c07d031d0416070816b07fe15940f087af03aa0ffc0b580e10aca078427a87af020a1f1c3908519036e1e5c26788250a26036c37a81d10939144e1ff816b01c215940f084f5020a1f1c3d781b70f2e133c4128721000a146447c81d101ee127612181cd051e023c25e819510220f542f943ff83ca1ebc1ff842f83ae242a1ffc1e502710d4e121866503990cf60eb88fa82d71c8408287c704aa0384142828d051207a4100882302d61b2c19e879703f6080c49e874506a60ffc11582290dea1d8c023817686a706640d0877f06a620821ffc39b17e50cf60b586cb0402208c14682850e4204143e3825501c2089c19e81e503fa136c2b18745031e1dfc0cc8a6b085a1f7219ec1050f8e06dc3d7416b820a1f1c0ff82050f5e06dc3cb4137800a08e40448d6a820b0414070826b0a62207c2958825079e146409b816b104607543d78c3503c207f452d81e903fe1d143cb86cb04620e6c2d8416b8402078409c4137820a03842958825026e04e60ea87ae826f079461a84eb14b6208c2608796820b1c84070826b0a62207c09b83fb0a5620941e783330422001428c890111f203e409c84bd020904e641286af121204e43d781e509d62a2209cc909039e096c0eb811f1216328c2dd84f50a021a4427c89030a7e054c24e8bfd0c8210ba09bc0d901ba))) (q (q (ReplayFast.packedGroup 6 0x4d435d46e9820e355236fc1ff03fa0084275869588720c6c3ed88090e8216b600b869482ef07fc0fe84eb03f6136c15d84170616006420f82f1063e01bc15381770e2a025423783550cf612f444886330b5a1a4e00b8aa90fca1a3e2148b848c671b2c36186330d6d0fa607f80dd0a82092c1b18277187a366c14781ad07d118de40486c7100e1d040fb842918350fa607f810701fe03742a0824b04ee0d8c61e8d9b028234d407680ef1676036427583210ac6136c20b8019083e146431b846f180a0b6c1f4463785760c2400c8555097a1a4c31b868f0d2f054c170469396e60ba2347c637084a058c00a85ad0d961b4436386cd0d1e1b122d6cce1104620242d687f88c6f026431b87f9156e1b1231bc6370d961b4436386cd0d1f0e344614637956e208c40485ad905e0e3c46143f38f9e2adc35f424d800a14a429580fa846f1d2422e873081ff0d8c0a083210ac6037413b80ff0a5208dc126806f17a634d4580424d86c6050427580ff0a5203742b18321046e0c7c20f846b0a620a9c13b817b049a16b459d8b971a7908de20f831f08d635fc15d82a717c6073c0df8b7c81ff0c841b1814109d60c7c153831b01ba09dc15d8005083e146419983f308d614dc01c804f0d5e1aac11b85ad14b6362411c84bd043a036407f45ad882e006426a872c87e70ccc1b18141063e0a9c06e8277082e0064002852b01f635045e98b971b3601d4147854b07d30d54640414186c6105c27a83f30a52133c1998141063e0a9c1f4809682830fcc1b184f50402037413b824b051e06b41b1832107e614ac27a84cf0a5216b44a280dd187a09dc05a820104960a3c0d88140858b1ed43e681b70f350506100827704960a3c26784170616107c18f807b00fa10ec23786e90116145c16284bd02821d843ca45ad86c613d41f9824b0402037413b8075051d0b1652687f10fba0b1440845458206054443f43f381ba09dc20f83f30a82356c2a2871f0a6d151600c8421011629622a0c41f01de18da22fc9c70582226a1f9c36309ea0804190856309b6037413b82bb082e146436f814b0a8a0c7c1f980b902f600d418d806f08761a4c61e8517013212f437c88250ff6202c2d687e687e70c6c1f9445988be1162250c15110c10fce28c80dd06c613d410083210dbe0c7c15d8545000a013c35586af082e052c21d8517097a1be41ee84bd046e150434b85850d1e187c0a5827701fe03645e9805100ea017c14781cb0e2a12843b1875f0eb20fcc3a844a1807a116c25087d68df30f7411b8cb88a8b107c2a246ab82f61aac40546e985760c6c36b867b187a02d400f8d9c8dbf0c6c36f46e59b1228c236fc36309ea080419084db01ba107c18f846b0dae30f405a809905961d1439f87410e7616b61fe85ac859706c416546d7857601d4039806f02be05ec33d46af8db624144b446ab904a1dac31987e68d33107c3ac87d90dca2ea43f34695885a221233dc7450e621d04319873a8cc706a40c7463b8e822cc439d463781da14da22cc76708b21daa2fcc3210bf118ce15789688c2b1a0427f46038852288a2fcc41f063614fc2dbc05f092d16a600289c10a5203ea254c4a9082e2c422c4c6e101fe1ee21ffc79f0f221d4c5d486de86c70c8406e836307fe33ca29fc41f06361366324849687ff107c1ff831b092d0ffe06e82770c910d8e06e8cf300be0aaa16ec42b0fc9037e06f83cd15f90aae17e827b883e08c6190849682d7037459d827703c60a2c0b0813902cb25ec67d836103ae270c0a98736820b12a421b40ff82ca0f7455940dd820a0ffc20b836301fe08c410080dd03ca1454485849d183e0c8400f843a81c306940af807303190376118820101fe0ffc15d810501c215942b184eb04f60c8406e816b05560b360d2818e855704dc184416b960605ac38d877b100e066c3d5877b04b206c43ed815f051e0e2c00a801f044a1b1c63981ef17e105ae5818137061623540d8815f02c20a3c00a801f084a08940b580590ee21dd435c838b059a16a4639416b8e1a1c2439386b304b2066c23e81ef1445037607f823107fe041415d80e10ac613ac13d856506421624010816b04020d8c20b841f063e0c6c03e8079087614fc14785170a96072c25e846b09b205ec045824d055614c42db82dd0bf203741578a8481bb107c3f087e70fb21d6406e88ac8bf3054c48e45b78e761d0439f85ad8e0217da2c4c31f063610ec153851308231cec4248740870308041c0427b81c208c427585630aca03fc1ff8105093a307c0b5801f04f50fce23e8b3084f70054185827b06420b7405087710f6a1e9418d838b08561eac166866316710b76208870c846303fc08280e104620b742b284f503c207f40ff843d00420fcc04e8dd50e090fce010843d1baa1ad216ec3f3046203fc1b183ff082e041407081e5093a0b74259c209003e035a206c2af0c290b760f2827b081a0b7417b441182861c2216ec43d01421edc1c682dd0d56104411284b30ae20a1c5ed87b508522632259c56700fa0a3a208c19904be07dc57186851b1e0c843da42dd850a0a34144820514ae15c43c582dd0ee110360f2827b082e035c142828d0512081452b857105ee02843b887b70f160b7612f82dd026a1d5216ec30b083e05dc0bc845105ba129423587b50a5618f411387a287e703fc1b183ff01c2) (ReplayFast.packedGroup 6 0x37c09480d3024a078427a841f0ae20b7c2db44d183aa22aa16fc4d101ba037c09480d3024a078427a857106c60a3c120822515720b7c2a080d917ce161c2c487af0dea20943e3877f0ec607c41ee8251032e2e1a2c4cb3b056e037406f81250252034c0f084f50ae20d8c268828f0482161c16f82250a82036407f85190bde05ac25181d500321b843dc87550b122ea425f87a90f5a0d3c17245ef89ea0adc356890a8b0f13d43db854383ae0b4a268c0df01ba04a4069812503c213d42b882df0a8203fc00c841909a20e9404b44d181be037409480d3024a078427a857105be17ba1b1c41f03122c9a16fc019083e0934125828f0aaa062416f40df81fe006420c80dd01be30f4063851901fe034c06f80dd187a026413b80b503c6136c2b184eb06c6161c26885428c370d2c1d44543803210641c38005083e36240e68a3d097212dc1128ccb048632041a7842508a211c43778ae5002a150c36586c70d621b0c30d86d28a8702ec36f85a310761bf434883dd0a85161e1b180df01a6037413b8c3d016a078c27580ff0032107c2c38d89039a28f4121824519020d3c23682e5086e0d0467880868b0f037406f8c3d016a034c13b81e309d603fc268c01908320ea400c8b1886c7037c06980dd04ee30f405a81e309d603fc00c84191a36037406f8c3d016a034c13b81e309d603fc00c841907522c04048834f05ce1504084828f0aaa34b420f81ad08dd037e07f80190832037437c80df09e20e9c15ec3a30125037e06f80dd0df203fc00c841901a6107c68e80f502663054127828304e614d415e809306c613440e643638e5a037215ec387074a16c43ee88110dea20a4400877f07ae0c3c201848314c903d606380b481bf037437c80ff00321064069841f09b6037c07a85351a3a006420c82bd04150b7626d83a70c56082a06fc4db000a03ec6cc86f3016a0e9c10540d381be03fc00c80d30831037e07f80190832313410080ff003203741448363167a10641428d5b03fa0b740fd85a9025e366c04c813100a20e1c20f80911a7a0f0429c85370ae2161c23981e9051a1e3c06f86b50e8a02f42d0861f0ea618ea06fc28d0ea6011c66c8a9101be005c09a86b681bf107c3ee87d90fc20ff418680de8f1f080421e802103d2227c43c88971ba61ad43a2873b05c21d1c05e8489075a29e460787408b0f080421e80210f3a1aec39a85ad0f1d0d8e1b180ff01ba0a342c3812518190d8e2c38021051a03fc1b181fb1602021a2f7c541012116a62a384d486c703741b1820109ea161c10780ff003210641d4838705ba114428c834f011e16a466d843d00420aec2f787910d6a1d1439d874112a621223c8c1d50a2517be3d287af0dc21eac30d87b886c7161c16e828501ba04cc030820109e2079402f8201087a00841468ac317b60d8c2da88568b0f0374101872d01ba0a1410081fd09ea15c405a8c3d00a211cc10182dd03d20a2468b816300d6018402f8d4f0b0e1b2c36186b70d761b1c35e86b9166208bc12c81970bdd161e144820101ba0a140fe84f50ae20b7468b80b5187a058c0358d4f00be018407f801908320e1c57082031676161c3c887a50f560abc4bd87f312cd1e4606e82850ae230f457080ff003210640eb809f0a1e24844d48c8c8b0f005410181fd03d21ebc3cb87630efe08bc12c81970b0d1d5e3d987a911861eaa16ec2dd051203fc06e8019083e1d5c2aa8541167a106429b876b989a0f023b0c20103d21ad43a087310e961d241708311033e0e6c30a828d050a11cc23e818f0e651d5e07f80190a1e106222dc6cf0d6e116c369475380c2303236bc20103d21d2c39a86d90e9a0b845c88a828cf708dc39f434983f6024216eca3b05120a340bc80ff0032001420c80930042021c027834905c903fe19080ff01ba0b7410086d7099e19ec21d82cb0362057c03981a30e5b1be404846338c661b1a33dc6d701fe037416e84dd07d20c6c2da82010576105c28a851709ee039c2a5826f03c202a41478cf1035a01ec0d888570cf51b5e07f80dd05ba13741f4831b0b6a0c7c100841f0a6a14cc23582e30dae01cc391c14b0e4310ec42b40e7883e1c0468a841f08d214d4299826901ea039a0d5c41f177606ac29a8249051d1c7e1418cbe8e07006420f86f9022a152c11e85348e03107c67e46ff899e024237cc41f01de03b429c46e98496024226ec41f09b90b7607f841f05ba137618d849285bb037407f84dd05b91a963f587e308f61dd2315c26f1689082e105862b1045137618d83e90b6a1374349c2090595137621b84dd0282262a26ec43709e2137216ec0ff09e2037420f831b086e124c16e802107d216d442b84dd8e9e1d2c3a282e109ba279a1f4c27316050d8e05a843709e21d2c35a82e10416254c49542dd9a8e06c40b180b502c201cc63642cd886e058a105c6a51052137c3d7417784e60b320a0c14105ba20d20a0c429085a1f8a07fc0dd04ee0d8c26d8321028213ac07f81771a822f4c5cb8d9b07d21a4c10546df83f2306a349c2f100420aec1858019083e0c7c037807500be04546aa824308de1c5436b863303421a4c44043e983622a2a105c20b00421a52105c31b0d8d05de07f8363028213ac190856301ba09dc28c80d9167603bc2a0824b07d204940f0820b186a07f40fd81ff02ee1ba436f86b50d6e)) (q (ReplayFast.packedGroup 6 0x6420f854b02aa14d4299823913a60f02170c43709e605060b188570e9e1cdc3a582e109be2632047c41f00c202e400c8419063e017c15580d300e601bc03a832101ba09dc07f8cf3086e058c04780ab06f204941e081410122295429b8245051e353c23783ff8aaa12f43b0833b10ae2a445408aa91181050600c8419063e0a9c08a8243012a092c26a8354811f02e400c8419064209dc07f843702c603741bf8d4116920ef42c3808f0512353c06c8321086e058c18f82a7017214641268699007a31ec1ff84d508b60504208810288b71d2c1cb86d6807b0c8418f841f08de10dc0b182a70942116c22f86d90e7e00f4398445f886e050422f810288b70c8421b8163063e116c5c8845918561a5442b847d0fed128621b81630942116c5c8801710bd128621b816309420b844654587800a0a3c55c816501f5157630c82d88a932e242a4454d89d20e0a2a4c41f1a82329c29a44fd99563482268c277073e03fc27483f106f90fce1f98ab70d7a06dc35d444b8d6a35d43a5443984d20d3a206c201073e35c428b43dd838e31d21e5c0b90032107c2a3804d148211b41ce8cec86cb07540eb8aa086931edc21687a4867705044424173840202e400c841f0e0205cc57b8ab504d2049c1bc8ca8864b1d7c3b384790ed90b763b4873110b61d9a07fc4e90ae1023e045808f041d03d6139818e81bb02e460880af03ca13bc37c826f03c207fc1a440d385f60ae205cc01901ba03fc069841901720e9c1d182dd01bf09bc0d581e2817303d405c80ff0032106406980dd1766347416e80c701a2350406f42dd85ba02e406e8019083e02d46a08ca719510bd620f8d4118d204ba16ec0ff0b750af6626841881eb03fc00c8419189a0aec06e80d301fe006420c82bd01ea02e416e827717a60bac27a8b9705ea0c941a5833b0172037416e827701a603fc00c8419057a03d417584f5172e0d3c20f8353878214da1a7c21d047a08e4048433b86763114048433b8032092c147806d02290c9606e82770172034c07f801908320af407a82eb09ea2e5c26d8099070e320425e84d30a5235cc41788170796208c1fa832506750bd606e80b901a603fc00c8419057a03d417584f509b6026417a433b86ca0cec317863485eb09dc5cb86d10d962f4c00c8419070e0ea4361834f06960bd41a38cf102b610346938437051e07d43638ccb0d760ff41a986d30bee0f7435842f58d861b44010843d0d6a10b408184110d76073463b8a3d1b120894122818f09720bd2208c89f038e0b044e5440d8d8600546788061084a1b1c187840c868f057c0b181b3086d0bd636886b90d861ad436786bf08b60c54129863c85d709dc1d384eb1ab50b7606e80d301fe006420c82bd01ea13dc27880a9074606aa07acd1d01e90af606e80b91a82107c653853901fe00643b5841884671eac3b884830f7905ae15d830081bf082c16f40b981fe006420c816b018e037c06e816b024a03fc05c82bb060e049c00c841901a602d40f182bd176505ae11980df017203fc00c841901a60374048809306960734141816a8467037c05c80ff0032106406980dd074e0e941198d1d075e0b7c66d82dc85bf0e9c17a843d0b621ebc28687448467034c2ca84f081bf02e407f801901ba1be413b80df0c6205ae030813281bf037437c80ed01de02e415d806101bd039e267809481bf034c07f80dd060e30f464f8d1d016902e607f80190832034c06e80df025202e41d383a301ce05ac14783630ae206ae2818c8082d703fc00c841901720e8c1d380dd01260596125854081cf03fc00c841901720e8c1d380dd0df2024a05cc0dd01be04a4069812503c2036407f8019083214640b280b901ce1be40aa828f00da2e242a3854909a1055620f854b1bb9039e05c8165097a037406f812901a604940f084f5056e03fc00c8419070e14642b88363051e2bac112854b01de135426983a501ce05840af8425089601ac31986af0d560f742c381f91839039e07f816501ba037c09480d3024a078427a857106c60a3c2a584d3068e006420c83a5056e008421e816b0a2610443a240b982ca037406f812901a604940f084f5017215c41b1828f0492090426a40b982ca037406f812901a604940f084f5056e2cec20f820b03560bac249843901ce02e40bd85b500d6273c49789e313ce0554453416581ba037c09480d3024a078427a82b71676107c16f820b02ca28f411982eb092602e42da89cf113224ba175c41f045a06bc55c8534846713d410587af0f2e07544d4416581ba037c09480d3024a078416f820b0df203fc00c8419070e14640b288230f5e1bd441488010ec607c412e84030466157435186a90cfa2b8c27e8195033e109417584b51041059616f80dd01be04a4069841f02ca0bac2a681b508dd153606f80dd05be1be4069812902ca0bac0368d8901fe006420c8dab01210bae20f8ab9051e153429a416581ba0b7c37c80df0252034c09281e109ea0adc59d80d901fe006420c851909a20bac036806b02be10f40b285ee89a313d41058387000a013c2c484d100be16dc3b486fd007a1fe22dbc005009e13441c381f10b6e1d7c36d87510eb61db4201825909060c341ed8a648b6f0adc4b48905046600f43f687790ffe100c12c8483032e2ca22c4c7ab0f7a1b843aa87a908060c3452442df81ba) (ReplayFast.packedGroup 6 0xffe002806907ed0f0605c8019063e10641ce83a1035e0f0416c821c878308e45d0435386a602e400c831f083206bc1ce83a11b010ebe3b7879300b21c2a1a9c005007201a402580b906a60ebc29783c087ef013c69643c1883e00642aa846f0a7608741428c77050e00141538069042236dc1908bdb1abe0cc404a82cb018610f427c83c1125a25644d980a313c10f064fb81c7098e17821d7c005007201a420f8353043a0a1463b826b050e02e400c85331716025c08a8095074210641908079081a05021a9c04b000a0a0c1458289047e08e411e804f1a5a01fc04b841f01722e2c299834f156a007c21e869713ad08b638687ab00b21dc203dc019152501c61cf8418809701ec0258079008e02e400c8419073a0eba025c04b18c201c403d806f008e02e400c834080e308b40c8404b80f6012c15381ad007202e41ab841f07822b44042807106a610ec18d82b9092e0fcc2a2873287e7061442b83ed8e82016438243c180f6011c01c80b9003204dc1a0c41905c70e746ab407180960a9c0d68167083e2b44042831b0572125c171834106a61ccc21d815300e10d4e0b18a6d040210da1a0c2b910c60d0446e82c111b50d063f1847d0fb50b8e43388ed11de05445ac8add0d3d0b661428c80845b107c61886f70ace08b424942c58b6a239a126cb8f0ab61ca426f870c82e7107c29984090a69059661680b880f701ec05c81650b2e31640b94165947e0592124c36f083106be57d82e682cb05941238d4e82cb05940b9c07b003233da0b2c0b9073a025a073ccf10512353a03dc03d045a06bc26482d11aaa090420f85370072001407b807b0171037620c8d5f011f0e84640403d82f6107c01e407b9716025a038c15110c900e605c8019083e01c403d8d2d02aa0c7c01c817b007b12842354039811e006405c807100f6055418f82b9082e34b401c851901ce03641de80ef06fe0df4055812717f6192406e824d09a21a6421b803c81bb01c405c8039011e01ec073801902aa105c15c83bd06fe0df405580ef01ba2e2437f84f281cf00640968b8b01562d3a03dc08f00e200e417180dd01720064002841f02ca106418f832100f201ec02780ef025a2d2c5e98b8b015614d4073814080f7023c00c816508320c7c03c832100e2037403d812d169604c45e9871f02e6050203dc047011e02e400c816508320ae403d803901ba0ef41bf837d024e0b14294824909e6080414742c581720594047801908320ae401c83bd06fe02ac190831f083e11ac1a0809082cb00e405c839d07420594134c0ef0125059605c807100720064096836d0781023e6938019017201c418d815515f6106401c8005083e03bc1828daf06e2336c2a48c65092a08b41f6804e807302e400c8039063610641ce83a10126006405c807100720c6c20c808f0df2336c1b88dae82ab10641d083528073023c06c807101720064002841f0a3205942a08b890a6e366413b80ab0c92055420c831f064217e415c846b01fe00e421b804f0d3200f601e8021147633c20aac071011e059405c80050a823664055815482cb023c05c801904d209340b2831f0092357c1548d5082cb01c4134852b011e059432a8d2c82cb023c134824d02ca01c461e809904ee192405c8acd0a56107c06e8019092e33cc07f84db06e6106421b83f7094211bc2aa84bd058a01f40d885110c6e0b6422542c5897a01c405c8acd011e03742c3807f0392005416283ff19c20fcc21386c287ff1edc3e781b70f390fde05c826904ee01c4324841f092e03fc00c8c3d19e60dcc20c8437011e09340b28acd01ba01ec03c80470b0e36dc0b183fe85b30cec554885684d3107c047807101ba006429c82690c920b6420c832107ee01ec03c8ab9040205021fbc07104d21924190831f083e02e4566823f0df2037400c84a108de15541fb8ab900fe28ec01043f7864201f40a084cf12910d4e0418d4301010b6604786f900e202e420f853904d22b340aac39d0125023e038841f02622f4c134853880e302e406e806100be023c0aa807100d601b41a9852b0a5200d413b83a1073e0e741c380190126025408786550092011c27e828f1a82058c0f481c901320dcc58a845107ee144405e82d90b461f9440b855d0ff10b6605e85a30b4e186421c8017085a0b646c887a888731e943df875910b20944114828085b30b6400b842d1b221eb21fbc74b0e761d0435a873f0e8e214c18983f715750d4e05c808f02aa09dc2af83a1073a006420f80930a8210e41a940718172023c1ce839f00e2134c1d084b70512320225bc0b9011e0e7403883a1012600642a08114894309246a74071894202e4047841715f6006403081550a52354413b855f07420e7c1ce838701ba146425b8245169e320414780d9024a12f40d880711a6e10f426d875703aa144c22544b7817230b404744a18172023c20b83a1073a116e1468411810e0b865e0802082ab02e404783a1073e0e740aa802105c210dc6cb42e182aa01c405c808f07420084030841f00be126420b839d097212dc0ae804d19010556030841f00be126405c808f082e0e841cf839d01ba05040da84b909fa02520a0c4f3083e126421b85b50281023e02f806101ba02e400c841f08320c8403a806f00e60aac04785b505c20804206870302aa0a3c134812b0a6a307c37f41558172))))) (q (q (q (ReplayFast.packedGroup 6 0xfc410780dd003210645608b9d18ae0df4144828303ce0264112804b007208f404b832d06420c7c34b830b08e60c6c29f805105ba04d609a81ed03ee1eda16ec7370e761c143a587470e820e5c12d83d9185104d638a88911446074c3aa81350f150b6e19080730a7d083e05c811d07420064107828f083201b42b3841f059a099c16cc49506321262107c0dd023a031410742cd80da012c00c841f0a6a15542528493062e11ba107c06d01720e841f881e70402315c1c1411d81ba00e405c80b1023a32041ce81e780da02e400c83f108320e0c5608563178505ce1258172823b080410740dd80da02e400c841f023a0a142b3826d04ca14d424a84990632037208ec0b903ce34ec08e809483cf00845778590823b02e41ce8019153a02441668355065a0b640f181e50512026420c8321063e012c05c81e706360c2c03684730072006420f846f0d2e1c542aa853f0a6e014410e80d9023a1cc41dc8974823b224424f86610b720b6c3c9870b080a047216dc135038e0b7435b42d980da012c05c8019083e13bc6358c9f0832092c2aa821d094a041c24989b708dd0b3605c806d043200641a182a7059a13bc0b9824b0aaa0b6c57d42cd86fa02e210cc3f106de0dc40f241658f26120c3b7406d8032086403680ff02ca106210cc2190512012c00c841f059a06542aa42cd84320a1405c806d03fe2f741664219817201b45ee80ff0096006416c8287051630d40f180ad06e610642168555043110b620f819485b301b402580b90032107c16c828f04ca14d429c855501ba10e421682b9062e0c642374439882e03fc05c8019065a0ef46408097022a01e454e442d882e37340ef837c869f101c09142d980da03fc05c828303c202b4374806d050602e40f080ad059b03fc10cc173012103fe05c841f1b1207ec6cf8a5b039a13bc122853480db02e400c80ff063610641ce83a100da02546408d8904063032036c0b901fe0064025800504320b3418d84190742013c0368243174101b61668019017203fc025800504320c6c20c83a100d601b41a9803901620e7c02782a7083e0b64147842d09fa080c0838c03069e11bc34b8511166615c426d836f06d6112c28984390e26026c3d2444b8e6e1c143a5809b0dbd10e600b8c8b10de2252216c0ff0172006418d840885b3006405c80ff063610641d0839d05b10d4e0318190859b03fc166835313b5063e0d2815f050a063a1a9c2cd003202e407f831b08320e741d081b106a6033a166c0b901fe0064166840d80420f3e18d8a92859b006405c80ff059a0f3a1fbc41906de0c021e7c31b075f1064047c39d011d0b3607f828d1799086605c80ff00320c5c20c839d0742086422d8c80858b00840434219809202e407f8019062e0d0207fc04b0172006420f80ff16060a0c142826704ea1bdc29c8555032a10645da808e832b0c846da40ff800a00e403488df007208b407f800500d2065410881b701ee0ebc6c48243160a07340838203004201fa0cac039045a03fc002806900960b14384877b0ee6096c10c83f7032a0f3c16681e903d631dc1d743cf8ea208bc1e784ab075d06560258751032a06740cf8ab90e661e0c568815d17b50fde3bd82f3057225921e7c751000a01a400c841f046a08bc3c383af162a362458280211b6d0b3601c8709080a02e428c8b290f12333c295853109d21e1c3c087850eea0f3c18783970bf50b1601c822d01fe012c0c28259058a0b34383819707ee050c38243f7809600e4383851903622ae40f482010412080c39486b3075e0e6c11785f10bea1a7433e824d0e5e333c29584db174e1caa166c185007208b407f800500d201641fb8807085a2ae4100840d059a0804404801f02ba1f6c05886c7084e026c494442d836210360a1874087ef0c8456881b509722ae4100815d08790b16162870e81ff001401c80690172006407f832115a206d420c84b9073a0e7c1d0843d06a7057464042c580b21f0a07fc353000a00e4034804b01fe0b1421688e707ee10343bd87ab036e1e4c0a182030e8110b61a980ff058a001401c80690096239c1fb840d0e361eac0db88d70f26036c0e682430dd910362068727106a1d9c3da8783080a096c0f88229032e0a042e081d50245103623e87510e121e143b88229033e101412d81f1036e0a0457f876f0b821ae4090808901b61b721fbc7cd0ee611f43e142c5800a00e403480b904022ad416240ff86a600e405c80ff07ee08041cf8ab50a2e09e43bb843a87ef03fc00c80b90072012c20f843707ee06c40b18161003e080c206855508de3364048440d807202e4025835301fe0fdc0d8843702c2080c0b1801f083e14dc20680791a7910365da809487ef10dc15c800500d2006420f869707ee0ebc5828d89016200846068dcd1b6e0fcc1a18b150eea1ccc615845e81ff02e41a9803905720014034804b083e0a0c1458289081a0914121846d0a6e14d407f843702c21a5c216831f1bc20e84606442d800a013c4c581850ea21dec1798968881b0a2405c83530072012c20f83af081a2ad429a85391716348a206c289051610dc0b0869707ef257c1e0c18513150d4e002803900d2012c05c835307820fdc2da826b01fe08741458289047210dc0b0869711c60ebc0c2895e87ef001403483f7003208f410e828518ee0c84204cc2d0831) (q (ReplayFast.packedGroup 6 0x22140cb80b90742215c0f6801701b907b60f287910d79079e0d3808f01720dbc1b881e5074200841cf806d070e12f4239851103ce1a5c39d874b0e9207e418a861483cf079421e833b0f2225520d3c08f0172012c1cf843d00da0f2c20b81a6834b221443883490e6d04d605c808f073e10f4036804b0796105c09a81a5034f06d425d41a58172023c1cf806d073a135c26983a10072107c24a8d1f0ace14a41988385016207ec0f14135811e105c18080d281bb02e4047839f00720e84036839d09a60e1c25e87130fc61f94361825f08f607e427f87eb0d0a14ac57182290f7d034e05c808f073e0e8401c841f01a6014406e8135087a008456881a5092e0fca0d2c43d0f0a1ae43ba85ad0e6504d606e80b90096023c03683cb073e0e7426b84d30a96105c20f8203036205841478437146e341206ec0b9011e105c036839f073a135c0698051037e2bec1d08181034e30340a581450b9e27e46bd895a81a702e401c804b011e01b41e5839f073a135c269854b082e0e8420f80d3086e10f465581b31a0a0a3c2b384990316237a069c1bf189200140b180d300d206045e28697143e2212069c16315a21a5c47140bd8d2e2212047c0190d36034c16e808f017a01b40258039003210641e5831f000a03740348b0300e601bc21d8275026a1cc41928856826b04d440387ed08ba25d209ac43b054e04d439f87f70ffe11e442b4135887625d411b88b305aa040a06ec191026a1d42069c0bd0172006420f80dd05ba2fec249841901a610ec1be81a503da085c29481e6842f01b405c841f15b614da0f6c201175d079e55e806c834b01b42988abc81bb006420c841f0642124c24b85670c91023e00280390302141403488df0302006404780dc833b0c6c13d40ff90fe21f206ec0bd0072006420c831b030a0fb419081530876262a05ec01908320c6c0ce803901ba060400c8419026e01b402583cb017a0ae40d281e701fe117446f8059063e1c5a0f3c039009601b405e80dd003210641e5819d034a079c0c2831f0fda11744c841e78072012c03680bd01ba006420c83cb033a06940c08137063e1fb422e88e4834b060409b87070ebe016423e88f4833b00e406e801908320c840c081370e4e0c6c403817380b2237a06ec04b01ba1d4405e806d0072006420c83cb026e0c7c190831b026b1de43c1877b0572117407fc8df13760bcc4ec40dd817a00640c8818f019f01cc20c40bd80321a6c05e80190832107c249849903ee29dc52b8bc6817b00e405c80190ace158c2cc8419017a06940c680e101a608240588382817b0064047c419083e1414118406d833a023c06e80bd00da033c0f681e681bb0a0c0b940cf81720e8404780bd00da006420f80dd0aaa373c0b180cf153e33c44628494819f02f405c806d003203742aa8dcf02c60e740d980ce81bb02e41d0839d011e02f420f853509560252047c0bd00da00e405c80190ace158c047828d0412080c07f408f817201b42b180bd011e037208ec11d07c612fc3ce40dd8032107c20c84a901ba12b40b181a5026a125a07fc0ff041f2efc20c41ed8032107c20c81f703da0b620fbc2fd086907b61338a4e833b02f40ce84ab01221a4c05e419d8172067417181e7817a01b401c80b900321064166828305160a2407f845502c1067601c80bd00da02e400c85670ac606741a0419f866234da0cec41f082e03fc14684ad034a12a424b8163026b0be450e8cf081ff105c67a80dd041202c41f8838281bb12a40b040bd80da012c01c80b90032107c28c80dd01fe02f40e68c77044a090c12285370a6a158c55a81350742023420c819d0e3a1c14394870d0e560e4c1ea84bf03da083c60e84290e4d0676185800501ee11cc20f819f041e11b40ce87310e961ce436c874d07721d0c06d84bf12ad067612d81ed03ee067444886030ecd06760ce857f0be216142f581e70852127a0f3c6fb03ce1f32107c48909160c741ff41f78dfa1da440b87cf107606741ea88a883cf036c10b419f8eaa1edc39b87a30dc21eb40ce81f704aa0f5c454413581622eb464040bd81ba03fc036803903d2080410280b1004204d465581e7017a1cdc1a486bd12aa221205ec04b04b61e4439d87310e961ad41cb809b017a169c0cf8281046a08a43a6852b0e71067e0cf81970e92122c39941e7840a02c4382870d19561e4209ac0dd040a008401c80ff00da080462b81e908e6146409a840b03ce1c14394872f0e1a1acc26f825d0ab61a8c2d28dd10e25079e203874f0f7a32ac286413581ba0814010806d050a362420f813500a206345688494826b1464036847301ba03fc0f48201040a083c09a8019004200e40588289050a012c20f81e701b208741668b33083230e41c382f70e9e1ef436a809b0a250bde1318b8f02461a8c2d282f70136255406042f78d6a1adc35f819d04522ca2107c0dd040a00e407f806d040207a423987290e5e1c3435984df04ba0e6c2b086a30b4a0bdc05e41e7826a04845f7825b0f7904d62de85c10b4a1a9c5c7883d0f7a1b5404d8aa4823b13141f140dd823a037414680b900320eba08ec0dd050e01b425680750a7d037606e806d08e6012c05c8019023a0e84107822508320c2c5608b9d03ce0cb409a8737133e1cd209ac69702690cb608e80b907420b7600c8d2483cf01b405c811d0742) (ReplayFast.packedGroup 6 0x70e0e381c314d10d4e57a81e4843300e4110821907ae2d34221432583ca350413784f10402078218bc00500d209b4581430584020f6210cc039044208643b980e50032317c3ea830508320c5c3e1832100e61f340c784790e421ce218bc0190d360c1601c822104321dcc1a98039044200141d086c104321dcc62f87d5062e1e8c182839f09e60e7400c8d37078a0cc218bc039044208643b9826d062d0866072805100720884002818104322e9460887d50e2213ec1c383a1073e1b043e781f9064a079404c823506cb308c2de4325843203940c08005182201a409b8314862f0e741d0831708ca078218bc39d07420dcc28d431580320fda10cc03904421e8c00c8219078a075c3e4897b06f210e2182c039044200641c3837106e60db41ce839f07860aa43e787bf0f92137c18a8305129626d41d989ac862b25444e883b313890c160f782c1057e0d9210cc03904421e8c0ea88fe835700e46728938813b001404e86c083470c542138b848273342427a8201035504b650a814681cb04b40728019027208640d183930605086609c80e507ae006447f81d5062e0c0c20c830506d2086413d43178072039409c88ff03aa0f5c5a684390f660c5c0f2409d8f8e0274388431780320c0c12482ba84f710e43d9417388721e0209cc31b01c9044601c85210a3e10e441f8331159604443d0412d81ca0c6c00c841906060e8415d4111838e0d144a040e5885a0392080c4f7016e117409c835d06c22612072c03900320f1400280390442044438887c301ca04b408086890ee601640b9831711e905ce00c83a104f61062080c0e5007208843e487c3000a0444388840500321f540b9826303222c3419284730f4610d43508a2508960cc455e808d011615443c686e30a12040221ac1d70ac104b601c82210666110a088c03904420f5c3e480e5087204b4055833281cb00e4110841f01ca10d40258499085a1f0c08889768097107c0c8804b0de110d601c8bd3075702cc5d280b0864b107c0c88b0d14ae34ac2494173807208843e1841f0ee6126408887ba81cb00e4110800501ca1b040028039044204b438887c3064a05cc3b94325800a00e4110812d0e220c943d1809b11fd0396225812d08aa11741d5832503aa1c340728936875711741d58333025a00e420f81d5086a085429088d7045a2e9424c8789030a24fa22ec03911f208544864455889604b422a88d107ae2014392845d00b21e0222ec41f032211745cc864888bb295c5868039044234ac4a28abd0399116e1e2833288ab00e400c83c508a9115e01c893f042a266a22ac44b025a00e420f8333100a1b34392809b0f6630d45d28cb5106612642668780889700e41e38221085a110e3e48439926e36c421ac03912f910b601c8937042a25f2205c20b12150ffe49e81d5093a21121f8c54f0f550fb66b2841885f310dc23182f887cb1de43be829f0ee90f661d18503074e32021ebc03900320f121eac29116c1068e0d180b2808306fc02043d18a7611aa18bc18511bd0a5601c8db285230a541a1829086030c5c18043cb88320e7c6b243b992de24d21dbc1b316120ae21d7c03908450e6e01c8d84872f0edc58942918522256a14ac29512e10e565d28c3f01610e4e1b88418871330f405c4349801a0d221bec3350b3d0d36470834d12710dbe4c3853d13050c364b182d7842a24ca159c1511af50ac621383970c2905661cd867d0b4a2fb40ac80c081d7181c30882bf05620acc61b821d07fa0c3416b83d30712187202dc0c3004206c402d8161050a080c0758090869f00e451543499ade1a2a1a0c29914c10cf600f86bb00110486202812080871ad4021884286770e641c78850852700c4034405783fa2942005c2d502de002c3354055805e2f52029c29300a628840538bb70b36015c2bc40538526014c30882b500b2015464d40538b0200fc0298148865b03dc07e83e5077d0c9661a8cb485b3075c16c42f9887a341c21b42f79882236a177c03905322da216ec37b129d0b660068c96859b11e451342a382ae04fe006813e85030e5454b40e381c60132126c24d067909ce18e8c7c849b0264657411d866a0472080c3d1020108de1498442846b098c1a741a79096069a118c26f172d087600982a2842f08fc5e741a787c2369a06ec29308ad034e14a8628817313dc6a284f2811f05bc345406d863e184a025c27304da02c201cc03901a601b405c808f073e0e842878c61009333c41a9848d086d00e603680b9011e012c1e5841715f6006401c804905ca1de2024c0b9011e0e7401c877d07a61dd414f83a10d720e7c3c281f900da12f42878b9b002a005c1a387328073034c03680b9011e0e7c1ce84d30a9600e41d084d700960f2c20b8afb070e12f400c851901ba080c1a382e3002a33c40d88425086e2c2414784730912093c02481e7034e099410b875b0e2e1fe43ff82310f81085e10b87eb107a087440e4217842e1c4c3ac87e50f7e08c65c7819703f208a45214217842e1ca438e821d83f2375a10bc407171e291435188170cfa07e427f41e78d661b0c36486d50dce1b12024c04905dd069e09a80c10b42169c34e8683049a13fc41e413583de07e43db40dd807202e404783a1073e012c21e8021026a0dbc1b88d9303ca065c0d3869703ce037438286b50e6e026c48140dd811e))) (q (q (ReplayFast.packedGroup 6 0x292056c09d00be039420f8497100e115c1c98718814b0f0c21c882c813b017c01c80ad013a0adc1dc83d7066610e43f0881f055e201204ec00501ca02b40da805f014a1174034812b00320c8420c809d0072107c1d0839d06e6304461f849908ae2f6c119843d036e04041018c7f051d04060b287a0815b017c052845d00320c8420c809d022204041b680ac8223018407240a580320394190841900be00e408882f1014a0ee45ef83d706620184080411183aa026402f80e5000a01a417a8d41025e115c1378232814b006402f8039014a0d5c1ae845b0355029615681d50132006407283210832027402f8039000a044415a8bb70296183408b859b00d2040405280ad06d6358c57d81e5004210f418687a512aa222443a411183aa04b2080c0e506420274002806905e202b402f80390032106457d830d020204441d081ab078604dc058845d0146093413d413781ca0c8404e800500d20bc4056805f0072006420c8afb061a040408883a106ae073c0f285c30772017c01c812d0296054421e80211112342c43b4111803210641d0835700be00e4124837306d613cc1dc845d03560f0c0e780a3025a284c0a581510222008443d410180720394190800500d202740568489062a15aa056c039015a1224656856a815b006420c805f09e202b46b180b308ba07941ff40ad89e2006420c805f01ca00e40b582ff0772040430b81e4813b02b402f838104020c8401c801908320e8c1cf83a7013a0aa419782bb00420c340d583c3077204dc1ae845d01bf037c05a413780be00e415d83b9103e20a43ee85210582222443d40ad815a039400c8137036a2f6c20c80bf80be00e41d1839f074e141c2b582bb065e02cc1dc81e5020102b61c0805f01ca00e400c8005055602b403482ff09120f2c1dc841903560e8c1cf83a7055204040598021061a079422e850706ba028c43a87dc815b03941558019083e106404e842c81432224439409d873e00e41758c3e80bf039401c82210032001410c80ad013a05642b4805f0556106405087cd091201a46a0837305d63562050c039044202b404e80190432039402f82ab083234243e283870f461dcc12c84db00a2001420f849b092e0f5c3e481d502861ce403081b10e220fec09180bf0b7a0804101867d0f9e130c3c6405f81ca017c01c82210432056424887c303421f1c1fe809d0f4611cc0728051000a1c4412d80a1024616fc3108b310f7d068601c82210432056424887c309161f3418880ad013a1e8c26d847301ca014400284e90f9e07c40fb8711080a1efc619863f0cf1056601c822101ca1f54182877300be00e411087d5060a1dcc04e80ad0f46097426d821908e6039402880050e22101c03185610f861a9c2e081d51a31027605684db043211cc072805100720884002809d04fa09fc1e287cf03422e9460887d50e220c1420387730ac2062c35186a70b8208d404c81e10bfa07fc39c81590d81068604e80ad043200e411084f909e2068466484890ee6066c3e641a1815a086427c84f10ad202740728039044200140d1832503c201a40fe848b0e7206843e641a3807208843e180ad04321f1c1c684db08e60394028809903d102760568039044200140e287d5174a13ac3e387cf013a08c43608d4101320e34056821909b611cc0728051007208840d187c303d31efc1fe82af166218e41b341a3815a136c10c84730072088424487cd03461efa04ec039044202b40e287d509d61f3c5d287c7071a039410c8569003202740f080b303d20aac31841e9815a136c10c847300720884248848b0f861f3416583110e72363c2148680813b001401c82210e2202b40e287d509d61f3c5d287c709b6086423980e500a207a40ff81fd0d82027439c826304be1dcc248848b0f861f34188868e84c7100409185bd0b4a2afa0e2c0ad09b6086423980e500a200e411080050aae0c143b9818b078a1f3c2788c110e22101c13185610d461a9c34e867d0b8208d404c81e103d207fc0fd85f10d821e340e28be4878b02b427680390032116c072821915c200e411087c700320f0c3e4894d078a106417e87c3055e1efa1e2c20107b202b2182c557015a136c10c847301ca00e41108019083e060413082ab09320f5c20c87c907f21584351867d060a00e4110821901ca0f5c3e4801908320bfc05684db000a1f3c27883a115f60dac3df86c1128e253415f8bec815b08640728039083e02b461f83c5085b018424c43c5815a07de02f80e4815b00e411080ad0faa33bc01c8221015a1f54002871101ca006409b841907ae2f242b683870f921e8c142828707f6075405fc03904421e8c3b9825f01ca014400281230b7a16940e881430e720b2c0af86250d8102b6002803904421c4407280510032155c1e281f70f46079404c82350b7a16942168069026e106405687c701660e9c40140ad803208640728419070e00e411083d70f920bfc04c87a3000a0d5c056839f06da1b0457d87cf129a07e405f8c17128d10b6002803904421c440728051078a07dc3d181e5013208d42de85a504da0fac0f180ad040207ec36087cf154e1e320fbc0390442155c10c80e50032107c27184df0f8e1f3c1cf81f708310f16002803904421c441318407043211cc07280510ac21a9c2e08235013207942d94393807200142b78c5f0dd5) (ReplayFast.packedGroup 6 0x1062080c4f7187a0ffa07ac05f057600e400c841f063631840428ad1050e30d420c8307092a04e42b640678072107c1838d590929017e01d801900be0c6c20c83a100cd03864c480ad883e11bc22c8bfe80cf0e74033409d8076001407b82790221019e643815480bf00ec01c80670302017c0f28c35174a13b406784db015a02740fe815f002a018427d8a75070e0e741b581a7190212f40f38aa3107a1ca43f288170dce1fe204ec05f186a02b401d80190636040202fc019013a1034070801900be0c841c084f309120fda02fc09d00be006418d8419073e0e8421b8cf0813b006404e80bd873e1a6a04ec0e100be13cc1a3843d013a02f401c8321091212e41438c24813b017c1a3843d013a038403381811b0e0064540831b00c2092428880f50e761c1404d891510d503d600b851301361c4a070c05f00ce014400c80f508320e1c1cf83a101c20d1c21e8061022e2a0412c811b03da1ad208dc347150210f401d80d9026a1e44382809b06ca046a08bc43d03490446086828e81c3006407a841907420e7c02f8067030200e46788061086e03840888279022b12242b54111803210641cf83a119e210dc010842500d600541ce838700a200ec06c826b022212ac25e84d304e6079c09a80c10b42169c2dc868309fe20f45f787288223006420440e1803203d420c83a10042017c678815b084a01ac0308015073a0e7c1c38051007600e4002856d051e08940888239047e08f407c80e1064606bc42381150d9204740f341158076036409a81150b5e0294370411180be006407a841907420084678815b051e10940308015073a0e7c1c38051007603640028a7501ee090c12580e10646044409a8115014a1edc3d68a7f0f71045600287291a9a29fc39541118042108400286bf0d7a06dc19e40e1807200641df405f80ce060400c82850402036c070805f01ea1064072c3a1073a0b82070c09d051a00ec00c80e101ca03d4080c419073a321c16240f5882e0bec1c140e58402036c14280670302017e01d8039003213cc2b782ab08320dac02f40e1813a080400c8163040610dc190820e819f036c66840a584b6026c5628c7280cf019c1ab82f10032302c0a5840d06ae0bc40338c0b029628640318019013a1ae418d806108321c241cf809b087a144a050c20102bd027669d803900320e8460f80d7083233041c1828505fa32da033c039003202840528cc105f60bfc1b482491b4202745ef839f0742370c1df81e500c201ac03387710e1206bc3c286b90f12026c26f83e5122d02960508015014a014401d80d90072018c3b98775019e1ae4030802100d60e6427d870903620b441cf87510f0a25a40fc80db19e2373c6e1878917de2d4c2de40db80720382067c019079d028618d80cf0072006420c83a10142036c1b4809d077e019c3ba86b90ee221c400b87330362057c070c2850512087a033c03900ce1d9206dc0a501b6018c3b940db803210641ce80a1070a0cc401d80f305c5028600c841907420e7c57d80cf014a00e412484f319921dcc3ba87711b8a0284244843710d5033e01c831b019e099410f828903c1029610880a50636033e0f2801908320dac05fc03b0072006402f40ad80320e840678d3a814b00641e78211013a23f405080630ee1028603180610d72026c384409d807600e400c8cc106d2017e1df806114e900ee072803b00c602fc04e8153015a00ec07280a50316017c01c82b90e760ee415f82c70b060c3405082db15f5028602f8039014102b605f803b01ca02940c5818900be05840fe820901b6356c05a80ac81b7006406d8419007603940528189017e05841048203177d036e07280bf00e6058a05fc03b01ca02940c58019017e036c20c81050402038206dc0bf029600ec07280a50316036c2518291007200ec0c0814513d6360c32740db8072107c24984370a0e15b205fc0bf040210f205fc0a5003202fc06d8ac10831036e01d80e5031610f41cf8507074e078c6ad40bf80760394052818b00322b0420c80bf03c6141c21e40bf8076017c21e839f0a0e0e9c1f580ad87fe1172052c03b003202940d4866301ea0a0c142826d06422f6c20c80bf087a00ec02f80e50032063c1658015016201ac22e811503aa0ffc37086bd0f6e1c341ce822b01b6188c3d640a58076017c0728019015a0c5c5818285050e02940c78161059602c4039845d083210dc1cf83fe814b03941c9805f014a115a056c0e50726017c22b803b02ee0296052815308760272052c7490e9e11e43a0409d80be00e449d8215131d00ee02f80e5083e027401d849708ae0e4c2da403b8072006401d80a5078605ca052c05f007606ac17880a501ca014401c801904a6066c056847305fe0ee41e181870872177c5dc8a130b820d6409180610e4902b602f803b014a115c23b8101003200e41e1805f05762cac1868301015904061ab829100be06ac20d8a0d08720caa056c05f035610e43f087f5053e194a01dc29105e2029402f80e50072006408083b907ae2d341988357073a0ad420c84fb13da0bf401d8457015a11dc32740ad85220ad430780a508ea1e22052c29100be00e405680a502020ee4178809d0f06039400c83d7169a0cc41ab839d056a106427d89ed05fa00ec22b883908fe193a080c0e50072006466083691699029604e80390032)) (q (ReplayFast.packedGroup 6 0xe4125855100960e9404484d68097006420c8039049615441a583c90032021c00b8419007215b41258551159e15bc26b804b1b9e026c287828e813700e404380170ade012401d828d06c633c46ca404b809200ec20f84f503f607841478d8d094e136200bc3c9013613cc05f8017018e0aa40248019083200ec1d080d1024a012c04c897b0092107c24c80bd05ee075c024803900321eac35e87b70f7a1eb43d28233061e04d42018281053e1b843d4824b159e11a423185510eaa1ed425e81970561034602484f3007634dc1348330817f0f2404d80be819b082c4bd40c781360f246af80bf841613cc4bd40af83aa248204dc017010e0f2401d8019014a07f404d8d5f09e2079409280cd083102960f181e1015e13c204dc03900320a240fd84d70aa1005e04380c1079200ec01c8019000a03dc1258551083202fc6af84d7002e07ec0f1837303c1005e00c8039000a00ec06080f70496154426b80bf07420e1c25e8acf009202c406880c7014a026c00b880909be203a00bc049083e005c0288059017a0634633819081371ca426f872e802f094404d803b01b2048462e8016814b1f3c26f87d481371f9426f87ea802f012415c803b01b2026c36880a5002a005c27e81630e95026e01d80d909be07c427f86d50136029416388fc818f006401c80050076030407b824b0aa212f4567804901b21eac35e87b70f461ef438687ad0f4a100c09a830f022632f42de85b90cfa164c27f83d3084e031a089c04900a2192411640d1816213cc00c8039000a00ec06080f70496154402484bd159e0b4c3d586bd0f6e1e8c3de87ad0f4a100c5f28257061e19e434186470d3a0f4c16680c78f52118c3da40bf89e20d4c05b820b017e048a060c0390225021e00c8087083102f63c4878509be1dc2043c01900720a0c2a8834b070e02f4143803b190e020c05e803b05060a141e480190072154464380c7097a0a1c127804901b20144149808704da09d40c5801519e2109417c81e7026a03042d085a70b721a0c27f880902421ca2063c3c9018e006401c8283083202f430d8550818f00ec09480bd050e357c6438082810b0a1c04240bd803200ec05e8277024e10641d080d0817b006401c82830aa20f2401d8019000a10641d083a509ae031c04480d104d603da031c01900c30e9c20c404980c2006405e80610402018c024803b016602d468e84eb1b1a0aec18183090632137208bc41f092a0b2416089c902a22d7a05dc41f092a10ec39d86a510ad01860318505009200ec08b802118aa01840fe80b1024a36ba030c5050092045c0108061036a00ec01c80bb024e0494612828f1876043408f82e30169019e08e80670f29047e5de84f11a8d02ee03081b50092045c0108161084a141400a8387013200ec01c8005016602c41ce837306da2e9467a86f3049e03f40d38095007603646cf84bd03ce02ec55b85a1107a1ca42dc8407023d045e0308505009200ec5688ba31b1a0e7464340638a0a031c02440618a0a012401c806300c20e841b9839480c3018c024803900c22f2461f80b680c30aec282804909ea077c6d78049007600e400c800500c236346b183bf022b362c07e40638a0a0124031837309e1018e14881150d2e10dc2828049007600e420f811700c22ec403185c3018e00846c680b106ae361c0e7811b16be054445185591141046e42b889d136217cc4e441178a0a105c024841f022e0e8406582bb18c2125418341178092141408a80cd086e105c20f8cf1181a3184143849503c60c1c1b880b4819b105c14680cd1819045621b8505082e012401d8039083e058c0658c5519e223140fe80b1016a04941b98307187e125207ac2870516087a033c11d07c6130440b405f807603b4049404980ce017c024850501a30e9c27881e5041602fe06882de80cf012402f803b000a019c04e8283050e09c413b826b01ee022428283a7074a00e401d800501fa00646b181a7083e10f427a81150d2e135c2a8846b02f20154070409d807215bc04e85911ab1027600c83a7183e0b6c20c40678d26012602f80f500ce0c6c0d8816100920274135811a813b0124067805f09ee019c07a81b102c20c6c00c8419017e305404e40bf8092033c02f84f700ce03d40d8816100c202761ff85ed0815012603380f50362058418d811700be006420c812d188e079402480bf036204cc61d818d01390126141812d00320c6c20c806701ea06c40b0815f00be00ec0f2812f009210dc1d48279025234b41a5803b039a2c02097c0190636106403380f5036217b40b0412d80320c6c20c806701ea06c40b0805f0072046c1388139022a17b421b411b807207846ac811b0ad9019e03380db050a045c01d80bf02660154696406780be080407a831b03fa00e414284f50ada082c15d88c500ce0184091c3ff1215045e18d805f00320af207ac117019e30d407a802100760c6c0308055010d045e07a80510042017c01d80d900320c6c03083ff022e144c35a87370e0a0cec052812302721062091c05f0e760aec0eb892b058e248208bc05f01ea01841ff80630636014401082bb0076036421e811b022e2a04091812b0a2219940eb81ef071e24841ac81d302a21cec38282c3158e2a62095c7450d96005c3ee412380320fb208dc01919a903d601080f4822f0ffc43441118bda) (ReplayFast.packedGroup 6 0x105c06b8c1f041210f2023c0170642012400f82b9002e06045558043082e00e420f843b086e0c7c259807f00f215ac2a68c01007a04040ca88d1030a01ea00fc1810092107c02f8497002e0c7c02380170072006420f804b003e01e467880e705120654033404b808e06040248043187a16d400b81330506107c01c801900f200f40ca855300e9007e02382a7003d011e00b831f00920ae40c0804700be012c0b18043054e015c17b8c3d022e02ea025c19d002d011e0c080170092107c0238887092e0c7402482b9054e03fa021c0170642010a023c18510c5010e0258017082e0c2c024803b084201a402c831f05720a9c03f8089032616d40408167008e00f403c816310ae046c05d806100861b6439f87410e9e1a5c1cc83db08060984100851509b62992040c04900d2016404485b5009601fc002841f002e0c7c01c81950102013c03c8acf02c6215c5c88990811301a4025804903220fa418b80b08103005c20f8195009601a402c807f063e0204010808590ae020e33d89748103005c20f8195009601a402c807f063e00e400c81b102c20a24033407f8092107c00b831f087610dc0d8820102be01cc03c81910b6a00f40ca807b8072264405684cf159e024201ec017063e00f203ac0ad1321016601c856f04ee0162034c0170092107c249849704ea17e402cc04b00720eaa025c0c30095007e024841f002e01cc00f80570926125c13a82da80af10ec024806105ee015c40387db0e8210ac1e088e280af018421d80490572015c0a9873b0e0a0afc02c88dc80c3064421d804905721dec3c187750e6610ac02bc8f313ae0bcc4dc404b802e0c840308069009600ec002805701fa03e4044810700fd015e03080690322005c20b8057153a00e400c83bf06f215ac024814104020834165843a80d3005c024803b0072006420f819316060c7c0378283180e05ec033c55300c702b44ba406180ae012c024803b00720064002841f0926125c13a856d06f20efc030405780ae017e190801680af012c05b81ff002e012401d80390032001420f805f00f6124c24b81df1802015c082869700c632d404480fd01ee022c19783be80c7012420f8497002e00ec0028075051e0c7c0378109180e03dc07c817d042e038202fc04b016e07fc0248039062e064402f81df0ade16d44738049059610ec1f988570e65017e024831700761bcc1a98055050e01fa025c017009200ec01c81250152049c055832100be30fc03d81910b6a266402481910b6a012415b804b12d5017e00b803909ee17e42b7404b8092075c1f84017802e012c00c8d0e802f01a4025801700c6307c27884f504e2164200bc04b0032312c034805f0096018c0f28c1f002e035c16f820b010a027200bc0170096018c60f84d303ca01a41428205011a019c105899c80f7012401c841f092e124c61f83ea80d301ec025405f80960064549805e80c31d9407e405f80960064030805f0096012401d8019000a01a427a84f103fe09c40f08125032603dc6a98419021a032c0404069809200ec0028093010604a40344083812609b413a80828127012c046808303fe34741a940838416020a046c0390ad9020e00b803b15ae024c025809b1046020c04684d3102212fc4ce408390461354041409b80762b5c02580190b621062049c049056e202c41287e70f7220ec15784e1015d01c61338b0280bf017c03180cf09ea0334024803b007230fc5e587650525018e02580190c61017e031804b8032012c100807100be02240888160811300e407a405f80e2012c0248019000a10641d1805f012601a4044409380be00ec01c876501e6024a044c04b003210641d180211b2a00ea038c04b003201c420c82010746176467840718096080400c80710222058a038c019083200ec002807101fa03ec20f80490096080400b803900320e7c1d182b9055202246408c870212140c28582e7187e07942648471096a18cc056889302562a0404f842e81130e7c1d1803b000a03f410080de80e30064025803908320e8c1df801900e20cba043cbbd187a13c2041c79709822672023c247008e353a025c03b0096021c077810701060084040c049007602045a18292810700ec025808701de041c00b80490362020c1498089176a134c04a82031901022601c80b30bfa0ffc27a890b19de082a043c0870076012c08480390032001407e8089187e09dc20c809b02660dcc6cd828f036200ec04d804b020e0084040409b8072022401d8087000a03f413b856f0032106461f80490096041c0848363051e026c6848410813700ec02581070212012401c8089010e001407e82770ade0d8c14781fd0589022601d8087000a03f400c8089016a026c27884f3014a10640fd8bbe816b00ec043800501fa0224025810715be02d4052828d010502d600c803b0096041c0aa80b48137021c00b801903ca106404d820b03ca00e448581d50f721e8c3de851d1341026e024839d033d022601d804b020e0a1c0948082810f00ec02581070212012401c800501da03cc10f8765050e01a4041404b80321064049803b012200e400c800506960cfc04380db0095021e01d80390032001463b804b877e03ea00bc03b0072006400283c9010e030400b84190ada012c07b808901222b2c0494089874213d40ff80a903c1012e00c84190792)))) (q (q (q (ReplayFast.packedGroup 6 0x4e2005c8df12b600cc49b800b00a6018428c897302a603ac0df8b7916020cd403685d516d6324c59f8b65030223fc4bd89771a3e030c56840eb92e6054c01a812b16ae023c2e389f90b9a25ec4b280a5023232840754053801600cc49b805300c302fc4b84053806624dc005851900c206fc5bc833500da172c029406d8c0a28345b6821d064e03c41944053837e2c04047896500da1a2c44080c300a501b60e38979037e2de41a5835102ce33dc32d4061811e259403685c70b9617242c68a0d0bca19140938b2f037222044bd81cf03aa23fc346806112f101b628c8a111af60acc0b3814f029a220432d82cf00ee048c2f38605054a0cd419c867f12f20eec026806c824706e40dd81d3024504be5bc8b250ca904ae6b0897281e30fd41e6838b06260ed2066c2b918762bba005c8b30066002c49b40af95de2cb4546400b81e2179c012895b025e25c400580cd1101002e01280af0b160544005812b024e25d44bb82ef12c904be59d8d5d12f205ac0e38379026a25ea066c0250a3203344b280dd025e014e47f81d500a504be07885cb025e04f40a58aee825f03c42ea802502de05a40b68aef029603fc2bd8b650382060c09740cd800618b414c8cb316420cd44bc804d075e051c4ba405386ba014a03fc01f12c900ce01988de808b0ae415d83690d3500ce02280330052220414a812b12ed00ce02280330026057a019c029008a02d409b8033028225dc0ae8143019900ce01480ad0bca036401980cd00fe05aa066c8ff019a25ea09bc0d9006605941ab813711fd05ae4de88fe82cb0aec4b2415f8686256a0aec29b00b104861bb8d2e80670e5c14d8009189e00cc03c8418808b048409f829701b200240198045054d051614c834e827f004c4ad413992ca368c4ad412192e204e446f40d186b60484305884f01a603441d883ad061e0e4465241398272051409f8029016a05044bb81438286046209fc519027e25ea0a2c145027100ee01d84f282b3073c6d64145828a00a405a8b630a3225d411b8ccd12ee04fc4bd811902962fac049897908a6256a09fcb630cee179c2ea802906b604841d8813e828b32543168b630cda179c06c80e3889a038c4bc814501261a344ad40e380e2038c2a3897b042227ec5fb41558532031a09cc8df027225944ba829900520ebc0a3c0d1199904e609c8964828b25ec62889788287054c4b9414181be25ca020c041015d04fe0eb8ce9167e27fc59784e7029a215209cc29900d104de0ea80da826b075c07a412f889215fa021c69f150e010a093c01302a20b0400d40cd86c2049a020c041019901f60e3807c822304440a340e783ae039a096c01312b904ae006815102222d92094c013002222ba093c1db01b5016602c8008824708a43f4412186b6285a08fc4a308d9047601180088237199c04e411993d627b42b1844f028e05140e7818114522c7424c411782a204fa089c5010226011c5cf837b091e334a089c37b1959044604d85d480bf017c04e410585220d32080c291069103fe1488d76800b001451740fd800a372207dc2910ba103d61488aec81e7001458340f185222e4a077c00501e103b60028a0081cf0a4450240e18522156206fc2911985036e148811881af0a4454740d185223262067c2910889033614889f0819700144f740c7800a2da2060c29116a902fe0028b36817b001459a40bb800a19a205bc00514e502d61488576815f0a442b940ad852215e2055c2910cad02a614889fc814b0a4432640a18522194204fc29108350276148864e81370a4450d40038522000a049c0051459023e002864a811b0014529408b800a2ba2044c29113e902161488a0281070014211408185222b6201dc1cf007501fe002829b08460d1455e852d19fd017e32e848480b3017c02c407d852235e2039c67100e50026002800880f7004c16482a302ae06fc00e4075859215d2039cb41007501c6191804d01c60cd41088a0680df05440244069800a28e2033c2910cae0f542e683351af606fc66b406586ba07542eb40638522171404740619b7e2a341b98c2115de06cc0ae8dbc80bf017c577405b95de016c02fc1b103fa058202dc0051466016602d8dbe80af13e401d404b851228c2024c29115a9011e0028b6e80870b0410e403d85222df201dc9eb17f2051a01cc37b173e0b740328d2e803f00145194019800a36142a385011842038c5fb843d0962296c11c820309e615941474017828e0afc3004005800a011c00b80791165001600b805f063e0014023801f002e012420f877900fa01cc00c4005806a00f420f82cf08de00144ba401983222e640c64005806a011c0218017007600e400c800508a205ec0568553159e08fc14180f700e604ca023c0170642012420f80470926125c13a80170bf20c7c29f806f007a301c031803b0072001456780c101ed011e023805f08760164023c0170642058c00f8017009200ec01c8005083e0c7c030839300de00f40ca80470b6a0fa403880f7159e018a023c017083e058c00f831f00c201bc01e81950109007e00b841f003e0c84037831f00e600f40ca80470096058c041404b803e005c0c0804900e60aac1c98321009601fa023c01f002e0604024807306420aac1c985b50e45007e00f804700ae016600b83210362028421b40579496005a025c043002e) (ReplayFast.packedGroup 6 0x54c15f8b831a162bc419b86090c2227e432085811ac22d642198b6b03a6065c02640579b06338c25180710672015a038cce31b06128c4bd8c2112f101b64be835b03ae342c4b980730bc6189c4ff85230655015e220857d00ae283a034c05912b5002e0a882c100160aca033c1630e79018e2518c2080c3031c671405f820e00bc688865480632b7c018802702160efa02ec8d1005223e202cc00506860fbc02e8b7305520cd46c18da3014a190c02c898106de260c0e384ca80b302a450580ab0b020aa419a8059164602ba02ecb731b0602944fc888112f2071c08b405992e2259402c88fe80b7024c49b4025804a237a02cc0a914162a52028c3e1077d01360fa81c2809725e4025897a804b0094459404b99ae25ca023c8d5014623aa022c1791906012a020c28d0dc9002e0df800a80370b242c7801a807708541d9817f037a0564074403982ae0b2404f80ab014a18142e68641086100b65bc83a5160100ae0e58ba0804f049407b401f839216a200ec09707be314a00cc21f0472012a008c9f91b8d000e6d18019126e00444ad8299011a004c00f80b70046237c001862d003a25ec6598b21066a25e401389730572011c67f8c2117d6121c23083b6804f00144be80df010225dc0638ad2803b007406688fe803b07641af80ad06fa034a00ccda30032001467181551b0500664ad8cb111be03b40498cba802325c4004cb1b06ea00b400e829500122b841ab847300a20a640638d83002223e44858019121900460ea8011128626840678992802307540428049013e00f404e859d13d6029c0a482550332004200ec8ff12ee00b414c801d1afe01a4015401d807200744a189a103aa009a00ec01d00730e5c022402d817a0022015c47319c500760ec82bb06ae03844be40098686237c0048b1b11fd0036002897c8013003414c81d500c2002401180f5037e071c4bc8345157a03bc04b400d926e00341ba8215005204fc04d802d16cd0036006801d06ea00b458f80da803b004c0a289aa801b237c0068129000a00744bb837501f62c6c2a1401d93ba231c1ba80e713bd003601a80050056003414c8ce300bd00361568013001a2444445808f00720072015c035000a04fc01d88f711ea0754223803d011202040248215042600ac0a68d32807700144be897703aa03ea019c02911bd00b60ec897a804f0854044401d86ee04845468d4715dd006610a80848023089c0f98032801f0a6c041400b801e0072002c0050032002c14d801100260d0c0164019809a002c002829b016e001414d804111fe006401380591101009e00a89370016001414d80cb1166009c02e807d007501060a9800b0132030464985d30bca001402d8937004e0104459405b877a2af40b540418536032a016c0cb115d00164b88005001600b40088040800b00b402680050046054c07f81c700772dcc4bc402d805a0034009800b025201ac43e402d80b60064005895b12e622cc0a9802d01da259415f803b00d6002a02dc04d02a6016c0ea8c93018219d44ad85d5004600dc3028c3700fd016e026805d00b601340a9800b11fe256c15f8c9112f6018c0138937024a34bc6df83571ad9018e040857b016a2f4408c848112ed016e026805b00bb054c4ad8881059201740318c7916b1018e01b82ed054101764ad807500fa040416782d512ea35f44bc405b91fe259400c805a8077058c01d404d803225ca01dc73d001100e601c801e806717740c34019801600cc05e8018806700cc005801900620012019c0331102256c005897102a201744b282c1024e324401d897b00ce35fc2a3804d17ee0cd40df8c4280bb0a6407688b3008e01a4220806312e900ce4ad8033001625c4038800b003200c4004805d00da06fc0e389790a8e022c5fb84d50c4e25ec27c867106b6075c272406d8062002420e80d90a320344036405d806a25d416a816f00b901b606c8979067201b42f381b902d6073c6e040d18a32151c026833500da1a1c2e585e703a228440b481228117151c0268bf7066a340c4bd403380160064018807e803300cc00c800b01160d0c00580330032022c14d80cb0251022e008812d052e032c45a403380660d0c045403392b6022c49b800b0536032c0198093804e22ca019c8b3073600cc4ba408b803225c202ec2e902f61d72029c29b001100fe22080928033006400880130116002a00cc019126e002c02980f3007e009c020403f881e34fc2f3803f0cde18b40754057859e0f4200cc95b00ae017400c8127007722040a882c1192225ec2b1850119a613cc1ab81cf182d006602b893700ba002c00c832312f20474229803f1a7e25d4316866f0bce038a00cc051003225d408e80b501a225ec2b185010075015e02e811b12b6015c093c9791102071c0a88c7480af00644408d7f02a20b0402b806712f5046e4ad893700ba002c08d811d804e01c603588b2803301c400c897a823700fc69f8cbb0c5a19bc2f380eb8646038c6bf405d8016259400f805d0571022e4ad8041811622ca019c16f05aa0102005c00b006624dc07580bb01e3004445940eb827e002a047c9a3011e22ea030c08f0251017e08e80808017002c46f405786b6075c04e80570235002e005805f052e0d3c14b897312ee047406f405f8016018414b8083088233340c282f300bd01860058053853a)) (q (ReplayFast.packedGroup 5 0x22201fc00d01090086010808c807b0034055402b8042032a014c13301ed001e0038b76804301ac0068021013a00a44bd829b0532075c4b2803f12e100a6010802901862bbc015829b053234c404a8077141100ae5468d471a5d0086014802105060a1414381df005607346df827709e61404023402b80420a14143802b02c22bbc014402b805200840ef8283000a00ac2808bf719ae369461084f51abe12bc2a9402b804200a40ef829b052e030c04a80911a12316a010c02900ee00f4024803d00ee00140148021051e090401540218052032410180208057030c14d8297000e1074144802b021e0914640804f00f20f9c1aa82e50a0e0dcc08f8d4a8093030c5d0828f03ba2324689403d80ee00a4024828f03ba03240588131007a0082024c02900ee0a24023c16115dd00f61018b00805300a41428289007a01ac00288c9009201340fd81ff010e011c14d8b01078d011e0028007022a087c49b805d008d01260068029007a232403084f506820354010814b03aa0122030c02903fe3522026c8c905360a6427a80e506fd00f614d8299070a07940268061009a0a6c0f28901001a0a6c14c838500c6075c0028089007a248c0548211042a06fc505812f126d0136485829b03ca0a641c281d5009a1ec2031c35b03ae1ec2030c29b0532076c3e987b080530a6c01481e505320e142a187b105320134030806306b62462031c29b1201018614d82990fa5013614d892513aa0a641ae89be805301ac0148007009a07840838db8809b0014014829b05320e240268cc50536001c08680f701f208ec028804e809b0a6c14c8389000a00a4003832d04d602e2014c06b000a0a6c1e3893700520884023c047009a1f2a023c00d05360a5c18682150026103c4c3402985360a5c014804719cd0136006829b052e32ec4d34043801a32ea01fc35b00e50046006829b052e25c44ad80111421005e00680a4802b003404f400f8102003602c800d002a256c00781510582001400b8065009a25c2006c00d002e111c4bb815512c9005647f8017007e00144ad804312e200544b2829900c10056007815112b6338c00b8015058232444bd83dd12f2018403180668087003c0a8800912ca0b040218335175625ec0eb82d900da175a021c00f00122594160815114fa010c036c1c706ae2dd44bc405783f634e200bc0051b05003e0028441001e005a026c0fd19c5005e4b880691102005c0018964802f01b44bd8013009a0d5c1ae88ff018602cc546826f039e077400b897300ae052c0ad8b7b02220a3c0df8ba10122042402d405799c633e46c140178026054c6e58525002d0136009805712e6) (ReplayFast.packedGroup 4 0xa0c00886550436017a008c01907be2de40df81670022023200cc00705060a1c0bc801f0436113402a827701762f641428283017e07340364007803a041c0178007003200a200ec007017e041c0178021004e08ec00e8655190a00141df40278042001c0b380bf020e00bc01381bf15ce00e414680c5040e07240bc8c87017632141aa8417172a119c0384039804e041c0e6828f1ad200e4020841907c201d2020c415000a007e05f801e804f008405f8007020e00bc5bc8c85000a007a00cc23b000a087a003c00704820064092805717ad00660838027005601540028018804f001c1208107004e104c03b806a804f001405f80070482007e1df805e800f00ac0838b791602001c0138a31183e0a341448179003e087c022402796f2001c1a8802d1602041c0178027018a08ec10f8ab919ee00e2003c041024a001a020c02b020e01040ba80bb16f202fc016835500ef0f7c03ac00500bd011605f865507be0efa020c041008901ce32a823900bd01c621f803d0b9a2844081813a80df0c7c32d406d96f23024580406b826600ac1114039835a196a00ec10f0cbe31bc04b40078196041c00e8006801b003401c4067801a01ba032c00d0bfd018e00680dc80c3003406b405d801a1962027c00d0151013600680a0809300342934047801a))) (q (q (ReplayFast.packedGroup 3 0x25f40278a0b007a173400a8be1066a0ce4440807b056606fc025400d92b6002c00380a3126d002e004895d00360024009803d0016220c01580070209002e004803d0b02173400a8035000a019c34582b318e208bc0cb81eb04b215fc2ed817103aa071c0068901130625fc005811312c9006e002897d12f600fc10a801a803f073c00f4021806624da004c00900d2004c031802300a500260048964803f0844023401b800e24da000c001003500765c0801680330ce4032401186ba0172003c011003a001c037865b1bc2006200ec0bf000a001c32d802d00a2006600280728023001c037865b16f200b457c4007800e) (ReplayFast.packedGroup 2 0x7541be400980120494018801f1b7d002e003800a801b00244b8400b81e2003a003c0590016006c002800d12c6013c0038a0b12660ecc0bf8357000a0134339896305ae011c02481cf0aae13da006c0050016013c505803d0bd216ac009800d0036136c003893700c2008c01588e9004200ec4684023800a)) (q (ReplayFast.packedGroup 1 0x10c01e8017002a00742e6858113e600040df868b006e2db400c8335167e012a001c881001a001c002800b009e000c4b2805b004a002447f835d0022) (ReplayFast.packedGroup 0 0xb2256c00388b300060544006800701e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26019 : (runProg 6 (evenMask 217) (s26019,get4 s26019 0) p26019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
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
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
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
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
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
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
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
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h72 h73 h74 h82 h83 h85 h89 h100 h101 h111 h114 h115 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6461 u21 21) u37 37) u85 85) u101 101)
  have u80 := (R (R (R (R Z6462 u21 21) u37 37) u85 85) u101 101)
  have u64 := (R (R (R (R Z6463 u21 21) u37 37) u85 85) u101 101)
  have u128 := (R (R (R (R Z6464 u21 21) u37 37) u85 85) u101 101)
  have u18 := (R (R (R (R (R Z7504 u21 21) u37 37) u82 82) u85 85) u101 101)
  have u19 := (R (R (R (R (R Z7570 u21 21) u37 37) u83 83) u85 85) u101 101)
  have u25 := (R (R (R (R (R Z7635 u21 21) u37 37) u85 85) u89 89) u101 101)
  have u17 := (R u49 (R u18 (R u1 Z840 1) 18) 49)
  have good : Claims4 f s26019 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4626,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u96 Z1446 96),(R u48 Z2408 48),Z3633⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R (R (R Z6821 u21 21) u37 37) u85 85) u101 101),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),Z2803,Z3862⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R (R Z7336 u21 21) u85 85),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,(R (R Z2024 u101 101) u111 111),Z3080,Z4184⟩,⟨⟨Z1148,(R (R Z7668 u21 21) u85 85),Z1148,Z1148⟩,(R Z2238 u111 111),Z3328,Z4402⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z4678,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,(R (R Z1517 u85 85) u89 89),(R u113 Z2520 113),Z3684⟩,⟨⟨Z531,Z6872,Z531,Z531⟩,(R Z1735 u50 50),(R Z2866 u64 64),Z3882⟩,⟨⟨(R Z748 u16 16),Z7368,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u112 (R u72 Z2076 72) 112),Z3121,Z4230⟩,⟨⟨(R u32 Z1219 32),(R (R Z7687 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2275 112),Z3432,Z4466⟩⟩,⟨⟨⟨Z272,Z4732,Z272,Z272⟩,(R u96 Z1556 96),Z2681,Z3759⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z7000,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,Z1822,Z2959,Z4080⟩,⟨⟨(R (R u18 (R Z908 u17 17) 18) u50 50),(R (R Z7431 u21 21) u85 85),(R (R u18 (R Z908 u17 17) 18) u50 50),(R (R u18 (R Z908 u17 17) 18) u50 50)⟩,(R u74 Z2169 74),(R Z3181 u64 64),Z4282⟩,⟨⟨(R u25 (R u18 Z1309 18) 25),(R (R Z7775 u37 37) u101 101),(R u25 (R u18 Z1309 18) 25),(R u25 (R u18 Z1309 18) 25)⟩,(R (R Z2343 u101 101) u111 111),Z3465,Z4518⟩⟩,⟨⟨⟨(R u72 Z335 72),Z6726,(R u72 Z335 72),(R u72 Z335 72)⟩,(R u32 Z1581 32),Z2762,Z3826⟩,⟨⟨Z632,(R (R Z7111 u21 21) u85 85),Z632,Z632⟩,Z1968,Z3009,Z4142⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R (R Z7648 u21 21) u85 85),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,Z2209,(R Z3236 u64 64),Z4342⟩,⟨⟨(R (R Z1407 u83 83) u89 89),Z7827,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u112 Z2376 112),Z3553,(R Z4570 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4638,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,(R u96 Z1456 96),(R u48 Z2456 48),Z3642⟩,⟨⟨(R u74 Z497 74),(R (R Z6828 u21 21) u85 85),(R u74 Z497 74),(R u74 Z497 74)⟩,(R u96 Z1648 96),Z2821,Z3868⟩,⟨⟨(R u74 Z703 74),(R (R Z7340 u21 21) u85 85),(R u74 Z703 74),(R u74 Z703 74)⟩,(R (R Z2029 u101 101) u111 111),Z3087,Z4198⟩,⟨⟨Z1184,(R (R Z7673 u21 21) u85 85),Z1184,Z1184⟩,(R u48 Z2243 48),Z3339,Z4418⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4690,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1521 32),Z2646,Z3703⟩,⟨⟨Z544,Z6927,Z544,Z544⟩,(R (R (R Z1762 u66 66) u100 100) u114 114),Z2872,Z3886⟩,⟨⟨Z764,Z7384,Z764,Z764⟩,(R (R Z2108 u9 9) u57 57),Z3134,Z4242⟩,⟨⟨(R u96 Z1236 96),(R (R Z7743 u37 37) u101 101),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2292 u100 100),Z3439,Z4478⟩⟩,⟨⟨⟨(R u72 Z288 72),Z5163,(R u72 Z288 72),(R u72 Z288 72)⟩,(R u96 Z1560 96),(R (R Z2705 u21 21) u37 37),Z3763⟩,⟨⟨Z599,Z7017,Z599,Z599⟩,Z1834,(R (R Z2970 u50 50) u57 57),Z4094⟩,⟨⟨(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51),Z7448,(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51)⟩,(R u74 Z2177 74),Z3190,Z4298⟩,⟨⟨(R u74 Z1349 74),Z7783,(R u74 Z1349 74),(R u74 Z1349 74)⟩,Z2348,Z3493,Z4534⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z6767 u21 21) u85 85),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1601 96),Z2780,Z3842⟩,⟨⟨(R Z644 u9 9),(R (R Z7117 u21 21) u85 85),(R Z644 u9 9),(R Z644 u9 9)⟩,(R Z1973 u101 101),Z3031,Z4154⟩,⟨⟨(R u18 Z1107 18),(R (R Z7655 u21 21) u85 85),(R u18 Z1107 18),(R u18 Z1107 18)⟩,Z2217,Z3255,Z4358⟩,⟨Z1413,(R u112 Z2386 112),Z3561,(R Z4584 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4650,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,Z1466,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3651⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z6857 u37 37) u101 101),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R u49 (R u1 Z1669 1) 49),Z2833,Z3874⟩,⟨⟨(R u74 Z715 74),(R (R Z7354 u37 37) u101 101),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u48 Z2038 48),(R Z3099 u128 128),Z4212⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R (R Z7678 u21 21) u85 85),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,(R u48 Z2253 48),Z3359,Z4434⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4702,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1532 32),(R (R Z2651 u50 50) u51 51),Z3710⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z6973 u21 21) u85 85),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R (R Z1788 u3 3) u51 51),Z2879,Z4050⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7395,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R (R Z2134 u73 73) u121 121),Z3147,Z4254⟩,⟨⟨(R u96 (R u72 Z1244 72) 96),Z7755,(R u96 (R u72 Z1244 72) 96),(R u96 (R u72 Z1244 72) 96)⟩,Z2308,Z3454,Z4492⟩⟩,⟨⟨⟨Z300,(R Z5376 u100 100),Z300,Z300⟩,(R u32 Z1573 32),Z2734,Z3769⟩,⟨⟨(R u74 Z606 74),(R (R Z7056 u21 21) u85 85),(R u74 Z606 74),(R u74 Z606 74)⟩,Z1936,Z2991,Z4110⟩,⟨⟨(R u19 (R u18 Z992 18) 19),Z7459,(R u19 (R u18 Z992 18) 19),(R u19 (R u18 Z992 18) 19)⟩,(R u74 Z2181 74),(R Z3207 u128 128),Z4314⟩,⟨⟨(R u25 (R u19 Z1362 19) 25),Z7796,(R u25 (R u19 Z1362 19) 25),(R u25 (R u19 Z1362 19) 25)⟩,(R u48 Z2352 48),Z3500,Z4546⟩⟩,⟨⟨⟨(R u72 Z385 72),Z6777,(R u72 Z385 72),(R u72 Z385 72)⟩,(R u96 Z1605 96),(R Z2785 u114 114),Z3852⟩,⟨⟨Z653,(R (R Z7145 u37 37) u101 101),Z653,Z653⟩,Z1977,(R (R Z3046 u115 115) u121 121),Z4162⟩,⟨⟨(R Z1119 u21 21),(R (R (R (R Z7660 u21 21) u37 37) u85 85) u101 101),(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z2224,(R (R Z3262 u111 111) u128 128),Z4374⟩,⟨(R u32 Z1420 32),(R u112 Z2390 112),Z3614,Z4598⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u3 3) u8 8),Z4666,(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,Z1502,(R (R u112 (R (R Z2487 u80 80) u111 111) 112) u128 128),Z3672⟩,⟨⟨Z512,Z6868,Z512,Z512⟩,(R u113 (R u65 Z1701 65) 113),(R Z2839 u115 115),Z3878⟩,⟨⟨Z735,(R (R Z7362 u37 37) u101 101),Z735,Z735⟩,(R u112 Z2064 112),Z3105,Z4220⟩,⟨⟨(R u32 Z1206 32),(R (R Z7683 u21 21) u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2260 48),Z3424,Z4450⟩⟩,⟨⟨⟨Z264,Z4718,Z264,Z264⟩,(R u96 Z1546 96),(R (R Z2676 u114 114) u115 115),Z3721⟩,⟨⟨Z565,(R (R Z6981 u21 21) u85 85),Z565,Z565⟩,(R (R (R Z1814 u67 67) u100 100) u115 115),(R Z2891 u128 128),Z4066⟩,⟨⟨(R u18 Z897 18),(R (R Z7427 u21 21) u85 85),(R u18 Z897 18),(R u18 Z897 18)⟩,Z2144,(R Z3157 u121 121),Z4270⟩,⟨⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R Z7770 u37 37) u101 101),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,Z2328,Z3460,Z4506⟩⟩,⟨⟨⟨Z320,(R Z5421 u100 100),Z320,Z320⟩,(R u32 Z1577 32),Z2748,Z3793⟩,⟨⟨Z618,(R (R Z7074 u37 37) u101 101),Z618,Z618⟩,Z1950,(R (R Z2997 u114 114) u121 121),Z4126⟩,⟨⟨Z1008,Z7483,Z1008,Z1008⟩,Z2200,Z3222,(R Z4330 u100 100)⟩,⟨⟨(R u25 Z1376 25),(R (R Z7808 u37 37) u101 101),(R u25 Z1376 25),(R u25 Z1376 25)⟩,(R u48 Z2362 48),Z3527,(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R u72 Z392 72),Z6790,(R u72 Z392 72),(R u72 Z392 72)⟩,Z1624,Z2795,Z3858⟩,⟨⟨(R Z666 u73 73),(R (R Z7295 u21 21) u85 85),(R Z666 u73 73),(R Z666 u73 73)⟩,Z2009,Z3052,Z4170⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R (R (R Z7664 u21 21) u37 37) u85 85) u101 101),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,Z2231,Z3323,Z4386⟩,⟨(R u32 Z1432 32),(R u48 Z2404 48),Z3618,Z4610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z4628,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,(R u96 Z1450 96),(R u48 Z2409 48),Z3637⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R (R Z6822 u21 21) u85 85),(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,(R u96 Z1643 96),Z2807,Z3863⟩,⟨⟨(R Z695 u16 16),(R (R Z7337 u21 21) u85 85),(R Z695 u16 16),(R Z695 u16 16)⟩,(R (R Z2025 u101 101) u111 111),Z3081,Z4186⟩,⟨⟨(R u19 Z1165 19),(R (R Z7670 u21 21) u85 85),(R u19 Z1165 19),(R u19 Z1165 19)⟩,(R Z2240 u111 111),Z3333,Z4406⟩⟩,⟨⟨⟨Z194,Z4682,Z194,Z194⟩,(R (R Z1518 u85 85) u89 89),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z3686⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z6873,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R Z1736 u50 50),Z2867,Z3883⟩,⟨⟨(R Z749 u16 16),Z7369,(R Z749 u16 16),(R Z749 u16 16)⟩,Z2083,Z3125,Z4232⟩,⟨⟨(R u96 Z1229 96),(R (R Z7733 u37 37) u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2280 112),Z3433,Z4470⟩⟩,⟨⟨⟨(R u72 Z276 72),Z4937,(R u72 Z276 72),(R u72 Z276 72)⟩,(R u96 Z1557 96),(R u49 Z2682 49),Z3760⟩,⟨⟨(R u74 Z593 74),(R (R Z7009 u37 37) u101 101),(R u74 Z593 74),(R u74 Z593 74)⟩,Z1825,Z2962,(R Z4082 u100 100)⟩,⟨⟨(R u19 Z941 19),(R (R Z7432 u21 21) u85 85),(R u19 Z941 19),(R u19 Z941 19)⟩,(R u74 Z2171 74),(R Z3182 u64 64),Z4286⟩,⟨⟨(R u25 (R u18 Z1312 18) 25),Z7776,(R u25 (R u18 Z1312 18) 25),(R u25 (R u18 Z1312 18) 25)⟩,(R Z2344 u111 111),Z3467,Z4522⟩⟩,⟨⟨⟨(R u72 Z336 72),(R (R Z6736 u21 21) u85 85),(R u72 Z336 72),(R u72 Z336 72)⟩,(R u32 Z1582 32),Z2774,Z3828⟩,⟨⟨Z633,(R (R Z7112 u21 21) u85 85),Z633,Z633⟩,Z1970,Z3018,Z4146⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R (R Z7651 u21 21) u85 85),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,Z2211,Z3248,Z4346⟩,⟨⟨(R (R Z1408 u83 83) u89 89),Z7828,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u112 Z2377 112),Z3555,(R Z4574 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4642,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1457 96),(R u48 Z2457 48),Z3644⟩,⟨⟨(R u74 Z498 74),(R (R Z6840 u37 37) u101 101),(R u74 Z498 74),(R u74 Z498 74)⟩,(R u96 Z1649 96),Z2822,Z3869⟩,⟨⟨(R u74 Z704 74),(R (R Z7341 u21 21) u85 85),(R u74 Z704 74),(R u74 Z704 74)⟩,Z2030,Z3092,Z4202⟩,⟨⟨Z1194,(R (R Z7674 u21 21) u85 85),Z1194,Z1194⟩,(R u48 Z2247 48),Z3351,Z4422⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),Z4692,(R (R Z218 u21 21) u37 37),(R (R Z218 u21 21) u37 37)⟩,(R u32 Z1522 32),Z2647,Z3704⟩,⟨⟨Z545,Z6930,Z545,Z545⟩,(R (R Z1763 u66 66) u114 114),Z2873,Z3915⟩,⟨⟨Z767,Z7386,Z767,Z767⟩,(R (R Z2109 u9 9) u57 57),Z3135,Z4246⟩,⟨⟨(R u96 Z1238 96),(R (R Z7747 u37 37) u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2295,Z3449,Z4482⟩⟩,⟨⟨⟨(R u72 Z289 72),Z5176,(R u72 Z289 72),(R u72 Z289 72)⟩,(R u96 Z1561 96),(R u113 Z2708 113),Z3764⟩,⟨⟨Z600,Z7022,Z600,Z600⟩,Z1840,(R (R Z2971 u50 50) u57 57),Z4098⟩,⟨⟨Z989,Z7451,Z989,Z989⟩,(R u74 Z2178 74),Z3191,Z4302⟩,⟨⟨(R u74 Z1352 74),Z7784,(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u48 Z2349 48),Z3495,Z4536⟩⟩,⟨⟨⟨(R u72 Z380 72),Z6770,(R u72 Z380 72),(R u72 Z380 72)⟩,(R u96 Z1602 96),(R Z2781 u114 114),Z3847⟩,⟨⟨Z646,(R (R Z7129 u37 37) u101 101),Z646,Z646⟩,(R Z1974 u101 101),Z3032,Z4156⟩,⟨⟨(R u18 Z1108 18),(R (R Z7656 u21 21) u85 85),(R u18 Z1108 18),(R u18 Z1108 18)⟩,Z2218,(R (R Z3258 u111 111) u128 128),Z4362⟩,⟨(R u32 Z1414 32),(R u112 Z2387 112),Z3589,(R Z4586 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4652,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,(R u25 Z1479 25),(R u112 Z2477 112),Z3654⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R (R Z6858 u37 37) u101 101),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R u49 (R u1 Z1675 1) 49),(R Z2834 u115 115),Z3875⟩,⟨⟨(R u74 Z716 74),Z7355,(R u74 Z716 74),(R u74 Z716 74)⟩,(R u48 Z2041 48),(R Z3101 u128 128),(R Z4214 u100 100)⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R Z7680 u21 21) u85 85),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,(R u48 Z2254 48),Z3361,Z4438⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4706,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,(R u32 Z1533 32),(R (R Z2652 u50 50) u51 51),Z3716⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R (R (R Z6974 u21 21) u37 37) u85 85) u101 101),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R (R Z1789 u3 3) u51 51),Z2885,Z4054⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z7424 u21 21) u85 85),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R (R Z2135 u73 73) u121 121),(R Z3152 u121 121),Z4258⟩,⟨⟨(R u96 Z1245 96),Z7763,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2314,Z3455,Z4494⟩⟩,⟨⟨⟨Z314,Z5383,Z314,Z314⟩,(R u32 Z1574 32),Z2742,Z3771⟩,⟨⟨(R u74 Z607 74),Z7059,(R u74 Z607 74),(R u74 Z607 74)⟩,Z1937,(R (R Z2993 u114 114) u121 121),Z4114⟩,⟨⟨(R u19 (R u18 Z993 18) 19),(R (R Z7465 u37 37) u101 101),(R u19 (R u18 Z993 18) 19),(R u19 (R u18 Z993 18) 19)⟩,(R u74 Z2182 74),(R Z3208 u128 128),Z4318⟩,⟨⟨(R u25 (R u19 Z1371 19) 25),(R (R Z7798 u37 37) u101 101),(R u25 (R u19 Z1371 19) 25),(R u25 (R u19 Z1371 19) 25)⟩,(R u48 Z2359 48),Z3503,Z4548⟩⟩,⟨⟨⟨(R u72 Z386 72),(R (R Z6781 u21 21) u85 85),(R u72 Z386 72),(R u72 Z386 72)⟩,(R u96 Z1606 96),Z2787,Z3854⟩,⟨⟨Z654,(R (R Z7146 u37 37) u101 101),Z654,Z654⟩,Z1996,(R (R Z3047 u115 115) u121 121),Z4164⟩,⟨⟨Z1137,(R (R (R (R Z7661 u21 21) u37 37) u85 85) u101 101),Z1137,Z1137⟩,Z2225,Z3317,Z4378⟩,⟨(R u32 Z1424 32),Z2399,Z3615,Z4600⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u3 3) u8 8),Z4668,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,Z1508,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3674⟩,⟨⟨Z518,Z6869,Z518,Z518⟩,(R u113 (R u65 Z1705 65) 113),Z2840,Z3879⟩,⟨⟨(R Z745 u16 16),Z7363,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u112 (R u72 Z2065 72) 112),Z3108,Z4222⟩,⟨⟨(R u32 Z1210 32),(R (R Z7684 u21 21) u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2261 48),Z3427,Z4454⟩⟩,⟨⟨⟨Z265,Z4722,Z265,Z265⟩,(R u96 Z1547 96),(R (R (R Z2677 u100 100) u114 114) u115 115),Z3735⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R (R Z6993 u37 37) u101 101),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,(R (R (R Z1815 u67 67) u100 100) u115 115),(R Z2892 u128 128),Z4070⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u50 50),(R (R Z7428 u21 21) u85 85),(R (R u18 (R Z905 u17 17) 18) u50 50),(R (R u18 (R Z905 u17 17) 18) u50 50)⟩,(R Z2159 u10 10),Z3158,(R Z4274 u100 100)⟩,⟨⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R Z7771 u37 37) u101 101),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,Z2331,Z3462,Z4508⟩⟩,⟨⟨⟨(R u72 Z328 72),(R Z5666 u100 100),(R u72 Z328 72),(R u72 Z328 72)⟩,(R u32 Z1578 32),Z2749,Z3806⟩,⟨⟨Z621,(R (R Z7108 u21 21) u85 85),Z621,Z621⟩,Z1962,Z2999,Z4130⟩,⟨⟨Z1034,(R (R (R (R Z7644 u21 21) u37 37) u85 85) u101 101),Z1034,Z1034⟩,Z2203,(R Z3233 u64 64),Z4334⟩,⟨⟨(R u19 Z1380 19),(R (R Z7809 u37 37) u101 101),(R u19 Z1380 19),(R u19 Z1380 19)⟩,(R u48 Z2363 48),Z3531,(R Z4558 u100 100)⟩⟩,⟨⟨⟨(R u72 Z395 72),Z6792,(R u72 Z395 72),(R u72 Z395 72)⟩,(R u32 Z1627 32),Z2796,Z3859⟩,⟨⟨(R Z669 u73 73),Z7305,(R Z669 u73 73),(R Z669 u73 73)⟩,Z2010,(R Z3075 u64 64),Z4174⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R (R (R Z7665 u21 21) u37 37) u85 85) u101 101),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,Z2235,Z3325,Z4390⟩,⟨(R u96 Z1440 96),(R u48 Z2405 48),Z3619,Z4614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4630,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1451 96),(R u48 Z2410 48),Z3639⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R (R Z6823 u21 21) u85 85),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,(R u96 Z1644 96),(R Z2810 u51 51),Z3864⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R (R Z7338 u21 21) u85 85),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,(R (R Z2027 u101 101) u111 111),Z3082,Z4190⟩,⟨⟨(R u19 Z1167 19),(R (R Z7671 u21 21) u85 85),(R u19 Z1167 19),(R u19 Z1167 19)⟩,(R Z2241 u111 111),Z3335,Z4410⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4686,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1519,Z2628,Z3697⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6878,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R Z1737 u50 50),Z2869,Z3884⟩,⟨⟨Z761,(R (R Z7375 u37 37) u101 101),Z761,Z761⟩,Z2084,(R Z3130 u57 57),Z4234⟩,⟨⟨(R u96 Z1232 96),Z7736,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2281 112),Z3434,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u72 Z277 72),Z4996,(R u72 Z277 72),(R u72 Z277 72)⟩,(R u96 Z1558 96),(R u49 Z2686 49),Z3761⟩,⟨⟨(R u74 Z594 74),(R (R Z7013 u37 37) u101 101),(R u74 Z594 74),(R u74 Z594 74)⟩,Z1826,Z2965,Z4086⟩,⟨⟨(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),(R (R Z7433 u21 21) u85 85),(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51)⟩,(R u74 Z2172 74),(R Z3184 u64 64),Z4290⟩,⟨⟨(R u25 Z1314 25),Z7780,(R u25 Z1314 25),(R u25 Z1314 25)⟩,(R (R Z2345 u101 101) u111 111),Z3488,Z4526⟩⟩,⟨⟨⟨Z341,Z6742,Z341,Z341⟩,(R u96 Z1599 96),Z2775,Z3829⟩,⟨⟨Z634,(R (R Z7113 u21 21) u85 85),Z634,Z634⟩,(R Z1971 u101 101),(R (R Z3023 u51 51) u57 57),(R Z4150 u100 100)⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R (R (R (R Z7652 u21 21) u37 37) u85 85) u101 101),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,Z2212,Z3250,Z4350⟩,⟨⟨(R (R Z1410 u83 83) u89 89),Z7835,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u112 Z2378 112),Z3559,(R Z4578 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4644,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,(R u96 Z1458 96),(R u48 Z2458 48),Z3647⟩,⟨⟨(R u74 Z501 74),Z6842,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u96 Z1652 96),Z2823,Z3872⟩,⟨⟨Z705,(R (R Z7342 u21 21) u85 85),Z705,Z705⟩,(R u48 Z2032 48),Z3093,Z4206⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z7676 u21 21) u85 85),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R u48 Z2248 48),Z3352,Z4426⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4694,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1523 32),Z2648,Z3706⟩,⟨⟨Z548,(R (R Z6934 u21 21) u85 85),Z548,Z548⟩,Z1765,Z2876,Z3923⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7392,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z2110,Z3139,Z4248⟩,⟨⟨(R u96 (R u72 Z1241 72) 96),Z7752,(R u96 (R u72 Z1241 72) 96),(R u96 (R u72 Z1241 72) 96)⟩,Z2302,Z3451,Z4486⟩⟩,⟨⟨⟨Z293,(R Z5248 u100 100),Z293,Z293⟩,Z1570,(R u113 Z2712 113),Z3765⟩,⟨⟨Z601,Z7027,Z601,Z601⟩,Z1843,Z2984,Z4102⟩,⟨⟨(R u19 (R u18 Z990 18) 19),(R (R Z7453 u37 37) u101 101),(R u19 (R u18 Z990 18) 19),(R u19 (R u18 Z990 18) 19)⟩,Z2179,Z3193,Z4306⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z7787,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u48 Z2350 48),Z3496,Z4538⟩⟩,⟨⟨⟨(R u72 Z382 72),Z6772,(R u72 Z382 72),(R u72 Z382 72)⟩,(R u96 Z1603 96),(R Z2782 u114 114),Z3848⟩,⟨⟨Z647,Z7133,Z647,Z647⟩,(R Z1975 u101 101),Z3035,Z4158⟩,⟨⟨(R u18 Z1112 18),(R (R Z7658 u21 21) u85 85),(R u18 Z1112 18),(R u18 Z1112 18)⟩,Z2219,(R (R Z3260 u111 111) u128 128),Z4366⟩,⟨(R u32 Z1418 32),(R u112 Z2388 112),Z3595,Z4590⟩⟩⟩,⟨⟨⟨⟨Z141,Z4654,Z141,Z141⟩,(R u25 Z1485 25),(R u112 Z2478 112),Z3656⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z6863,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R u49 (R u1 Z1679 1) 49),(R Z2835 u115 115),Z3876⟩,⟨⟨(R Z721 u80 80),Z7356,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u48 Z2047 48),(R Z3103 u128 128),(R Z4216 u100 100)⟩,⟨⟨Z1201,(R (R Z7681 u21 21) u85 85),Z1201,Z1201⟩,(R u48 Z2255 48),Z3372,Z4442⟩⟩,⟨⟨⟨Z247,Z4710,Z247,Z247⟩,(R u32 Z1534 32),Z2672,Z3718⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z6975 u21 21) u85 85),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R (R Z1791 u3 3) u51 51),(R Z2887 u128 128),Z4058⟩,⟨⟨(R u18 Z894 18),(R (R Z7425 u21 21) u85 85),(R u18 Z894 18),(R u18 Z894 18)⟩,Z2136,(R Z3153 u121 121),Z4262⟩,⟨⟨(R u96 (R u72 Z1247 72) 96),Z7768,(R u96 (R u72 Z1247 72) 96),(R u96 (R u72 Z1247 72) 96)⟩,(R Z2319 u37 37),Z3456,Z4498⟩⟩,⟨⟨⟨Z315,Z5385,Z315,Z315⟩,(R u32 Z1575 32),Z2743,Z3773⟩,⟨⟨Z611,(R (R Z7060 u37 37) u101 101),Z611,Z611⟩,Z1943,(R (R Z2994 u114 114) u121 121),Z4118⟩,⟨⟨(R u19 Z999 19),Z7469,(R u19 Z999 19),(R u19 Z999 19)⟩,Z2183,(R Z3210 u128 128),Z4322⟩,⟨⟨(R u25 (R u19 Z1374 19) 25),(R (R Z7801 u37 37) u101 101),(R u25 (R u19 Z1374 19) 25),(R u25 (R u19 Z1374 19) 25)⟩,(R u48 Z2360 48),Z3505,Z4550⟩⟩,⟨⟨⟨(R u72 Z389 72),Z6784,(R u72 Z389 72),(R u72 Z389 72)⟩,(R u96 Z1607 96),Z2789,Z3855⟩,⟨⟨Z660,(R (R Z7148 u37 37) u101 101),Z660,Z660⟩,(R Z2001 u37 37),(R (R Z3049 u115 115) u121 121),Z4166⟩,⟨⟨Z1141,(R (R (R (R Z7662 u21 21) u37 37) u85 85) u101 101),Z1141,Z1141⟩,Z2229,Z3318,(R Z4382 u100 100)⟩,⟨(R u32 Z1426 32),(R u48 Z2402 48),Z3616,Z4602⟩⟩⟩,⟨⟨⟨⟨(R Z165 u3 3),Z4670,(R Z165 u3 3),(R Z165 u3 3)⟩,(R (R Z1513 u85 85) u89 89),(R u113 Z2516 113),Z3675⟩,⟨⟨Z519,Z6870,Z519,Z519⟩,Z1712,Z2841,Z3880⟩,⟨⟨(R Z746 u16 16),Z7364,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u112 Z2070 112),Z3109,Z4226⟩,⟨⟨(R u32 Z1212 32),(R (R Z7685 u21 21) u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2269 112),Z3428,Z4458⟩⟩,⟨⟨⟨Z267,Z4726,Z267,Z267⟩,(R u96 Z1548 96),(R (R (R Z2678 u100 100) u114 114) u115 115),Z3756⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z6996,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,Z1820,Z2946,Z4074⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u50 50),(R (R Z7429 u21 21) u85 85),(R (R u18 (R Z906 u17 17) 18) u50 50),(R (R u18 (R Z906 u17 17) 18) u50 50)⟩,(R Z2162 u10 10),Z3163,(R Z4276 u100 100)⟩,⟨⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R Z7773 u37 37) u101 101),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,Z2340,Z3463,Z4510⟩⟩,⟨⟨⟨(R u72 Z330 72),Z5800,(R u72 Z330 72),(R u72 Z330 72)⟩,(R u32 Z1579 32),Z2750,Z3820⟩,⟨⟨Z622,(R (R Z7109 u21 21) u85 85),Z622,Z622⟩,Z1966,Z3005,Z4134⟩,⟨⟨Z1035,(R (R Z7645 u21 21) u85 85),Z1035,Z1035⟩,Z2204,(R Z3234 u64 64),Z4336⟩,⟨⟨Z1396,(R (R Z7814 u37 37) u101 101),Z1396,Z1396⟩,(R u48 Z2364 48),Z3540,(R Z4566 u100 100)⟩⟩,⟨⟨⟨(R u72 Z398 72),(R (R Z6819 u21 21) u85 85),(R u72 Z398 72),(R u72 Z398 72)⟩,(R u32 Z1629 32),Z2797,Z3860⟩,⟨⟨(R Z670 u73 73),(R (R Z7334 u21 21) u85 85),(R Z670 u73 73),(R Z670 u73 73)⟩,Z2013,(R Z3077 u64 64),Z4178⟩,⟨⟨(R Z1145 u85 85),(R (R (R (R Z7666 u21 21) u37 37) u85 85) u101 101),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R Z2236 u111 111),Z3326,Z4394⟩,⟨(R u96 Z1444 96),(R u48 Z2406 48),Z3620,Z4616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4634,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u96 Z1452 96),(R u48 Z2411 48),Z3641⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R (R Z6825 u21 21) u85 85),(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,(R u96 Z1645 96),Z2816,Z3866⟩,⟨⟨(R u74 Z702 74),(R (R Z7339 u21 21) u85 85),(R u74 Z702 74),(R u74 Z702 74)⟩,(R Z2028 u111 111),Z3086,Z4194⟩,⟨⟨(R Z1172 u21 21),(R (R Z7672 u21 21) u85 85),(R Z1172 u21 21),(R Z1172 u21 21)⟩,Z2242,Z3337,Z4414⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4688,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u32 Z1520 32),Z2645,Z3699⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6879,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R (R Z1761 u66 66) u100 100) u114 114),Z2870,Z3885⟩,⟨⟨Z762,Z7381,Z762,Z762⟩,(R (R Z2107 u9 9) u57 57),(R Z3131 u57 57),Z4238⟩,⟨⟨(R u96 (R u72 Z1235 72) 96),(R (R Z7741 u37 37) u101 101),(R u96 (R u72 Z1235 72) 96),(R u96 (R u72 Z1235 72) 96)⟩,(R u112 Z2287 112),Z3437,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u72 Z287 72),Z5158,(R u72 Z287 72),(R u72 Z287 72)⟩,(R u96 Z1559 96),(R u49 Z2692 49),Z3762⟩,⟨⟨(R u74 Z595 74),(R (R Z7015 u37 37) u101 101),(R u74 Z595 74),(R u74 Z595 74)⟩,Z1828,(R (R Z2968 u50 50) u57 57),Z4090⟩,⟨⟨(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51),(R (R Z7445 u37 37) u101 101),(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51)⟩,Z2176,Z3189,Z4294⟩,⟨⟨(R u25 (R u18 Z1316 18) 25),Z7782,(R u25 (R u18 Z1316 18) 25),(R u25 (R u18 Z1316 18) 25)⟩,(R (R Z2347 u101 101) u111 111),Z3489,Z4530⟩⟩,⟨⟨⟨Z346,Z6744,Z346,Z346⟩,(R u96 Z1600 96),Z2776,Z3830⟩,⟨⟨Z638,(R (R Z7114 u21 21) u85 85),Z638,Z638⟩,(R Z1972 u101 101),(R (R Z3025 u51 51) u57 57),(R Z4152 u100 100)⟩,⟨⟨Z1095,(R (R Z7653 u21 21) u85 85),Z1095,Z1095⟩,Z2214,Z3252,Z4354⟩,⟨⟨(R (R Z1412 u83 83) u89 89),Z7838,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u112 Z2385 112),Z3560,(R Z4582 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4646,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1463,(R u48 Z2461 48),Z3649⟩,⟨⟨(R u74 Z504 74),Z6851,(R u74 Z504 74),(R u74 Z504 74)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2827,Z3873⟩,⟨⟨(R u74 Z714 74),Z7353,(R u74 Z714 74),(R u74 Z714 74)⟩,(R u48 Z2035 48),Z3094,Z4210⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z7677 u21 21) u85 85),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,(R u48 Z2249 48),Z3357,(R Z4430 u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4698,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1530 32),(R (R Z2650 u50 50) u51 51),Z3708⟩,⟨⟨Z557,(R (R Z6972 u21 21) u85 85),Z557,Z557⟩,Z1770,Z2878,Z3951⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z7393,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R (R Z2133 u73 73) u121 121),Z3141,Z4250⟩,⟨⟨(R u96 Z1242 96),Z7754,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2307,Z3452,Z4490⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z5271 u100 100),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1572,(R u113 Z2718 113),Z3767⟩,⟨⟨(R u74 Z605 74),Z7028,(R u74 Z605 74),(R u74 Z605 74)⟩,Z1924,Z2985,Z4106⟩,⟨⟨(R u19 (R u18 Z991 18) 19),Z7455,(R u19 (R u18 Z991 18) 19),(R u19 (R u18 Z991 18) 19)⟩,(R u74 Z2180 74),Z3201,Z4310⟩,⟨⟨Z1360,Z7792,Z1360,Z1360⟩,(R u48 Z2351 48),Z3498,Z4542⟩⟩,⟨⟨⟨(R u72 Z383 72),Z6773,(R u72 Z383 72),(R u72 Z383 72)⟩,(R u96 Z1604 96),(R Z2783 u114 114),Z3849⟩,⟨⟨Z648,Z7141,Z648,Z648⟩,Z1976,Z3044,Z4160⟩,⟨⟨(R u18 Z1114 18),(R (R Z7659 u21 21) u85 85),(R u18 Z1114 18),(R u18 Z1114 18)⟩,Z2223,(R (R Z3261 u111 111) u128 128),Z4370⟩,⟨(R u32 Z1419 32),(R u112 Z2389 112),Z3613,Z4594⟩⟩⟩,⟨⟨⟨⟨Z161,Z4662,Z161,Z161⟩,(R Z1490 u21 21),(R u112 Z2481 112),Z3660⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z6866,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u113 (R u65 Z1695 65) 113),(R Z2836 u115 115),Z3877⟩,⟨⟨Z724,Z7360,Z724,Z724⟩,(R u112 Z2058 112),(R Z3104 u128 128),Z4218⟩,⟨⟨(R u32 Z1203 32),(R (R Z7682 u21 21) u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2259 48),Z3378,Z4446⟩⟩,⟨⟨⟨Z257,Z4714,Z257,Z257⟩,(R u32 Z1535 32),(R (R (R Z2675 u100 100) u114 114) u115 115),Z3719⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z6977 u21 21) u85 85),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R (R Z1812 u100 100) u115 115),(R Z2890 u128 128),Z4062⟩,⟨⟨(R u18 Z895 18),(R (R (R (R Z7426 u21 21) u37 37) u85 85) u101 101),(R u18 Z895 18),(R u18 Z895 18)⟩,Z2138,(R Z3156 u121 121),Z4266⟩,⟨⟨(R u25 Z1255 25),(R (R Z7769 u37 37) u101 101),(R u25 Z1255 25),(R u25 Z1255 25)⟩,Z2327,Z3458,Z4502⟩⟩,⟨⟨⟨Z316,Z5398,Z316,Z316⟩,(R u32 Z1576 32),Z2744,Z3774⟩,⟨⟨(R Z616 u80 80),(R (R Z7070 u21 21) u85 85),(R Z616 u80 80),(R Z616 u80 80)⟩,(R Z1948 u37 37),(R (R Z2996 u114 114) u121 121),Z4122⟩,⟨⟨(R u18 Z1005 18),Z7480,(R u18 Z1005 18),(R u18 Z1005 18)⟩,Z2189,Z3211,Z4326⟩,⟨⟨(R u25 (R u19 Z1375 19) 25),(R (R Z7804 u37 37) u101 101),(R u25 (R u19 Z1375 19) 25),(R u25 (R u19 Z1375 19) 25)⟩,(R u48 Z2361 48),Z3506,(R Z4554 u100 100)⟩⟩,⟨⟨⟨(R u72 Z391 72),Z6787,(R u72 Z391 72),(R u72 Z391 72)⟩,(R u96 Z1608 96),Z2791,Z3856⟩,⟨⟨(R Z665 u73 73),(R (R Z7151 u37 37) u101 101),(R Z665 u73 73),(R Z665 u73 73)⟩,Z2002,(R (R Z3051 u115 115) u121 121),Z4168⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R (R (R Z7663 u21 21) u37 37) u85 85) u101 101),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z2230,Z3319,(R Z4384 u100 100)⟩,⟨(R u32 Z1431 32),(R u48 Z2403 48),Z3617,Z4606⟩⟩⟩,⟨⟨⟨⟨(R u72 Z184 72),Z4674,(R u72 Z184 72),(R u72 Z184 72)⟩,(R (R Z1514 u85 85) u89 89),(R u113 Z2517 113),Z3680⟩,⟨⟨Z522,Z6871,Z522,Z522⟩,Z1723,(R Z2865 u64 64),Z3881⟩,⟨⟨(R Z747 u16 16),Z7367,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u112 (R u72 Z2071 72) 112),Z3115,Z4228⟩,⟨⟨(R u32 Z1216 32),(R (R Z7686 u21 21) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2274 112),Z3430,Z4462⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4730,(R Z270 u8 8),(R Z270 u8 8)⟩,(R u96 Z1549 96),(R (R Z2679 u100 100) u115 115),Z3758⟩,⟨⟨(R Z590 u16 16),Z6998,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1821,Z2958,Z4078⟩,⟨⟨(R (R u18 (R Z907 u17 17) 18) u50 50),(R (R Z7430 u21 21) u85 85),(R (R u18 (R Z907 u17 17) 18) u50 50),(R (R u18 (R Z907 u17 17) 18) u50 50)⟩,(R u74 Z2166 74),(R Z3179 u64 64),Z4278⟩,⟨⟨Z1307,(R (R Z7774 u37 37) u101 101),Z1307,Z1307⟩,(R (R Z2342 u101 101) u111 111),Z3464,(R Z4514 u100 100)⟩⟩,⟨⟨⟨(R u72 Z334 72),Z6725,(R u72 Z334 72),(R u72 Z334 72)⟩,(R u32 Z1580 32),Z2754,Z3823⟩,⟨⟨Z628,(R (R (R (R Z7110 u21 21) u37 37) u85 85) u101 101),Z628,Z628⟩,Z1967,Z3006,Z4138⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R (R Z7647 u21 21) u85 85),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,Z2205,(R Z3235 u64 64),Z4338⟩,⟨⟨Z1405,(R (R Z7817 u37 37) u101 101),Z1405,Z1405⟩,(R u112 Z2375 112),Z3542,(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R (R u72 Z400 72) u80 80),(R (R Z6820 u21 21) u85 85),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,(R u32 Z1636 32),Z2802,Z3861⟩,⟨⟨Z671,(R (R (R (R Z7335 u21 21) u37 37) u85 85) u101 101),Z671,Z671⟩,Z2022,(R Z3078 u64 64),Z4182⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R Z7667 u21 21) u85 85),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,(R Z2237 u111 111),Z3327,Z4398⟩,⟨(R u96 Z1445 96),(R u48 Z2407 48),Z3632,Z4618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26019 ok26019)
