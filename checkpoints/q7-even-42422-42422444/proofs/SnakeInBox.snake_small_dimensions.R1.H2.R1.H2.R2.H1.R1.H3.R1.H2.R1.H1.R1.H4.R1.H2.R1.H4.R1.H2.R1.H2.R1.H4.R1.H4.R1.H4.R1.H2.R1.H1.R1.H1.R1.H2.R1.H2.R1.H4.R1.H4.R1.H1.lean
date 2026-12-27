import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s22924 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6715371531134182948888) (lf 90117) (lf 90117)) (node (lf 65424633258023) (lf 8855392028460266979400) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215052822) (lf 6125012664882062114830) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1135045111048782010)) (node (node (lf 12147990681) (lf 9297996768450533867548) (lf 12147990681) (lf 12147990681)) (node (lf 12685107373) (lf 1107974029086474262) (lf 12685107373) (lf 12685107373)) (node (lf 6241820701) (lf 91269531746326) (lf 6241820701) (lf 6241820701)) (lf 3277083)) (node (node (lf 86441664369572614550798358) (lf 9297996769550045495326) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 179225630408775) (lf 127556906131560) (lf 179225630408775) (lf 179225630408775)) (node (lf 1908965) (lf 909834887874773028) (lf 1908965) (lf 1908965)) (lf 3342675)) (node (node (lf 3020201997) (lf 7895990184446622285868) (lf 3020201997) (lf 3020201997)) (node (lf 122609439694991) (lf 7748371178268217606156) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577880275) (lf 7748524331441874059332) (lf 16577880275) (lf 16577880275)) (lf 7600743184681767469072))) (node (node (node (lf 2751602693) (lf 8855401009271242670104) (lf 2751602693) (lf 2751602693)) (node (lf 9076653868811560468630) (lf 9372081028500401651824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 909824990793580558) (lf 5973401685) (lf 5973401685)) (lf 1153061708849987774)) (node (node (lf 1252047979033067543) (lf 8043735265026314502172) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341855) (lf 11006148641) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 108861718052886) (lf 8523604059) (lf 8523604059)) (lf 3211559)) (node (node (lf 1319057) (lf 8043744273325080887326) (lf 1319057) (lf 1319057)) (node (lf 5436416069) (lf 1108013062487457896) (lf 5436416069) (lf 5436416069)) (node (lf 1108013067185733798) (lf 909834888008990758) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3178857)) (node (node (lf 1450033) (lf 9298059828740921819182) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 7231925394598193938444) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 127556503011396) (lf 136905641074869) (lf 136905641074869)) (lf 7526983229984559317008))) (node (node (node (lf 15944059559941) (lf 6862945485923151052828) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416524441) (lf 945844441829752844) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 1126008768023805966) (lf 14564368537) (lf 14564368537)) (lf 3285391)) (node (node (lf 50029725442059) (lf 7600815249972386922526) (lf 50029725442059) (lf 50029725442059)) (node (lf 1056825) (lf 111062621102130) (lf 1056825) (lf 1056825)) (node (lf 14966972575) (lf 16778444822) (lf 14966972575) (lf 14966972575)) (lf 3522871)) (node (node (lf 100617059377319) (lf 8855220874082240544808) (lf 100617059377319) (lf 100617059377319)) (node (lf 13826097355) (lf 909805199449767948) (lf 13826097355) (lf 13826097355)) (node (lf 132506789159081) (lf 127554489745446) (lf 132506789159081) (lf 132506789159081)) (lf 3342709)) (node (node (lf 16174686377) (lf 7896107283534492270646) (lf 16174686377) (lf 16174686377)) (node (lf 133055269994707) (lf 1126007668377944076) (lf 133055269994707) (lf 133055269994707)) (node (lf 140204444672215) (lf 9076743949046417866822) (lf 140204444672215) (lf 140204444672215)) (lf 9297942718657935556624))) (node (node (node (lf 25840603766799) (lf 8043591149838238384156) (lf 25840603766799) (lf 25840603766799)) (node (lf 1126004373065261234) (lf 882794047180668942) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610245001371) (lf 16778379278) (lf 122610245001371) (lf 122610245001371)) (lf 3244303)) (node (node (lf 981886983952629915) (lf 7379517371482252951582) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105505) (lf 1107993269130674244) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 127553684439066) (lf 2105567) (lf 2105567)) (lf 3211591)) (node (node (lf 1044931881915957412) (lf 7896134297435675148328) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14027432077) (lf 82472767504396) (lf 14027432077) (lf 14027432077)) (node (lf 138554573095084) (lf 9002902918560800620594) (lf 138554573095084) (lf 138554573095084)) (lf 3441021)) (node (node (lf 11363716799950966136882) (lf 9298276005921082507318) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134704738771141) (lf 9002956940865608237068) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440295481) (lf 137454524383336) (lf 66528440295481) (lf 66528440295481)) (lf 8855391997673941401616)))) (node (node (node (node (lf 565253) (lf 7600842268271616311320) (lf 565253) (lf 565253)) (node (lf 93696104730989123407757334) (lf 9298122893429356281928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122609976631495) (lf 84671925010446) (lf 122609976631495) (lf 122609976631495)) (lf 1711438235534524476)) (node (node (lf 12080873624) (lf 7896107269240841109532) (lf 12080873624) (lf 12080873624)) (node (lf 16980091061) (lf 801725404724740122) (lf 16980091061) (lf 16980091061)) (node (lf 14832853205) (lf 7305712376390724501526) (lf 14832853205) (lf 14832853205)) (lf 3473693)) (node (node (lf 8191075032088930599054) (lf 7896107270340352737310) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893181639) (lf 1044950573076250706) (lf 13893181639) (lf 13893181639)) (node (lf 2007269) (lf 108862657576996) (lf 2007269) (lf 2007269)) (lf 3490133)) (node (node (lf 12684992677) (lf 7600878309163263246382) (lf 12684992677) (lf 12684992677)) (node (lf 1712209) (lf 9076536751577721241612) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 9076689904751377694788) (lf 16309182643) (lf 16309182643)) (lf 5829873768000938803216))) (node (node (node (lf 4899282961) (lf 6715326497336932417564) (lf 4899282961) (lf 4899282961)) (node (lf 8120639543) (lf 725162012774154252) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 1125997772907364366) (lf 5973385289) (lf 5973385289)) (lf 1056889)) (node (node (lf 12282224791) (lf 8855401011470265925660) (lf 12282224791) (lf 12282224791)) (node (lf 17114325179) (lf 1098968479837356068) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 13557219350) (lf 6376054815) (lf 6376054815)) (lf 3309867)) (node (node (lf 1315079681179164676) (lf 8855419026968287068190) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 119310502125765) (lf 16510099574) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129453998121) (lf 909835987520634918) (lf 62129453998121) (lf 62129453998121)) (lf 3342697)) (node (node (lf 3288703017) (lf 9298113871936450363438) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 8560090967907697573900) (lf 14027432081) (lf 14027432081)) (node (lf 9150688575524852891828) (lf 135253084520516) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 9297870661063897497616))) (node (node (node (lf 42334217805837) (lf 7895963154052764991516) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094124083) (lf 10805673996) (lf 4094124083) (lf 4094124083)) (node (lf 1794139) (lf 1098989369283215374) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 50031738740763) (lf 8855193846986918133790) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564857) (lf 17248436274) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 1125991176642805786) (lf 778321) (lf 778321)) (lf 3408193)) (node (node (lf 26940786663461) (lf 7379517376979811090472) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495245659191222284) (lf 9002650696090946486284) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 8855486620552901755048) (lf 135251071254566) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3277175)) (node (node (lf 168229171789875) (lf 9298086854736732602422) (lf 168229171789875) (lf 168229171789875)) (node (lf 48933972369477) (lf 108861046964236) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775308983) (lf 134153707094086) (lf 136905775308983) (lf 136905775308983)) (lf 9371765723749927010320))) (node (node (node (lf 9961448981879765196810) (lf 7896026204447548293148) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1126004372998078618) (lf 1044923633766301710) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003407855771) (lf 7231817313704694988822) (lf 138003407855771) (lf 138003407855771)) (lf 3457297)) (node (node (lf 51129237069837) (lf 8855256897381701435422) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459208065542299652) (lf 1157540566243360838) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 2105565) (lf 16778477594) (lf 2105565) (lf 2105565)) (lf 3408201)) (node (node (lf 3959808045) (lf 7896161319033439420456) (lf 3959808045) (lf 3959808045)) (node (lf 8117504253868195217548) (lf 6567734521552385032204) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 1044946176170590258) (lf 1974385) (lf 1974385)) (lf 3359103)) (node (node (lf 12148170917) (lf 8043699252721969889338) (lf 12148170917) (lf 12148170917)) (node (lf 14832804037) (lf 1126027459587538956) (lf 14832804037) (lf 14832804037)) (node (lf 136905775554777) (lf 1108019662308687988) (lf 136905775554777) (lf 136905775554777)) (lf 9298239956233342550032)))) (node (node (node (node (lf 1237135) (lf 9371765728147973521432) (lf 1237135) (lf 1237135)) (node (lf 105015642841255) (lf 9371909873022863589454) (lf 105015642841255) (lf 105015642841255)) (node (lf 118211661586583) (lf 8560027918612425900046) (lf 118211661586583) (lf 118211661586583)) (lf 9445872513900345000124)) (node (node (lf 116560313417880) (lf 9371846795140289593372) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228341815) (lf 945844442769276954) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 1125997773444235286) (lf 14832804045) (lf 14832804045)) (lf 3490079)) (node (node (lf 1318945) (lf 8043699237328807100446) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 1157560358258262098) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 115459727441956) (lf 16443547813) (lf 16443547813)) (lf 3318163)) (node (node (lf 1433647) (lf 9297978763947629002798) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 7305658327697637818380) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 1098989372907094084) (lf 66528305913909) (lf 66528305913909)) (lf 7895909104260166680592))) (node (node (node (lf 1006739467) (lf 7822131141761518780444) (lf 1006739467) (lf 1006739467)) (node (lf 8120639529) (lf 747686058225090572) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 9002893891570336563214) (lf 5973286937) (lf 5973286937)) (lf 2105593)) (node (node (lf 1253401) (lf 9150566931048665137180) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 945847192018108454) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 115458787917846) (lf 14967070935) (lf 14967070935)) (lf 3195187)) (node (node (lf 125355869667493) (lf 9298239963929923944478) (lf 125355869667493) (lf 125355869667493)) (node (lf 972891882211819716) (lf 137455328985121) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 136905372803303) (lf 9076689888258703278118) (lf 136905372803303) (lf 136905372803303)) (lf 3441009)) (node (node (lf 7583703057) (lf 9371909855430677545006) (lf 7583703057) (lf 7583703057)) (node (lf 50033618231379) (lf 1125997772773146636) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511255) (lf 1044946177512767558) (lf 69827109511255) (lf 69827109511255)) (lf 7600815242275805528080))) (node (node (node (lf 94568470151309) (lf 6862963500321660567580) (lf 94568470151309) (lf 94568470151309)) (node (lf 11584834534455804051482) (lf 1107974028415385612) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 138003542139091) (lf 9002956941965119864846) (lf 138003542139091) (lf 138003542139091)) (lf 3514795)) (node (node (lf 10404369013426366930954) (lf 8043555122140730982430) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1548473) (lf 111063829061700) (lf 1548473) (lf 1548473)) (node (lf 729169) (lf 107762474844186) (lf 729169) (lf 729169)) (lf 3522881)) (node (node (lf 7046766631) (lf 9371765736944066543656) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082829) (lf 6051207673089068548108) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517069) (lf 7305793456577180106802) (lf 16980517069) (lf 16980517069)) (lf 3449251)) (node (node (lf 133603213615283) (lf 9150539923744552026166) (lf 133603213615283) (lf 133603213615283)) (node (lf 12544308438262711230532) (lf 945866981818122252) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9372063017957968363702) (lf 1126035160061362246) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 7822320286348798918672))) (node (node (node (lf 13892722831) (lf 9371765730346996776988) (lf 13892722831) (lf 13892722831)) (node (lf 8389107771) (lf 137449759162382) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675162) (lf 9002704744784033169430) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293463)) (node (node (lf 10537361549) (lf 7379535385880762466334) (lf 10537361549) (lf 10537361549)) (node (lf 1026937276964864197) (lf 17248600134) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1777825) (lf 91270471270436) (lf 1777825) (lf 1777825)) (lf 3359055)) (node (node (lf 483373) (lf 9371900844932887904296) (lf 483373) (lf 483373)) (node (lf 12322848423588720590862) (lf 84671790792716) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16175145169) (lf 137452510920754) (lf 16175145169) (lf 16175145169)) (lf 3473791)) (node (node (lf 16443187381) (lf 9150566947541339553850) (lf 16443187381) (lf 16443187381)) (node (lf 1761367) (lf 1126034056657403916) (lf 1761367) (lf 1761367)) (node (lf 9445854496202495295672) (lf 16778936402) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 7895909108658213191704)))) (node (node (node (node (lf 1630359) (lf 7896107267041817853976) (lf 1630359) (lf 1630359)) (node (lf 9076653869361651925158) (lf 9372026969911710318676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 9002758783581515202574) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204578889919)) (node (node (lf 47832447000599) (lf 8043708243428550230044) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309023) (lf 137449759260698) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 107762206408726) (lf 14832738461) (lf 14832738461)) (lf 3260709)) (node (node (lf 270353) (lf 7896161313535881281566) (lf 270353) (lf 270353)) (node (lf 4899528773) (lf 15570313320) (lf 4899528773) (lf 4899528773)) (node (lf 15638257831) (lf 135250937036836) (lf 15638257831) (lf 15638257831)) (lf 3473761)) (node (node (lf 96768768655502) (lf 7600959373956556062766) (lf 96768768655502) (lf 96768768655502)) (node (lf 5436416017) (lf 91268860657676) (lf 5436416017) (lf 5436416017)) (node (lf 1675407238955171892) (lf 115461874925636) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 6198817656675055681552))) (node (node (node (lf 122891) (lf 9150296715071022415900) (lf 122891) (lf 122891)) (node (lf 16711622839) (lf 891801246301208588) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 8560181040999756775438) (lf 16711885015) (lf 16711885015)) (lf 3195139)) (node (node (lf 1269787) (lf 9372080982320913285148) (lf 1269787) (lf 1269787)) (node (lf 516145) (lf 1107976778603741222) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 9076843001849941131286) (lf 14967038159) (lf 14967038159)) (lf 3424565)) (node (node (lf 30239724216359) (lf 6715398561528040243240) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874766045380) (lf 6051171644292049518604) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 128108608430249) (lf 1107996570148585510) (lf 128108608430249) (lf 128108608430249)) (lf 3539313)) (node (node (lf 11879686313) (lf 9372080992216517935150) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596499) (lf 8560172032700990390284) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684412239320891446) (lf 137452511084614) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 7895981161854204739600))) (node (node (node (lf 918828892453732493) (lf 7895990175650529263644) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 138001528610995) (lf 738678859104550926) (lf 138001528610995) (lf 138001528610995)) (node (lf 122610245066955) (lf 9003056021156922195982) (lf 122610245066955) (lf 122610245066955)) (lf 3211529)) (node (node (lf 120409073885339) (lf 7895990176750040891422) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515681) (lf 13154656324) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 108861986488346) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260741)) (node (node (lf 128104447402149) (lf 7896107275837910876200) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832738507) (lf 7305586270103599759372) (lf 14832738507) (lf 14832738507)) (node (lf 16980418733) (lf 909835988325941298) (lf 16980418733) (lf 16980418733)) (lf 3219847)) (node (node (lf 133053390700723) (lf 9150548930943806783542) (lf 133053390700723) (lf 133053390700723)) (node (lf 14832804051) (lf 1107996568403755020) (lf 14832804051) (lf 14832804051)) (node (lf 9372058511608756486326) (lf 137453047988306) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 9298059812248247402512))) (node (node (node (lf 5436219409) (lf 7896044218846057807900) (lf 5436219409) (lf 5436219409)) (node (lf 4094009373) (lf 1157533965952270358) (lf 4094009373) (lf 4094009373)) (node (lf 8389369947) (lf 7305649325995941199894) (lf 8389369947) (lf 8389369947)) (lf 3473689)) (node (node (lf 17044242358287) (lf 7896044219945569435678) (lf 17044242358287) (lf 17044242358287)) (node (lf 125358554316997) (lf 1157560357452955718) (lf 125358554316997) (lf 125358554316997)) (node (lf 1892581) (lf 97867541135396) (lf 1892581) (lf 1892581)) (lf 3195219)) (node (node (lf 385035) (lf 9371909852132142661672) (lf 385035) (lf 385035)) (node (lf 114912858300559) (lf 6567779557548658819084) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846332147) (lf 134152364916786) (lf 16846332147) (lf 16846332147)) (lf 5829855753602429288464)) (node (node (lf 1499191) (lf 7896134315027861192776) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 909809597630562318) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578660539) (lf 135256305746036) (lf 140204578660539) (lf 140204578660539)) (lf 7600770210677578252312))))) (node (node (node (node (node (lf 17314168836) (lf 8855193843688383250456) (lf 17314168836) (lf 17314168836)) (node (lf 65424633258007) (lf 9298113886230101524552) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748167) (lf 7231817309306648477710) (lf 119311441748167) (lf 119311441748167)) (lf 1144052310303523002)) (node (node (lf 14295474329) (lf 9371783744745506291740) (lf 14295474329) (lf 14295474329)) (node (lf 12685107357) (lf 1157560354231730198) (lf 12685107357) (lf 12685107357)) (node (lf 8389369933) (lf 9002758787979561713686) (lf 8389369933) (lf 8389369933)) (lf 3375389)) (node (node (lf 86441664369572614550798350) (lf 9371783745845017919518) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 179226167279687) (lf 1654945) (lf 179226167279687) (lf 179226167279687)) (node (lf 16443580645) (lf 8560172045895129923620) (lf 16443580645) (lf 16443580645)) (lf 3391829)) (node (node (lf 11068316686594672459788) (lf 8043618180232095678508) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122609439662223) (lf 8560027917512914272268) (lf 122609439662223) (lf 122609439662223)) (node (lf 16577880243) (lf 8560181070686570725444) (lf 16577880243) (lf 16577880243)) (lf 7822104113566684741648))) (node (node (node (lf 2751668229) (lf 9298239960631389061144) (lf 2751668229) (lf 2751668229)) (node (lf 3825655861) (lf 88520082333708) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 7748434229762512535566) (lf 5973401673) (lf 5973401673)) (lf 2105473)) (node (node (lf 1252047979033116695) (lf 8855392004271011168284) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325111) (lf 11007172644) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 9002902903167637831702) (lf 6376087583) (lf 6376087583)) (lf 3260711)) (node (node (lf 1351717) (lf 8855401012569777553438) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 1108013060339974248) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 107763280150566) (lf 1908841) (lf 1908841)) (lf 3211625)) (node (node (lf 3288719401) (lf 9298086850338686091310) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 7305712370893166362636) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040563618513108) (lf 9003056050843736145988) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 7822131135164449013776))) (node (node (node (lf 24740957921293) (lf 7379454319987958022172) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622825) (lf 945832896219463692) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 945866981952339982) (lf 16711885001) (lf 16711885001)) (lf 3293443)) (node (node (lf 50031738724379) (lf 7822176178857304195102) (lf 50031738724379) (lf 50031738724379)) (node (lf 401441) (lf 111062620839986) (lf 401441) (lf 401441)) (node (lf 17114587295) (lf 1126035156840136726) (lf 17114587295) (lf 17114587295)) (lf 3391803)) (node (node (lf 15503532199) (lf 9150368779262130241576) (lf 15503532199) (lf 15503532199)) (node (lf 14631403723) (lf 7748272099076415275020) (lf 14631403723) (lf 14631403723)) (node (lf 136904835670185) (lf 9003056034351061729318) (lf 136904835670185) (lf 136904835670185)) (lf 3162487)) (node (node (lf 1466419) (lf 9298059833138968330294) (lf 1466419) (lf 1466419)) (node (lf 133055538430163) (lf 909835985775804428) (lf 133055538430163) (lf 133055538430163)) (node (lf 140204444672183) (lf 127556637229126) (lf 140204444672183) (lf 140204444672183)) (lf 7379517363785671557136))) (node (node (node (lf 43432789811215) (lf 6863008536317934354460) (lf 43432789811215) (lf 43432789811215)) (node (lf 9224227824150620029082) (lf 891801246435426318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003676356763) (lf 9076897040647423164430) (lf 138003676356763) (lf 138003676356763)) (lf 3293455)) (node (node (lf 119859250954395) (lf 7600878300367170224158) (lf 119859250954395) (lf 119859250954395)) (node (lf 9445588753034933305504) (lf 137452108128324) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 9003056027753991962650) (lf 1826977) (lf 1826977)) (lf 3260743)) (node (node (lf 1044936279962468516) (lf 8855364989270316662824) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14832738501) (lf 9002686724887965515788) (lf 14832738501) (lf 14832738501)) (node (lf 131956697825452) (lf 9076689894855773044786) (lf 131956697825452) (lf 131956697825452)) (lf 3473789)) (node (node (lf 101716973740197) (lf 9372062982216054931510) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564368581) (lf 9076743917160580661260) (lf 14564368581) (lf 14564368581)) (node (lf 113643749955258445145505848) (lf 16376217716) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9298113855443775946768)))) (node (node (node (node (lf 2483134469) (lf 7896026202248525037592) (lf 2483134469) (lf 2483134469)) (node (lf 101717107957927) (lf 9298239987019668127816) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068499) (lf 1125984578767634446) (lf 135804653068499) (lf 135804653068499)) (lf 1711438235534327868)) (node (node (lf 14228357272) (lf 8043681221830785957916) (lf 14228357272) (lf 14228357272)) (node (lf 12684992669) (lf 882794047985975322) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 909824991330451478) (lf 14832853197) (lf 14832853197)) (lf 3490077)) (node (node (lf 8191210140627843104918) (lf 8043681222930297585694) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127008023060679) (lf 14094180434) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876165) (lf 9076689887159191650340) (lf 1876165) (lf 1876165)) (lf 3359063)) (node (node (lf 11611185293) (lf 7822239238048180518958) (lf 11611185293) (lf 11611185293)) (node (lf 5436465229) (lf 1125990076191637516) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 945866985576218692) (lf 2007157) (lf 2007157)) (lf 6198808649475800924176))) (node (node (node (lf 4899282969) (lf 6862900449926877265948) (lf 4899282969) (lf 4899282969)) (node (lf 3825639449) (lf 725164211797442572) (lf 3825639449) (lf 3825639449)) (node (lf 8120901717) (lf 7305793436785970806798) (lf 8120901717) (lf 8120901717)) (lf 1056881)) (node (node (lf 118209782210711) (lf 9298122869240100470812) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 882796797234806822) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 1098989369820086294) (lf 8523604047) (lf 8523604047)) (lf 3391789)) (node (node (lf 1315079681447600132) (lf 9150566932148176764958) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 128106595147973) (lf 17248993398) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 8560181054193896308774) (lf 66527500509225) (lf 66527500509225)) (lf 3285391)) (node (node (lf 3288702993) (lf 9371900848231422787630) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 97865930522636) (lf 16174948553) (lf 16174948553)) (node (lf 9298262528114529304756) (lf 16778821700) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 6420223621556246741008))) (node (node (node (lf 81000834017446539126980612) (lf 8043537106642709839900) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4094124059) (lf 17248124940) (lf 4094124059) (lf 4094124059)) (node (lf 51133398278171) (lf 1107996568537972750) (lf 51133398278171) (lf 51133398278171)) (lf 3416479)) (node (node (lf 50031738707979) (lf 9297915704756752678942) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564849) (lf 137450900168754) (lf 1564849) (lf 1564849)) (node (lf 778273) (lf 7305712378589747757082) (lf 778273) (lf 778273)) (lf 3440961)) (node (node (lf 2751782949) (lf 7822239234749645635624) (lf 2751782949) (lf 2751782949)) (node (lf 12249052440094493409292) (lf 9076437672385918910476) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9150634525732254580904) (lf 16778575910) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342711)) (node (node (lf 168229171806259) (lf 9371873831031705026614) (lf 168229171806259) (lf 168229171806259)) (node (lf 51132995625029) (lf 9002902897670079692812) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204310421719) (lf 135253218738246) (lf 140204310421719) (lf 140204310421719)) (lf 7896044212248988041232))) (node (node (node (lf 9961593097067841052682) (lf 8043600157037493141532) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4094124085) (lf 10805690382) (lf 4094124085) (lf 4094124085)) (node (lf 138003407790235) (lf 7305604289999667413014) (lf 138003407790235) (lf 138003407790235)) (lf 3490065)) (node (node (lf 10478020867438799962124) (lf 9150404802561591132190) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1459212463588810756) (lf 1044943976006484038) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1810593) (lf 9076897047244492931098) (lf 1810593) (lf 1810593)) (lf 3391821)) (node (node (lf 3154485259) (lf 8855392010868080934952) (lf 3154485259) (lf 3154485259)) (node (lf 1695823) (lf 7305604284502109274124) (lf 1695823) (lf 1695823)) (node (lf 1657395039200477232) (lf 13557448754) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3383707)) (node (node (lf 134702322573477) (lf 8043708259921224646714) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443482325) (lf 134149814779916) (lf 16443482325) (lf 16443482325)) (node (lf 136905641238745) (lf 137455463907446) (lf 136905641238745) (lf 136905641238745)) (lf 5829873772398985314328)))) (node (node (node (node (lf 1368207) (lf 8043618169236979400728) (lf 1368207) (lf 1368207)) (node (lf 135801968418983) (lf 9372081009808703979598) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 90169483231246) (lf 135804116164759) (lf 135804116164759)) (lf 1720445434923302974)) (node (node (lf 1237015) (lf 8043699236229295472668) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 1157540563290570778) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 7305793441184017317910) (lf 16980353237) (lf 16980353237)) (lf 3522847)) (node (node (lf 270367) (lf 7896134291938117009438) (lf 270367) (lf 270367)) (node (lf 1035945575865450695) (lf 137453047652434) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15369543845) (lf 127554355527716) (lf 15369543845) (lf 15369543845)) (lf 3375457)) (node (node (lf 3154436111) (lf 7896044228741662457902) (lf 3154436111) (lf 3154436111)) (node (lf 7583965261) (lf 909818393589497868) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 1107996572161851460) (lf 68727329169461) (lf 68727329169461)) (lf 8043483056850111528976))) (node (node (node (lf 1812045835) (lf 7895918118056491204636) (lf 1812045835) (lf 1812045835)) (node (lf 8120639513) (lf 801729253753634828) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 9076680867865308987406) (lf 8120901657) (lf 8120901657)) (lf 2105585)) (node (node (lf 10330573028833030774806) (lf 9298140883638609985564) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 17114325151) (lf 1157552658723962918) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 9076743922658138800150) (lf 14967070927) (lf 14967070927)) (lf 3277107)) (node (node (lf 125356406538405) (lf 9372026940224896368670) (lf 125356406538405) (lf 125356406538405)) (node (lf 1044949476249747652) (lf 137455329091700) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132506789404841) (lf 945866983562952742) (lf 132506789404841) (lf 132506789404841)) (lf 3457393)) (node (node (lf 11879702701) (lf 9150666020136072118318) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157846528083) (lf 7305793435686459179020) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827109511223) (lf 13557612614) (lf 69827109511223) (lf 69827109511223)) (lf 7895963147455695224848))) (node (node (node (lf 112160656195725) (lf 9297933718055750565916) (lf 112160656195725) (lf 112160656195725)) (node (lf 138001394393267) (lf 1107962482805096460) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439131) (lf 9076743918260092289038) (lf 121510733439131) (lf 121510733439131)) (lf 3547567)) (node (node (lf 10404369013426501148682) (lf 6715398556030482104350) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548449) (lf 945863684692525124) (lf 1548449) (lf 1548449)) (node (lf 1056857) (lf 9076680874462378754074) (lf 1056857) (lf 1056857)) (lf 3547567)) (node (node (lf 7046766629) (lf 8043618178033072422952) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849541) (lf 6124994649384040972300) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980517037) (lf 7748515314347014651954) (lf 16980517037) (lf 16980517037)) (lf 3506553)) (node (node (lf 102266796671155) (lf 9298113876334496874550) (lf 102266796671155) (lf 102266796671155)) (node (lf 119311307530437) (lf 1044946173620453388) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372063017957968232630) (lf 14094516306) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 7896107262643771342864))) (node (node (node (lf 13892837519) (lf 7379535384781250838556) (lf 13892837519) (lf 13892837519)) (node (lf 4094074925) (lf 747686058896179222) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029609626) (lf 9076491721079005593622) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326231)) (node (node (lf 14832345243) (lf 7527109338470707314718) (lf 14832345243) (lf 14832345243)) (node (lf 116561924391109) (lf 1107994367903711265) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105553) (lf 1125991177313894436) (lf 2105553) (lf 2105553)) (lf 3457359)) (node (node (lf 368651) (lf 8855401018067335692328) (lf 368651) (lf 368651)) (node (lf 1504253957957607438) (lf 9002704739286475030540) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 16175145137) (lf 115460666966066) (lf 16175145137) (lf 16175145137)) (lf 3506559)) (node (node (lf 16443220149) (lf 9298140900131284402234) (lf 16443220149) (lf 16443220149)) (node (lf 48934106587207) (lf 5682272792713718054926) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204713140467) (lf 134155988795496) (lf 140204713140467) (lf 140204713140467)) (lf 8043483061248158040088)))) (node (node (node (node (lf 1630375) (lf 8855337958876459368472) (lf 1630375) (lf 1630375)) (node (lf 9076653869361651925142) (lf 9372081013107238862932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 9076545759876487626766) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204578693311)) (node (node (lf 47832447049751) (lf 8855364982673246896156) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 882795697723179044) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 9076680872263355498518) (lf 1826911) (lf 1826911)) (lf 3309861)) (node (node (lf 1319071) (lf 8043735266125826129950) (lf 1319071) (lf 1319071)) (node (lf 5436416071) (lf 17248878696) (lf 5436416071) (lf 5436416071)) (node (lf 16577781959) (lf 16778559524) (lf 16577781959) (lf 16577781959)) (lf 3490145)) (node (node (lf 104465417232526) (lf 7822320302841473335342) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965201) (lf 9002758782482003574796) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576181) (lf 9002956971651933814852) (lf 139104664576181) (lf 139104664576181)) (lf 6346391609265000529936))) (node (node (node (lf 221195) (lf 9297870667660967264284) (lf 221195) (lf 221195)) (node (lf 12416622761) (lf 891789700690919436) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 108861181181966) (lf 14564384921) (lf 14564384921)) (lf 3219847)) (node (node (lf 17044376608779) (lf 6420223629252828135454) (lf 17044376608779) (lf 17044376608779)) (node (lf 516129) (lf 137450094862374) (lf 516129) (lf 516129)) (node (lf 17114587351) (lf 1126027460258627606) (lf 17114587351) (lf 17114587351)) (lf 3506485)) (node (node (lf 161631296618535) (lf 7379481348182792060968) (lf 161631296618535) (lf 161631296618535)) (node (lf 120410416455883) (lf 6124958620587021942796) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108474212521) (lf 137452510822438) (lf 128108474212521) (lf 128108474212521)) (lf 3178869)) (node (node (lf 11879686289) (lf 9371765743541136310324) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 107761535320076) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537855774774) (lf 8560235114981610897478) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 6715398548333900709904))) (node (node (node (lf 1171471) (lf 8043564128240474112028) (lf 1171471) (lf 1171471)) (node (lf 138001528610971) (lf 747686058359308302) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003676356819) (lf 9076842997451894620174) (lf 138003676356819) (lf 138003676356819)) (lf 3293449)) (node (node (lf 120409073901723) (lf 9297942726354516951070) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105529) (lf 17248583748) (lf 2105529) (lf 2105529)) (node (lf 1827037) (lf 9076689881661633511450) (lf 1827037) (lf 1827037)) (lf 3293509)) (node (node (lf 128105521160357) (lf 8855337967672552390696) (lf 128105521160357) (lf 128105521160357)) (node (lf 121509793849485) (lf 909809597496344588) (lf 121509793849485) (lf 121509793849485)) (node (lf 15369609389) (lf 7748524321546269409330) (lf 15369609389) (lf 15369609389)) (lf 3375485)) (node (node (lf 1482805) (lf 9371909859828724056118) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 137452510609420) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 15570911336) (lf 2039929) (lf 2039929)) (lf 7896125277042280857616))) (node (node (node (lf 82209907429036952849072140) (lf 8043618171436002656284) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107757) (lf 1157540563022135318) (lf 8389107757) (lf 8389107757)) (node (lf 6241869853) (lf 90170020102166) (lf 6241869853) (lf 6241869853)) (lf 3490073)) (node (node (lf 34636696870935) (lf 8043618172535514284062) (lf 34636696870935) (lf 34636696870935)) (node (lf 1630279) (lf 137452241600545) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 9002812838871671652388) (lf 1990885) (lf 1990885)) (lf 3227987)) (node (node (lf 483339) (lf 9298239969427482083368) (lf 483339) (lf 483339)) (node (lf 114912858267791) (lf 7231862344203410636812) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662547) (lf 135251876560946) (lf 16443662547) (lf 16443662547)) (lf 6420151563962208682000)) (node (node (lf 31339772796967) (lf 8855365006862502707272) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003799) (lf 82472901722126) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144052860663513306) (lf 16779214964) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 7895918115857467949080))))) (node (node (node (node (node (lf 106501) (lf 9297915701458217795608) (lf 106501) (lf 106501)) (node (lf 65424633159703) (lf 8855401035659521736776) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 7305604285601620901902) (lf 135804250415315) (lf 135804250415315)) (lf 2072701)) (node (node (lf 14295670937) (lf 7600959364060951412764) (lf 14295670937) (lf 14295670937)) (node (lf 16980091067) (lf 801725399423000602) (lf 16980091067) (lf 16980091067)) (node (lf 6241755165) (lf 1125991176374370326) (lf 6241755165) (lf 6241755165)) (lf 3391773)) (node (node (lf 86441664369572614550765582) (lf 7600959365160463040542) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 179226167328839) (lf 2105546) (lf 179226167328839) (lf 179226167328839)) (node (lf 15638241477) (lf 107763145932836) (lf 15638241477) (lf 15638241477)) (lf 3424597)) (node (node (lf 11879686309) (lf 6863008546213539004462) (lf 11879686309) (lf 11879686309)) (node (lf 8191291231262545068174) (lf 90169349013516) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315731) (lf 108864805060676) (lf 16846315731) (lf 16846315731)) (lf 7895891089861657165840))) (node (node (node (lf 2751668241) (lf 6198817663272125448220) (lf 2751668241) (lf 2751668241)) (node (lf 3825655849) (lf 134151224172660) (lf 3825655849) (lf 3825655849)) (node (lf 8120901719) (lf 97866064740366) (lf 8120901719) (lf 8120901719)) (lf 1056895)) (node (node (lf 118208171548823) (lf 9371900838335818137628) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325103) (lf 11006910500) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 9076689879462610255894) (lf 6376054863) (lf 6376054863)) (lf 3309863)) (node (node (lf 1315079681447624741) (lf 9298122870339612098590) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 99135754527527676485877828) (lf 137454524047464) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 9076680881059448520742) (lf 66528037642313) (lf 66528037642313)) (lf 3260777)) (node (node (lf 3288719377) (lf 9371873826633658515502) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 909824990659362828) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040563618513076) (lf 9076843027138708570180) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 7895918111459421437968))) (node (node (node (lf 42333143965709) (lf 7600815248872875294748) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622809) (lf 1157540562351046668) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 1044946173754671118) (lf 14564270233) (lf 14564270233)) (lf 3318163)) (node (node (lf 32437673615371) (lf 7895963155152276619294) (lf 32437673615371) (lf 32437673615371)) (node (lf 96718788214909369626001440) (lf 945853789087875122) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 90170288537626) (lf 778333) (lf 778333)) (lf 3350935)) (node (node (lf 1035927981531660455) (lf 9297942731852075089960) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14631420107) (lf 8559928838321111941132) (lf 14631420107) (lf 14631420107)) (node (lf 9150666052579048063176) (lf 1126027461332369446) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211639)) (node (node (lf 32439284441139) (lf 9371846809433940754486) (lf 32439284441139) (lf 32439284441139)) (node (lf 133055538446547) (lf 7748524300655548481548) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905775440087) (lf 9003056051943247773766) (lf 136905775440087) (lf 136905775440087)) (lf 7896026197850478526480))) (node (node (node (lf 43433863553039) (lf 7379517370382741323804) (lf 43433863553039) (lf 43433863553039)) (node (lf 1126004373065261210) (lf 141300801323022) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003407855819) (lf 1126034056791621646) (lf 138003407855819) (lf 138003407855819)) (lf 3375377)) (node (node (lf 119859250970779) (lf 7822239229252087496734) (lf 119859250970779) (lf 119859250970779)) (node (lf 1613893) (lf 111063963279430) (lf 1613893) (lf 1613893)) (node (lf 1810649) (lf 134150754304026) (lf 1810649) (lf 1810649)) (lf 3293511)) (node (node (lf 1044936280432255142) (lf 9298086847040151207976) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 13758931085) (lf 9076473701182937939980) (lf 13758931085) (lf 13758931085)) (node (lf 138554572898476) (lf 1126008770439725106) (lf 138554572898476) (lf 138554572898476)) (lf 3506557)) (node (node (lf 12416622771) (lf 9372080996614564446262) (lf 12416622771) (lf 12416622771)) (node (lf 16443449557) (lf 127552744914956) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955257345633878072) (lf 16510435446) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 8043744265628499492880)))) (node (node (node (node (lf 4630618117) (lf 8855256894083166552088) (lf 4630618117) (lf 4630618117)) (node (lf 101717107957911) (lf 8855392031758801862734) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631447) (lf 7231862345302922264590) (lf 122609976631447) (lf 122609976631447)) (lf 14020102025498824769596)) (node (node (lf 14228553880) (lf 8855337961075482624028) (lf 14228553880) (lf 14228553880)) (node (lf 16980091053) (lf 891801247240732698) (lf 16980091053) (lf 16980091053)) (node (lf 16980353243) (lf 7748434234160559046678) (lf 16980353243) (lf 16980353243)) (lf 3359007)) (node (node (lf 8191210140627843104910) (lf 8855337962174994251806) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503794375) (lf 17248698450) (lf 15503794375) (lf 15503794375)) (node (lf 1876133) (lf 13557334052) (lf 1876133) (lf 1876133)) (lf 3424599)) (node (node (lf 12684992653) (lf 7896026214343152943150) (lf 12684992653) (lf 12684992653)) (node (lf 5436465225) (lf 6567788564747913576460) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867093) (lf 1044946177378549828) (lf 68727597867093) (lf 68727597867093)) (lf 6862891436130552741904))) (node (node (node (lf 1188989886728896516) (lf 7379409283991684235292) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 8120639541) (lf 738678858970333196) (lf 8120639541) (lf 8120639541)) (node (lf 5973385241) (lf 909834886398377998) (lf 5973385241) (lf 5973385241)) (lf 2105599)) (node (node (lf 14429905047) (lf 9371909845535072895004) (lf 14429905047) (lf 14429905047)) (node (lf 17114325175) (lf 891803996489564198) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 1107996569074843670) (lf 6375989279) (lf 6375989279)) (lf 3506477)) (node (node (lf 99517413531813) (lf 9298140884738121613342) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035269) (lf 2048161) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621357445551554600) (lf 108862791794726) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375473)) (node (node (lf 3288670225) (lf 9150548926545760272430) (lf 3288670225) (lf 3288670225)) (node (lf 16174948497) (lf 9002812825677532119052) (lf 16174948497) (lf 16174948497)) (node (lf 9298276040562678857908) (lf 1126034060415500356) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 6715371526736136437776))) (node (node (node (lf 112711552868493) (lf 9297915703657241051164) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228341787) (lf 1098955282677243916) (lf 4228341787) (lf 4228341787)) (node (lf 1558297154291458074) (lf 137452510625806) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 3449251)) (node (node (lf 10404224882845128286218) (lf 6862963501421172195358) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564833) (lf 891820489163980868) (lf 1564833) (lf 1564833)) (node (lf 761945) (lf 97866870046746) (lf 761945) (lf 761945)) (lf 3473729)) (node (node (lf 57727112241189) (lf 7896026211044618059816) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082885) (lf 1125977981563551756) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052579047833768) (lf 9076897053841562697766) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408249)) (node (node (lf 102816619602099) (lf 7896161326730020814902) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135158341) (lf 9076689873965052117004) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310323415) (lf 16778838086) (lf 140204310323415) (lf 140204310323415)) (lf 8043618164838932889616))) (node (node (node (lf 9961593105863934074890) (lf 8855256896282189807644) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4094124077) (lf 17248141326) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675210) (lf 8559982887014198624278) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211543)) (node (node (lf 10478164998020239958042) (lf 9297978755151535980574) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1459212463857246212) (lf 1157552660871446598) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1777873) (lf 7231871364596804927524) (lf 1777873) (lf 1777873)) (lf 3457357)) (node (node (lf 385069) (lf 9150539916047970631720) (lf 385069) (lf 385069)) (node (lf 44535523106831) (lf 7748326142271943819276) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577380161131920359472) (lf 1098989371699134514) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3408255)) (node (node (lf 16443154611) (lf 8043735281518988918842) (lf 16443154611) (lf 16443154611)) (node (lf 16443416773) (lf 135249326424076) (lf 16443416773) (lf 16443416773)) (node (lf 9445854497302812229816) (lf 127557442535506) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 6715317487938654404632)))) (node (node (node (node (lf 1630351) (lf 7600959361861928157208) (lf 1630351) (lf 1630351)) (node (lf 135801968418967) (lf 8855401042256591503444) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 9002749776382260445198) (lf 135804116066455) (lf 135804116066455)) (lf 14093889002893308837950)) (node (node (lf 30238650343447) (lf 7822347314543632957468) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341883) (lf 1044923634571608090) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 909834886935248918) (lf 14832803997) (lf 14832803997)) (lf 3178789)) (node (node (lf 270365) (lf 9298086841542593069086) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 15570108449) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 9003056033251550101540) (lf 16577798375) (lf 16577798375)) (lf 3408225)) (node (node (lf 855780697969049742) (lf 8043618181331607306286) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436448785) (lf 7748380185467472363532) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768852) (lf 137452511068228) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 8855139796094808195088))) (node (node (node (lf 106507) (lf 8043492070646436053020) (lf 106507) (lf 106507)) (node (lf 12416639157) (lf 882794047046451212) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 1126007668512161806) (lf 14564384981) (lf 14564384981)) (lf 3162371)) (node (node (lf 14564139161) (lf 9371927859933582409756) (lf 14564139161) (lf 14564139161)) (node (lf 516157) (lf 11141390374) (lf 516157) (lf 516157)) (node (lf 17114587355) (lf 127553416003606) (lf 17114587355) (lf 17114587355)) (lf 3309875)) (node (node (lf 125356406571173) (lf 9372080983420424912926) (lf 125356406571173) (lf 125356406571173)) (node (lf 1044953874296258756) (lf 5534662810227242549260) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835915977) (lf 1044946175365283878) (lf 136904835915977) (lf 136904835915977)) (lf 3482023)) (node (node (lf 11879702697) (lf 9298239972726016966702) (lf 11879702697) (lf 11879702697)) (node (lf 185823237144659) (lf 909834886264160268) (lf 185823237144659) (lf 185823237144659)) (node (lf 66528440148023) (lf 1098989373041311814) (lf 66528440148023) (lf 66528440148023)) (lf 8855193839290336739344))) (node (node (node (lf 112161729937549) (lf 6862972507520915324956) (lf 112161729937549) (lf 112161729937549)) (node (lf 138001394393243) (lf 137449759145996) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003542139083) (lf 1126015365093670926) (lf 138003542139083) (lf 138003542139083)) (lf 3383707)) (node (node (lf 102815008792731) (lf 6862972508620426952734) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105533) (lf 1044942876494856260) (lf 2105533) (lf 2105533)) (node (lf 1056849) (lf 1126007669317468186) (lf 1056849) (lf 1056849)) (lf 3178821)) (node (node (lf 97318121824421) (lf 7527172394363048755240) (lf 97318121824421) (lf 97318121824421)) (node (lf 13758980293) (lf 6567716507153875517452) (lf 13758980293) (lf 13758980293)) (node (lf 16174915757) (lf 107764085456946) (lf 16174915757) (lf 16174915757)) (lf 3539321)) (node (node (lf 133053122248883) (lf 9371900852629469298742) (lf 133053122248883) (lf 133053122248883)) (node (lf 14564368595) (lf 13557137420) (lf 14564368595) (lf 14564368595)) (node (lf 9150697582724241866934) (lf 1098993771356258386) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 8043681215233716191248))) (node (node (node (lf 927837191354318991) (lf 7527109337371195686940) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094074909) (lf 882794047717539862) (lf 4094074909) (lf 4094074909)) (node (lf 6241869909) (lf 6125057705276382412822) (lf 6241869909) (lf 6241869909)) (lf 3408153)) (node (node (lf 8117414157133615939724) (lf 7600896314765679738910) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125358017413317) (lf 1107994370789785670) (lf 125358017413317) (lf 125358017413317)) (node (lf 1712289) (lf 7231925407792333471780) (lf 1712289) (lf 1712289)) (lf 3539279)) (node (node (lf 3959808011) (lf 9150548923247225389096) (lf 3959808011) (lf 3959808011)) (node (lf 12322848423588720590862) (lf 9076491715581447454732) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1153054011328954544) (lf 1126015367509590066) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3539327)) (node (node (lf 16443154597) (lf 9371927876426256826426) (lf 16443154597) (lf 16443154597)) (node (lf 65426915254295) (lf 6567716508253387145230) (lf 65426915254295) (lf 65426915254295)) (node (lf 139105067229403) (lf 135255500439656) (lf 139105067229403) (lf 139105067229403)) (lf 6420178589958019465240)))) (node (node (node (node (lf 108862792450190) (lf 9298059816646293913624) (lf 108862792450190) (lf 108862792450190)) (node (lf 9076626847213796245654) (lf 9150666042126304673878) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 7231925395697705566222) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445881521099733975230)) (node (node (lf 1252030385236410391) (lf 9298086840443081441308) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228243487) (lf 111061681578020) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 7748524306153106620438) (lf 6376087639) (lf 6376087639)) (lf 3326245)) (node (node (lf 1319069) (lf 8855392005370522796062) (lf 1319069) (lf 1319069)) (node (lf 7047028807) (lf 1157559260223012968) (lf 7047028807) (lf 7047028807)) (node (lf 16577781927) (lf 1126034058268016676) (lf 16577781927) (lf 16577781927)) (lf 3514795)) (node (node (lf 855780697969049742) (lf 8855337970971087274030) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448525) (lf 9076545758776975998988) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 9076743947946906239044) (lf 139104933028053) (lf 139104933028053)) (lf 6862900443329807499280))) (node (node (node (lf 1155085) (lf 9371657643955939688476) (lf 1155085) (lf 1155085)) (node (lf 12416622745) (lf 111061480079372) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 9002902898769591320590) (lf 14564368585) (lf 14564368585)) (lf 3227907)) (node (node (lf 32437673631771) (lf 6862945487022662680606) (lf 32437673631771) (lf 32437673631771)) (node (lf 1056829) (lf 882803394304573490) (lf 1056829) (lf 1056829)) (node (lf 14967038111) (lf 134150485868566) (lf 14967038111) (lf 14967038111)) (lf 3359031)) (node (node (lf 161631833489447) (lf 7822203205952626606120) (lf 161631833489447) (lf 161631833489447)) (node (lf 119860593524939) (lf 7231763265011608305676) (lf 119860593524939) (lf 119860593524939)) (node (lf 136905372803273) (lf 115459861659686) (lf 136905372803273) (lf 136905372803273)) (lf 3277173)) (node (node (lf 16174686381) (lf 8043618184630142189620) (lf 16174686381) (lf 16174686381)) (node (lf 133605092925651) (lf 9002893890470824935436) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905775538359) (lf 115462009143366) (lf 136905775538359) (lf 136905775538359)) (lf 7379481334988652527632))) (node (node (node (lf 25839664226315) (lf 9297942725255005323292) (lf 25839664226315) (lf 25839664226315)) (node (lf 138001260109979) (lf 1157516373229092878) (lf 138001260109979) (lf 138001260109979)) (node (lf 122610245066907) (lf 134149948997646) (lf 122610245066907) (lf 122610245066907)) (lf 3244301)) (node (node (lf 102265185861787) (lf 8043591150937750011934) (lf 102265185861787) (lf 102265185861787)) (node (lf 1450145) (lf 1107993268392067105) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 13557252122) (lf 1827033) (lf 1827033)) (lf 3342661)) (node (node (lf 828759099802173604) (lf 9298059825442386935848) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13758980237) (lf 7748308127873434304524) (lf 13758980237) (lf 13758980237)) (node (lf 16980222125) (lf 8560181060790966075442) (lf 16980222125) (lf 16980222125)) (lf 3391869)) (node (node (lf 64324987412517) (lf 9298239977124063477814) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916741) (lf 8560235083095773691916) (lf 14295916741) (lf 14295916741)) (node (lf 66528440393833) (lf 1099005865984163944) (lf 66528440393833) (lf 66528440393833)) (lf 7896134284241535614992))) (node (node (node (lf 936845490254913678) (lf 8855274910680699322396) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8389107741) (lf 10805755926) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 7231871356900223533078) (lf 6241820749) (lf 6241820749)) (lf 3195163)) (node (node (lf 52228882915351) (lf 8855274911780210950174) (lf 52228882915351) (lf 52228882915351)) (node (lf 47834058006599) (lf 137452242346054) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 9076599815166644076580) (lf 1990887) (lf 1990887)) (lf 3277139)) (node (node (lf 1342104577880981514) (lf 9372026945722454507560) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 122609439695047) (lf 7305649320498383061004) (lf 122609439695047) (lf 122609439695047)) (node (lf 16443662515) (lf 16778674226) (lf 16443662515) (lf 16443662515)) (lf 6715299469142098378768)) (node (node (lf 34638307680295) (lf 9298086864632337252424) (lf 34638307680295) (lf 34638307680295)) (node (lf 65427317907479) (lf 9002686725987477143566) (lf 65427317907479) (lf 65427317907479)) (node (lf 1144052860663513274) (lf 16779231350) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 8043492068447412797464))))) (node (node (node (node (node (lf 303109) (lf 7895981166252251250712) (lf 303109) (lf 303109)) (node (lf 93694038668630720082395158) (lf 9150548940839411433544) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 7748326143371455447054) (lf 119311441748119) (lf 119311441748119)) (lf 1711438235534524508)) (node (node (lf 14295670941) (lf 7822320292945868685340) (lf 14295670941) (lf 14295670941)) (node (lf 12685058221) (lf 801729254693158938) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 7231925400095752077334) (lf 8389369885) (lf 8389369885)) (lf 3440925)) (node (node (lf 7010483411371519295630) (lf 7822320294045380313118) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 118211393167559) (lf 16778870945) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241445) (lf 909835987386417188) (lf 15638241445) (lf 15638241445)) (lf 3473749)) (node (node (lf 11879686285) (lf 7379517380278345973806) (lf 11879686285) (lf 11879686285)) (node (lf 999913480378695822) (lf 9002749775282748817420) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16846315699) (lf 9002902928456405270596) (lf 16846315699) (lf 16846315699)) (lf 9297843639466133225488))) (node (node (node (lf 4899151889) (lf 6346391615862070296604) (lf 4899151889) (lf 4899151889)) (node (lf 3825655833) (lf 725157614727577612) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 9076599803072016171022) (lf 5973401625) (lf 5973401625)) (lf 1056893)) (node (node (lf 14429659287) (lf 8043744272225569259548) (lf 14429659287) (lf 14429659287)) (node (lf 12819325087) (lf 17248321572) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 1126008768560676886) (lf 8523604055) (lf 8523604055)) (lf 3326247)) (node (node (lf 1315075283132653572) (lf 9371909846634584522782) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 114912455614661) (lf 17248977012) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642281) (lf 1126007670122774566) (lf 66528037642281) (lf 66528037642281)) (lf 3309929)) (node (node (lf 7583703087) (lf 8855392014166615818286) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 7748434228663000907788) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040563618382004) (lf 134153572876356) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 8043492064049366286352))) (node (node (node (lf 42334217707533) (lf 7822176177757792567324) (lf 42334217707533) (lf 42334217707533)) (node (lf 1531963) (lf 1044923633632083980) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 13557153806) (lf 16711884953) (lf 16711884953)) (lf 3326211)) (node (node (lf 50029859659787) (lf 8043537107742221467678) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564861) (lf 11946696754) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 91269800181786) (lf 778329) (lf 778329)) (lf 3375425)) (node (node (lf 1384489) (lf 9371729708147047514152) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 78074720927756) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 134151559610406) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3252619)) (node (node (lf 168228903354419) (lf 7822347328837284118582) (lf 168228903354419) (lf 168228903354419)) (node (lf 1744981) (lf 8560181039900245147660) (lf 1744981) (lf 1744981)) (node (lf 136905775440055) (lf 9076843028238220197958) (lf 136905775440055) (lf 136905775440055)) (lf 9297978747454954586128))) (node (node (node (lf 43433863667727) (lf 7822239228152575868956) (lf 43433863667727) (lf 43433863667727)) (node (lf 1126003273486450842) (lf 945844441963970574) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 120410684874907) (lf 1126035156303265806) (lf 120410684874907) (lf 120410684874907)) (lf 3408145)) (node (node (lf 1286173) (lf 8043600158137004769310) (lf 1286173) (lf 1286173)) (node (lf 46734143692805) (lf 945864784204152902) (lf 46734143692805) (lf 46734143692805)) (node (lf 1810641) (lf 135250265948186) (lf 1810641) (lf 1810641)) (lf 3342663)) (node (node (lf 1044936280432255140) (lf 9371873823335123632168) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14832738445) (lf 6125012663782550487052) (lf 14832738445) (lf 14832738445)) (node (lf 138553767592108) (lf 945866984368259122) (lf 138553767592108) (lf 138553767592108)) (lf 3539325)) (node (node (lf 12685058227) (lf 8043681238323460374586) (lf 12685058227) (lf 12685058227)) (node (lf 134705007206597) (lf 9076842996352382992396) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554793) (lf 2048202) (lf 136905775554793) (lf 136905775554793)) (lf 9298122862643030704144)))) (node (node (node (node (lf 4630814725) (lf 9150404799263056248856) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669491) (lf 9298122896727891165262) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 7748371179367729233934) (lf 135804116164807) (lf 135804116164807)) (lf 16980599029)) (node (node (lf 14228553884) (lf 9298059818845317169180) (lf 14228553884) (lf 14228553884)) (node (lf 1564735) (lf 111061480194074) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 97866601611286) (lf 14832853149) (lf 14832853149)) (lf 3440927)) (node (node (lf 8191210140627843072142) (lf 9298059819944828796958) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 127008023109831) (lf 1108000967859552338) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547845) (lf 8560235096289913225252) (lf 16443547845) (lf 16443547845)) (lf 3391835)) (node (node (lf 846773498580074636) (lf 9150404811357684154414) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965263) (lf 7231871351402665394188) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 13557596228) (lf 68727597867061) (lf 68727597867061)) (lf 7379400270195359711248))) (node (node (node (lf 1188989886728962052) (lf 7526983236581629083676) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 3825541145) (lf 1157515273583230988) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 107761669537806) (lf 8120901705) (lf 8120901705)) (lf 2105597)) (node (node (lf 963870386419859607) (lf 8855419025868775440412) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819226783) (lf 111061815795750) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 137452510691350) (lf 8523603999) (lf 8523603999)) (lf 3162419)) (node (node (lf 125906229502117) (lf 9371927861033094037534) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560262142083443769540) (lf 2105594) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361843598065704) (lf 9002902911963730853926) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3408241)) (node (node (lf 7583703081) (lf 9298122879135705120814) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 9076599801972504543244) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1126035159927144516) (lf 2023543) (lf 2023543)) (lf 7379454313390888255504))) (node (node (node (lf 112711552966797) (lf 9371702679952213475356) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959840795) (lf 1107962482066202636) (lf 3959840795) (lf 3959840795)) (node (lf 121510733439179) (lf 115458251046926) (lf 121510733439179) (lf 121510733439179)) (lf 3482023)) (node (node (lf 10404368998033204142090) (lf 7527046288075924013086) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 2105535) (lf 1157533969039278148) (lf 2105535) (lf 2105535)) (node (lf 761937) (lf 7305793443383040573466) (lf 761937) (lf 761937)) (lf 3506497)) (node (node (lf 3288670247) (lf 9297978760649094119464) (lf 3288670247) (lf 3288670247)) (node (lf 14027432139) (lf 5682272791614206427148) (lf 14027432139) (lf 14027432139)) (node (lf 9150666052578913616040) (lf 1126035157913878566) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424633)) (node (node (lf 133602945179827) (lf 8855392018564662329398) (lf 133602945179827) (lf 133602945179827)) (node (lf 12544308438262711230546) (lf 1126008767889588236) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9372063017957968363734) (lf 9076897071433748742214) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 7600959357463881646096))) (node (node (node (lf 9961593105864873598986) (lf 9297978754052024352796) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4094124061) (lf 1107974028549603342) (lf 4094124061) (lf 4094124061)) (node (lf 8191345281055680184474) (lf 84672461881366) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3277079)) (node (node (lf 10478164998020239958028) (lf 9371765731446508404766) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 117111747322053) (lf 13288874054) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105561) (lf 909818395200110628) (lf 2105561) (lf 2105561)) (lf 3539277)) (node (node (lf 3959791627) (lf 9298113868637915480104) (lf 3959791627) (lf 3959791627)) (node (lf 52232104501263) (lf 8559982881516640485388) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577380161131920359472) (lf 1107996570953891890) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3441023)) (node (node (lf 12416622757) (lf 8855419042361449857082) (lf 12416622757) (lf 12416622757)) (node (lf 9003002018649834406084) (lf 9076897039547911536652) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302006923448) (lf 135254024044626) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 6862891440528599253016)))) (node (node (node (node (lf 1368215) (lf 7822320290746845429784) (lf 1368215) (lf 1368215)) (node (lf 7010591510958326464662) (lf 9298122900026426048596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 91268994875406) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204578889951)) (node (node (lf 47830836387863) (lf 7896134290838605381660) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309039) (lf 10805788698) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 7748515298953851863062) (lf 16980353229) (lf 16980353229)) (lf 3195173)) (node (node (lf 270361) (lf 9371873817837565493278) (lf 270361) (lf 270361)) (node (lf 57729259987013) (lf 15570575464) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 134151425392676) (lf 15638257863) (lf 15638257863)) (lf 3440993)) (node (node (lf 104465417232550) (lf 9371783754641110941742) (lf 104465417232550) (lf 104465417232550)) (node (lf 7583965257) (lf 8560036924712169029644) (lf 7583965257) (lf 7583965257)) (node (lf 1675405039931916340) (lf 8560235113882099269700) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 9297861653864642740240))) (node (node (node (lf 1812062219) (lf 8855148809891132719132) (lf 1812062219) (lf 1812062219)) (node (lf 12416639145) (lf 891789696731193356) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 909835985910022158) (lf 14564384969) (lf 14564384969)) (lf 3187075)) (node (node (lf 972878685320454294) (lf 9372026939125384740892) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 516153) (lf 17248337958) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 9003056025554968707094) (lf 14967070879) (lf 14967070879)) (lf 3326259)) (node (node (lf 1368103) (lf 7379472340983537303592) (lf 1368103) (lf 1368103)) (node (lf 1044953874766045382) (lf 5682236762817187397644) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136904835915945) (lf 13557350438) (lf 136904835915945) (lf 136904835915945)) (lf 3506545)) (node (node (lf 16174686383) (lf 9372062977818008420398) (lf 16174686383) (lf 16174686383)) (node (lf 185823505580115) (lf 7748515293456293724172) (lf 185823505580115) (lf 185823505580115)) (node (lf 69826975031351) (lf 1107996572296069190) (lf 69826975031351) (lf 69826975031351)) (lf 9297915697060171284496))) (node (node (node (lf 112161730035853) (lf 7822203199355556839452) (lf 112161730035853) (lf 112161730035853)) (node (lf 105015911276699) (lf 725164211931660302) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003542139035) (lf 127552879132686) (lf 138003542139035) (lf 138003542139035)) (lf 3178761)) (node (node (lf 120407194837147) (lf 7379481342685233922078) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515697) (lf 1157552660737228868) (lf 1515697) (lf 1515697)) (node (lf 663585) (lf 8560181047596826542106) (lf 663585) (lf 663585)) (lf 3195205)) (node (node (lf 101716168335525) (lf 7600959370658021179432) (lf 101716168335525) (lf 101716168335525)) (node (lf 112713566560397) (lf 7231799293808627335180) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980418765) (lf 1126007670928080946) (lf 16980418765) (lf 16980418765)) (lf 3187075)) (node (node (lf 133053390684339) (lf 8855401025763917086774) (lf 133053390684339) (lf 133053390684339)) (node (lf 121510330785989) (lf 1098989369148997644) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372063017957162926262) (lf 1108000970611015762) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 8855337954478412857360))) (node (node (node (lf 1140973581) (lf 7822257242551085383708) (lf 1140973581) (lf 1140973581)) (node (lf 8389107765) (lf 891801246972297238) (lf 8389107765) (lf 8389107765)) (node (lf 6241869901) (lf 7231862349700968775702) (lf 6241869901) (lf 6241869901)) (lf 3424537)) (node (node (lf 1302559) (lf 7822257243650597011486) (lf 1302559) (lf 1302559)) (node (lf 125358554284229) (lf 1107994368642302022) (lf 125358554284229) (lf 125358554284229)) (node (lf 9445732885817342951584) (lf 7305712384087305895972) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162451)) (node (node (lf 483375) (lf 9298122875837170237480) (lf 483375) (lf 483375)) (node (lf 114912858300615) (lf 6125057699778824273932) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577896691) (lf 127555295051826) (lf 16577896691) (lf 16577896691)) (lf 5756068777307456864272)) (node (node (lf 9002857885867424759972) (lf 7822347338732888768584) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003847) (lf 7231799294908138962958) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067032763) (lf 16779116648) (lf 139105067032763) (lf 139105067032763)) (lf 6862900447727854010392)))) (node (node (node (node (lf 1677860869) (lf 7896134288639582126104) (lf 1677860869) (lf 1677860869)) (node (lf 9076653869361651826838) (lf 9372081014206750490710) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 7305712371992677990414) (lf 1777753) (lf 1777753)) (lf 1153061709118423230)) (node (node (lf 1252047977422454807) (lf 7896161312436369653788) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8523341871) (lf 1157552658589745188) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 8560181045397803286550) (lf 6376087631) (lf 6376087631)) (lf 3162407)) (node (node (lf 1319065) (lf 9298113863140357341214) (lf 1319065) (lf 1319065)) (node (lf 57729796874309) (lf 1108013059601661985) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 97867675353126) (lf 15503777959) (lf 15503777959)) (lf 3539297)) (node (node (lf 104465350049934) (lf 9150485876150976970798) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027448521) (lf 1125991175703281676) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028021) (lf 1126015368717549636) (lf 139104933028021) (lf 139104933028021)) (lf 7379409277394614468624))) (node (node (node (lf 15944059559947) (lf 6715371533333206204444) (lf 15944059559947) (lf 15944059559947)) (node (lf 16711622837) (lf 945832893064945676) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 9076689875064563744782) (lf 16711885013) (lf 16711885013)) (lf 3260675)) (node (node (lf 50029859676187) (lf 7379454321087469649950) (lf 50029859676187) (lf 50029859676187)) (node (lf 466993) (lf 111062620192801) (lf 466993) (lf 466993)) (node (lf 17114587343) (lf 135249997512726) (lf 17114587343) (lf 17114587343)) (lf 3424567)) (node (node (lf 161631833538599) (lf 7895990182247599030312) (lf 161631833538599) (lf 161631833538599)) (node (lf 119860593524939) (lf 7305550241306580729868) (lf 119860593524939) (lf 119860593524939)) (node (lf 136905372803241) (lf 9076743931454231822374) (lf 136905372803241) (lf 136905372803241)) (lf 3309941)) (node (node (lf 11879653521) (lf 8043618185729653817398) (lf 11879653521) (lf 11879653521)) (node (lf 119861130461395) (lf 9076680866765797359628) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204444672231) (lf 9002956972751445442630) (lf 140204444672231) (lf 140204444672231)) (lf 7895990169053459496976))) (node (node (node (lf 43431850270731) (lf 6862999529118679597084) (lf 43431850270731) (lf 43431850270731)) (node (lf 855787295844221082) (lf 801729253887852558) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138003676356811) (lf 135249460641806) (lf 138003676356811) (lf 138003676356811)) (lf 3211535)) (node (node (lf 119857371906203) (lf 6863008537417445982238) (lf 119857371906203) (lf 119857371906203)) (node (lf 2105521) (lf 1107993271278157892) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 115459056353306) (lf 1827025) (lf 1827025)) (lf 3162439)) (node (node (lf 8560118009301034123428) (lf 7822347321140702724136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027432133) (lf 8559964867118130970636) (lf 14027432133) (lf 14027432133)) (node (lf 138554573095116) (lf 108863597101106) (lf 138554573095116) (lf 138554573095116)) (lf 3416479)) (node (node (lf 93091568025198314593337380) (lf 9372026953419035902006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443416787) (lf 115458116829196) (lf 16443416787) (lf 16443416787)) (node (lf 66528440295513) (lf 1108013065238921320) (lf 66528440295513) (lf 66528440295513)) (lf 9298086833846011674640))) (node (node (node (lf 936845490254913676) (lf 9150422815860589019164) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12685107381) (lf 17248206870) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 7748380190965030502422) (lf 8389369941) (lf 8389369941)) (lf 3244315)) (node (node (lf 52231030431771) (lf 9150422816960100646942) (lf 52231030431771) (lf 52231030431771)) (node (lf 1468220762757857351) (lf 115462278226002) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16242229476) (lf 7305793448880598712356) (lf 16242229476) (lf 16242229476)) (lf 3293523)) (node (node (lf 1417261) (lf 9372080988917983051816) (lf 1417261) (lf 1417261)) (node (lf 113813078204559) (lf 909817294077853708) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846348531) (lf 909835989533900868) (lf 16846348531) (lf 16846348531)) (lf 7379382255796850196496)) (node (node (lf 30239992635415) (lf 7896161336625625464904) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 9076473702282449567758) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052860663316666) (lf 1126035163148370036) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 8855148807692109463576))))))
set_option maxRecDepth 524288 in
private def p22924 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe5c31889e30466045c31184ef09c219d4374874d01660c942f1809307fe16bc20d89da8103077c316863113c618cc4ef862f13ca188c27982e105be02044388115090e09f434e860d057e1d743b2864b0ca21cbc345856f01de0e6c01e807f0f910206319862f0abe15840ef862d0c62278c4ef8623010217943a7864d0e6210943e4895183620e6c2b7422d84ee1832040c233045a204404089ba8d3b09f424385e50c1a1d341dec75f0eb908c6316863113c61a744a88231075e18cc317855f0ac2077c4f28623153e275472083bd0bca163c4dd84250f9200940428810884b13cc17082df1c2d0ef6311862f0c5a279431889e303be0ebc34e895104622a7c4ea86330abe13cc2778425085e276c4e283bd05de13fc18583309c8318b431989df035e18bc2af856103be188c27982e105be1d3c32687310ade0e6c3e48e17809a01fa54fc58d085611fc2f283cf0e061d3234ec69d0af6385a429ce4502791b6e34d86b98e221b6a34ec62d0c62278c31981470c5e157c1a3856102fe077c4f282db0d7226ec356812d0b1213fc593858d13aa0f744298a9f15ae0494007869d1c820bb2429c62f0c66158416d851910a51ae6316863113c618bc4f2858f164d077e316863313be18c44f18525138a149c4a885230c5e279431182df05b639ec0e18e950ac2157c74982ef13aa163423f8167024604b44dd8277045a077c30686b90ea21d8274ac62d0c66277c31889e30a4a271429184f309de3a5273dc62d0c66277c31889e30a4a271429184f309de39ec74ac50b067139ee73d862d0c66277c31889e30a4a271429389510c5e279431182db0ac2157c35689bb0b1e09dc74982e505de2754215847f0c1a1d84326870507a139ee73d8e9282bf04b40af4e938c5a18c44f1863313be14944e284f30a4613bc19c4e7b8c6618bc284855f0ac218b44ef863113c614944e2852712a2148c16f82db05de39ec2d64e918672059c4e2802b12a138ee2c28e3a9d1f161c12e81d89d1b0ee437ec0030dfa1cac31f4e8b84ba0372744c02d0d3e195e3ab86569c7718bc31685fb08d2164a353c6a71c760c0a743c62d097e13da742c53f0be1214e0dc812d02b909ee13d827104da214a13dc85104f6220273ec3a51cf939ce73980ee9d07144c0994e818a0e04ca73fc58703a91fd603280630fe939f6177833090131b8418145d7873e12cc40485d709ee0cec4ccc43d05f1241627084e305c52026244848b05f11fe63fc806110111b2636482c48baf0e7c2eb84f691af2414032806311ad24164828061133139c673882c49cf704b40b345d786520e122e9c5d309fa175a73cc58303ad39de329871e9ceb19343a74e7389b21a143af87149273254414f89388ed3047424c804f01e91c0e3af87028e37194438d84d88cab136438986550ed21852738c6c71cdf1dac3b4466d8eb219b237dc0d30df619fe3a3867e9cdb141417b4e6b8b0e07622a1c5430be128be5178a2d05c539a60dc8287025a063a733c57f09fd1ab6096828703ed060e34581830ca21ab2732c50109fd398e17783389cbf022472f808e9cc307a40eb4e5f8882396272ec1e90111396e2c384fe888b047c22280b69cb3047c05b410782360a9c0834e5584fa395272bc7470cc1185631286149cab189c24382c501de1b24729c75f0d0939462b682c50e661cd43664e4f87ba0f0a726c32b0625392e2c184fe8e171dac3854e498e5a1bc63b586f09c8f07d409a46ab858a1b2432586ab030519be395866e9c7338e418046e58e221b9231ec63d0005192635383b90c921c02722ce1d0d3d390e709867e943b18cc3188a1c9c83192436e46458006190e32286429c7f19243534e3d8d4e0c1471dc6490dcd18ee31d86e1060919f633e865f8eb2197a350c6a1027d38e637287110d492876294852b143938de1fb8e35860a38a61dc8e238dc21d6437c45938c5e18b416a82cf0b2617fc2fd858704bd1b5617686378daa18dc31ac63500052746007812a92db2c3459386310c5a13bc27483ef15b60f341da89d10b6227522c9c4491c4638d42c98b0d15b604dc318862f09de13a416f82db0a12143428083ef164e2a9c0af8b1b079a003c0a6896f12da0edc2c7870102521906324869c8b2719042c98e289c6b19042c9850b1c5313fc2c38ac88c83388c3208b0c9c1b18cc3178e2e8d670d5c17c46418c5e13f471484f909d21384711846f0c62383427c8449164e19041db86f70c6e1b543594641879a1902719ce0f0ded38a6317862d09fa38a2703c0031c0e04aa718c7110dfd38ae39586fc8b27388c71585790afe2c3459384e909c211bc716813703860b3c16d82190b251906319862f1c5e2b6a2c9c4490b26190436c84fb0d6718cc317855f068e0d541ae8adb14960f3400682ec8b2718c431786b30dfa071c2c983b69c5f0d542af4e2d84022caa715c1c30c5e18b4714c2d5059e097c2fe4e278772072c712c6ff0e221ad2711c465160927860a6813c8b2716442c989e08d431a8431d86b1039538860e386b10c761a8409e4e1f8402072a357c6af1c3b1d5c34a4e1b83ba072270cc3dd011d385e318862f07be168a70ac72b0d65384e3a3863c9c230f7417c49b78b6e26da707c7570da938360f685a49c1704a4704c0031c0f1a543ab86349c0b1d643704e038eb21a82700c51d0ba1) (q (ReplayFast.packedGroup 6 0x1c4631589da8d8b18c474245438c62150a2f2c6290bc9178e31485e281db045407646138c4a184a304c6270c1101ee08c807a8167045c059460d8c4e1832303c6270c0d182e313860a8ad718ac2b546918e3a1a42001c6c500051ade36286b68ce71b1433946718e2219c232dc7110cb51bce39a86f28ddb1cd4376470d8ea21c32382c7510e091afe3a886be8e1f1d7c38746eb8ebe1baa361c75f0d851c7e395873c8d031cac340465d8e8e197238cc7590e4519663ac86588e2f1d5c39d47158eae1c8226cc71f09b11c4e38c84d88d9f1c5c26c46cd8e2a1362323c71309b10b1636782c48c731b3416240038c8e000a2b7c6390005040608981008207044c0814105822604121cbc3970add26de31689b68ed704643b549518c5625423b4c43d1cf91ab611d86ac80ff048403f407d824201f207ac11d01e9043e08d810e8217046c08545758c6615d22f8c6310be1188631686208bdf18c42f745ed8c6217b2084c11b0211043608d810c8c3f18b430f461d8c5a1872308c62f0c210a2e14587688da30b1426c8e770da126ce07880e28d2b1a5434f49ad90a6049a4cfc0151a0d1b1e36382c48da70b1436986d0833f004463d419983320b2c0cf49759c0a1a5a4a1ce2d1591250670286b08cc71c44331474987fe0c12040cb2f01022c1237fc5dd0b71164e23383448103020427e862f0c5a11942fd43b3860a16e4371830d8e561d22040c30d0102147c28b8324861b2974040851f140e016c16782df033a145c58d830d0765050e23585928103020428e8143002e29b20a1c08109c213bc28e8417028613cc28c8b1b09de0cdc4ba458d80ca019c3d2408194ba0204503805b059e0b7c0ce85151c260c9458d83b38c620eca292c151027502060408b2a876725044cf89430a4a24ea040c4ef09c2105c52e805b05be0b3c0ca8a07136602040fc84e109e6297402d838709fa13e4318862f135e26b455b8b0d027e1a945828711068a1bfc22483b3078e16342d18b26940f064c55b49758c6225d450349b395e20fdc58649758c6226cc50e89748dc31ac43ac86e1060129e627084ef083a18c45788b1b15b60c5c53c8a079366281c29389588d2b1d5c34a81269507380c36b49418c6618c44a04a7f956e2b240ff8a7e94f704fc321c0030c861a9253ccb2b07fe29fa536ca6d14f22be2536ca7b150529765978a5d14da147431684fd0c5e17f412e8593156d29b61678a5d0a3618b427e862f165e17f42fd863109de138416a825f08d229b40088e170832174a53ccae907f629e253dc3f707fe29ea4d9c6331365297674e8a5c94cb0fe44044a5d965e297431684fd0c5e17f42fd8449048e2adc59585931c7609745868ac90402389c1fb801515e1297631684fd0c5e2cbc2fd8a5d0b2611ac5324a8396220fe454149b392e62874502499f8a4e14a44cf494193662504295899c9d3b004c536498d87fe202618285b380061b843ac8638866b1d6440440818c6218b419a80810b6616c44c640818c5a18c419a80810b6a26c271ece3d027d25d629289749c2713cc27783368cc3235c3e7406f80de000c70986608adf18ac0d785290add26de25a8620931f12ec20b4335931e26dc4d64333866613b419a4e9b874a122c27b456d8c5615b274cc1a70ad53a5e317823f0b3e17b274ac27d0c153a4e28084c30566188430f8e918afe194273dc50b05e9391e21b84b9073e13da4e2c4d9138a0412077c119008a12140774e45822a09e402180ee9c87000c72180cc9c8315ec1ef83c2963b08cc21989bb89b226ec0594a9f8d4e04f24fac32b153d24be1ab805292071cdc335c71d0cd51dae0d8839b00f51a361dd80de8cd30fb417b46658aee140c328c51509fd14e629c84fe81d7046403184ad00f61994334876b0e6a1a343448103056a03aa2c7c4870ca2163a45ac48704fa2c72345c71d0d15220e28784fe8d271a4c45a8883019220f2349c92f120602fc4fa46538ca61a4a497c0c3017a24ba576c1f5031d19363268aec9c2f0b6c16782170a3a086a58ec0ed0ca31a2c32887650c192bb638283ce95af144c17b4acf822a03ba33bc7510ced1b2e36582c4953f14142a247098ca21c224f1c75504121b0632986c08d7b1dac35e467b8e3a19ea4edc1a70add1d3e00981968b1f09f4077422d8b1e08b22d6c5ad0e9d27163ae8712937719dc3a887168c9f193c33447c98e5a1d763b5868c8e9f2b3c18e8ad68e8b142c17c45bb8b761cce35886e98eb21d12342c3b51c4a071a33ac6fd076918fe31f80028c9714442d245ad864616b2311c511026516b618c8aec85c30fb417045a785d2153e36d81288a9b144472344e98db6049a268c6850ebe19d2217c64f0e6510ae2a784f90a9910962d684fb0b4d0c9616f82db02c90b8628782f884630c0c17581df9c1e1b7a040c62d0c5e279431889e3010214040ef8509163a16344ea858f1376142c27780851022143427982df05b63a42040c1df0c5a18c44f1863313be18bc4f2862309de13a42b0855f0462020426684d1085610bc21989d5138a204417783ef0b16020c438827d0c1a1d7432584250e5e1f240d8856e810308c4319862f0abe077c316863113c6279431184ef09d202042c5858d0b1e27544dd83ef010a021c17282ef102221c44e2848704fa0b84325875d0c150b86316863313be) (ReplayFast.packedGroup 6 0xc641744f37897e188279acf1f0a5d3cce20583c49e630c5c1754f2f88ca3b0a21bc4371c8d3cb61a9832905c512f611b8f2a81570aac05584bd021d3cae0dc828104d1152e0ac85190a95397608e811f1cb93c9e79382ec9e5300e40014f279c660eda792c3f91c693c8e090811d05a60b740c78ac106ba014a790c26101b93b1e0a5813b1d8e1a7a40fc11d023e022a3fdc1210236047c40f878500c61fea24bc58907810a262b085630512125c30841b7874206dc2ba4f1f8dca1c9a78ec4f90ace15841d385749e3700142b74109897a042278cc4351e2f12e41714f15854e12dc06d810a8b6b380c70283030b6a04f236dc00f0db50c960ff83248b7b08e476a85f10b7a171c7324f13887217ba788c4130b020f022a1c2430a85088e14882230d913c3e24383bd0c1525b61aa83408a770544297896d027914e629d853889a313440594eeb88ca0d0a772c36505e93a6e24584910785015e02b8053037601f21ecc3d9011e022c11e8e5881030204775445b8102116a12ac08104a9391e0408e9a8baf020472344f78102175a171c08109ed09a604082e284cf099c16382689c1b0d1c597c36b068122ce459892c910302fc4404b2b806219122a7c00f0a9e0baa593c14702652c6e2c483c48cab12bc15086548ff30f343fc47f1906602543f847ed9052025c3f648939126244405e89e891a311a406f48cd904e234406188cc961b0ffc1028a9e8443088432e4b058d720baa578c57d09fd22ce4f980bd11652ba600782e895b70f341754ac9868e112419e46db85d61b6c16d406d807201b2331c6630d352ade2338342956723e446f80990fed2a9e1ab834094ff0f7c1e04a79801e0bb2525c14d027513a600784e88b5b16b40e4496d9c7e1ca24a1c50909fd24de0fc81db03a923a62ee880d8e4e18be0a9852e8c5b051c77242cf9caa0c120a1c35d031d020658282cf010218bc3168b2f0bf6050c553463387de0242318c50d09fd174e1de86cc884b203404b88e885b7003c093404b8062012a167c08109f618bc319855f0ac22c1453c8adb06ba292c00685d312862a9c09b8ac902fe0d1c16d82cf126e2cac10c8425161a1614597442595b618c4317896d078e0f34593842503ea076c53f496d875e2b6c17686d9165e38ac2bc896c954f006c55b4a7f95d22a9a2e9c0810036174c4a1c587165d174e55b81f90c6218b44a18a7f082a174a2d6ce25076d13ce39084ef8e5a0e4e7378612864b190c09e42df800a191216ac1cd0269020658286330c5e0b7c16a8a7901020c941c9850d09c2063c2b2834716362a9c0a98adb15e22c6c5538a4b0302003c18b84e889c30d741a04393810229e4319862f0abe0d1c1ae85ad14960e4c56d408194f20204319863109e613bc28083310a890e4e01a800d1d810c9627084f3070e29e41c98013064929e62858e0c92ab0c5c174866783be0c021c9c4ef09e60cbc1c984e1070e020400980110b5a199c553850d09fe13bc279832f14f224de2bf8b2e8ccf0b7c16a81230cce25541ae818f1496060449b439389c213cc1c386330c5e0d1c2af850d0a160e4c0098aa70ccf052c0a98ab2872718cc31783470aca0b7c16a855f0a1a063c3338071007a13bc279832f00b616b41c9466785be0b6c0b343938c6618bc4ad895d0f5e0e4c241876b06921bac3334f0d891211ca785c5871cc13c2621e843506253c1e19482f69e0b161423483c29e0716cc1804f019282071a77fc6a502753bf61de86c89df70fec1da4ef9840204f277bc5851c9d3bd6102813c9de70fc4778c3c707813bbe2348ec29cfb05fc73e4eed8406072a775c28703660b8a522ca4514820b8a549ca9315220b8a774c3751c9215b22ccc3cd0b313b9e10081c69dcb076c0994ee384023afe09e81471d7d1a8e18686a29d7f3afc0994c038632300a770c31918393b7e1fb83029ce339c43094edd87e20ed276dc1f903a93b6670a863e9daf18042fe82ad136d3b5611c85ec89d313a417442219d5e1a6a10ec22105920872769c24f1c3d3b460a8813c9d9f141419582f49d9b0f641e14ecb848617b2764c58509fd116e228845b09ed3b1e70e865c9d8b0f6c1e04ec38b0a0f12760c63705d13afe0ed81c69d7b09744d94ebb862a0bc2215c5ed08553ae62bc850309fd3ade00b8ca09d6b0f1c1db4eb38022328232ec14b0cb93ac61ce82f49d5f001c3224ead8326081409f4eab8cda028a754c69105893a9e2c38e9e9d4b064c09f4ea38de61c4a750c44907713a7e28284fe9d3b07740e34e99862a0f1c17b4e958b7214ac09e4e93862e0c0a52eca5d0c253a1618e83029cfb051c0984e7785ea0be418a83c71ce70c0c72ace23076938ee00486449c5b191435a81c684ab095412d82e29c2f111c0464e138be613fa63bc2ab021d2c7618c83029623002463b4af982a619760038126834f069c365404b80ee001431e865d00952ba60e386af8d5e04aa441c579110529b61e683b494bb1c6c3b94a1d862a2b5a503c51305f1276e2c3825d03ad22d619a856e8ff30ed471982ec8feb07b40eb475f8b0e075a3acc0f1011d1d5e2b58751885e1c4a3a3c1151ce503ae1c880ea8e7b045c58e458f822a163a34ec6270d391cee3168e928e6b045445a472b8fea1fe2391c1151ca91c863158e98816f090405b471d8c4e3a52116c6290459))) (q (ReplayFast.packedGroup 6 0x15544f48395008a049409087cd04ea22cc2cd89ef0aaa27a405d868901dd166e2438627017604843e6811f1026046c47d80e109e20b64088811d09a20e6c45885f11efe148c4a88739085e1b4c012822712a6218c2a185c313ce1a4c21884af0e2509d605d81210f9a154c2ae89ef13d2011424282750d122b3a13ac1210f9a0e6c092c6ed069102ee070811b11f602ec09087cd023e204c16c82d309d60b7413c827504fa260c4de89f3004a009c092895313ce162c09686ad0c22059c2c38538824b260c4de81210f9a047c40982d905ba0094013801f12a6279c322812d0d36059c09285390b362aa23a8c1b107363942375c4e3059a187a30ec39b0ea22542304c395008a1b343758348872703843048e110b16046c08e811f0c3a1a4c7b9811b023a20ac15084a3110211e41c986068c1338442c580e10236047406180c90c3a1a4c2508295118e20ec138860907270e4c3ad48c7823e04747b948af8236047445780bd12511f5607084f105b217bc3fe81210a7e14f4463802500561f52463c11b023a212c05e88c691bf237c27882d90bde04843e6811f102626fe29f802512a5237e27a82dd0bce15d230ec4e3059a18742df8e9e9163038445889f09167038408d811d116522c608d811d1161218e070811b023a26fc46f80bf10c53e261f7808a9e73180430184e3059a3ce4709c5571c253e1e28e84fe81c3046c08e80e1152d3e0e2c0840f07893dc60d8856a8eaf06c41cd87568feb0d741a1476b8afa1fd233dc347068519ae3108f710c3d03fe07f839b03621b4416280e90cd619ec3b580f9016503fe0d880fe89a306c4219823304fa3e0c07fc0ff01fa13427c2c67b01653e0e13e8487073606c421982330da203ec39e4f81890e1c727bfc11b11f6047415082990d26170c4df4f7d890e18327bdc4f1023608bc11588c711ba16842a14f7789e20b6408d87750ece18542d785ed0b1616747bb45c189c60b342e086209dab046c05e81210f4e09bc27882d91d2e17bc76a8ea9125a148c2c5860d0ec610bc4a845c389c60b342e186209ef30b7416681969eef18344964f7587f20ee27b9c59f0b3a02427b8c57f0c013db62d088a09257048408d879d036223f243fc11b023a23fc05f887e9103046c08e88808fdf046c08e811f0fde02fc3fb48b1916202f44954ea9817a121c49647fd8236047408f87fd017a1fca480c095044e3aa40824881910224027b2c58303b13ce628e86209e47060409340cf8cfe033a33ec1150232044c0b8816d019a19f4034407f837601fa1f3c03700050f861f083e705c53c661aa83429d8700ec0014e9f8aee250a74dc57f0c0538d61a1839d068938462bc860f0c012c9638c8696960f0e842ba4a958a263842548c0091e712a06261861c897b0a8c09a84bd0c4528f61ce85851d3616147618f190785275e1ea8407077d1a0e4b684b30685192628a8e9e88db13ac2718683075e1924237846d13ae28f253bc517065614142a449d782420474028811d023603740c5824704ba3c8c5838a9c8c93048408e86490676014c3e2864906760474090805313ad18ee31d86f893af004453b864906d61a0c2248e3507f2275a53bca770c920cec7ad8aff0f8929de324833b15fe2a52324ca8109e21a0c53b801500220b7432482d90026059427a833709c213c41d784e30832275c54a83f9063a2a4254ac03514712a46090811f0fa6206401289589503192401d8a9508d62c9253bc4e10f891d3e090811b05ba0b343a7807493af00d451446499ee2138432448218236047c4eb8923012a2082539c0af0032105a324c6830242046c22487c5002a01d40c880130c911f1601a8f648c9300443e28a81075e13c427184170c920ee437c8e050242047c181802900561e123e2c2cd05b2087c1d784f109c6105c090811d14722bd453b8aad07f608145484649875e13c427184170f8a2bd453b8aad07f6192409d47c5859a0b6410f812115020ee437c8e050cda380c09d8a3114e63db418187c5004e0282540c3f707f22a027b8c5151cca1a0c2c184eb09c60ebc2bf84711edf047408d82d3059a3c827b6c1210236047408f87f1007e1e9254cc31d16112a463e2803f10d12a3e0a584e88d072a3c01d8a99152211ac3414a99807611942338a989ed7048408e8050960f048408e811f00a205fc35781db01111abe00086ae95ff048408e80528d5f1abc0e44a8f95fe00ec5474a3d806a28f257fc11b023a2bfc4688b068d07119c58940ed81da04043ae86828d970b6416e816689a302cc33b86ca856b0ad415b84d1159d040e25782a102053da62be81d49ecf3b640e54f658072289a7aec3230bba0bac7ae852e9ec7062c09a4f6183d23a02586c31916191e963d280950f090aae11a850d026506d6030829d0209043611b81b502820592083c4c3021d02ae2c480ab03b2041c153810d081a3d82055c589055602ac0868f61896e0f127afc3b51c6738cc1754f5d8d721c9a7adc37f06813d660fa81329eaf14642a44f558a3a399a7a9c65700593d461fc83b49e9f0e8c7a6c4b3070d3d2e07880dc80ab0d740c580549e930acc261810c9e8f0f1c0464f45862e0ba27a1c4b50bf2187221ec513140e0d0c17a843d096612241cf82e2886f12c421b4f418ba6183279fc135047604c279ec3ab0ae93cee25f861e9e73) (q (ReplayFast.packedGroup 6 0x44416e82cd0da60a7c46a8141032d03fe02d80e1017602fc08d80c3023e1fdc090879d01fb009445e40e987360e6447e853d11e102ee02d80e1017603a43f78121023a1e34012884081d3016c07081210236047408f80c90f121fac01288248177038402d80bb09e20e4c2a180e9024204743f7878d004e21ca074c05b01c2048408d811d023e03243c487eb004e20b205dc11b023a21fc064883880b702ec02d80e1023a21ec0908793036222bc08e81210f2606b4425811f0fe613d416e8027111615042ba405b823a02ec074805b023620d4090879300c2216c16e82cd033503a608e80bb10f60384125811f023a02ec3f980e902421e4c012884b004e222c07e88b1046618a443d811b106a0a4c27882d9022213d416e82c50d8e1a4473780ff024a17cc29c833702ca059c28f8630824b047405d887b023620d4149811f0fe6038416c8111059a1a4c74d8603095e161c08289010126086c43540ff823a02ec43d811b106a0a4c07086eb0d2612bc30940fd823e04742788f730a8503be2df84fe81d3047405d887b01c2046c41a80c5116603bc241847f1126228407485ff023e04743f981210f26009c00f888b1d8203ee1778ae281d3047408d80e1116603bc2418893017620d4090879309c60b34074889901f6018442d8f371ef2187c2bf8f3881f702ec08e80e9113222cc077847f1142046c07084831126131443d82710c4e20d4149811f0fe604843c98111120221ac2e188b104660b143488105004e025c44588a7060e1da2074c11d017622cc077847f1142046c07084831126131443d82710c4e03a441a8293023e1fcc09087930222018c480886b0b8622c411986390de6009c445876905f60dc2077c8b3023a02ec43d82710c4e03a408d88350526047c3f980e109e20b64088860b0eb61d943b38e6f0da6089c119822b10d622c443085c30d2612bc30a871b0b5e10b47b685ec81d3047405d887b023620d4149811f0fe604843c980e102220b7426a84cf072a0e6c1c88893115e22642aa8551116609ec30587670da608bc119884b116214fc58340bb81c202ec07780fb049a03a207dc1210236038405d80bd0f4e04743158627115e24b42a88553122201640228a2281df048408d80e1017602f43d381b1115e04740d588cd0aaa24442a98ea9116609bc38e87650d1603ba074c11b01c202ec05e826f0ffa044408e80e9098e1334213842d086610c4490891b1162242c2e08f7b0d261b4c7bb40e98236038405d80bd0ffa04740748227046608ac47388b111ba170c34980fb11663aa438e87650eb639bc07e84a7124217243ea8ed5115d03f6090811b01c202ec05e87a702221c6c1cd8615115e16bc3ea40fb89e20b4c2758e970b3e3a6c30840e98242046c07080bb017a1e9c13787fd09e2044408e84f50c721b4c364842f0ece394c013890b01d203ec3688ea9090a1204449891b0aa20bbc45783390a461d4207dc0e1017609bc262856b115e03ec090811b01c202ec05e87a7023a154c72288cc81f7182c45940e98242046c07080bb017a1e9c137811d072a0e6c44988af0aa23c3c45940bb81c2048408d8111023a0b7408f88fb10261f3405d80fb01fa0494458862908660ad470886eb0d260a8407f89ef04ea148c0748b0713d503a608880e1023623ec09087cd023e204c09288b10c5210cc07e80bb023a0ad470886eb0d260a8407f89ef095e03ec1c8806301d206ac4c185531166121c7a040e98c721b4432780e900f50ad608f8813024a22c4219862901fa02ec09087cd023623ec0708111023a0b4c27582b513de134407f89f305420a7414c86110d26265443185f3004a009c4a989e70a72043215ac11b11f60384271811d09ea0b7416682b505421a4c2ba861f0c420b0628a82bf8afe399215ac11f10260494458843301fa03ec05d81210f9a044427a82dd04ea148c2ba42758c521a742f289f30eaa154c36981ab1305049607e80fb017604843e6811f1026038427882d902223dfc13a8a250be2148c3a8812513dd09d60708f7f01fa03ec05d81210f9a047c409811b11f6044408e8e110dd61a4c31288df13de06c407f86d3099a10b43b389ed0c1a16744f940fd81f602ec09087cd023e204c08d88fb01c2044408e82c1044e08cc1158863116226f42e18693095e03f42cf85a1116627b4243842d0c1a163c3b28043008a1c6c4c18893073615544f740fd823e204c11988b1044e218c27885bc81f7047c40984f10b1603ec113823310c616f445840fb82421f3407e8983035602ec08f881301c2044407d84d3099a10cc72288b10d163dfc16240fb85a613ac2c5827513e6184409087cd023e204c07084f10236047427a802713ce03ec2428481112627b401282ef12a60ce41f785850a7103ee09087cd023e204c07e8983004e279c0d5858b0176046c47d80e109e2044472286870d16009433b89530166150c07d88b10c520b1213ac1210f9a03f44c180430356047c409811b11f603842438275116210cc119872301f60ad213ac58b02421f3407e89830356166c4f7811f102613c416c8125937e17c207ec58b017604843e6811f1026046c47d80e109e20b6413a88b30c4e121c09282bf035a06c44a989ef0d8a155445889e908660e540228acf0e8e1a1c07e86770165049613a88b3090e04843e6859b13de) (ReplayFast.packedGroup 6 0x58e287866882c3058c16b8160845f141c2a5422d8b12398205bc11f016d02ee28680ba80f30aa403c422b8a1a3d8a10dc2b31501041e1598106836f142c77241ab85523d0a0d2c58903b1050628982f4824b16240eb411180120c8c175410d8a3e13fa07fc31715d103ee23e834881d30e6c03d89031ee103861ff83028187160c10a81d48183123430840bf838214cc58340bb831604c203cc5f9096a187a02dc4e30236047416680e101821a4c335811b023a0384060869300b601e406480c3017e127441980e90992131405d811f0fd608cc09087890c52044437585f31c2613fc4178559119a011c1a486ef049a03ea074c4e3059a173431040bf81c201e4126811b023a038405d805b00f2030c08f80c90fd610cc09087890c5203a439c80ff119a09b40d580bf099e11e423b883b105e15442b58836817f1d9c08d8111023a136430580bf107503fe08e812102361e2408880ff09b20e541cd882f0aaa20da07fc11b023a03fa074c0bb01c2016c03c80c30236047c08e80c90fd608cc09087890c52044407d88cd01d203fe23c84771076157441740e981c2047408d805b00f2032408880bb0c52030c0908789023e1fac11980fb119a10cc074883b0aa61d5c41b40fb84da06ac36940e98176038402d80790186046c08f811d01921fac119843302421e24314811104e2182c3698765036206ac38d8837119a0e542aa882e818302ec070805b00f2030c08d811f023a03243f58233086604843c486290222128414a80c1107611e4138860b0eca1d9c38d86d3072a0e6c0d5882f106e155446640c180f20a5402d84a101760384061811b023e047406487eb046604843c486290222030423b882f0aa2157441b88cd036209b473840c181c2016c03c80c3019202fc14a84a10176046c08f811d0fd610cc314811114b902fe08e812102361e241ca839b105e154441b407980b60384090811b0fde01e405f879d004e016c08d811d01c203a47088079017e1bac34984a102421e7423d80bb0fde10cc31481110c12016c0708079017e046c08e80e91c221bac34984a1018211ec2c580bb0fde046c47988f102421e74219862909e213d4012801f117a1914760814101fe0ce43a682ef0e060f4447b407981d23844070805b0fde048408d811d0f1a20ac0638027003e21cc03c847708ea21d476080fb10ed01e602d80e10236047441581210f1a1fbc00f80c70c8a009c01280e91c221bac34982a10946162c05d8233086618a4088807901fe1d4c3aa871b0da60e541cd887510fa15542a8827a81ff1c9c11984330c5204442f287570a5901e608e81210f1a038402d87ef004e21cc0128841023620ac0748e110dd61a4c15084a3017610cc3148111036206ac0d2807910fa214442a86470e3615042a986bd0eca220411680fe81fb0bb476186dc81d3048408e805b01c203a405f878d018e1fbc16984eb01fa11e423b84750896220443b8611004a210408e887502421e34013801f021a21cc760853905de1614569410d824204743c684f109ea009c731887281fb048408e805b01c203a405f878d01fa21f425180bb0fde10cc314812481ff047402d80e1017e04843c680c701761fbc11982d905ba007c0b2810d0c8a04dc43186b5012a072410340fd823a016c07080e9017e128c05d87ef086618a408880fd036e210407f87130e361bb43b2822f10a208ac10d8874845f03f4090811d0f1a1fbc16c82dd0aa62204116885f025a009c0b3854110e508ae090811d0f1a13c427a80470696009c17288730a820ce210dc0fd023a15542a8827b0c16220207fc05b01c203a405f811d036e2104090878d073221cc2a080fe836f038402d80bf023a04843c680250fdd03f608e847908ee22042a8887481d3038402d87ef0242046c3ce80fd023604843ce80e1023a13d416e80e9125606ac466855511e60e5410d822b0ae903a602d811b023a20ac23d81210f3a02ec07087ef046610cc314811101d21a4c250802711e2050410d839507360e4447988fd11ea15542a881b7119a220446a82790c160a7c77e421b81c2016c08d811d0d261284415847b01761fbc219862909e2138c16c811105a613ac166811f0e361d9438e88810c223a6c30185870b0a1cf4049821b08362aca0a0c11b02421e7408885230a8208ba074c05b02360474415847b02421e7405d80e10fde10cc314811101d20504291822b045f187447e422b89c60b342998621057e187a0a0c11b02421e7427a82dd024a15d447e412582221d5a074c11b01c2016c05d84e3059a127447c80e90c42172c2e686310d9503fe27a82dd0ae903a608d849d11f2132427182cd0a4603a42b688fd0a6618842e58e6481d3148c3f782330866138c16687311cea178c2d786208177016c07084f10242046c08f80bb017e030c3ce87f711fe03fc0748543004e23c2074c05b01c202ec05f811b018623fc23d811d0b16384437588c70d262204250827d0c1a1d6c73780e90572184a074c58b0176038402d80c3017e046c47f88c7110209f423d860d0ec610bc3ad8e6f023a38443758693094203fc090879d09e20b6409282b70c2a16bc2f785230a7e03a42b688fc824b162c05d80e100b6030c05f811b11fe231c440827d08f618343b3811d1c221bac349862501fe044436981250536218a092c6250236)))) (q (q (ReplayFast.packedGroup 6 0x39c00a887b09420f9c3808741006e13ec27c863f1c2a0f442848d468943109c3c94091806e18fc70a866f078e03e404840e7890a031c43d8d2b0076039c3b44485890a128433ec51b1ccd121643d8d4a81fb07fc43f40cb87f2000c74686e708920c64760834705fe0dac19e40c980120312063c00901f903161fc81ff0192031406580c70cf903260ff83f90c7e3a3406487ee81fb03f401d83190b6505660ed848481fb002407e801b02b102460698e430122072241ac5191d710566420815911ea03f428c8eb91ba1056647a80fd1b9e093c01d8645084e1ad468581c902b223e207ec00901fa23d4250884110f6145c75c8d4e8df7382432e44a190f634b207ec009120623fc1e688f501fa20d443d8d3881fb0f3441a83cd10f600ec12780fd068e3d6c60d80f909421bea1a4c6d50e020d22481c00911fe0f3447a883510f634c247fc8f50012210447f49018a0e13fa47fc87b1a9923f672c84e501e923d616088f487a30f340ee8597076a0f440e347578e021b743ab47558e021b743aa48fb88920d1247cc1db1d0123d66e688f511ef006c6a548f5801221ea479c60f0acd23c61008ea491cf0fdc45948df879a0c5c73948dd862e3b7c46ac6e30dce3854466ce3f1dc5154e1fb8552918f0f3473948bd8596097a459c00f1ebd032633780c9014522c618b803b0b6503161fc80c50771210601d88768e6716ac2d181db0bb6071c39985b8906b093c42045538aa60ed437c87011c061adc41a8ee6915f07fc75f483583b6071441a455387ee154c70f48a1886a175244cc3f707691bae00686ea8bcf15dc2f385a2912715dc7c344c987f6132203ec3a3037e01f2445c4fd0c1e38442fe8f1d059626da350c17b02f21a82440c193189d21fe11580bb10fb076c0a38e2090f700ec12787ee90ef0fec101863f1d1a19bc70a80a301923bb2416c60f105a38423a9c24f0ea521d630785aa8ea708043a94873806a2d32429c3fb076a07fc42940bf817e158a435c46f00b5218e01a8b4090c3026401743718e161002131c2cd09d60b4c131837090bf18842fd485b8976187a42ac1ff040634fa428c03701f2214431f40d3806e03e4069863e8ea31d442e748538df21c0470186b7027a18b477348518cde028a425c0090bed21061fd85531dd920e630a81050ca61dd241acb27027920b62fd882b85521882412c23f1e25204e0ff8a7a8ffb13ec27c84150ba91f5631887d48fef07fc71647f3801a2e023f7c1ff1ecd1f562848d168f9b0c8c760436786c20d9a3d3c50917c11e762808bc68f27142460c478d8a12140462c47698a1234ba1c1c5090a0237121bdc38306f60b8a3b3c46b0fe9039e1e6800f03ba1d9204fc46b068502460ed80e707620244058809e8ecb136431a45c18d4a04f22d0c5a108be11542e040d38d02034a2d0c3450b420d0a37dc6fb076d1d5e1a482ec8eab29e41a4c349076d1d4e0c986a08ea317541568f3a847308e42f847138a16143468046ed8dda1c4a343c50b0d0d19f633e81ca8e9b0ee405180c903951d1e28685090a02345239ec5090a02350a39cc171039105be0b781c88e6b0c5c2e545b38b66172a398c5010a12377238ec50d0a162dea381c00b006a060470346fd829a09c234ac14d0d2a292a377c3cd1ea11bae01980028dc3172c7118f508da70fe41e68e550b9518ee286863a8da3142c5ab46cb8a022e5a364c3cd1e611b1e32f806a8d8b11ac1a246ad82961a8e42981288cab0c6432a469d80123b02349c0390c891a2e1a38b2f06011a2618b86e70dba0c0470680fe8d0f14242808da28d0733541278d568cfb3aac358467b828e3be233bc0b1014119ae0ed81288cd300dc00184798dce1c0423c466787f238a42e546558cce2a42218c153086118ee28585011a05031637c8e270cda031405145bb840616ea31cc319079a173230ec3190601184618b866701fd18361fc83048c130fe431d8f508bef18dc08845f3868a0d0422483471e4d179637e8f508b9b0bac0ef85cb87f20c0a2e4c269120a13c420c436786ce0b8a2e1c4b31e1917061a882e306ee0d022dec3ef103d16861be83508b3f08fc2f8443b847a10ec72c454f8646054c2a7459d8632112a2cdc27f0349163e1a084b308e1136600784d88ad7084c0a245599ea2002418c8e328aa738941da45518632153a2a5c6e10391150e18c8ec086b70a8c134435186a20d6a142c5f7050a184229fc153057d14f61a28e351e2d14ce36e82ea855f0abc087452b823e0474044418d831a061c13444d99c3a383c38b812905d61356295859689a7084c0ea44d1891212441a144cf829a1322266c6a50d720442264c205027a1a8c37f44bd8cba128e0b6813a880f101c1ea83c0894311241a1448581620232053c0a7011911ee23283c288f30c141b58ea10689112e33382ea887b11947758a3d068910ce20783c0886304a42c8852e884f00ec1278ed91c350f461f881f90bb617521c9c3190296153a1adc35b05c50dc6238805a86973964222843b06250d26224867a857f00247ae42b98c56187215bc1190ead0ad601d867c8557044c32a42a18646291a14fc5110979088e1358222852b0c9c7964293887a0d0213dc27d0b1d09d62bd8ec481d306c4074427180163c8a137c237055509b61aa8682849b00c478d424b8c4e1cd2119c39b1ee1) (q (ReplayFast.packedGroup 6 0x2f65558ed115a9010627a84f11482067400c81f7065e24042718011070a005c16c82dd02ca008c52e846d0242046c08e811f060622d43718e1512a6104c05789590fa627e4444890903f206b402080eb017a072a4a9c017033a29740e182d902360474166811f1531240616e82cd033a004400b819514ba07dc27a84f11482006419784650046119c2718a710542254c008801909ea138c1c3834083ef29740ce811b023a047c5408017033a070c16c82cd04323c4428a858103860b6416983df0a5624040fb4a9984322a063c180ae94bb070c16982cd00b6262412f4a419382067219ac3350d61270608e811f07ba022a188c3551cf506760e18a5d033a2a041888017138214ac0088a4105b20b4c0fb85150f5a2c4a520ca6715620bec27884e305b2048408d811d09ea0b745848a99066e05940a887af117e01dc0318a4112ae24bc1c24311833a070c54883109553001c0a58e0a8aa30f342a84a9185b20b4c29589c10a2607da188c0111502067408d811d0622037406f824708922a4254ece1b000e3b62188c1c3151e0c4434e896d13812a4640f83c70c6616b20cec19d0236047406f8a9108d62c0a548c1c310210676540819d0386297417d84f109ea2a4454e4a69863a29a254ec33702c52a060e18a5d05f613c4271811b023e105c54080ae833b070c27884e30236047c0ce8a8114e5067652e82fb09e2138c27a82dd059a2a7419780170022008c1c3819d054229aa46bc8d715b12a760e18a918a2a140c547ce6704c52a0616c82cd002e086253dc44901bd297600c8aee93e30cac73649c189e213ac2de48119ede098e2718262901700642098af48f5b15fc3184095812a270404b88e0812b026404a89088efb0fe41ff8b0e804729744f88acc8043203c40585b11021007e090811f00421eb400f88008043048408f802300421df253cc5dd0a7529764f8831d15a928a616982cd1445262608d811d01bd23467018eac8f7726243dd806311a521ae00a8a6a8d3b138c16984eb059a1a723e2c11b023a0b4c16688d11e411a560c986948f070eec045414385a60b740a1469d84be21aa319c1db0a5515f60fb852a8623138c27a8311070d0746278811d09d6047c2be81d10b1218ca330ca33145228ac12780d28ab700ac3c1412d868e13a427584f505ca0da416982dd031e046c08e82cd025a156c19d805b01be288a2adc34508da1a72150c12102361982096c4e9025a0d1c4f880150f8a0a84006842b823a047c04583c70da904b627482e505a60b742ad855514ba063c09684f105b213d453c85170a2a0cc42154a7989e20b6431885470bda16044f94a5d85ba0b4c0c78f59025b04b42954a25832604ea274c18b09d1288e72e825e93e713c408e84eb023e14ac04581f507dd27c6191831915d5235e27a84e3070e0b9427883310242046c5778a6b0632198646b86610f7a019c3cf46618242046c33044e9868e0d742ad855509d127be224824700b5166e0c98ab489d305fc54e859b003613a24f1c25f00b513a617284f109ea0cc4572831909d2051c0a98f571601166e54e82d905ba05745578a8f062a0c8c18c8b010b362b921f4c3e307d20b8a2f1c9e30bc502d605a808c93db160c0ea49eb8486279e0dc816483c7055c0f189e7026527a618e852f1e3e0c0a4f3c4fb03a91c3e18b82308b37145c2a44441888202ba2b5ce831e5604d2277c2130b36134a26bc51d0ad5132e58d8995086a12e420e44398b06380449684390b3d124e21a849305c5094e129875e889b1b34387844c85870bf41ba42bb89ae0b0c15d84cb09de15b22e0cb2b0b810d6e0e68995010e038a11ac23506b50b163748e031c0a0fdc1008e951dbd0926769803b1db1083e10781e503a9053e32d86b9005e032417540c7832600e400280770c8a18f406386a50d52395c752813b02fa01b403481fb03fa053c1278249095a0b14348810081eb0224046849501e926fe28b84fe937b122425a82e2932b16241e1491b89a2246a4c1c1e90185254e245833b08e5250e7888413042a030c04280ae925b160c109851d0bb1083610681e503a51dd62c481d48d831b043ba41eb8afa07ac0ea829f03ad24ae2bd83c10a1e10da494c1c70d62381407045ab8af216ac2d18443047e17ba1d1c053074601c402b492189fa0d0c1e183c50922246e21a853c9223122421a84b105c510de21b82f69217385c2d443ab8756157a482ce351d0e0d1221bc2f9086e0f0a459c3cd1165240e1ab82f491ff140c57848f980121a8247ac3cd0ead21fe0fa862290fb01cc07246a183fe1a8406342b982320ae215bc62b056d0aae31282aa84f7189c13d45e78a06179a269c58109a521ee1c7871090ef091c07248419c063a923f7c1930072204a0acc0a102b2071a064c0b11e8d031e3f781771025024604880c70e6a1b9c0048ec2818f002406488410122031c0098c45090b00dc24285e4819302440648841018e34d2420c00901223b0c3c9c3f908f10d2609a887d0261024600480910692006c3c9410d8af21424086479390f634da1e8c28104bd0d260488db281cf183c2fd409181ce006c1e88037049e02441a443d187a230ea3b4c57912851d56023802c8693000c1a444a180061d52242c24f01210f4600980e781ce21ec01d88771a91039e073887b090a143467840e7890a) (ReplayFast.packedGroup 6 0x91c571846500b50276571803f15a613ac27a8045007a0da41988a8b0066119479783f100a716f41a2403f89d613d40228053007a0da420a83af004613c427181210236047c04e8015159a10641fc8005007e0d1403a846d00260644001856f15561b9c70180c3060604fc01487a4807f10541fc8121023a0cec74688a7007e1f9204ec053000a014c01e83af013a2a2c150824f157a033440f409d8236047404e80dc80a7014c581409d848e0ebc278811d09d6047c295808b03b60f1c1f785ad03da2af2029ca35008f0d74022c0470f362cb4029809f008a0b4c16e82cd007a0274224805b1446063a04ec047017a2af40028047013a2cb4029809f1516093c15040bd808e02745308b2d00a6027c5458037008a05fc31982a1048e39743af87bf153502760238053165a027420a4045808e2cb4029809f1516105402280f914c2027600a874f06863bac566836b08923c945694045808e048408e8059008a28d2024c4150c7e1a04024405395a2011e5818047001a048408e8053165a02f4023800d001e2bfc4f98a2c808f105416982dd1606011c01e809d019e03e4022818f13e62cb472e80bc819f2cb4581809f152d02760238b2d1606027c20a82d905a60b74166809d14ae00541a180351dd62a3422487bb1525033627882d309d6047c1f781ed01e902760238033165a2c0c775834106d6027453380150ace2b9a04ec86b082a02741fc8aee813b2c0c1a18449008e00cc7464047965a2c0c57f809f1456105416c82d305ba0b3401d8047144e00543a78eeb14720dac5328a44808f027c01183430892011c34e8660808f28ac01d84150ade19b432f86351c3a03e401184490cc2034c2c382470ebe07640ed81f90252381c04e8169004a01a2022c0470089012607c80cd13de033a023c12102360474023882f00861e82023c1210236047402480470f111f0e28488f28cd7190433547bf83b6381a3ddc3f91d191ee616982cd0f5709942cd479b95fe28d2022c121023604744678827008a1e6a319c00b0c65014e00780530d391a9e08d811d14f51a7672e8a2c8c67397454d40cf81f2033c31e45bd86d620222cdc05b09c6046c08e84eb01ba11c22c6c3b706020f1c75d456780061b9c30e44e982a2030a20ac02314f907de08d811d03ee037a198c46713110b7e407809713b10b562bf85d48543008c5458a6101a629d20cace890279050e1e38496825f1a9c09f40c38c8604ea011c023160502b6514805a8047006427a801100460d142718386808325144b280671195008e0088b0300820b4c16680230b120064233846504ca076457e812f015a030a097c023002e2c0c2328aba8187125c1e3858908ce0b34169846504ca07640fc812503b6030c72e89c114b20e4c53040c388da3a9435280c305be119452a40238082005c08d811f00460fc40578215003204bc5588ab907ee2ab2097c11f0236010401183f1003202bc10a8b03161604bc0a18a6f07ee298a0a1c46d028504be090811d125e06740974143823e046c1f88019015e08540fc814314a23a9416f86a482870fdc7528a390d4a0014595412f95be0fdc56640c3823a13d41ae80568047005c55a8041002e2c0c08f84f109c6046c01181f914e602bc20a80c305ba0b340ca812f05aa160c09084f5066228e40c9807702860a843de414382420b741668195023e1dec2c182d90056050c0b287aa8663010408f84f109c6046c01181f914e6160c1988303063a050c58b4331808207e408f84f109c6046c5398b0305ba0b3400b8195018602bc20a812f08da292427486e685ab160c2368a2714c6001445a814314d1008e020801716060b5410a801914d6160c27884f500460a861988649066d008e16e82cd032a0a84011850b05ea0cec2cd812102361eea0a1c5151cc9008e0a180228543048408d87c3130e0184470414389e213ac33285bc825f13c4090811d09ea24bc02b8f6b033a0cc40a1833b025e29841508e4b0a2a008a16ac2dd059a005c0ca8b0309e2138c090811b023a13d408f8a7305aa24bc029819d067600640568aab14c20cc43fd81930542009c3df42d585ba010416982d51cba063a16ac11f09e2138c08d8a7305ba0b3400b81951606048408e82d514b628c42b3833b015a01dc3c887b900921f6a2b3c121023602b431980770b1a1f7216ac11f09e2138c08d8a7305ba0b340208017032a006405681210ace298c51386330d3a1ee40b481810f960b5452c469d823e1a744038027004a2a7a34ec11d02d206040218a5910f20b5628682d48c67048408e88590f7e010c4c045678242046c08e819310b223643df898100c6010c71e8a38835b003c0944041808206b40fb8ac089d3001400143858a16159a0fbc46708d620420d6c041024204740fb869d070a24bc0d6438583ee11240208a33000a01045438ac5023a047c0458011078e297c1db83e70e0107de0208ac10082119456541ad957a06767b584e915fd03ae4978b02817b0b4c166846500b61f1412f4041802e00640208aad017a004453180eb10821ac2075c01900822ab40d680bd8082067408d811f03f2080440580ae80830b64520819d003207dc00b802314ba11b40e1811b059a047c02083f1015e07e410c8f11078e03ac32280030d4a1b7417580bc81d703ac35881ad8c66071a075ce030012))) (q (ReplayFast.packedGroup 6 0x150479e44938bd603aa1c8c1130722018c236c4ad1389116e12284471cb1043e153810e8217130c08544558b6e1852161c4a50585069e31581a681db12a404d80ec887b160479944378be205840b281b90a9910ae13f82a501b9109609482eb03b63d1a19bc96d0a163c6408e831086130c241cf8336852b0f6c14a441b8b763bb220cc7c9020910566a0815319e10fa618e83231aa10f8620480ea86f7052c00380c286cf11541a1435b87160dca1a8c4210c9a1b3a16cc3dd05b10a0e2348e8f06b6276a12ac4b309120f4c12a80eb023a3ac202dc9430826016c06d8b1a84c3037c141826086630f042e183c485ff1614732423b85a208ec07a42e38112022c0ed83c70d090b6616c83c085bf09fc06e42dd82a20afa0f5c0090b39007e00f81ea85b3007c21b42d5803e0fa2169c01f09250b3600f891a8543007c482429f803e14f214ac01f12550a4e00f89208513007c4de4235803e08d2134c01f0ad5098e00f836684ab007c1bd422f803e168210bc01f087907de00f8350831b007c0c641d1803e0f820cec01f053d066e00f8a3c832f007c7954191803e0a520b4c01f0525020600f8080825b007c22d412b803e0952090c01f1c8d047e00f85d6823b007c27b411b803e3a1a075c01f05c5037600f8268818b002431c403f803e033c062803e819f0d341a040c592220d1205ec3550e8901fe0de8f3c80d70034387405b842a3d92029c04d00fd011e2878892808b1474725404380061b9c17f401f803e2c0a01fc5171c99007e01f801f08d62cb201fcf19007d008e35a8eec80431fc4434401f807e007c27182d309d60b3413280c500b5007e01f811d02422c0c4978045008613c401184e30042107400f84151e5e011c5878af507f216f44b6803e808f010c278802309c6008420e8b031e5e105401f811d024224bc022801f00a61df40234053808613c401184e3004210745818f2f007e0474090892f008a105457383fb15ce00fc00f8e8d08923c62023c80906d625b2022c03b00d5008602282d3059a278c01f84e309d6011c021802309e2138c16c82dd00a6119420d80bd09fa147c28b8165004102f602984e3004613c40218465083600fc05e84fb0bea033c19582f506760c4a067c03f09ea0b742ba8e2e817b014c2328045007e220c54884fe80a700fc06e80459cba138c01184f1008602f420d82d905ba1ee42c3801b02ba008616c82cd0046087c01f80cf14ee011402984f105b217bc01089d9129a149c58b402189e20b642f782cd09c6188408d802111de23ac2d88b28804313c416c85ef082a047c04b82df004220042938b20808b105408d811f008a109441040cf89ea0b742ba80ad8a2e3992029c415156a08145944045882a046c08f8821013602643ff4043807e270454b8b0b007600fc0568583019e2c0c324801f09e2048408d84f505ba0b340218449008a065c029801500ea0cec31f83371c563ad41794053815a033c5818045007e160c324802300a6396c28d801c80a700fc08e8121125e00fc289801f0c8a1a6c55a8a49162e1bf45514045807e160c324802309e2138c16c851d0426220c2f880eb05a9010e01f80ad0b06033c5818649003e13c416c82dd059a016c0298e5b1106144c2f88043002a059c0cd84d70c7e38ac40f8045078e3b7416a4043807e160c32484f105b217c4029805b00460b4c16e82cd0b92010c2ea40538a36007c20a8aef07f2014a075c01b0831033e16982cd017a1eaa056c0cf015903764e08262819f0b6401f851305a6143c2be40c5938211c2056c03f138202b400f8415019e2a5c5858ab5018a2b1a067caef0a362a3a05ec9c1007d02b601f851d13822a3a023c9c108dd011601182d9059a085c021c1cd0a55007e01f811d024203ac00f80050086001c5164043807e0b6416982dd059a270472e8005146629140218163008a00fc56b83c70a0a105427882d914a217b4429822f1461010e16682d9007e270416982dd000a291420a832b14720c5408e811f0085011628a8046803f00140228123015a28e434e801b1466105401182d905ba0b34518821702ca07fc00f40ad807e011416c82d305ba0b344e08a45148e0bec01f841509e213d419b831d15ae0f1c3704047902200fc2898e66808b001c16c82d305ba0b340028a2e8087172c3718e2b01160f1c7a8403f817a010c28b82d90a3e0b7428d8047015a13f41668023043e075408d811d1d16011401f812d09ea13e42ba81ed051103360c980c280870b3402382dd008a010c08d811d01be0cec3a7819b11ad02f627580430236047402380ad06623a2c2cd84f1023e074427f85091f1102b602181f7008f011c01f8009007e01141a3842a813b0c5c76040478076011c035c035145501261a386d4808f067401f4043808a00fc27584f5033a0da201fcb030092010c01f844900b60b4c1668047146a18cc0fb825e809300ec0248a8a80872c0c021836b11f600fa021c03f0892046c08e804301be00fc22480ac8087000c373803f0892016c20a82d3059a01240218015159a202430683f115a62c6c12f40498d4e00fa021ca611536027431e8e570c6a387451a841505a6047c545804901f201ac021812b03b603d204ec04715a100fe022803f146a0d74581403f800a00fc56984eb09ea011401e83690662027456680150542) (q (ReplayFast.packedGroup 6 0x24740d8872283670a644b4894b1186026c0d94299837618543b68773077a1a4415e8977129e232c02089650136149a0ddc97912fe259c4be884f0842189c0dcc38f09c506ce4b888c3127a1e944af41018f1215e4284860f0b4606ac143823f0abe17a4077806101ba18643c485790a12183c2d1823f0bfa06ac14380dd04b60a2c04540ef869e0d64075845f0c2e039a030c1ab059615e4284860f0b4617a42af878900c20d8c1af80eb0c2e17f407384630ef101862bc85090c1e168c03080ef0bf9036e21085a680c315e428484ff01b601840d581b3030e15e4284860f0b4617a42d7855f0b1616fc28d85c70b8a039c197872b08ae036433780b906d20e240808a171412287c3f2842905550406125889710d222a442c88ad095a0a6427940db80c206ac0c385790a12183c2d185e90abe1da42df851b0b8a039c197872b08ae036c06c866f06d2248c4898833124e24244928919071218ac25580ed8852138a030c5790a12183c2d1855f07e21cac07781ab0af2142430785a31e0a02e40dd81b9036606842f485af0abe162c07384af08ae118c06c80eb0cde04841c480610b8e13fa030c68f084203b4030810105ae0a6c22a876d0ee20ef437982bd121e236c48a87a900ca0b0a030c421022612a404d85a71386253c4e4899113ba1f1c17e80610a5214aa076c42101da0b5c08984a90b4e27244c887a513c90b5e16b882881db03b4080829b08aa129c210876d0ede0ef43868401057a243c17e8914857b11fc3034101926a092c41e40ed8842044c25482990b4e0404223875d090203b415e86468d1f1dec25487c301360a64080868f0d221afc3b9845512e208244d547c390ce092c4e9477b9062092c48f45a78c4e11fc2d3472b8356061c16585790a12183c2d183d1092e392c39585bf01cd0eae1658778874b13942768368865f0cbc1d283aa8ef307b41e8472b891611bc26f83688b4f1b341de860689b7136c245882c852f026c20c4207844a04e414b820685630ac404044938c1e15e40de812b01ba18042fe861b0c32115c24984ed0ae217ba249c4930ae912be30785790bfa039c24584b701b611ba221c48b096203aa197c443065d0b7e0738e110c360b7a04cc72b0f021de4033877a804300843f6809b01321faa223c89d117220ec42e886f053612ba1d3c0090b4d0b5e47188e111da07ce252838d0c4e138a0d5c78903da07cc16b878903da07cc3e185090c1e15841d385790b461f6c24580eb0bd6111c2f484ff035617f43ee87ca8fcb120423f88aa8fbb036404541ab8356222a3edc5090c1e15e42d180e71c220aa4077862085af1f0c284860f0ac20e9c2bc85a30f1208fc26e87db01ce186c16b857301b91f6e3e185090c1e15841d385790b46118c25a85fd09fe14c43e5c8bd0ae91f2628d840f06250276006809c8acf159c1e047c588ca0cf23dfc3550a16266418845458a160d544b6826d084910161be837701d610fc202442585f20bd41cf82d480b3021c02c405181e20142195c517065614142a2843f13e102c600486571c3a383c01780b1084906461be837705aa18e40c882f880ff183c28782f50f8601fc2af47b99dd611941a3834506d625523d5c867113e16dc45242d78c2e17bc16b85748f4b0a7425747a1894a129c4b34245888e09142f7479b92720a6c14b89468ab71e6c2ad87d08f3700a40128816882b052c20a41df9e8a077c74946b3869a03aa0e8caa712061acc1cf81d08f1315e428488748efb3c2c0f481971cfd039e2bc80e6819f0ddc06745a983ea153443f89eb0b5117462ea85d104a70aa442d41e783ce094a3afc3c507860f5e20483d701d51d3e28981e9032e07523a4c4651c811d162c2850f05b11b3e269821303b201e421c46c789f6170e18b85c31d251b0e2c482d88d4f161416c469d89f60f02342c1471d050fbe24a83ee876707b47b442cf87ee0ecc18282cf0b223c0233bc1e91cf10b8e35882e30cda19da340c51d0f5919e60f4822a84d7080c494420b8752158a0f1c20b03c5094601880770d8e15ba111c26b038a088c3618250846b09fc11a466f89660e7407545ed888617b212ac32b0a2e14142078581062627c412a83c482b319bc70a8158832f0a8c09a8133046e065a177c43f114107460e882ef08be0d0a330c3c7143913063a489411dd910162c083c30782113c20280ea839f13042c941cd839a073c76b45418a8204ea326c2011da118e617a82f7073a0b52319c3190646335a087c3230ba5038e06f810f01c517d607889b3002a043c06f45d78646054c0d68b250a5d174e1008a788b9313ec27c84130ba9170e1f88ef105d516f62868d1c8b4f0c8c0a985a68b771b1404f836b068e25522d8c6e50d720c0470682e88b5b3b4429d86a50b222c122d0c42f0cf10b3627d8467059a0f122cecef30dfd166e1ea80ea8afb0f74782456b87be3c122b3c43b01150b3627d8467059a0f0a2a0c06500590e8e07883a2856700cc002863e81572c6c166899480b7016c055894282170acc0854455894e1152104c2250272082229ec117090226ea257c4af00ce20e220cc87b00ce0a7420c452b871e3ba21bac38f10f639241ba42ad84b2180c15681d88a4f0a64256810489ef0f5c17c84fb1d9913d6151819689e315ec53f44eb84fa3df2271c115090e174c7c044c38382) (ReplayFast.packedGroup 6 0x2fe403d809b013200ac0dc41058c1e14242af85790b4601342f585e701021e2411f81ab01d613fc29a80e705be186c0c381050c1e14242af85790b4601342f585e7010201043c481ab050e1b140f6825e82271cec25b80e680a70ea402940678f1215e4284860f0b4608fc0d5804f009a179c27f85350abe17ac040804101b6009c08d806701d6126c08940678c1e14242af85790b4601342f585e7010201043c481ab01b6009c27f8535047e1464030804f023626fc1a7806700ea046408b806580ca305c0fa814b1825046e4fe80290fbd044e02685790a12183c2d184ff0a6a157c2f585e70102010406d80270226282c01487e8822715e430787890a12168c11f804d0bce13fc28c80610a6a26fc2af85eb0102010406d80270a46044c08cc7d90fce1f1c3e082fd027234b2089c1af01da1cb43788113022f00a44d04113871e01941b9410b8c0212d42fe40ed871e15b206dc5090af214dc27f4041873a19bc08d80e6804f15e4284860f0b4601342f585e70a46157c3c481ab050e08fc2c5804109fe26fc28c853500c2020407685fd01ce013c0af844309620e241d4841d0126036c05282a701ba0684013810b12de25fc4ae894f109a20143128429044e2594255853c82170af42758846804f1d8c217856d12b6200c01387b481db148c39d82b10976263c075841d1e0a0e241d480930516036e06d84c501da1cbc1de860712ca12b446540ed81da12b43d8895112c503b646487111175036e06d884512ae1ec44b1895f12ca121c21482b881b703b406d897b128a106446540ed918624f420c896a81b7042c15e85a70eb610a43ae88bf127606d43d74041809a15e4284860f0b46010429a84fe808315e4284860f0b4601342f585e70abe06ac3c4823f010201041a786c501d6117c16f83ab1c2101062bc860f0f1214242d1823f009a179c7ab80610a46157c0d5858b00ce06c41c483a901da0ac4085804112c223144ac896912ee12b40e640418082129425488c08083044c06d896512f625744a2804105fa0dd2089c94b118624f44af829712d5042e08981190f3103b60d883890216013428480670af2183c3c485a3047e179c7ab80610a46157c0d5858b0bfa013c0af879b03e61e840d981170c4e06ec2db883f129203b44a541bb837625c20f9c96112f225644b4897712e60aec25581cd8852169a0d8c04d0a12019c0b1810b0c1e157c2f380810af21e242d1823f1eae01842f585230356162c075849b096a118c2fe828b009e1e6c0d98369007a063412c81cd12c2231449f89731ad606c420c41cd822e09ec42785b7107d045e4bf85b7129d042e02685090c1e157c2f380810af21e242d1823f0356039c708882d0552137c0c68104810315e426d4067809a183c284855f0af21cec1e084ae80c3073476b82a30431013e1528080809b183c284855f0f1206ac2bc85a3047e162c02685ef048a20942d584ed083e01841588209009e0d74362828b00a6019c73481f280cf0a2c033802b00520892033c28b00ce089440b881d1032206c40a81190465019e08b828b046a019c08580111e91019e0338a010fa227fc4fb8a031336241c315848704c5019e24080670fae281450589fb133a24343138263853a025c1c840678c5600943de87cf0f3e0e3c14e80670fa6045c2528097138908d63c7888d110a2224447888704670e6c25280da83e709f40f987af12ba25644ad8957090e08d20f9c1f304c60e6431384eb09c61d8c217823312e612944b141f38f661ec40f987b684fb2114421878b108e212442684a5071a04642d3426392de25dc4b2897b090208d625282b6844b1e143bb87810efe07cc3c342098a12183c02685ab0f1215e42d18245047e17bc2af82090c020cec027c1ab02c60e94027808a841301842bc85090c1e168c3c4823f009a17bc26e882a837321942db88908363080c399415f81b20a2a030c60f0af217f407385090b461e2411f804d0bde13b427285ab104a157c0d580610596061c3bc846b020b058c1b440618c1e15e42fe80e709ba13943c485090b4608fc095806106ba03be1e0846e80c31e240d5828715d9013630785090abe1e240d582870af2168c2f480ef00c20134080c26315d901363c485790a12183c2d1823f0356224c2af85e901de01840af828701ba18642fe825b0516039c245866f054e10ac11a828f0b5e162c24d84b1020206cc02681a301360414049845a820b10842238115090206c4082893513722884033862b071e11b2082c6250c2a1dbc3b9870d0d221c6c200836d071e041449841b19392284c4d186150d82082204dc421057a1d6c737875d0d7a1c2c30a81b10372044c04d81050b4e1004104836d134906e6313883d126606e448b41b18c4e272c43881b913bd068e143823f01ba0a3c2c5845b0126068c15e875b1cde1d7430a8a11124e26c40338104834726bc4928a1f0f4a283a03dc2bd04f61d8c44b88590f2220cc444864f00ce068c1cc807a809b0a1c11f80dd051e162c0d3804d1232285c50a89cd113e044c31384eb035e089413e8efc834f06c411282990c2a22944d58a1b143209f410486bf022a069a14cc76d0ede0ef435f820910ae3e044d441b193aa23944c587a5138d0136143823f01ba0a3c2c581f5031e00f402681b110ce09ec4e941b1813608943d18831123e))))) (q (q (q (ReplayFast.packedGroup 6 0x8d60d9864483631c6470284fb09f20c5c749852f07e2176c2da85d517d906360fc8175829a03fc27d80070a162e840ea81db1c1604a434b8e0302f204ea07fc0ff001203fc003871c81ff09ec07f826903ba140411a850b031a2e3c0a681290d2e1a6c34c8e031c2a386c09d81750c89063607f826904f6140411a850b031a06c40098b3c83631a4c34d40ff81fe140411a827b03620a1428482911736004c01c8b4881ff06c42848501046a09ec14282911736000c31a86e70cae005c00d8b6317963a4c18b815310c103ee36e86e7062e0c0418180ff013612941c580fb08fa1084376429183fe2d8c00c8bcb062e0a440a6869b0d4a128c09342918b622f5a142c501046a06c42848285173609ec0a6813d0d3e0a3e19180b0850f0fc4778809a850b06c428082350a12006c5e58bf117ae16ec5b9803b049e3d9a0d8c501046a09ec0a981b084fb2d4c00c8b90836309ec0ee81290d3607740d88eae84f7140411a871d09f213ec3188509170e09ec5bb827d00362df45bf87b9171509f6191850909f213ec3188b8717022b6c1e68e0f04fa2df431a84f909f618c400a8039167109f6191844b06d617cc5bf427b864613ec27c81510ba62e2413d86a50e4e04f429781f903fe176c5a887fd0baa17245be83f1118e2e0213dc32309f61b9435c811115b60f1c5c086c70782103c5be417182e2381a13bc1930a4909a6284850b1779098e18c88c684bf085c5f4425187ee11e2125c0f907f2028a11ac24b17a6142c5dc823504321adc35a800f11ea2f741668b6f00761912125c24b0a162ee411a800f0c8208642138b6f17a60b3447a82328497086411a81dd0392142c5dc817113a105be00786410d6e000c0b789d0848b077401c863f1c0e385439c4243802e2d7a11ac4fb09f214043188b82846714045ee42298a022ea2113c597052208a42f142258b2e165413b860a8447189c3148594843307b4398420b83021bea0f6c20b0f1a1d1c343800f03da1cf4104c14b019907b60f6801b070507b60f686dd0dce1d1c1048686841707b436e86e70e8e1a1c00a838304130c64103c68b15d107b63a38687001e190471f81ed0e7a19740a5813b02d6000a0f6c1ed00261e320f9ce3f0c8213ec0d68937027907b63a38687001e3ca20e6c4fb09f21f520dec3fb0ff106ee27d81db1db616b2066c039019906e671a834306b203aa0dac38101d506ce01d803516d506c60bd81730d5d06be1fd8203014506ae3218a4a834f14246d3406383fe018a042c513010a07bc22282f6834730bc0c98d228343159c047419d889e03aa0c6c1dd0235061e00386ac82bf187c2bf862082732d0c0c08c0e8257075c0cb89ec8133141c0f486771ec227b404c81348237054c003812882330f9448541178246105208ac0090a85044e00282508217090c21b4105842610e205ac1ef01690406289826880cf144c03340ef8b0a11ea076c1f5033902962858e2e8137003c1754099846e13d2040c48d050901ee003843080eb15e44164067836e0d940c580bb0986158a032c587055a217a031c2031a4900ae70283031c0619b4050802b027901861d6820a80a70c6445a404d893e0132027c291044501361ad84771d45010600786a0805332cc1008c8c804f0dc432340218af2183c28485a3035600840de802709fe14c45834027835600842848789050e15e430785a3047e06f406e849309fe14c42ba84e709be13b42f786190b8a039c14381f50782063c270846e804315e430787890a12168c02685e70abe17ac010810b0c0217f44db82cb03560a1c0804025897620aa010c579009a183c2f38021004a039c25d882c804b00842bc85090c1e168c3c4823f03560a1c2af804d0bd6179c0408041009e014c27f851900c214d44df80db004e148c2c58443096217e40af8389082e10741d78f05012601ec033811b0052120403180a500ca0f3c383842f01361fa4012882280cb10b4214881c80c701d40314029940600a43f14063822a162c2408063035e03b439b8709079e10a44d080650fb1018e4988a0b0fd226d4510829d00c610a4312846c80cf024c2438f810eb61d843b1875d0d7a1c1421780990136019c1e784c708521f5c4ce81b51219019e506891d139e019c3f040998126029415380dd034215b41e881c30132269c10389ce81330f3c2168429103501ee049858b00f6029415380dd034203bc04c888c81df15b4396872f1cde0ef42ad82bd023622e4437829b0956184a03dc58b00ea01ec077811b0f2e019442e40ef8c0e0af426288a3112a215c20c883080f71d6c3b1875d085e01ec04dc1af0ad901ee44d886d106e1e54033c0630a4d00862bc85090c1e168c3c4823f0356157c02685e70102014c27f851900c2148c2c5806700420e2426f834f105a17e40af809b00f61eac15e8763085e03bc09581a10ada22dc43685b7115101ee30785090abe15e402685e7010206ac0298021069e137c41680670b1601ea04dc60f009a179c6f2407b849602e407740218356183c284855f020a057c02685e7010215e42d185eb01d6117c25a811309361e2411f8041009e014c03384ff0a32018429a80db004e058c1b4803d031a061c147858b0042024c057807b034e026c0d1407b84f61eac15e807b0ec606e42178397013300a43ca402184f601d422d80210ab6) (q (ReplayFast.packedGroup 6 0x5d604083cd0a16142404a805f031a05d40c3418d879a0afc04a40818102025412f87a717c6003c2ee832302a6175c29781db029e1c9a040c09502a60202082c01b171d020604a805f031a0064285850909f606c404081f903aa076c05885dd020a175c5c74105812a177427d81f903aa076c02f8019040a175c36840b196c608145cd40818362017c0588095020a063427d83c307e200642858509037609a45b18b9b1dea1a9434f86b91c3a1c540ef8ae9068e02020efc32304d106ee2ee86ff0e861d2c38a8e3f0a5e04f41918b8e8363006c02f418d8036142c5df800f173a053400a80cd169504161e380b107e2017c00c850b0a120254082814d02ea06341348b63099a3bd20c6c095099e0b74368410580be04140c3c01b1739041602f83c70a12041400d8b9a820b0254285805f003614fc5c740b180be142c2848095092e006c1e380b1020905d65df8bef001e046e19181bb0a9d04165da8bd717260b745ec40b189f60f1424b848908b202c4075837703e502c61ea8496812f0f341fd8674812b14045f2405f812e017c04a82330162003c3ce821901620f3428082430c120dac2f98bd2816314042858bb8812b017c04b8095020a02c412f8175002e1b441fc811b0426142c5df411b82ea13ec0ea81db020f046c07dc9751d0902c6082805f012e142418b80fb17c2005c5b187350dbe054c05840fb820a025402f809701fe13ec0838ba7148628fc5f1821303aa076c08d864101f5041e18b8523079a1b4c083801716a9041e27d801716ca084c0ea81db0361041604a805f012e03fc27d8ba3179a2f14284850b04262f2c5d981d5079a076c2a7409580be025c07f809517462f14284850b002e2f2c5d98b590bba0f341fd8efb0df21bdc3748e1d0b7207e40c3409580be0414134825f0bba0fdc04a410580be025c284800f062e041c0a18017020a2d720a1c3cd11cd041e18b8be1002e0fdc5b181df0cce0d1c224834317ad017e04b80ff09f6017c0838509001e050c10c8bad17962fbc18b801716c60ffc10a81df04621a6c3938347078e0f0c0a98081801e13ec09482db0a5a076c0bf856903ae02042b24143820e017c04b8143179a14045f38a53149e003c07d801316960f9c5ba82cd17b1050e2808107012e03fc0c682430bba050c5d18317101a085627d86e50d720a1c1814143802e2d6418b82150dca1ae4181809b07e2050a10ac31711d106362808107001e025c0c68bc707fe004c5a28319007222d20c6c1070bba06341ff83171d261b7c38a862e831b1774083800f01fe28ec51b8ba3031a000c322874b0c6a1a6c0c381f90dfe0fc41fe83f5092e0f1c36a8e0f0e2e165404d8483063e1b341de8224831b06cc1668bc2830f13ec0ea81db0235041e02f809704d2005c36885010a162ecc5dc8bbf020b17741ff809582a627a202fc05f012a142c5d94095812e017c0ba801309a609a42c580170da2076c10985010a160ccc0828bb9020e054c08d831d000e1a5c7028659060600bc1f8809482eb03fc2858ba082c311945d2405f82ea003c17280ff02c208a45d183e902a6044422586d70cb21c64016852d1096017c074416182ea025c26981db00260584280818d030e153c5a24187806e061a0d8c54f16bd06362a78b6e830f003c705815317c9058604b84d302c2021c10984fb09f20bbc0098509002e1404082859f020e1a342ea4175878e058627d83c10a12025c280816102ea084c26981d904a604120bac0ff1761058627d83c30a1203fc0778ba509f61b3a04bc097031a06c407f8b8d0a1614245cd8161172a2e445c7831702ea2e742ee862f09f61c9c39286b9061a167404d417581fe2e3428484fb041e148c0c383c707aa17c40ba4187850a2e7a0bac0ff171a142c5c78317001e13ec27c809b08961b5c7028e9307e2125c1e285cf07aa0a241b581f3172505865c7800f17220c5c1e685cd16a6148c09181610666054c15f8949042a2e7204bc1b1031a03fc04b8ba313c21a942858bb3001e053427d869f1c3a06b40ed81d7179e097411a4097836206344f086a50dca1ae40ba8097001e1b1a04bc175036206344f0869f0e2a1a94372814d01fe09a42858ba11d0a025c5df85dd063a14ba04bc14d13c2142c1f8849707aa13ec1e2858b0d4a196c291812309f2083c2f885d5042a2d5c0b08333030e0c74003802f03b6025c0eb8f15117d07ce1a7834082eb06340d881f304be27843528e310dca142c0ba830507720dac2248345176905d60c681b103e603fc5d0825f07f20fdc3688175042a2efa12fc50b176d07ce4f0869f0e2a387435286b91c7e05342848317035a026c296852f0c56164452680fa83631b2c2808bd30a02142c5dc81b104be086411983cd001e12820d8c5010a162ee4007821901fe08a40d8823311ea052c0f941b18a020b3401d8b6e831b063436581b10a022fa410b8bd28363140428581f909f603fc11481d5043208cc5dc8bc703b60f341c9418d83f203fc0c68b8d172214242858b9b171e2e7c27d81d503b63a3c5b3803b03622e5413d83c7050b03bc5c9427b862e136436f830317260fc479741b1801e0f343b2418d81fe063428481f9001e053427d827b03aa2eb45d1831703621a5c36b81290d92026c5d385911e6a1b1a13dc00f029a076c0d686970d3606c45d18bcf1d1e) (ReplayFast.packedGroup 6 0x2b3a06ec2bd182600bc08e82bd1a0a05d406e8009057a148c01b800304a223d40f68e911a3105d615e8c13057a33e40178175057a0d2c004833b045e0af416e8d0486970af41ac433b866e33fa0bac02f057a047468882bd02ea0cae0048d0482eb0af46828f2902ea140c12cc8f51a2d05d62c389bf1a1100be15e802f02ea303c5c08005057a343c0f3c151019905d615e8b85067605d4002803b00061c0437382bd063e34120bac02f0676079c0ba82bd181e343c18b80370655079e1a5802f81ba00bc19d81e580760af45c280050a460af4001863b1d22094468c402f86760af401780dd857a3442017c02f16f21bac38085011d2233f41fb889914da0f1c0108cfa805f304c1a7803b03ce161c00186450e821a9435481931d4a07e40ec83b31cfe091c12c81db03ca05f406e817f1a2e14042b9802f0ac10cee19d82bd18260af41ac835b800a2e121acc0cd02a2344a1a5c2bd19f200ec1a5834f801a2e121a5c6450d4a0d2c60986351c1e191439f86a51d4a07e473f81db019a344c68b83cd09aa2b6a1a5c3b303f23a94609433b857a34241998cf88673145c75343338b0e02b2198c03b065f0c64195c1150653383478141f786520d041a2845f03ed0ca61c081b503ee0d9a191c6a504ed0c7e28583551e3225b4224836b0b190c36144875686173c644b6844906d638da183c3190cba16c434d4305801615bc32c814b063208843aa811485ef119477b42f591323a6476f42f183260dea104c007041104e609c822085df003c0a5861d0632150216fc8f503d90b761ab832907c60bca01fc50513e2064401f42db8326292c0f642d7819a315a14dc1811656064c70386a9053605f2166caa90006077447a8d50823b0d5c55383430a0a047417a42c39e5223d215fc02117950af6003803b02960884322816d1dfd05360a680cc82533cbc204840302510aee1a2851500e902ae23280aa80cb3b24797840908ca3e0c077806505a6155c1bb87c48573339c28d8cd8856f331c28f8cd880ff0d9403f40fb81f62be2158c5871cc90ab6702861c809f07145448a85009d09a62c083dd1c9e3c441e081a1081609a2155c295081e16047c183c107a63c3425a82348553160c2e881d882c3103c2c08f83066205841e0429b848e0a6a0b0c1611e190a9e0ed854a853b0f3436a429b83b639e214cca7713ea0cac765429787da0082148c51d1d3d0a261e38020850f0fdc58e428587f207fc54f427f8a26235428985530cc23b7a13ec2011c5a19140ed86a50cf6188a131c3f704c5050e18c814284f71604283865084eb1434092409b8632026a134c48f08e504960f4812484c3064c0cbc11115061492092c775032e049212fc18100161a52129c3c70ce9090e10081ff195908f613080e482071bd4329810284730c7471c852480eb039c25f8074846b173c11c85d8823f0e844b640c18a1e0f6c13a811f05e1029628580a51e3203042b141b586f206d20d8c5630abe030614680c0811f08d40d883dd0812104417982f9064e0c1c18584fb0ebe023c075423587ba1a7417c4155836205520b0c4df02c108ce00d8d84841f113c27b41b187a60ca41794155819e083c0aa837d0361085610a83bf0782117427d820b1e0e03aa114c39d0922166a10ac48b0429089628d8581080a1d4210ac491077d07ce201840903e6083c204840303e60ddc18383d705e5083e06781550679023e247808e84170c9c17b41d18a1e0742102c5171d7107ce1a986b283c304a41a041df8b0a114476641bb86aa142c21284e0836313dc07541ad88ea11320cec5130d4d04b62c280eb025a10341e2410588ce0a4a047c08f020a022a0c6c3c702b1061e0ec827f03a905d600787f282c3137425883390625055622c819c82530d641a780ea823700140038b7a820b08f41a540ff800e082a074c15502ae0372059cca3079a3272058c435088102562e58e991ea101ee1fc866880bf00dc59d405d81f22cfa017c6050b3100b607f805f012a14240168269175a142400d8b9b029a003c01781f9020a04f2017c50900362e6c0a6800f09f607540ed81ad1c161a5c7018179149500b6016850b177500b602f8095005e03fc058801900360bec0078129005a09f45ae840f092e0f1c08d402d80be025401780ff016204a40ba80b30e5205840a6800f06460444296807b0d2e387432c8e03005a292c31a805d01d102ce3208e3f016505d6049800f003613ec5ca8f83081e005424b8b3b078e04442a786dd03b6083c1f381d71cbe03645b341618dae1b747018641016504a61e6832302a6212c0b986da816713ec0a689e1126e06b2058c50b174202c4007832302a61b6c2858ba10222383c0b98634816313ec1e383cd08662e9a017c50b0a12025407f84fb005e2eb45d08baf01622e9c29f83c7078605845d840b197422eb41e6853e805f02540a9802e81031b7456d402f8a12025402f80ff09f602041348bef001e0c8c00d8b9b031a17842ef80b1012605d40fc81d503b604a41d386970cb2380c38c802d005e292c29683950166168439041758646003c76889ad0d461a94139865b03c200bc7c286ba816314245cd8269001e2d8c0588ef5020b26b435281731d5d0206040850b012a017c0ba8bbf030e2d5c1fd84cf0209063600384fb0a7614bc0fc87290cd607520c3c01900bd))) (q (ReplayFast.packedGroup 6 0x11ac362809f03360d1c005837f06d600ac32a8dbc8017085c01582bd009e002a04ec6a51449013e3b38cde801700ac02786c5013e11ac0cd800b168600d409c400b80560274027846b0d8a027c0cd800b06aa2eda005c02b013a013c005846b0d8a027c0cd80dd06aa354a027c02b057a013a005c00b0389013e10b804e813b00ac016809d013e11ac362819b189e1b1404f846b0336003c0e28bde813b027c23580dd0d8a066c6b9404f96da013c603403d8d8a027c1b581ca805b0af4015821719bd00ae016876700563314016803d06ae0d0c22f81ba807b00ac01e8cd1001e0c1c0b9832e807b00f4015801519b100f6003802b19a200ac01e809d180616c40a58307065e1a940b5813a813b00e4068403d807a3344604803903263ca42b7875711ea380c1e388f1149600840a48ce2807b33346688c090b0e00e40c98f290ade23d47018a4b05b613fc670851719b100b601680a9013a00f4362801106b62e141b5803510120fe463d409d8a8a00b408d8b3916f600e4004809c823700d404e800d02350276054803d0d8a0dac40483f70152000c016809c815302a4016803d0d8a0dfc68440a9815206ac01e40a9805a2e14016803d01ba027c1a38cf9006a02a4002811d181a1f34608411d800a2cac0be86a50b1623c40e6811c815300b401e846b013e0d1c01a80a9000a05f4606829d182905f679482591a0900f6016802b198900b62a2802d007a1b1404f836b02fa072c5dd80110305072e1a386548307002c01a880907f232620bec03d005a1b141bf81e51766003c07f8ba30d4200445ac40ff88d61b1412e887c81530aec75c403d80562dc4015803d19a20604005830680db1904344403d805a00ac00a80fe805b02a404f83550152027c1a386c506d601b401e817d005a00e432a8b3c805b00b41788b3d0c222d120bec00f023500b640483f7005a3a4432a8bbe815301b40158209166d01b605481ab01521b14036803d006a0dac005864510121a6c1fb81c50dfa315c00581c505820c1461940a980da00ac05441498582334c1868cea8153002c0e5406d80da027c1aa80a881bb11ac0a486c4815301b401e86c506d611ac0058181006a20241fc80a901ba07645fa40a98302002c01a86c506d63c0c23580a903b23b820a4c0a901b901b60158c09009f002c01a86450d521a940c08193019a3a940be814903f2091c3818e6b009d00f6015803d00da06ac0c1800703962d3c3f78b36839730240e2c03503022cac0c986a50d5204fc0be81c51c0d01b601e806d03570d5404f406d807a00ac0368c09000e00e40c981ab03962da419c8b6e80db01b401e802b16d630146658c6b001600c42b78e0304be3ab466b82b91d4d01b60158182807b04dc036803d03da068c08d81f7167a2fdc01a881283ef1fbc64c41ed83da027c1a3803d00da003c3508bfb00723ca436a88f5078e008465e41ed8056334401e806d0056003c3508c6e807b01b401e86c508d607b406e8d5483db003c362846b01ba0dac5d5818103b2309206ec58704ba037425f860283b300d4595819300de1aa407b887702f90376747825d18ee039201ec06d00563344015800f007a07645b48b37007203720eccc09001e072e01a80dd199900f66028ccb036631ac2b788d1007901b6015806d0396076400c8bb283b3027c0c08019068e012c615406d80da076404f834703ca006400781c3167e00e436a82cd078e0afa0f2c181006a0882037c039032601ba0ecc02b003203fe5b581b301fd072e00c8cce80db00ac0c186c501520dac00c8c1f1746052c03b819304e2198c036418380323362054c46b1d1e097405480e481bb064c32286a514960ccc670403d96d630140d9829b19b500be01a8b3680570ebc15e803d005e03740c181cb03b22c440ff83f908f200ac33986b70df21d320e5c011039503761d7803d01ba07dc26e81ba83b30ebc008803c81bb151406e83af007a00bc15e8011000a2d440488b7a81bb07640c18ec301b9060e0ec83af005e0af401d82491d861b740c18d051a260c5c1948f4483b3151415e83af007a004401781cb802a33fc0488c78807b0cdc01e40dd8e021b9c18f403d805e0af406e832b007906a60048c0c807b00f415e803b049e191435486b5039607240fe81fb154a304c01d8193019a05f415a81a904e61aaa06ec0dd033f002408d40dd805e0af406e819f0006092406e809d83062e14682809d1a25060e68c857f0cca09640c1419f805e067c15e8c13057a1d4c285811c833f0af46828009057a00bc609803707ce19143528753023a09dc16f411d9a1219f468c40dd806600dc59c409d862e0ca404e402f857a344415e802f023a03740cf81f703b20d5c553801106860dac1f1844905e60c5418086e31c563dd463d41d9857a34120cfc0dd033e151408d419f805e047406e803b03ca0af4689831d0b66067a0c1cd050c9234620bac3190b61037606e811d805e0af400a8d08805f0af40178c1281bb00ec068402f82ea0af401780dd066e33d206ec03701a30024197402f81ba05d401780d1023a064c15e8d05154e0dac11c411d857a0cdc68140d181ba05d401782bd01a2343c00483170b620c8a068c587007a0af40048193006e1914001863d019a1a94354867f1d4a07e423c875703b20f2c1d8824702fa03440d482790306) (q (ReplayFast.packedGroup 6 0x9c61e6809a84db30c4628809117f9099e6d68d9f112609446d7425f9b4a09446cb425984060fec17181c6815b006c0568dcc805b054c018802c815b02b412c801b19ed0966056801b183e097c6a882591ab2099c41a8d61001e0b0a112c3c7079a089212cc0ad0036307c12f8d5d00720962133c2171ab5097e00d80ad066e35620c0c01b1b6502b600d8db3003630ec00d8d0900360604056402d80ee00b20c0c835026e097c0c08bc90ed21d9c15b41818072060212fc25f000e20d41f386dd1b863614144811084bf20d401c81d1179206060c08eaf0d362be46e140ad803602b43b3825f19b102b66e480ad1791097e00384271b9109666a8800f04b218d211ac097191d08a618b8cba844b00846b041d59b2236346c983f70dfd04a601083e507d604a422f81d480db01b457c40fb9aee35ec5d583f7030203ea10ec3c7013507ce0218d0883e300d4001411f846a152208ec63305d103fe060896d04da029408f83868087346c02182171a19022e28c82fe809b119c1e183c5086a107425c8592808707cc6828319065634445508aa51a1a047463d83f9018a156468b83c901160ecc0fc80ff198a00ec761885100860454380804d0771022e6828c7b065633e447c8cf118f633e40488cc5018a004c045411d9a1a005c08e408b863215642d983c7007200d460a8b3901e21d64045866703e2396422484dd01c5086e28a85011c9507ce2a28d0c83c3146415841d5836a0d120cec35505c103fe06e8d1a81830d5407f80c0829b0b940a641998e020bd208ec11d19e1063618c80090b610306060896c82b30024387414d8e261a9a094c1b503c104964b687bf06120c42090c1810095046e10183fb0c7e063433a41098a361eb2075c08d07de0222056c1dd0e0502a61fd8158810b17043168e2c80cb1adc466402990aa00a463f4025802a0092031c03b19b90096054801b00c60754012406380c60214630406380ca0534031808504ed018e03180a98a36103c2c08065010a3e0c1e0844f08b208943e48f0902420d02031c0851bfa021400d80930152018c0568009199a1fbc66440ad803600dc05686450d4a03ac7568d1e81d700dc07940ad810a006c04980a90012018a054c06508ce2adc0548593077e0df411440a980ca2adc23384030812038c24c829e80c7068c049821d0332099c0318683043604244cb89850b6e264a042c065010a3b242328f2f02520c3c19e40638332068c2d78d5500c63342042c50d004901966238065003202a46574065804a019428986c300ca02a40758deb015235c403280a9004a144c00c82030036021469d40a980ca0674012406580ca02b408d4065804a01942838125015202b40f98d710072064c004881283e702b46ca40a9803602b469d4065815a02a40328d951bd6160420783c1078e064c0cb8de0815b02a413880ac8153379c0328025015200646c7828319ba32a401b8ead0d4a1914006867917a902a60f980a903e601943a98cdd1dde104465441f39b1e35ac032809300721d4c0c9881319ba0034777846917aa10242fa41558e961bfa056c0250b0a18c2012c025029a34340b980ac829b0d540aa40ad804a01940f98f2f11ed019600d8d36804b0194630802504be02b408ec00b1a3502b612f80250036085c6794025804a16240568273001e019408e814d1bed047608e8273003601940128d451a9e00e42078497078e212a08ec065003609cc08e806504ef0064660411d8072003c08e8d4a84e736ac032c25f004a3cbc032830f02521f1212fc25f1a1909c628d8de484bf006c020c1731a6d00960128d7d004a346c00d802504be30bc020801917f501060208c1684bf352c6d5800f00321fbc660425982a60a3a12ac4671c8108d62f6854681e7093c079411b803232ba079ced91dd90096079858508ca03bc7978f8308120094169837702520cf2079c01b1a1a046c69b408f8012023a031c06301f2234a075c51b04aa03cc28d840f052a09542c080191f060f0422e83d301d608d419387c90c3e1d4416485f084a700240028b8e842b001c10a423b8012001459e41a9800e06a211cc201069108b6004800516ad023e0028ba0810b0d241ee8a95011e0a2c70c80850115088600280091781087e0028009177d08560048cec841f09f45ff4209864a08243fb420b8266279c09a41d58b1207a4116801903aa0a8c137821e8413076c34241fd9cfa03320b0c1ef1d0103ce1558160811f0f7404780f31e0e082c1f0821482b3080c0ac404d87160132079c4e501e5013e018804e814b0d54052412b8b0604aa0fdc241047507de28b829883db0d3417c41e586aa0e1207fc353041d037607f80dc829f00240a741d98a2216a2079c0f307b103ae0758453077e125407141cb84a600820b9c1cb02f205cc7634049878e0122012c5fb004a18020e6c4271b4d072e110816d06f506de1fb83f9193506b61b6836f085206b208dc2090235015e1b281b701e20cb402b41c58072190c47841bb8d422fe20cdcf4b08c631da0c1ce11004a039a0bec319000e000c45a86dd07e23bc404d416b884e31220a4c50b05b104e60a58a24823b23442b7411b8016311a054c019191500ae00c8b5a8017085c015800b1a21013e0028077063a0544016cf530c69002e015802d08d61b1404f819b00163c646cc400b805a) (ReplayFast.packedGroup 6 0x30402240e7802e32a40608f5480a701b46f28039018a0fdc03d800f00a503160c0806d818a01b462740c580f6031401c800f065d0316036801b1b7903060078f290dce1c0439a86ef043101b603d802d018a039c630806d01820112036c06d01f7005c660406d801e3ca438086e70e6a1bbc0368df51bf2146447f40e7818a01ec01680dd01ce147473380c101f5041e01d8bf281f7003c1988c088183003c79482c30181039e01680c500f6003c073814301ba078460488b118ad039e01680e7001e3ca4128810681cf00e400783f91e521b9c38087350dde086472d8519039637ca062c07b005a031400d8c3b0036373410989ed03b61474733800f00720b0c70581530431031607380c500363732062c07b005a031407d4107802e32fa07dc01b1d6d031606e800f018a006c6e540c58072025c1fd80c503f2214466c810d19c903161d9801b1b9101ee03d80fb1b1d01ee07d8d9901f630bc003802d018a03ec6d5801701ba326403d8cd081f7001c07d83371ba503ee01680fb0a16011207dc0c501f63794623802d020e07846f3410780720fdc02340fb818a03ec62f80390ade381431f8e2b063d03ee18580c4808f011c45a40e7803630ea062c181066e08ca056c3ff066a3bb203fc6dd0dce170a036cf2904a100b6056802d0085015e1fc83f7195900de001807e805f00ec017402d800e00b402b8c21006e02b40368ee11852031460e406d805a015c01b8c290356308202bc03700da015c056802d1aaa04546b540c58d8a03ec04f406d80ae00b401b80ad1aaa0c6406285091ad605d4449869b00da0d1c57486d71c0a09b2036c2fb06820d0c2308387073e0e842b1817f00da049c0a38f571aed03166b98d79018a039a03fc6e70331015e01b8057005a15f403f40e7802e323a02bc02d006e02b402b807f866e35c202bc50b01723d540d58abf158635bc6b38039040e0fdc3dd85b314ca06b433a402d805a311c02b802d006e01d4630402d80ae00b401b80ad052a09542b580390af605f46ca4047863a376a016c0ad00ae00dc016804700723ca403f8dd9065e367a03fc6dd00420f1c03a809b1b1501d6284846b0d8a3d5403a4047808e379c02380391e52162c284832f04cd011e01c86450d6a3ca436e87010af214243078021078e0edc2248e1101ce091c0e481db0b4a10fc02381a71b1d011e26882a0805b02b402b802d052e15146ec402d9e521c0401680471bce0c2c6fe402d8a1e1da40108f550a320f1c03f889917da00b46fa4105802e32a2060c6890431015e0828057018200dc08380ac8287005c5fd4107989207746268eef07e2041c090c08b1889015e05680370182041409b8c49188607740908c2d0e062d0400b8bf907f2041c02b8c44820b00e432286b502e2378c060c037015a0cdc060810502d6077410b8c35028605bc36e416b842e3192082c03902d6077423381050c8a382c71686b5028e07e470d8145002e091c07281cf055d05ae10b8f290dba36b40a1c31915d20d1c55b41158632164c55b80fb86d60d1c07d8ae881830cdc01b80ad0182045409b8c65186a048462a4115813e0d1c08a81dd02860c640b786dd15d1050e38187671679045604f83471862045401a87671691030612280c082430c640ee855104e20f3406281431166054c36e86d907e61adc38f8e1b044e3a72060c0c1015a0cdc794816b1b59030612280c081f70ab436b40c1806e027c1a38337015a1d9c01c8121022a2ef201bc007006e333401b81d1184200dc0e8819d015a03ec01d80c1039a307207dc03b1846000c37380fb1dc23b7c1488c2681f700ec00180fa83a3067401b80ad03a20a5401d82731aa9074601b8d6b015a00dc0ce81d107ce1b9c148826d9aaa35cc1438d7a83a30f9c07dc7010dce03ec18f8d7481f7011c41a81d101f635ca0cec19d006e35aa103c0171915073608a83471dd630a20cec19d006e085c6be419d806e0cdc0568d73007635e46aa8183863204720b5c3190dce1b74103411d8c6e2b6a016c31d005900de0038037181200dc056811d02d6313476186dd034e0a5c616411d806e04740c1819d015a00ec139419d8e92030461a4183823a00dc05681831d8606743738c550a12224c1438c66833b067461a418383063b0c36e81a6830730bc0238c4f0616317a08ec037015a04740c1803b084e04541a38eeb18c9060e127803b153a0cdc618411d823a0b94213801704d90476127803b153a31942138c3118a2142c1858f5518c500de056803719ba04740c18277039909ce2bd817c839b379c3a28d8e8307047401b8183039a376466e8091002e32ba0e6c03719ba04740c183e70dba02b40d3c21d0041060e6f382971b1d047601b8cdd084e378a01bc0ad04e600dc0c182fb1e521b740d38ce9106a04741a38eea834f1d2414a8cd4830700dc0c1417183ba05c470d4183807233940ee8171153900de13980ad030609dc01b8115068e3bac1d78037022a0f9c36e809b08fa0c6421386e70c3a0c0c5998b3106de0db41a84183884e073406081a71b5611947aa81831e5d073619b81cc84ef15ec01b817c84e709cc66f8273066e02b401c8f290dce1b7400b827706320a1c56d82790d12032c636866518e509e60658c7084ef3ca43c98c6884e70cdc0568273006e0cbc6cc4273802e00dc19784851931)))) (q (q (ReplayFast.packedGroup 6 0x1160338051026e03bc286802b014202fc05e80c300de021c5708add1866011464d406f8a1a02f403781db018e0b143588ee6818f00ac5df804f186501be28680bd026e03bc0158133041609bc0fd824101d61b14046808701620dac619821f01ee01ba05fcd93040201943a581d4814314340158da51b1a019412f409380ca0552028c067026e15fc07380a100ce014406c8ded1ba600444408c4f018600e45ef800d09d10146050850d00ce035c0f780510202024c0c580fd017602fc654409391f2036a028c0c7021a062c05d8105026e378c0b281bf00120144049410d802205440868beb168e0f3401c884a821b003406780cd0dba1b2462e40c7818e376c082c0110185031e2868105028e04c40bf8be516322c5400880c718ad04165f2800d00220b5a06bc0a10a1a019c099822b028e035c0808317050a036e65e80db16c1040647c8cb481f7003435040d7845614340998067005604dc105826f03f609040758089011a13b426e80b10022035c1c3834501f503261b585f2817f399c270835d017d030e27080551e9e1fd2050c57f00ce04dc07380670056368405081db018632640ff81511c41030e0158da102a2076c01580c90d6207240bb824f02f6030c6688d8f0ece03fe0028bba819304dc701813b0022068a050c02b0a1a36640338137026603fc0a38c9903fe04f435286711c620fe405080c91ea103fe115850d0266082c0fd824101d613b426e8011021a363a077c57901cf21fc0fa860f0042192c1f2810a81b70c5c1e6800d0a66033e01a800d0005019e03380858af221fc0fa860f01b6192a03fc00d0109019e033807f018223e475940c18056361203fc0670a0e01fc06080cf0022036665880fd0d4200345ef40cf819e23e40088087197d033e6f180731bc903060158d990056363c05ec02b002206dc23c8e3f0d6e01944578c9a8127018c0c1407f8a0e3a42033c5070056019c748807f187636146e58009038901fe2838e91005601fc6178c4f18be154c1e68c5c80ff141c748807f012637bc3a9803d19bd024e01c81930a0e024c100855307ee0714173812e8127141c7488df9079a07ac1b586c509c2339c5f6800d0dd6047438082fd14d901fe0158d9900fe021e032825080ff00ac6d44067805636cc2838e9100ce363c00481c51bc9019e6218c4b1892019c2a94073879a154a033cc43079a30b2015c09302e600ac17b814c8057024c0b9802b00a6002c033899e80571514049807f1ad603bc00a80ef0126144c015803f8322033c05e835505aa117c19e402b826e00fc07f8073040203bc060803f0a26021c09b809301ce19340a886a50c8a00145eb8bd1099200aa043cc45010e2f4a039c07301b2006407740af963e316c59180af17cd00fe077803f01de04dc04980e700e607dc76785550032144c121834881ff144c07f40ef8a8a019c6d940b595ee2bcc61f8bcd015f00140fe80c680e715140338093021236ca033c1730086024c2a2807f1ad605cc021806702e6010c04980ef015e01cc00880b481b332b406c8bd8816b2f5406c8ca880e7144c235809f0d8a38d41a9836b070201cc0da863905aa039418a80b5048e096c1538100815f02bc0b98042815f15145ea806301de001410480111951020e04180ae81cf15e40738104822b375c0168dd4808b07fc75280450d4904361c386c4820b0fb40ec40ff86ca062c05d8f3f0ac607040b240ef81de05cc033805281df03bc09280ef01f7311c5ea804f1bb503be049817300a601fc19b8d6b012605cc02985131d220cdc6e9827f1bc901fe2c3807e81cf058c29c887e81c7323c1fc8d5e81b3001435040c59c7e2892060c01500f502ae12b81d2812715146f34037800a00da03fc1e900fd021e002808480ff1d3c0eb4029838600a203dc03910c501e60ad816080db004c007405b8dd601fa029c04d001e33c2026cd1b00163432024c25d1d1e066c75e40478d7238c417682eb076a0d1c18a83f107460c4a022c3f90dca19c4718860d0b96092c1da81ad077100b618e85d2801f003c00d81f2801f00b4022800f0426069402d858900f2012403683bb008d003e007802d008a01241418c4d0b12009400b804c8093003c0298c4d005a01140298cdd00f6012400781a90b123b0c616807f024101ee022800f004a30da029c00f18c2085c0224049801e311c01680450156021a023c0d90341003e023800f0209011e022800f042e03ea007c02d008a024c00784d3042601e421d81a5018a001c016804500a6003c03c83f100923374060804704d2363a024c213034a134c28e84ef042e0aa4132823f05960a9426b821b02cd003e007805300920ffc6f24049801e379c029800f008a001c023c0390116011a007c0390126014c0168045004a038c007807b00920fc41ff8f2f1bf901260078039009233a42c4885103f21dd40d2818703b6091c1328e0b01a60a940a3844905260512024c03901260094232804901dd038e01680450156021c6d540c580da03643c140c1801e084c0d2824701a60f9c22486dd043a265203cc213034a2c6c03c892c810f009407f406d80da265203dc467132a01262658049067d01b6269843d010e038a029c02d008a014c0128dcc80a700940558db2808b01140368dd2808b01140368c46808b031403d806d005a014c00b80e7195e) (q (ReplayFast.packedGroup 6 0xaa030c061001a000400f8d4b00d7085c1298d231a7a01145cc81f10ead01860008d3680bf1a6c35284bc80b70cdc0cf400b8002002a02cc5451a4d01161e383cd008901560b98d06802b005460b405186863d341a0404f8b1e0d0a022c0211a8d00c60228c0100622d9a022c03300bd00be01c8c36805b00e4017400d801a015405d84e1002a01f2015c03910e5007e1aa81688003007c13a8000803b144402283df03ea21fc2bd8119016e0232000c05b000200ac6d5801d000223e4660401d80221434030805b003a00046308193007200b46fb401d803a007c0128001005609ec0278051031608e2028c00d1bd5013e110804f18160924633404f99d21d4c6fe401d826e000400f801d1bcd01161ef81f5014e13c200ec02508ce00744eb81b908ce10340e783bf047a039406f82a30105009e02780f4803f01840358027003e07a4000802b008a0054630850d045600a400c8dfb198200e411080971bf901160008dcd004e01440228011003e07a4000802b1bf60f34037850d001a00a4099822100b2051c352813b02f2032c660406f802200047b08099028e33045868dfc80b31b947188f5100b23b7c6614045826e007401381e9000201bc62080090a1a0112037c02713060004015813700e214340374071800207a400f80711ec2051c0f480010632098c0a7809d18cd01c60918c651bfe16f414381330dce051c062406f803e07a4099820b05920b441208237041a09940758089011a03540584027804e01ae0008df0804f009c030c001005636aa013c02700b700046be402780a2009c0fa805b045623e443f8147000204dc00480cd00c201ac00a8cc30a22021c13e803516b101ae039820e80c3153443f81f50a2215dc74f86650232146c0ec810b07d6169400e81b50aba0d0202dc02703ea08ac008887f028e00040158221019a3182013c0010056009c6d540598452329a013c051000235f4000802b11f233046fd802700320032013c221002223e400c802718822d3418c80cf0101009e1e680391e52071436a87010dba1d0453683b715b6088c211849d08ee0c8418c8afb004d01460008de6809f23f472f400d8186138403880548003000410b800c808b2c9c066400d800209d4286800d000200946d9400d800216140128137008a013c3188521001a3c1477783c707e2104c6b58ca91bb603f40358bd4801b01140278001004a04dc2c286310a42077c6b58ddb19ba00345ea822b031603f46548407025a3c441b0806100b1013e0158d8e808b00040158d8f1ad63a446f28009049233747828eef078e0fc418c8230801b003402d400180ca00046b9806500a2013c0008015184a00e409b8109008a00246bc8d7b003208d2028c05100cb14343be4051809e0004037806500a204a40088d5f1aee35e407188de80cb14346b581291d2201946af406f809e0004037807900fe089460f82611ab901fe061813701de309401c8d771af22eac18b800d023901e6000804f00de04dc610819301de35a46b683cd032d01be02780011abe02142868e9100cb35e41318d7a80a300046b5404f800200ac286877d1aa900a60f4812a80030004014804f00121a8400c8cb0809f00ac6cc4045840a03ba000c0290002013c02288f9002a014403c8065021201ba03cc22f09ba11ac2fa40658072041a028c8f9002a042403f4045809e01140158078808b00a4015801502120142000c029009e00040158044808f00e45fc4045808e00240848015008a07140dd4047992a1a8400280fd1769000601585070126011c00a867d040a01e447c806f000200e45fe8bff00ca23d2037c00900dd01e607e8c98808f024c28b8079014202b412180af000200ec66e80f11cbe076c0fa81c70d6a011c1e68cab04b237a2057c24300f200243228e2d0d4a076c7408e5f028e03c477c8cdd012232b2056c5070cf90286049802b01fa3252049c5070056005433e805111f201fe004806f00e700e401a8b3480df19143528cbf11e22fea028c05100cf00e401a8b3c80a304dc0d18da9040204fc3528e030c8a08ec1268bba809f006401440459bbe312c00481e6805b0024274402980ce00ac09b8029005a03bc0228d811b8236ec0878dbe808b04dc033802d01de00a4286802b009e014402288f9194a043c65140519b06361c6c48c9304020fec049404f826e019c01680ef0052013c028806f0a1a004406180b5021e00240e28c3c80df36d40878db680a3371c1008db10a1a004461c80c3007201fc5e3404f805636246bf802b002230ac06181c5000a2eca016c0291b7a15fc033813701ce00a4015802d1b0a23e4650404591f2327a016c067005200b46e18db30022030c61d8dc9179200e41e6800d0bed00b606080298a1a019c09b805101de01140168ded062e013c0148349031601bc65883ff015a05dc097406f97c603ec659404f805a37b418b81150022030c0278201021e00240a8819517c201dc628404f80222f8c629800d006a064c274402d805636746cb802d1b3501160338051026e03bc2868045009e01bc46e88f9197d01be47c8cb900e632da027c13700ce03bc286806f11ba028400880c3015e318c0278bee815f00ac10f83cd062e032422540a18a1a23746f483cd001204440cb86dd02f2000a037c50d00de004404380c3015d01be6ee80731bbd) (ReplayFast.packedGroup 5 0x54007c01d06ca142c007401d802e01b42858141140e0c541e3801d1eaa36cc6e9850b0016015c73b401d801636e46ec86e1195d005600b8015003e01b200ac017003a005401080151b9900860688daa802b002c10b86c50ece01d4036836b0d0200540688021192e2edc6ce80051319008600581b710120014116821f177a080c1674015842e01b4340809f068e01d43b3800b002a36046498d891766001408d4015801200cc01080148067002400580b30da9008600480030c7e1b5447a83c70152373a00ec0170016008410b86c5013e1d9c03a807106d60d1c0478681003a32246ad8d511ac206f46b1401d81a200745328d52804335940688d56803b002c643803d1921005e00e8019002e0084000801f00c1008e12780228043005c00680010016352c5cc8109000a00846638c811a3e03cc6a440218002352c0d5806a802f00046a580710002331c00080171a96009469e800b1902347c048803f1a45005e0008d2d002e008400080d100b100860008071198d005e0008d1f0002002c00b8c75049e001c6428a9d0006151464186dd034e31f200bc017049e00040218007153a000c6a386dd00420f1c04d85e51a460bdc69e401d800234dc00b8001007600d45cc80010ece331a00bcd4b000305cc000804c8017002c00b80199a6e05cc0008d0c80230154694400f97aa379401b8db28017002c03980110016010417d800f1b56142c1aa896d00a20e8427381ed014a0f6c027400f85f6002c0088c6100820634352801906820d0c02883a10966139c238801d001e346c09c8d4a803b143400e81b08033063435283190012002c008834705d21b5c00c8001002e352a00cc6591c0a31840078d1b05de352a005c0170015005602f8d988017002c00a860f1a8e010466382171a7a016c01d8b99000a000c47a85451a450056020800b198e00540f2805b173200cc00c80619a4600240304045801203fa01fc50b007d00560208217002a06142a2806d0016011200ac217002a016e10b8041001600340368545008b08546638d231a7a00c676180450ead005602d801f0016010400b82530062331c6918d3d008a1d5c1f380148063002c020801f04a6004401880619a460cbc696405f865e36f202dc18f05020a3416882c700da057402f801100160104036805b00620064029806d02fe191434d8127022e140416089b70bfa13f42bc811f0aaa15c4028405f868a17fc30084bf02bd0106030805f00da010202fc06100e2346c00b80071a96052c2a28dab003237340ba805e80e700646e64071801606ac3b3806d00d5010602080611a1901be0be8d2080c3005c030402b8026))) (q (ReplayFast.packedGroup 4 0x35ac6f2831d04d632a2007c021003a00546e9801f00c6003a011c1db002e00cc00a822b0a1a002c099813502ae0624013402180661a0400b401f802a00740318036803b005400b801d00da002c0068681003e0084015803b008a03443228d551932008c6d4402b803e003401580d119a100ae009802c804300340d98cd90026002c650800d0056307c5d18005004100ae340800d049e00ac6e58eed0d62385433682b300ba06ba015c681001a00ac35a8eed1b9500ae3228e3b000a2f1417b8bb2803b005c0368dcd001a00ac00e40218ade197c07c8077022601a41b5816d02ee012c56480d2803b007c0104015802e005400e802f00da0034015402f83561d9c017803d0026019a017c039006a004c59f401d802a005c01f801d002600ba01fc0170016004c023401d803a379c00a80390066005c34080131895007600a80b9003a0c6c6b5820307fe00e40bd8eed0982106c35884ab0cda0dcc08180a2803b005407086e31c2a05ec7768d6a802b005400e8de6806701b400b401d803a00540198037801636cc6c78dd300120c642d98ca88067007400a801701163bbc7828ddb07e236cc6c783c702b1007600a801d0afa379a00ec50b002a002c00e8365006636e46ec8bdb000a15bc0018e050e0202546574033802a374c00b850b1eaa) (q (ReplayFast.packedGroup 3 0x14340078001001600140f48133026a06246a581e301d2009c10880aa800b01940074003801e00040018de70b0e01940368cef1a66009414181490022018c0374003801e000c00c80010a1a1df40098d3a8007003c00180070012001402987130efa07a41158bda8007005400780030ed60ecc0768018802b003c000800b007601ec66e80491a7619e403640038016378c65480030e02003c00a8017003301b400c40178a1a1df40148dea802b000477d8097078e00540368d36802b003c000800b0a1a1df40f48d3b1b2a02340f1844515ad003e007801b002d003e00e8de7003a005c00580210046003c0458ddb1b66) (ReplayFast.packedGroup 1 0x14000800300da352a001c00500da000c2a280010006001c10b8d3c800f00046918005042a003c00180dd0062331a002c003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22924 : (runProg 6 (evenMask 217) (s22924,get4 s22924 0) p22924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h50 h51 h53 h57 h67 h74 h85 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s22924 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4940,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1375,Z5770,Z1375,Z1375⟩,⟨Z2214,Z7069,Z2214,Z2214⟩,(R Z3156 u117 117)⟩,⟨⟨(R u74 Z497 74),Z5146,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1547 96),Z6286,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2361 48),(R (R Z7328 u55 55) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3446⟩,⟨⟨Z747,Z5266,Z747,Z747⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6606 u37 37),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7523 u37 37),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3706⟩,⟨⟨(R u21 Z1101 21),Z5425,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2018,Z6952,Z2018,Z2018⟩,⟨(R u113 Z2933 113),Z7734,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4743⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5043,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1412,Z5871,Z1412,Z1412⟩,⟨(R u48 Z2243 48),(R Z7120 u37 37),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3262 u119 119)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5173,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1582 32),(R (R Z6385 u55 55) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),(R (R Z7366 u55 55) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3500⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5298,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u4 Z1831 4),Z6666,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2626 u119 119),(R Z7589 u37 37),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3793⟩,⟨⟨Z1201,Z5549,Z1201,Z1201⟩,⟨(R u112 Z2064 112),Z6982,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,(R (R Z7755 u55 55) u119 119),Z2988,Z2988⟩,Z4775⟩⟩,⟨⟨⟨Z258,Z5077,Z258,Z258⟩,⟨(R u96 Z1456 96),Z6074,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),(R Z7144 u61 61),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3324⟩,⟨⟨Z627,Z5200,Z627,Z627⟩,⟨(R u32 Z1638 32),(R Z6502 u37 37),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2436 112),(R (R (R Z7394 u55 55) u61 61) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3579⟩,⟨⟨Z967,Z5336,Z967,Z967⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6893 u37 37),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2673,(R (R Z7619 u55 55) u119 119),Z2673,Z2673⟩,Z3849⟩,⟨⟨(R u96 Z1245 96),Z5666,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7000 u61 61),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3031,Z7780,Z3031,Z3031⟩,Z4824⟩⟩,⟨⟨⟨Z308,Z5122,Z308,Z308⟩,⟨(R Z1514 u85 85),Z6130,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2336,(R (R (R Z7169 u55 55) u61 61) u119 119),Z2336,Z2336⟩,Z3385⟩,⟨⟨(R Z668 u69 69),Z5248,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1657 96),Z6563,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),(R (R Z7475 u55 55) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3644⟩,⟨⟨(R Z1038 u68 68),Z5391,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u118 Z1966 118),(R (R Z6928 u55 55) u119 119),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7702,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3876⟩,⟨⟨(R Z1330 u10 10),Z5705,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2176,Z7019,Z2176,Z2176⟩,⟨Z3061,(R (R Z7807 u37 37) u61 61),Z3061,Z3061⟩,Z4885⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4971,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1385,Z5777,Z1385,Z1385⟩,⟨Z2226,(R (R Z7078 u55 55) u119 119),Z2226,Z2226⟩,(R (R Z3180 u54 54) u61 61)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5151,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1558 96),Z6307,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2375 112),Z7344,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3455⟩,⟨⟨Z772,Z5271,Z772,Z772⟩,⟨(R u67 Z1798 67),Z6630,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z7535 u55 55) u119 119),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3713⟩,⟨⟨(R u118 Z1139 118),Z5524,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2030,Z6957,Z2030,Z2030⟩,⟨(R u113 Z2939 113),Z7739,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4751⟩⟩,⟨⟨⟨(R u4 Z160 4),Z5061,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u32 Z1420 32),Z6038,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2253 48),(R Z7127 u61 61),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u67 Z555 67),Z5179,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u96 Z1602 96),Z6390,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z7373 u37 37) u55 55) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3524⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5303,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1846,(R (R Z6694 u55 55) u119 119),Z1846,Z1846⟩,⟨Z2647,(R Z7597 u37 37),Z2647,Z2647⟩,Z3800⟩,⟨⟨(R u32 Z1212 32),Z5570,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),Z6986,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2996,(R (R Z7764 u55 55) u119 119),Z2996,Z2996⟩,Z4782⟩⟩,⟨⟨⟨Z267,Z5082,Z267,Z267⟩,⟨(R u21 Z1471 21),(R (R Z6086 u55 55) u119 119),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2295,(R Z7149 u37 37),Z2295,Z2295⟩,Z3328⟩,⟨⟨Z634,Z5204,Z634,Z634⟩,⟨(R u96 Z1644 96),(R (R Z6520 u55 55) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),(R Z7422 u61 61),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3615⟩,⟨⟨Z990,Z5353,Z990,Z990⟩,⟨(R (R Z1948 u37 37) u54 54),Z6898,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2677,(R (R Z7628 u55 55) u119 119),Z2677,Z2677⟩,Z3855⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5685,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2138,(R (R Z7005 u55 55) u119 119),Z2138,Z2138⟩,⟨Z3035,(R (R Z7791 u55 55) u119 119),Z3035,Z3035⟩,Z4848⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5132,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1518 u85 85),Z6146,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2340,Z7297,Z2340,Z2340⟩,Z3395⟩,⟨⟨Z680,Z5254,Z680,Z680⟩,⟨(R (R Z1735 u33 33) u50 50),Z6576,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R (R (R Z7485 u55 55) u61 61) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3653⟩,⟨⟨(R u21 Z1044 21),Z5397,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1972,Z6935,Z1972,Z1972⟩,⟨Z2840,(R Z7706 u37 37),Z2840,Z2840⟩,Z3880⟩,⟨⟨(R u74 Z1341 74),Z5720,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u74 Z2180 74),(R Z7026 u61 61),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3081,(R Z7815 u37 37),Z3081,Z3081⟩,Z4899⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5001,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1397,Z5827,Z1397,Z1397⟩,⟨Z2230,Z7089,Z2230,Z2230⟩,Z3207⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5156,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1573 32),Z6322,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2385 112),(R Z7352 u61 61),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3465⟩,⟨⟨Z777,Z5280,Z777,Z777⟩,⟨(R u67 Z1810 67),Z6648,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R u113 Z2557 113),(R (R Z7548 u55 55) u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3756⟩,⟨⟨Z1148,Z5530,Z1148,Z1148⟩,⟨(R u48 Z2039 48),Z6962,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2962,(R Z7745 u37 37),Z2962,Z2962⟩,Z4762⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5066,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1431 32),Z6050,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),Z7134,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z565,Z5184,Z565,Z565⟩,⟨(R u96 Z1607 96),Z6422,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),(R (R Z7379 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3555⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5308,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R Z1866 u68 68),(R Z6705 u61 61),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2659,Z7603,Z2659,Z2659⟩,Z3828⟩,⟨⟨(R u32 Z1221 32),Z5576,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2084,(R Z6991 u61 61),Z2084,Z2084⟩,⟨Z3005,(R Z7770 u37 37),Z3005,Z3005⟩,Z4791⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5091,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1489 u61 61),Z6094,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2327,Z7155,Z2327,Z2327⟩,Z3337⟩,⟨⟨(R Z643 u9 9),Z5217,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1648 96),(R Z6538 u37 37),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2465 48),(R (R Z7449 u55 55) u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3619⟩,⟨⟨(R u4 Z999 4),Z5362,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1954,Z6918,Z1954,Z1954⟩,⟨(R u118 Z2774 118),Z7688,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3861⟩,⟨⟨Z1287,Z5690,Z1287,Z1287⟩,⟨(R Z2162 u10 10),(R Z7009 u37 37),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3047,(R Z7796 u61 61),Z3047,Z3047⟩,Z4861⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5137,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u32 Z1523 32),(R Z6166 u61 61),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2344,Z7304,Z2344,Z2344⟩,Z3428⟩,⟨⟨(R u74 Z702 74),Z5258,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1759 u97 97),(R (R Z6588 u55 55) u119 119),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2483 112),(R (R Z7497 u55 55) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3680⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),Z5402,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R Z1999 u37 37),(R (R Z6942 u55 55) u119 119),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u118 Z2878 118),(R (R Z7711 u37 37) u61 61),(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3884⟩,⟨⟨(R u74 Z1349 74),Z5744,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2189,(R Z7035 u61 61),Z2189,Z2189⟩,⟨Z3104,(R (R (R Z7829 u55 55) u61 61) u119 119),Z3104,Z3104⟩,Z4915⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z5015,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1408,Z5849,Z1408,Z1408⟩,⟨Z2237,Z7104,Z2237,Z2237⟩,Z3250⟩,⟨⟨Z522,Z5167,Z522,Z522⟩,⟨(R u32 Z1578 32),(R Z6346 u61 61),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),(R (R Z7358 u55 55) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3493⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5292,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u4 Z1822 4),(R (R Z6659 u55 55) u119 119),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u113 Z2605 113),(R (R Z7562 u55 55) u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3761⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z5543,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u48 Z2048 48),(R (R Z6967 u55 55) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7750 u55 55) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4768⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5070,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1446 96),Z6066,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),Z7139,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3319⟩,⟨⟨Z618,Z5192,Z618,Z618⟩,⟨(R u32 Z1629 32),Z6442,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),Z7386,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3566⟩,⟨⟨Z941,Z5328,Z941,Z941⟩,⟨(R Z1870 u68 68),Z6887,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2664,(R Z7610 u37 37),Z2664,Z2664⟩,Z3832⟩,⟨⟨(R u96 Z1238 96),Z5586,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6995,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7775 u37 37) u61 61),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4807⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5109,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1505,Z6114,Z1505,Z1505⟩,⟨Z2332,Z7160,Z2332,Z2332⟩,Z3352⟩,⟨⟨Z654,Z5229,Z654,Z654⟩,⟨(R u96 Z1653 96),(R (R Z6554 u55 55) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),(R (R Z7457 u55 55) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3637⟩,⟨⟨Z1019,Z5376,Z1019,Z1019⟩,⟨(R u118 Z1958 118),Z6923,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2778 118),(R Z7697 u37 37),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3868⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5695,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u74 Z2169 74),(R Z7014 u37 37),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3051,(R (R Z7802 u37 37) u61 61),Z3051,Z3051⟩,Z4866⟩⟩,⟨⟨⟨(R u4 Z372 4),Z5142,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R u32 Z1533 32),Z6260,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2351 48),Z7311,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3436⟩,⟨⟨Z735,Z5262,Z735,Z735⟩,⟨(R (R Z1763 u66 66) u97 97),Z6596,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2506 113),(R (R Z7518 u55 55) u119 119),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3699⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),Z5407,(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨Z2007,Z6948,Z2007,Z2007⟩,⟨(R u113 Z2924 113),(R (R Z7727 u55 55) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4734⟩,⟨⟨Z1360,Z5762,Z1360,Z1360⟩,⟨Z2204,(R Z7060 u37 37),Z2204,Z2204⟩,⟨Z3147,(R (R Z7849 u55 55) u119 119),Z3147,Z3147⟩,Z4929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z4948,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1376,Z5772,Z1376,Z1376⟩,⟨Z2217,Z7072,Z2217,Z2217⟩,(R Z3157 u117 117)⟩,⟨⟨(R u74 Z498 74),Z5147,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1548 96),Z6288,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2362 48),Z7329,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3451⟩,⟨⟨Z748,Z5267,Z748,Z748⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z6614 u37 37) u55 55) u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2550 113),Z7525,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3708⟩,⟨⟨(R Z1121 u54 54),Z5459,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2021,Z6953,Z2021,Z2021⟩,⟨(R u113 Z2934 113),Z7735,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4744⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5052,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u32 Z1414 32),Z5879,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2247 48),Z7121,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3264⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5174,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1599 96),(R (R Z6386 u55 55) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),Z7367,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3503⟩,⟨⟨Z883,Z5299,Z883,Z883⟩,⟨(R u4 Z1834 4),Z6667,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2628,(R (R Z7593 u55 55) u119 119),Z2628,Z2628⟩,Z3794⟩,⟨⟨(R u32 Z1206 32),Z5564,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2065 112),Z6983,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2993,Z7756,Z2993,Z2993⟩,Z4777⟩⟩,⟨⟨⟨Z261,Z5078,Z261,Z261⟩,⟨(R u96 Z1457 96),Z6075,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),(R Z7145 u37 37),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3325⟩,⟨⟨Z628,Z5201,Z628,Z628⟩,⟨(R u32 Z1639 32),(R Z6503 u37 37),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2437 112),(R Z7397 u61 61),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3591⟩,⟨⟨(R u67 Z972 67),Z5337,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6894,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2674,Z7620,Z2674,Z2674⟩,Z3850⟩,⟨⟨Z1254,Z5670,Z1254,Z1254⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7001 u37 37),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3032,(R (R Z7783 u55 55) u119 119),Z3032,Z3032⟩,Z4839⟩⟩,⟨⟨⟨Z309,Z5127,Z309,Z309⟩,⟨Z1515,Z6134,Z1515,Z1515⟩,⟨Z2337,Z7170,Z2337,Z2337⟩,Z3388⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5250,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1658 96),(R Z6566 u61 61),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),Z7476,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3647⟩,⟨⟨(R Z1039 u68 68),Z5393,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u118 Z1967 118),Z6929,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7703,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3877⟩,⟨⟨Z1335,Z5706,Z1335,Z1335⟩,⟨(R u74 Z2177 74),Z7020,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3077,(R (R (R Z7812 u37 37) u55 55) u119 119),Z3077,Z3077⟩,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4996,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1388,Z5784,Z1388,Z1388⟩,⟨Z2227,(R Z7081 u61 61),Z2227,Z2227⟩,(R (R Z3182 u54 54) u61 61)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5152,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1559 96),Z6310,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2376 112),(R Z7345 u37 37),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3456⟩,⟨⟨Z773,Z5272,Z773,Z773⟩,⟨Z1799,(R (R Z6638 u55 55) u119 119),Z1799,Z1799⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7537,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3716⟩,⟨⟨(R u118 Z1140 118),Z5525,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2032 48),(R Z6958 u61 61),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2946,(R Z7741 u37 37),Z2946,Z2946⟩,Z4752⟩⟩,⟨⟨⟨(R u4 Z161 4),Z5062,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u32 Z1425 32),Z6042,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2254 48),Z7128,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z557,Z5181,Z557,Z557⟩,⟨(R u96 Z1604 96),Z6410,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2409 48),(R Z7374 u37 37),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3528⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5304,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1847,(R (R Z6696 u55 55) u119 119),Z1847,Z1847⟩,⟨Z2648,Z7599,Z2648,Z2648⟩,Z3823⟩,⟨⟨(R u32 Z1215 32),Z5571,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),(R (R Z6988 u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2997,(R (R (R Z7765 u55 55) u61 61) u119 119),Z2997,Z2997⟩,Z4785⟩⟩,⟨⟨⟨Z270,Z5083,Z270,Z270⟩,⟨(R u21 Z1474 21),(R (R Z6088 u55 55) u119 119),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2302,(R Z7150 u37 37),Z2302,Z2302⟩,Z3331⟩,⟨⟨Z638,Z5206,Z638,Z638⟩,⟨(R u96 Z1645 96),(R Z6530 u61 61),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2460 48),Z7435,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3616⟩,⟨⟨(R u4 Z992 4),Z5356,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R Z1950 u54 54),Z6899,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2678,(R (R (R Z7629 u55 55) u61 61) u119 119),Z2678,Z2678⟩,Z3857⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5686,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2141,Z7006,Z2141,Z2141⟩,⟨Z3037,(R (R Z7792 u55 55) u119 119),Z3037,Z3037⟩,Z4853⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5133,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1520 32),(R (R Z6154 u55 55) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2341,Z7298,Z2341,Z2341⟩,Z3397⟩,⟨⟨(R Z692 u10 10),Z5255,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6578,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2480 112),Z7486,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3672⟩,⟨⟨(R u21 Z1045 21),Z5399,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1977,Z6937,Z1977,Z1977⟩,⟨(R (R Z2864 u54 54) u55 55),(R (R (R Z7708 u37 37) u55 55) u119 119),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3881⟩,⟨⟨Z1342,Z5727,Z1342,Z1342⟩,⟨(R u74 Z2181 74),(R (R Z7031 u55 55) u119 119),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3092,(R (R Z7817 u37 37) u61 61),Z3092,Z3092⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5007,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1401,Z5837,Z1401,Z1401⟩,⟨Z2231,(R (R Z7091 u55 55) u119 119),Z2231,Z2231⟩,(R (R Z3235 u55 55) u61 61)⟩,⟨⟨Z512,Z5160,Z512,Z512⟩,⟨(R u32 Z1575 32),Z6324,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),Z7353,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3467⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5286,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1812 u97 97),(R Z6650 u61 61),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2558 113),(R (R Z7553 u55 55) u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3758⟩,⟨⟨(R u21 Z1160 21),Z5536,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2044 48),(R Z6963 u37 37),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,(R Z7746 u37 37),Z2965,Z2965⟩,Z4763⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5067,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1432 32),Z6058,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),Z7135,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z588 u10 10),Z5185,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1608 96),Z6428,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),Z7381,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3559⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5309,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z1867 u68 68),(R Z6707 u61 61),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2661,(R Z7605 u37 37),Z2661,Z2661⟩,Z3829⟩,⟨⟨(R u96 Z1229 96),Z5581,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6992,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3006,(R (R (R Z7772 u37 37) u55 55) u119 119),Z3006,Z3006⟩,Z4793⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5100,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1499,Z6095,Z1499,Z1499⟩,⟨Z2328,Z7156,Z2328,Z2328⟩,Z3339⟩,⟨⟨(R Z644 u9 9),Z5223,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1650 96),Z6542,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2466 48),Z7451,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3620⟩,⟨⟨(R u4 Z1005 4),Z5368,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1955,Z6919,Z1955,Z1955⟩,⟨(R u118 Z2775 118),Z7690,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3863⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5691,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2164,(R Z7010 u37 37),Z2164,Z2164⟩,⟨Z3048,(R (R (R Z7799 u37 37) u55 55) u119 119),Z3048,Z3048⟩,Z4862⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5138,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z1530 32),Z6242,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2345,Z7305,Z2345,Z2345⟩,Z3430⟩,⟨⟨(R u74 Z704 74),Z5259,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6593,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2484 112),(R Z7500 u61 61),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3684⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),Z5404,(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨(R (R Z2001 u37 37) u55 55),Z6943,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R u118 Z2879 118),(R (R Z7714 u55 55) u119 119),(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3885⟩,⟨⟨(R u74 Z1352 74),Z5745,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2191,Z7053,Z2191,Z2191⟩,⟨Z3132,(R (R Z7837 u55 55) u119 119),Z3132,Z3132⟩,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z5017,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1409,Z5852,Z1409,Z1409⟩,⟨Z2238,Z7105,Z2238,Z2238⟩,Z3253⟩,⟨⟨Z531,Z5168,Z531,Z531⟩,⟨(R u32 Z1579 32),Z6362,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2401,Z7360,Z2401,Z2401⟩,Z3495⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5293,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u4 Z1825 4),(R (R Z6660 u55 55) u119 119),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u113 Z2615 113),(R (R (R Z7563 u55 55) u61 61) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3762⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5544,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2050 48),Z6968,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2979,Z7751,Z2979,Z2979⟩,Z4769⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5071,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1450 96),Z6067,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),(R (R Z7141 u55 55) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3320⟩,⟨⟨Z620,Z5194,Z620,Z620⟩,⟨(R u32 Z1630 32),(R Z6446 u61 61),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2433 112),(R Z7387 u61 61),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3569⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5330,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1899,Z6888,Z1899,Z1899⟩,⟨Z2670,(R (R Z7611 u37 37) u61 61),Z2670,Z2670⟩,Z3842⟩,⟨⟨(R u96 Z1241 96),Z5597,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,(R (R Z6997 u55 55) u119 119),Z2110,Z2110⟩,⟨(R (R Z3025 u51 51) u57 57),Z7776,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4814⟩⟩,⟨⟨⟨Z300,Z5110,Z300,Z300⟩,⟨Z1508,Z6118,Z1508,Z1508⟩,⟨Z2333,Z7161,Z2333,Z2333⟩,Z3357⟩,⟨⟨Z660,Z5233,Z660,Z660⟩,⟨(R u96 Z1654 96),(R (R Z6556 u55 55) u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2472 112),Z7459,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3639⟩,⟨⟨Z1030,Z5378,Z1030,Z1030⟩,⟨Z1959,(R Z6924 u37 37),Z1959,Z1959⟩,⟨(R u118 Z2779 118),Z7698,(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3873⟩,⟨⟨Z1307,Z5697,Z1307,Z1307⟩,⟨Z2170,(R (R Z7015 u37 37) u61 61),Z2170,Z2170⟩,⟨Z3052,(R (R (R Z7804 u37 37) u55 55) u119 119),Z3052,Z3052⟩,Z4870⟩⟩,⟨⟨⟨Z377,Z5143,Z377,Z377⟩,⟨(R u32 Z1534 32),Z6268,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2352 48),(R (R Z7316 u55 55) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3437⟩,⟨⟨Z736,Z5263,Z736,Z736⟩,⟨Z1765,(R Z6597 u61 61),Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z7519,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3701⟩,⟨⟨(R u53 (R u21 Z1062 21) 53),Z5413,(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨Z2010,Z6949,Z2010,Z2010⟩,⟨(R u113 Z2927 113),(R (R Z7728 u55 55) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4737⟩,⟨⟨Z1362,Z5764,Z1362,Z1362⟩,⟨Z2205,(R (R Z7064 u55 55) u119 119),Z2205,Z2205⟩,⟨(R Z3152 u117 117),(R (R (R Z7850 u55 55) u61 61) u119 119),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4950,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1380,Z5775,Z1380,Z1380⟩,⟨Z2218,Z7073,Z2218,Z2218⟩,Z3158⟩,⟨⟨(R u74 Z501 74),Z5149,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1549 96),Z6305,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2363 48),(R Z7331 u61 61),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3452⟩,⟨⟨Z749,Z5269,Z749,Z749⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z6616 u37 37) u55 55) u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2551 113),(R (R Z7527 u55 55) u119 119),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3710⟩,⟨⟨(R u118 Z1134 118),Z5521,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2025,(R (R Z6955 u55 55) u119 119),Z2025,Z2025⟩,⟨(R u113 Z2936 113),(R (R Z7737 u55 55) u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4745⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5057,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1418 32),Z5943,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2248 48),(R (R Z7124 u55 55) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z545,Z5177,Z545,Z545⟩,⟨(R u96 Z1600 96),(R (R Z6387 u55 55) u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),Z7368,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3505⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5301,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1839,(R Z6670 u61 61),Z1839,Z1839⟩,⟨Z2645,Z7595,Z2645,Z2645⟩,Z3797⟩,⟨⟨(R u32 Z1209 32),Z5565,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),(R Z6984 u37 37),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2994,Z7757,Z2994,Z2994⟩,Z4778⟩⟩,⟨⟨⟨Z262,Z5080,Z262,Z262⟩,⟨(R u96 Z1458 96),Z6076,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),(R Z7146 u37 37),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3326⟩,⟨⟨Z632,Z5202,Z632,Z632⟩,⟨(R u32 Z1642 32),Z6506,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),(R (R Z7407 u55 55) u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3613⟩,⟨⟨(R Z984 u81 81),Z5338,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6895,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2675,(R Z7622 u61 61),Z2675,Z2675⟩,Z3852⟩,⟨⟨Z1255,Z5671,Z1255,Z1255⟩,⟨(R (R Z2135 u73 73) u97 97),Z7002,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3033,Z7784,Z3033,Z3033⟩,Z4843⟩⟩,⟨⟨⟨Z310,Z5128,Z310,Z310⟩,⟨(R Z1516 u85 85),(R Z6140 u37 37),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2338,(R Z7171 u61 61),Z2338,Z2338⟩,Z3392⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5251,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1712,(R Z6570 u37 37),Z1712,Z1712⟩,⟨(R u112 Z2477 112),(R (R Z7483 u55 55) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3649⟩,⟨⟨(R Z1040 u68 68),Z5395,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u118 Z1969 118),Z6930,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7704 u61 61),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3878⟩,⟨⟨(R u74 Z1336 74),Z5707,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u74 Z2178 74),(R (R Z7023 u55 55) u119 119),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3078,(R (R (R Z7813 u37 37) u55 55) u119 119),Z3078,Z3078⟩,Z4889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4998,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1389,Z5819,Z1389,Z1389⟩,⟨Z2228,Z7085,Z2228,Z2228⟩,(R Z3184 u54 54)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5153,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1560 96),Z6314,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2377 112),Z7346,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3460⟩,⟨⟨Z774,Z5273,Z774,Z774⟩,⟨(R u67 Z1801 67),(R (R Z6640 u55 55) u119 119),(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R (R Z7542 u37 37) u55 55) u119 119),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3719⟩,⟨⟨(R u118 Z1141 118),Z5526,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2035 48),Z6960,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2958,(R Z7742 u37 37),Z2958,Z2958⟩,Z4757⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z5063,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u32 Z1426 32),Z6046,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2255 48),(R Z7129 u37 37),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u67 Z558 67),Z5182,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u96 Z1605 96),Z6414,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),(R Z7375 u37 37),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3533⟩,⟨⟨Z920,Z5305,Z920,Z920⟩,⟨Z1856,(R (R (R Z6698 u55 55) u61 61) u119 119),Z1856,Z1856⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7601 u55 55) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3826⟩,⟨⟨(R u32 Z1218 32),Z5574,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2076 112),Z6989,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2998,(R Z7767 u61 61),Z2998,Z2998⟩,Z4787⟩⟩,⟨⟨⟨Z289,Z5086,Z289,Z289⟩,⟨(R u21 Z1480 21),Z6089,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R (R Z2319 u37 37) u61 61),(R (R Z7151 u37 37) u61 61),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,Z3333⟩,⟨⟨(R Z639 u9 9),Z5211,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1646 96),Z6534,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2461 48),(R (R Z7440 u55 55) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3617⟩,⟨⟨Z993,Z5357,Z993,Z993⟩,⟨Z1951,(R Z6900 u61 61),Z1951,Z1951⟩,⟨Z2679,Z7630,Z2679,Z2679⟩,Z3859⟩,⟨⟨Z1281,Z5687,Z1281,Z1281⟩,⟨Z2144,Z7007,Z2144,Z2144⟩,⟨Z3042,(R (R (R Z7793 u55 55) u61 61) u119 119),Z3042,Z3042⟩,Z4854⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5134,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1521 32),(R (R Z6156 u55 55) u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2342,Z7301,Z2342,Z2342⟩,Z3424⟩,⟨⟨(R Z694 u10 10),Z5256,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6580,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),Z7491,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3675⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),Z5400,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨Z1984,Z6939,Z1984,Z1984⟩,⟨(R Z2865 u55 55),(R Z7709 u37 37),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3882⟩,⟨⟨(R u74 Z1343 74),Z5733,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u74 Z2182 74),(R (R Z7032 u55 55) u119 119),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3101,(R (R Z7819 u55 55) u119 119),Z3101,Z3101⟩,Z4909⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z5013,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1402,Z5839,Z1402,Z1402⟩,⟨Z2235,Z7092,Z2235,Z2235⟩,(R Z3236 u55 55)⟩,⟨⟨Z518,Z5165,Z518,Z518⟩,⟨(R u32 Z1576 32),Z6326,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),(R Z7354 u37 37),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3488⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5290,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,(R (R Z6657 u55 55) u119 119),Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z7554,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3759⟩,⟨⟨(R Z1195 u85 85),Z5537,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2045 48),Z6964,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7747 u37 37) u61 61),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4764⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5068,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1440 96),Z6062,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),(R Z7136 u61 61),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3317⟩,⟨⟨(R u74 Z607 74),Z5186,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1627 32),(R (R Z6434 u55 55) u119 119),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2430 112),(R (R Z7384 u55 55) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3560⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5312,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R Z1868 u68 68),Z6885,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2662,(R Z7606 u37 37),Z2662,Z2662⟩,Z3830⟩,⟨⟨(R u96 Z1232 96),Z5582,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6993 u37 37),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3009,(R Z7773 u37 37),Z3009,Z3009⟩,Z4795⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5104,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1502,(R Z6098 u61 61),Z1502,Z1502⟩,⟨Z2329,(R Z7157 u61 61),Z2329,Z2329⟩,Z3341⟩,⟨⟨Z647,Z5224,Z647,Z647⟩,⟨(R u96 Z1651 96),Z6546,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2468 48),(R Z7452 u61 61),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3632⟩,⟨⟨Z1016,Z5373,Z1016,Z1016⟩,⟨(R u118 Z1956 118),Z6921,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2776 118),(R (R Z7693 u55 55) u119 119),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3864⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5692,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u74 Z2166 74),(R (R (R Z7012 u37 37) u55 55) u119 119),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3049,(R Z7800 u37 37),Z3049,Z3049⟩,Z4863⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5139,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1531 32),Z6254,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2349 48),Z7307,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3433⟩,⟨⟨Z721,Z5260,Z721,Z721⟩,⟨(R (R Z1761 u66 66) u97 97),Z6594,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2485 112),Z7512,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3688⟩,⟨⟨(R u21 Z1056 21),Z5405,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R Z2002 u55 55),Z6944,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2891 u119 119),(R Z7717 u61 61),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3886⟩,⟨⟨(R u74 Z1353 74),Z5746,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2199,Z7057,Z2199,Z2199⟩,⟨Z3137,(R (R Z7838 u55 55) u119 119),Z3137,Z3137⟩,Z4923⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z5019,(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,⟨Z1410,Z5857,Z1410,Z1410⟩,⟨Z2240,Z7118,Z2240,Z2240⟩,Z3260⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5170,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),(R Z6370 u37 37),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),Z7363,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3496⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5294,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u4 Z1828 4),Z6664,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2616 113),(R Z7565 u61 61),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3763⟩,⟨⟨(R Z1199 u119 119),Z5547,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2058 112),Z6969,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,Z7752,Z2984,Z2984⟩,Z4773⟩⟩,⟨⟨⟨Z247,Z5072,Z247,Z247⟩,⟨(R u96 Z1451 96),(R Z6070 u37 37),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),Z7142,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3321⟩,⟨⟨Z621,Z5197,Z621,Z621⟩,⟨(R u32 Z1635 32),Z6494,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2434 112),(R (R Z7392 u55 55) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3572⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5333,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6891,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2671,(R (R Z7614 u55 55) u119 119),Z2671,Z2671⟩,Z3847⟩,⟨⟨(R u96 Z1242 96),Z5603,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2112,Z6998,Z2112,Z2112⟩,⟨Z3029,(R (R Z7778 u55 55) u119 119),Z3029,Z3029⟩,Z4816⟩⟩,⟨⟨⟨Z303,Z5113,Z303,Z303⟩,⟨Z1511,Z6120,Z1511,Z1511⟩,⟨Z2334,(R (R Z7167 u55 55) u119 119),Z2334,Z2334⟩,Z3375⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5242,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1655 96),Z6561,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z7464 u37 37) u55 55) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3641⟩,⟨⟨(R Z1036 u68 68),Z5380,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u118 Z1960 118),Z6925,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2780 118),Z7699,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3874⟩,⟨⟨Z1316,Z5703,Z1316,Z1316⟩,⟨(R u74 Z2171 74),Z7016,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3054,(R Z7805 u37 37),Z3054,Z3054⟩,Z4877⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5144,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1535 32),(R (R Z6278 u55 55) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2359 48),Z7322,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3443⟩,⟨⟨Z737,Z5264,Z737,Z737⟩,⟨Z1770,(R Z6598 u61 61),Z1770,Z1770⟩,⟨(R u113 Z2512 113),Z7520,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3703⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5414,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2014,Z6950,Z2014,Z2014⟩,⟨(R u113 Z2928 113),(R (R (R Z7729 u55 55) u61 61) u119 119),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4739⟩,⟨⟨Z1371,Z5766,Z1371,Z1371⟩,⟨Z2208,Z7065,Z2208,Z2208⟩,⟨(R Z3153 u117 117),(R (R (R Z7851 u55 55) u61 61) u119 119),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4960,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1381,Z5776,Z1381,Z1381⟩,⟨Z2219,Z7075,Z2219,Z2219⟩,(R (R Z3179 u54 54) u61 61)⟩,⟨⟨(R u74 Z504 74),Z5150,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1556 96),Z6306,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),Z7343,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3454⟩,⟨⟨Z771,Z5270,Z771,Z771⟩,⟨Z1796,(R (R Z6626 u37 37) u61 61),Z1796,Z1796⟩,⟨(R u113 Z2552 113),(R Z7531 u37 37),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3712⟩,⟨⟨(R u118 Z1137 118),Z5522,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z2028 u119 119),Z6956,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2937 113),Z7738,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4749⟩⟩,⟨⟨⟨(R u4 Z159 4),Z5058,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u32 Z1419 32),Z6030,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),Z7126,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u67 Z547 67),Z5178,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1601 96),(R (R Z6388 u55 55) u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),(R Z7369 u61 61),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3506⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5302,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1845,(R (R Z6692 u55 55) u119 119),Z1845,Z1845⟩,⟨Z2646,(R Z7596 u61 61),Z2646,Z2646⟩,Z3799⟩,⟨⟨(R u32 Z1210 32),Z5568,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),Z6985,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2995,(R (R Z7763 u55 55) u119 119),Z2995,Z2995⟩,Z4779⟩⟩,⟨⟨⟨Z263,Z5081,Z263,Z263⟩,⟨Z1466,Z6078,Z1466,Z1466⟩,⟨(R u112 Z2287 112),(R (R (R Z7148 u37 37) u55 55) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3327⟩,⟨⟨Z633,Z5203,Z633,Z633⟩,⟨(R u96 Z1643 96),(R (R Z6518 u55 55) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),(R (R Z7419 u55 55) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3614⟩,⟨⟨Z989,Z5339,Z989,Z989⟩,⟨Z1924,(R (R Z6897 u55 55) u119 119),Z1924,Z1924⟩,⟨Z2676,(R (R Z7627 u55 55) u119 119),Z2676,Z2676⟩,Z3854⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5680,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z7003,Z2136,Z2136⟩,⟨Z3034,Z7785,Z3034,Z3034⟩,Z4847⟩⟩,⟨⟨⟨Z320,Z5131,Z320,Z320⟩,⟨(R Z1517 u85 85),Z6142,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2339,(R Z7172 u61 61),Z2339,Z2339⟩,Z3393⟩,⟨⟨Z671,Z5253,Z671,Z671⟩,⟨Z1727,Z6574,Z1727,Z1727⟩,⟨(R u112 Z2478 112),(R (R Z7484 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3651⟩,⟨⟨(R Z1041 u68 68),Z5396,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u118 Z1970 118),Z6933,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z7705 u37 37),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3879⟩,⟨⟨(R u74 Z1339 74),Z5712,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2179,Z7025,Z2179,Z2179⟩,⟨Z3080,(R (R (R (R Z7814 u37 37) u55 55) u61 61) u119 119),Z3080,Z3080⟩,Z4892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4999,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1390,Z5826,Z1390,Z1390⟩,⟨Z2229,Z7088,Z2229,Z2229⟩,(R u118 Z3189 118)⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5155,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1572,(R Z6318 u37 37),Z1572,Z1572⟩,⟨(R u112 Z2378 112),(R (R Z7349 u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3463⟩,⟨⟨Z775,Z5275,Z775,Z775⟩,⟨Z1808,Z6646,Z1808,Z1808⟩,⟨(R u113 Z2556 113),Z7546,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3735⟩,⟨⟨(R Z1142 u85 85),Z5529,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2038 48),Z6961,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2959,(R (R (R Z7744 u37 37) u55 55) u119 119),Z2959,Z2959⟩,Z4758⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z5064,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u32 Z1430 32),Z6048,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),(R (R Z7133 u55 55) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z561 u73 73),Z5183,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1606 96),(R Z6418 u37 37),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),(R (R Z7376 u37 37) u61 61),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3553⟩,⟨⟨Z927,Z5306,Z927,Z927⟩,⟨Z1865,(R (R (R Z6700 u55 55) u61 61) u119 119),Z1865,Z1865⟩,⟨(R (R Z2652 u50 50) u51 51),Z7602,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3827⟩,⟨⟨(R u32 Z1219 32),Z5575,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2083,Z6990,Z2083,Z2083⟩,⟨Z2999,(R Z7768 u61 61),Z2999,Z2999⟩,Z4789⟩⟩,⟨⟨⟨Z293,Z5087,Z293,Z293⟩,⟨(R u21 Z1483 21),Z6093,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2326,(R (R Z7154 u55 55) u119 119),Z2326,Z2326⟩,Z3335⟩,⟨⟨(R Z640 u9 9),Z5213,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1647 96),Z6536,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2462 48),Z7444,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3618⟩,⟨⟨(R u4 Z995 4),Z5361,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R u118 Z1953 118),Z6917,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2680,(R Z7632 u61 61),Z2680,Z2680⟩,Z3860⟩,⟨⟨Z1284,Z5689,Z1284,Z1284⟩,⟨(R Z2159 u10 10),(R Z7008 u61 61),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3046,Z7794,Z3046,Z3046⟩,Z4860⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5136,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1522 32),Z6162,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2343,(R (R Z7303 u55 55) u119 119),Z2343,Z2343⟩,Z3427⟩,⟨⟨(R Z697 u10 10),Z5257,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1749,(R (R Z6586 u55 55) u119 119),Z1749,Z1749⟩,⟨(R u112 Z2482 112),(R Z7493 u37 37),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3679⟩,⟨⟨(R u21 Z1050 21),Z5401,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1995,Z6940,Z1995,Z1995⟩,⟨(R Z2866 u54 54),(R Z7710 u37 37),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3883⟩,⟨⟨(R u74 Z1347 74),Z5743,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2183,Z7034,Z2183,Z2183⟩,⟨Z3103,(R (R Z7828 u55 55) u119 119),Z3103,Z3103⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5014,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1407,Z5841,Z1407,Z1407⟩,⟨Z2236,(R (R Z7103 u55 55) u119 119),Z2236,Z2236⟩,Z3249⟩,⟨⟨Z519,Z5166,Z519,Z519⟩,⟨(R u32 Z1577 32),(R (R Z6334 u55 55) u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2388 112),Z7355,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3489⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5291,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1821,(R (R Z6658 u55 55) u119 119),Z1821,Z1821⟩,⟨(R u113 Z2604 113),(R (R Z7561 u55 55) u119 119),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3760⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z5541,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u48 Z2047 48),Z6965,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7748,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4766⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5069,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1444 96),Z6065,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),(R Z7137 u37 37),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3318⟩,⟨⟨(R Z616 u68 68),Z5189,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u32 Z1628 32),(R (R Z6436 u55 55) u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),Z7385,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3561⟩,⟨⟨Z936,Z5317,Z936,Z936⟩,⟨(R Z1869 u68 68),Z6886,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2663,(R (R (R Z7608 u37 37) u55 55) u119 119),Z2663,Z2663⟩,Z3831⟩,⟨⟨(R u96 Z1236 96),Z5585,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6994,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3018,(R Z7774 u37 37),Z3018,Z3018⟩,Z4797⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5108,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1504,Z6110,Z1504,Z1504⟩,⟨Z2331,(R (R Z7159 u55 55) u119 119),Z2331,Z2331⟩,Z3351⟩,⟨⟨Z648,Z5225,Z648,Z648⟩,⟨(R u96 Z1652 96),Z6548,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2469 48),Z7455,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3633⟩,⟨⟨Z1017,Z5374,Z1017,Z1017⟩,⟨Z1957,Z6922,Z1957,Z1957⟩,⟨(R u118 Z2777 118),(R Z7696 u61 61),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3866⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5694,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2167,(R Z7013 u37 37),Z2167,Z2167⟩,⟨Z3050,(R Z7801 u37 37),Z3050,Z3050⟩,Z4864⟩⟩,⟨⟨⟨(R u4 Z354 4),Z5141,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u32 Z1532 32),Z6258,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2350 48),Z7310,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3434⟩,⟨⟨Z724,Z5261,Z724,Z724⟩,⟨(R (R Z1762 u66 66) u97 97),Z6595,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2487 112),Z7513,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3697⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),Z5406,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨Z2004,Z6946,Z2004,Z2004⟩,⟨(R u113 Z2921 113),(R (R Z7719 u55 55) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4733⟩,⟨⟨Z1355,Z5761,Z1355,Z1355⟩,⟨Z2203,Z7058,Z2203,Z2203⟩,⟨Z3141,(R (R (R Z7839 u55 55) u61 61) u119 119),Z3141,Z3141⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z5030,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1411,Z5862,Z1411,Z1411⟩,⟨Z2242,Z7119,Z2242,Z2242⟩,(R Z3261 u119 119)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5172,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),Z6380,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),Z7364,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3498⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5296,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1830,Z6665,Z1830,Z1830⟩,⟨(R u113 Z2617 113),(R (R Z7584 u55 55) u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3764⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z5548,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u112 Z2061 112),(R Z6970 u61 61),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2985,(R Z7753 u61 61),Z2985,Z2985⟩,Z4774⟩⟩,⟨⟨⟨Z249,Z5076,Z249,Z249⟩,⟨(R u96 Z1452 96),Z6073,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),Z7143,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3323⟩,⟨⟨Z622,Z5198,Z622,Z622⟩,⟨(R u32 Z1636 32),(R Z6501 u37 37),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2435 112),(R (R Z7393 u55 55) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3575⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5334,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6892,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2672,Z7616,Z2672,Z2672⟩,Z3848⟩,⟨⟨(R u96 Z1244 96),Z5658,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6999,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3030,Z7779,Z3030,Z3030⟩,Z4820⟩⟩,⟨⟨⟨Z304,Z5116,Z304,Z304⟩,⟨(R Z1513 u85 85),Z6126,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2335,(R (R Z7168 u55 55) u119 119),Z2335,Z2335⟩,Z3384⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5247,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1656 96),Z6562,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),(R (R Z7470 u55 55) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3642⟩,⟨⟨Z1037,Z5390,Z1037,Z1037⟩,⟨(R u118 Z1962 118),Z6926,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R Z7701 u55 55) u119 119),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3875⟩,⟨⟨Z1329,Z5704,Z1329,Z1329⟩,⟨(R u74 Z2172 74),(R (R Z7018 u55 55) u119 119),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3060,(R Z7806 u37 37),Z3060,Z3060⟩,Z4881⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5145,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1546 96),(R (R Z6280 u55 55) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2360 48),Z7325,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3445⟩,⟨⟨Z740,Z5265,Z740,Z740⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6602 u37 37),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z7522,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3704⟩,⟨⟨Z1095,Z5417,Z1095,Z1095⟩,⟨Z2016,(R Z6951 u37 37),Z2016,Z2016⟩,⟨(R u113 Z2930 113),(R Z7733 u37 37),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4741⟩,⟨⟨Z1374,Z5768,Z1374,Z1374⟩,⟨Z2209,Z7066,Z2209,Z2209⟩,⟨(R Z3155 u117 117),(R Z7852 u61 61),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4933⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22924 ok22924)
