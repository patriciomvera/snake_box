import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s34719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 1098987168514752538) (lf 57349)) (node (lf 26941055082509) (lf 981897981551394894) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 98967724146734) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057823917) (lf 945830694041714696) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1812045835) (lf 3342715) (lf 135251071254566) (lf 1812045835)) (node (lf 65424633159703) (lf 810734804546076696) (lf 65424633159703) (lf 65424633159703)) (node (lf 1089990970819895490) (lf 981886979388653626) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 8121147479) (lf 107761535320076) (lf 8121147479) (lf 8121147479))) (node (node (lf 82209907429036952849072136) (lf 918823944650850332) (lf 115462277578826) (lf 82209907429036952849072136)) (node (lf 4228341815) (lf 9371720694350722990108) (lf 4228341815) (lf 4228341815)) (node (lf 104575551798932480008470554) (lf 945844441963970574) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067180221) (lf 1098956382189010958) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6241361947) (lf 109963243708488) (lf 1107993268392362052) (lf 6241361947)) (node (lf 8412634141899923931268) (lf 8043600158137004769310) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827033) (lf 16778535034) (lf 1827033) (lf 1827033)) (node (lf 3326229) (lf 82470351814678) (lf 3326229) (lf 3326229)))) (node (node (node (lf 73733) (lf 3227987) (lf 409636) (lf 73733)) (node (lf 11879702695) (lf 136350381572182) (lf 11879702695) (lf 11879702695)) (node (lf 100948774286038799349235726) (lf 954865387664212026) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16174932143) (lf 108860778528776) (lf 16174932143) (lf 16174932143))) (node (node (lf 42333143932933) (lf 878285499884830736) (lf 9076680881059448520742) (lf 42333143932933)) (node (lf 3825655849) (lf 981883685014552600) (lf 3825655849) (lf 3825655849)) (node (lf 121510330785989) (lf 9372062994310682837068) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445950812216) (lf 7453376395475658784780) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 151738242007044) (lf 918823944785068062) (lf 135255768875116) (lf 151738242007044)) (node (lf 17114325175) (lf 8043600157037493141532) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 10804936730) (lf 1810525) (lf 1810525)) (node (lf 140204578889951) (lf 9002920913168100835342) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 86441664369572614550765582) (lf 837769597188259894) (lf 9224317903835385970762) (lf 86441664369572614550765582)) (node (lf 40136939708425) (lf 981871586225864734) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876131) (lf 945864778902454305) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 909809595080851478) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543626759) (lf 3408225) (lf 891820483057057828) (lf 1543626759)) (node (lf 7583703081) (lf 1144050655733727352) (lf 7583703081) (lf 7583703081)) (node (lf 13893165199) (lf 954876382780489806) (lf 13893165199) (lf 13893165199)) (node (lf 1153054011597390000) (lf 9076689871766028861448) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7527046286980976582794) (lf 1116982327450206224) (lf 9224317884044176670758) (lf 7527046286980976582794)) (node (lf 1531963) (lf 8043735262827291246616) (lf 1531963) (lf 1531963)) (node (lf 65426781003799) (lf 725157614459142152) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243499579) (lf 78072305106958) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 819742003801809042) (lf 927833893154439208) (lf 945866977925742642) (lf 819742003801809042)) (node (lf 1564849) (lf 9298077833243826683932) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 11141390374) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 82466727821334) (lf 3195139) (lf 3195139))) (node (node (lf 1319057) (lf 927843788759089210) (lf 1319057) (lf 1319057)) (node (lf 936859236700815496) (lf 9371864816135868874792) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974887) (lf 135247849914401) (lf 974887) (lf 974887)) (node (lf 3391789) (lf 135247849357338) (lf 3391789) (lf 3391789)))) (node (node (node (lf 79791760605869319544422404) (lf 3277173) (lf 1098993765584617508) (lf 79791760605869319544422404)) (node (lf 12617973941) (lf 9371720687753653223440) (lf 12617973941) (lf 12617973941)) (node (lf 16174948559) (lf 1144046258828066928) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028069) (lf 76968230076428) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 113811198713999) (lf 89620398915608) (lf 16778215474) (lf 113811198713999)) (node (lf 4094124061) (lf 9150296715071022415900) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 747686058225090572) (lf 8120901657) (lf 8120901657)) (node (lf 9298289549712696230074) (lf 9224119712466432475150) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 17044376608779) (lf 981879287706239020) (lf 1108019656671526962) (lf 17044376608779)) (node (lf 1663171) (lf 7527046288075924013086) (lf 1663171) (lf 1663171)) (node (lf 8523603999) (lf 17248600134) (lf 8523603999) (lf 8523603999)) (node (lf 3293449) (lf 9002758787979561713686) (lf 3293449) (lf 3293449))) (node (node (lf 26940786663461) (lf 1117002669690388552) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478159274122) (lf 1135006073687605292) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925323) (lf 639585920856735752) (lf 1925323) (lf 1925323)) (node (lf 3506491) (lf 15838576666) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 129749620686874) (lf 1138821)) (node (lf 11068532865974057410572) (lf 116559171993684) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306960629957) (lf 8043618181331607306286) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 91268592222216) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5033385995) (lf 3441021) (lf 909818389160411174) (lf 5033385995)) (node (lf 135802102669479) (lf 810740302104297496) (lf 135802102669479) (lf 135802102669479)) (node (lf 1089990970752647314) (lf 9371927876426256826426) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986667575) (lf 9396092940) (lf 7986667575) (lf 7986667575))) (node (node (lf 97316510998665) (lf 981891931620196380) (lf 135253487173706) (lf 97316510998665)) (node (lf 4228309039) (lf 819754098697355292) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139091) (lf 88520752660502) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345131228) (lf 7748515294555805351950) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 120957017759884) (lf 113261778591822) (lf 9076707920249398837318) (lf 120957017759884)) (node (lf 47834058006599) (lf 7600896314765679738910) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 891820489163980868) (lf 1810649) (lf 1810649)) (node (lf 3375385) (lf 1125982378402398230) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 14093533220) (lf 2483134469)) (node (lf 11745419407) (lf 139651063988310) (lf 11745419407) (lf 11745419407)) (node (lf 14027448523) (lf 1144016572014116922) (lf 14027448523) (lf 14027448523)) (node (lf 139654084772046) (lf 135249057988616) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 81000834017453136196747268) (lf 98966986424336) (lf 8707755006783841157158) (lf 81000834017453136196747268)) (node (lf 8120639529) (lf 7600878297068635340824) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 1144030862041071700) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554745) (lf 9002902897670079692812) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 47830836387863) (lf 89620801568798) (lf 137455463252086) (lf 47830836387863)) (node (lf 516157) (lf 7822257242551085383708) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 111059332055066) (lf 6241869853) (lf 6241869853)) (node (lf 17114783935) (lf 9002956941965119864846) (lf 17114783935) (lf 17114783935))) (node (node (lf 999887088878010510) (lf 927848737836482614) (lf 9224434997425697816650) (lf 999887088878010510)) (node (lf 99135164195684672269221896) (lf 9371927861033094037534) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 1157562556476244038) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 9076743922658138800150) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 1062957271447273508) (lf 4764917767)) (node (lf 11879702673) (lf 6862891436130552741904) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 1144027567130394702) (lf 5436465229) (lf 5436465229)) (node (lf 16846348531) (lf 1107960283043528712) (lf 16846348531) (lf 16846348531))) (node (node (lf 17043571204107) (lf 756694357796782104) (lf 1125991174495862822) (lf 17043571204107)) (node (lf 67624193450011) (lf 9372080980121890029592) (lf 67624193450011) (lf 67624193450011)) (node (lf 103367511432038939215151126) (lf 9127075848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1702429936633724986) (lf 9529753614) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 100066162565266) (lf 1080956280485314600) (lf 1107996566926999602) (lf 100066162565266)) (node (lf 1548465) (lf 8043735265026314502172) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 1157533967026012198) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 945838390623109142) (lf 3318163) (lf 3318163))) (node (node (lf 160531650748420) (lf 981891933633462330) (lf 160531650748420) (lf 160531650748420)) (node (lf 1663051) (lf 9371927866530652176424) (lf 1663051) (lf 1663051)) (node (lf 7584161833) (lf 1157562559697469558) (lf 7584161833) (lf 7584161833)) (node (lf 3359023) (lf 882796790993436698) (lf 3359023) (lf 3359023)))) (node (node (node (lf 92919001325701) (lf 3375481) (lf 135247849914404) (lf 92919001325701)) (node (lf 16376103093) (lf 1144013271063314448) (lf 16376103093) (lf 16376103093)) (node (lf 14027432081) (lf 7822320307239519846454) (lf 14027432081) (lf 14027432081)) (node (lf 136905641074869) (lf 1062926485121351692) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 927828394321764490) (lf 1144003925751349272) (lf 13154189380) (lf 927828394321764490)) (node (lf 8389107741) (lf 6862945485923151052828) (lf 8389107741) (lf 8389107741)) (node (lf 16711885001) (lf 945844441829752844) (lf 16711885001) (lf 16711885001)) (node (lf 68727732084829) (lf 111060204470286) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 50029725442059) (lf 98967724777518) (lf 7748524331441874059332) (lf 50029725442059)) (node (lf 42336097181701) (lf 8043564129339985739806) (lf 42336097181701) (lf 42336097181701)) (node (lf 17114587343) (lf 14094180434) (lf 17114587343) (lf 17114587343)) (node (lf 3326221) (lf 108861718052886) (lf 3326221) (lf 3326221))) (node (node (lf 57727112241161) (lf 954875282128011340) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 7527172396562072010796) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 675614714251886600) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408193) (lf 108856349179930) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204363) (lf 3342667) (lf 11140382756) (lf 1204363)) (node (lf 103365905588364) (lf 1080980469741125716) (lf 103365905588364) (lf 103365905588364)) (node (lf 8707854109071898132676) (lf 927841590876684342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167116) (lf 7453232278088559411208) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 111060205011083) (lf 3359103) (lf 1098969576328544294) (lf 111060205011083)) (node (lf 135802505322647) (lf 7822194189957278826520) (lf 135802505322647) (lf 135802505322647)) (node (lf 64327135158341) (lf 9371864833728054919240) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310421687) (lf 137448349712396) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7674638256168252833928) (lf 756694358199435294) (lf 134154512400466) (lf 7674638256168252833928)) (node (lf 8523341871) (lf 927840489754443804) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 88520753217558) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445872510601273245884) (lf 7453376396575170412558) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1302559) (lf 13087703126) (lf 9076743949046417866822) (lf 1302559)) (node (lf 47834057990151) (lf 8855274911780210950174) (lf 47834057990151) (lf 47834057990151)) (node (lf 1777873) (lf 945863682545041476) (lf 1777873) (lf 1777873)) (node (lf 3490073) (lf 9002893895968383074326) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 16509747236) (lf 4630814725)) (node (lf 3288719405) (lf 1117012567442522202) (lf 3288719405) (lf 3288719405)) (node (lf 122609439695047) (lf 1135017069340753992) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974385) (lf 1107960283043086344) (lf 1974385) (lf 1974385))) (node (node (lf 95118293082253) (lf 900827137522073616) (lf 7748542329347709157414) (lf 95118293082253)) (node (lf 12416639129) (lf 9297978751853001097240) (lf 12416639129) (lf 12416639129)) (node (lf 1098997070630109380) (lf 9298276025712291807322) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153058410315284664) (lf 8707809035685718540300) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 47830836371463) (lf 1134996726899245086) (lf 107759119401010) (lf 47830836371463)) (node (lf 499769) (lf 9150422815860589019164) (lf 499769) (lf 499769)) (node (lf 8389369933) (lf 141304022384666) (lf 8389369933) (lf 8389369933)) (node (lf 1056893) (lf 1107963581578412046) (lf 1056893) (lf 1056893))) (node (node (lf 1318945) (lf 981884785264377910) (lf 1108000964973756498) (lf 1318945)) (node (lf 119310502125765) (lf 954862088324022312) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443613413) (lf 1157562556744679498) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 9224480004834669281302) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541666164743) (lf 3285391) (lf 108858631045156) (lf 22541666164743)) (node (lf 16174686381) (lf 9371648630159615164432) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 1135023666410520660) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 7305550241306580729868) (lf 2007157) (lf 2007157))) (node (node (lf 43432789811215) (lf 107214464548888) (lf 13153894450) (lf 43432789811215)) (node (lf 12752224443) (lf 810734804814512156) (lf 12752224443) (lf 12752224443)) (node (lf 5973401673) (lf 909815644542287880) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140411) (lf 78072305188878) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 84628054252200188107210760) (lf 98967590559788) (lf 1108000964973576242) (lf 84628054252200188107210760)) (node (lf 1515681) (lf 8855419025868775440412) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 1318962) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 91269531746326) (lf 3449251) (lf 3449251))) (node (node (lf 3691323431) (lf 1144016570873266234) (lf 3691323431) (lf 3691323431)) (node (lf 1486230763086635018) (lf 900818893063913516) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 66528037642313) (lf 630578721601978376) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 1107976775717404698) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110512261177481) (lf 3473785) (lf 11140481062) (lf 110512261177481)) (node (lf 31339772796951) (lf 900799096083251216) (lf 31339772796951) (lf 31339772796951)) (node (lf 8855378520966094717072) (lf 8043681238323460374586) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9298276040563618513108) (lf 1107962482066227212) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1187857) (lf 878294296783290396) (lf 137452107808836) (lf 1187857)) (node (lf 16980091067) (lf 6715389547731715719196) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 88520215789582) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 134149948997646) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50031738740763) (lf 954870335063883822) (lf 9224263857341322543172) (lf 50031738740763)) (node (lf 1459212463588810756) (lf 900818892124389406) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 778321) (lf 2105448) (lf 778321) (lf 778321)) (node (lf 3408145) (lf 129752439291926) (lf 3408145) (lf 3408145))) (node (node (lf 101716168335497) (lf 1080976071694614604) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114897932) (lf 7822347323339725979692) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639371844329504812) (lf 675614717875765256) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3522881) (lf 135247849472026) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597587) (lf 3359055) (lf 945847186716147748) (lf 1597587)) (node (lf 1062952877965025420) (lf 119857706909782) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695823) (lf 1144014372990861366) (lf 1695823) (lf 1695823)) (node (lf 17114734827) (lf 9076545756577952743432) (lf 17114734827) (lf 17114734827))) (node (node (lf 24740957921293) (lf 3473791) (lf 7453367402570055188518) (lf 24740957921293)) (node (lf 1107989974287310998) (lf 900818891721736216) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 7852433477) (lf 9298113888429124780108) (lf 7852433477) (lf 7852433477)) (node (lf 139654554599606) (lf 1107962482066341900) (lf 139654554599606) (lf 139654554599606))) (node (node (lf 5704491033) (lf 837759151492251678) (lf 16375513192) (lf 5704491033)) (node (lf 12819325087) (lf 1135006072613863452) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967399051474) (lf 10804822042) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 115457138711704186634616894) (lf 9002902898769591320590) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52228882915343) (lf 136351522775160) (lf 9076897071433748742214) (lf 52228882915343)) (node (lf 13826056386) (lf 900806792664645662) (lf 13826056386) (lf 13826056386)) (node (lf 9445732885817342951584) (lf 1107993268392067105) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277083) (lf 891795196571336726) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1006706695) (lf 3490139) (lf 115454224252964) (lf 1006706695)) (node (lf 3288703017) (lf 1144034165206794330) (lf 3288703017) (lf 3288703017)) (node (lf 122609439694991) (lf 112162266333260) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279994892218925104) (lf 7748515291257270468616) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 112711552966797) (lf 89619862044688) (lf 945847188192903206) (lf 112711552966797)) (node (lf 16711622837) (lf 7822347312344609701912) (lf 16711622837) (lf 16711622837)) (node (lf 65426915254295) (lf 88520216551438) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056315) (lf 6124994650483552600078) (lf 2056315) (lf 2056315))) (node (node (lf 10256777044239291965446) (lf 819747502097350696) (lf 945864778902454322) (lf 10256777044239291965446)) (node (lf 1056817) (lf 7822320292945868685340) (lf 1056817) (lf 1056817)) (node (lf 14832853197) (lf 108862456250404) (lf 14832853197) (lf 14832853197)) (node (lf 2105597) (lf 82466727739414) (lf 2105597) (lf 2105597))) (node (node (lf 270353) (lf 1135007172595253302) (lf 270353) (lf 270353)) (node (lf 114912455598217) (lf 8043618178033072422952) (lf 114912455598217) (lf 114912455598217)) (node (lf 974953) (lf 1108000967859552338) (lf 974953) (lf 974953)) (node (lf 3260709) (lf 111055640756250) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 1062960569982205988) (lf 40133852274697)) (node (lf 168229171806259) (lf 7526983229984559317008) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436416017) (lf 139650057355350) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028083) (lf 675616913275142156) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 81605370651179753903570950) (lf 900809545872900120) (lf 852018) (lf 81605370651179753903570950)) (node (lf 16778756283) (lf 7822131141761518780444) (lf 16778756283) (lf 16778756283)) (node (lf 8120901717) (lf 725162012774154252) (lf 8120901717) (lf 8120901717)) (node (lf 140204578660539) (lf 747675606824828942) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 828750302635278472) (lf 918828892922937388) (lf 135247849914418) (lf 828750302635278472)) (node (lf 2105505) (lf 7379454321087469649950) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 17248583748) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 7453232285785140805654) (lf 3383707) (lf 3383707))) (node (node (lf 95668787273890) (lf 109962102227016) (lf 95668787273890) (lf 95668787273890)) (node (lf 129207314784459) (lf 98967589929004) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941739) (lf 639585916293333000) (lf 1941739) (lf 1941739)) (node (lf 3326259) (lf 13288128538) (lf 3326259) (lf 3326259)))) (node (node (node (lf 900812294115631236) (lf 3219847) (lf 115459861659686) (lf 900812294115631236)) (node (lf 30239992635415) (lf 6862891440528599253016) (lf 30239992635415) (lf 30239992635415)) (node (lf 185823505580115) (lf 8043708259921224646714) (lf 185823505580115) (lf 185823505580115)) (node (lf 2023543) (lf 747674510937079820) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398537) (lf 819744752848519196) (lf 129755660517446) (lf 44533509398537)) (node (lf 12684992669) (lf 7822194192156302082076) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694859) (lf 882794047180668942) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245805) (lf 891790796242960398) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10404369013426501148682) (lf 981891932828155950) (lf 9224281871739832057924) (lf 10404369013426501148682)) (node (lf 125908377215173) (lf 1144013272002838558) (lf 125908377215173) (lf 125908377215173)) (node (lf 1056849) (lf 17248977012) (lf 1056849) (lf 1056849)) (node (lf 3522833) (lf 882787994900512790) (lf 3522833) (lf 3522833))) (node (node (lf 101166412513416) (lf 1144026466477916236) (lf 101166412513416) (lf 101166412513416)) (node (lf 121509793849541) (lf 837768498414829614) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127639725) (lf 9127100424) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227973) (lf 1126007667169984538) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3457353) (lf 1126008766681628698) (lf 90117)) (node (lf 59926672416805) (lf 1080977171206242382) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871693) (lf 981883686490947630) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 74773770305544) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5033271307) (lf 3375485) (lf 137450094542886) (lf 5033271307)) (node (lf 93694038668630720082395158) (lf 6862900447727854010392) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 981901281160872082) (lf 8855419042361449857082) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 66528440148023) (lf 108861046964236) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82209907429036952849055752) (lf 927831143905607708) (lf 13556842570) (lf 82209907429036952849055752)) (node (lf 4228341807) (lf 810743600907665436) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961242) (lf 88520216346638) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527069) (lf 1107963581577969678) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51129237069837) (lf 109964250480712) (lf 1126007667170279492) (lf 51129237069837)) (node (lf 8412670170696942895236) (lf 9297978755151535980574) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827025) (lf 17249026170) (lf 1827025) (lf 1827025)) (node (lf 3211543) (lf 1062931982679687190) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 13153894436) (lf 2483101701)) (node (lf 11879702671) (lf 138549404860502) (lf 11879702671) (lf 11879702671)) (node (lf 12322848423588720623630) (lf 102266661683258) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17114685647) (lf 111059801817096) (lf 17114685647) (lf 17114685647))) (node (node (lf 42334217674757) (lf 734172510832263184) (lf 9224254833649393369126) (lf 42334217674757)) (node (lf 3825655833) (lf 1135006072345427992) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206611) (lf 9372081008709192351820) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445145505848) (lf 7748524300655548481548) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 927831144039825438) (lf 137454792163436) (lf 1237015)) (node (lf 12819226783) (lf 7379535384781250838556) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 107762944606234) (lf 6241869909) (lf 6241869909)) (node (lf 17114816735) (lf 9076707889463073259534) (lf 17114816735) (lf 17114816735))) (node (node (lf 105014031999119) (lf 900819991971561526) (lf 1062960569982451786) (lf 105014031999119)) (node (lf 57729259986953) (lf 8855419026968287068190) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 945864784204152902) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 9076707893861119770646) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617368583) (lf 3440993) (lf 909834881834975268) (lf 2617368583)) (node (lf 7583703057) (lf 7379382255796850196496) (lf 7583703057) (lf 7583703057)) (node (lf 14966972559) (lf 113261777961038) (lf 14966972559) (lf 14966972559)) (node (lf 16577896691) (lf 909801898499457032) (lf 16577896691) (lf 16577896691))) (node (node (lf 7527046286980775231620) (lf 1134996725959720976) (lf 1062940778773151782) (lf 7527046286980775231620)) (node (lf 67624059232283) (lf 9298113859841822457880) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426780905495) (lf 725162012505718792) (lf 65426780905495) (lf 65426780905495)) (node (lf 1702429936701104218) (lf 1062927584632979470) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 86871620378770) (lf 954855490918711336) (lf 111057654333490) (lf 86871620378770)) (node (lf 1564833) (lf 9371864809538799108124) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 11141128230) (lf 14832803997) (lf 14832803997)) (node (lf 3227907) (lf 882787994900398102) (lf 3227907) (lf 3227907))) (node (node (lf 1368227) (lf 954865386523361338) (lf 1368227) (lf 1368227)) (node (lf 972888033719779464) (lf 954855485751328808) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 581671) (lf 141304022384744) (lf 581671) (lf 581671)) (node (lf 3457325) (lf 137447141048346) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760605869320014209030) (lf 3309941) (lf 1108000964973576228) (lf 79791760605869320014209030)) (node (lf 134153036562613) (lf 900818891184865296) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027448465) (lf 1144052855897833596) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 9395453964) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 113810124955787) (lf 981874339165716504) (lf 108864805060676) (lf 113810124955787)) (node (lf 8389107771) (lf 9297870667660967264284) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 10805673996) (lf 14564368585) (lf 14564368585)) (node (lf 9372076526007534436538) (lf 9529868302) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 32437673631771) (lf 1080958479508570156) (lf 1126034055449444402) (lf 32437673631771)) (node (lf 1728707) (lf 8043555122140730982430) (lf 1728707) (lf 1728707)) (node (lf 14967070927) (lf 13557309514) (lf 14967070927) (lf 14967070927)) (node (lf 3326217) (lf 9076545764274534137878) (lf 3326217) (lf 3326217))) (node (node (lf 31338833174565) (lf 1135017068199903304) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 1144013272942362668) (lf 1679437) (lf 1679437)) (node (lf 16846250187) (lf 675614713312362504) (lf 16846250187) (lf 16846250187)) (node (lf 3522875) (lf 16375513114) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 134148204068890) (lf 1204357)) (node (lf 90673421238059478307602444) (lf 116561319477332) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 837769598329110582) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 747672308289945608) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9597722763) (lf 3473789) (lf 945847186716246054) (lf 9597722763)) (node (lf 135802102669463) (lf 756688306053644312) (lf 135802102669463) (lf 135802102669463)) (node (lf 1744981) (lf 9298239979323086733370) (lf 1744981) (lf 1744981)) (node (lf 140204444672243) (lf 129751768203276) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 114908697043081) (lf 1116982328255512604) (lf 137452510462026) (lf 114908697043081)) (node (lf 4228309023) (lf 837768497206870044) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139083) (lf 10805755926) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345131196) (lf 882783599270068238) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 120958896832669) (lf 116560313475156) (lf 9224281872839343685702) (lf 120958896832669)) (node (lf 5302198343) (lf 7822257243650597011486) (lf 5302198343) (lf 5302198343)) (node (lf 1810641) (lf 891820487016497220) (lf 1810641) (lf 1810641)) (node (lf 3408153) (lf 7305793441184017317910) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 852004) (lf 4630618117)) (node (lf 12819226767) (lf 1080983768276009050) (lf 12819226767) (lf 12819226767)) (node (lf 114912858300559) (lf 954873084245606472) (lf 114912858300559) (lf 114912858300559)) (node (lf 139654084772014) (lf 137448081276936) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 112709673787531) (lf 819744752043212816) (lf 9002902911963730853926) (lf 112709673787531)) (node (lf 8120639513) (lf 7822239225953552613400) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406084) (lf 9298140914424935563348) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775325369) (lf 9076689873965052117004) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 30238247673863) (lf 107212987613214) (lf 891820483057057842) (lf 30238247673863)) (node (lf 516153) (lf 837755298369716252) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 115459526115354) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099733975230) (lf 9076743918260092289038) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581619609750) (lf 954870335600754742) (lf 9224480033421971603530) (lf 999903581619609750)) (node (lf 99135754527527676485877768) (lf 810742502201327656) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990819) (lf 945866983227408458) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 1062931982680129558) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 1098986069003108388) (lf 4765048839)) (node (lf 16174686383) (lf 7379400270195359711248) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 116560312844372) (lf 5436465225) (lf 5436465225)) (node (lf 16577880275) (lf 1125974681821446152) (lf 16577880275) (lf 16577880275))) (node (node (lf 17043571204103) (lf 878294296514854936) (lf 9003074048749571244070) (lf 17043571204103)) (node (lf 67623924949019) (lf 6198817663272125448220) (lf 67623924949019) (lf 67623924949019)) (node (lf 103367511432038939215052822) (lf 10805641224) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204713140467) (lf 78068681310222) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1253401) (lf 1116985077504344104) (lf 1126010965704917042) (lf 1253401)) (node (lf 1548449) (lf 9298113862040845713436) (lf 1548449) (lf 1548449)) (node (lf 9298154428528259072156) (lf 909818394999078950) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3326211) (lf 82470351699990) (lf 3326211) (lf 3326211))) (node (node (lf 1368103) (lf 1080966176089964602) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 810743601981407276) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121032777) (lf 6124949611188743929864) (lf 8121032777) (lf 8121032777)) (node (lf 3457327) (lf 891803990382395418) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110512261111941) (lf 3408249) (lf 137447141605412) (lf 110512261111941)) (node (lf 134153036562613) (lf 8043618164838932889616) (lf 134153036562613) (lf 134153036562613)) (node (lf 16174948553) (lf 900819986804178998) (lf 16174948553) (lf 16174948553)) (node (lf 139104664461525) (lf 1125976880844062732) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 927837190414786698) (lf 734173611149213724) (lf 129755526299716) (lf 927837190414786698)) (node (lf 12685107381) (lf 7379454319987958022172) (lf 12685107381) (lf 12685107381)) (node (lf 14564270233) (lf 88520082128908) (lf 14564270233) (lf 14564270233)) (node (lf 68727732084797) (lf 115458251046926) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 50031738724379) (lf 819750800632234030) (lf 891820485338775620) (lf 50031738724379)) (node (lf 46734143692805) (lf 9297942726354516951070) (lf 46734143692805) (lf 46734143692805)) (node (lf 14966972575) (lf 17248698450) (lf 14966972575) (lf 14966972575)) (node (lf 3211535) (lf 111060741341206) (lf 3211535) (lf 3211535))) (node (node (lf 57727112224777) (lf 954875284275494988) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551661581) (lf 7822320301741961707564) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 7231799291609604079624) (lf 62129722466349) (lf 62129722466349)) (node (lf 3440961) (lf 6979731482) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335435) (lf 3391821) (lf 91262820859940) (lf 1335435)) (node (lf 129754989985965) (lf 1135023665269669972) (lf 129754989985965) (lf 129754989985965)) (node (lf 8117504253868195217548) (lf 954863188640956470) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167084) (lf 7748380183268449107976) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1155085) (lf 3383707) (lf 1107976775717503014) (lf 1155085)) (node (lf 135801968320663) (lf 810743600639229976) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704933445) (lf 9298140907827865796680) (lf 5704933445) (lf 5704933445)) (node (lf 139654621749490) (lf 909804095509250060) (lf 139654621749490) (lf 139654621749490))) (node (node (lf 14161207443) (lf 98966986539038) (lf 135254024044626) (lf 14161207443)) (node (lf 8523341855) (lf 954862087518715932) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855819) (lf 141297311350806) (lf 138003407855819) (lf 138003407855819)) (node (lf 2089087) (lf 7748524301755060109326) (lf 2089087) (lf 2089087))) (node (node (lf 17044242358287) (lf 119858848358490) (lf 9224317901636362715206) (lf 17044242358287)) (node (lf 5839052807) (lf 9150422816960100646942) (lf 5839052807) (lf 5839052807)) (node (lf 1777825) (lf 107762944901188) (lf 1777825) (lf 1777825)) (node (lf 3522841) (lf 9076680872263355498518) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9463472261) (lf 3539287) (lf 16778215460) (lf 9463472261)) (node (lf 3288719401) (lf 1135026963804553306) (lf 3288719401) (lf 3288719401)) (node (lf 13893198023) (lf 1144024268595511368) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132188991568) (lf 1125974681821003784) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 112710479126669) (lf 918823943845543952) (lf 8707773021182350671910) (lf 112710479126669)) (node (lf 16711622839) (lf 8043618169236979400728) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653364932) (lf 9372063002007264231514) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445854497302812229816) (lf 1107962482066784268) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 47832447049751) (lf 774711505823563816) (lf 1107993268392067122) (lf 47832447049751)) (node (lf 499761) (lf 9297996768450533867548) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 294945) (lf 6241755165) (lf 6241755165)) (node (lf 1056889) (lf 9224434964440348983310) (lf 1056889) (lf 1056889))) (node (node (lf 270367) (lf 981891933365026870) (lf 9076861049233799479378) (lf 270367)) (node (lf 110514274869385) (lf 981883686088294440) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 115459526295634) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 91262015537178) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133852209159) (lf 3375473) (lf 1107994367903711268) (lf 40133852209159)) (node (lf 11879653521) (lf 6346391609265000529936) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 1144030865665278036) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 7453124193896525578252) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 43433863553039) (lf 819744752580083736) (lf 13288128562) (lf 43433863553039)) (node (lf 137451705696443) (lf 6862900449926877265948) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901719) (lf 88519813693448) (lf 8120901719) (lf 8120901719)) (node (lf 139105067229403) (lf 1098956382188896270) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 101715094462601) (lf 107214464712748) (lf 1126015363751493682) (lf 101715094462601)) (node (lf 2105529) (lf 9150566931048665137180) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 2105394) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 747680004871340054) (lf 3482023) (lf 3482023))) (node (node (lf 2751782919) (lf 927851487487967304) (lf 2751782919) (lf 2751782919)) (node (lf 1486237360156401674) (lf 918833291573428268) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 66528037642281) (lf 8707493781512778776584) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227955) (lf 1125991174495322138) (lf 3227955) (lf 3227955)))) (node (node (node (lf 110512261243017) (lf 3506553) (lf 107763280150566) (lf 110512261243017)) (node (lf 34638307680295) (lf 9371864802941729341456) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728595) (lf 8043699252721969889338) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513076) (lf 91268860657676) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9346855575561) (lf 774708756574732316) (lf 111063962566726) (lf 9346855575561)) (node (lf 12685058221) (lf 6862963500321660567580) (lf 12685058221) (lf 12685058221)) (node (lf 67626206978075) (lf 747686058359308302) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792889672658288700) (lf 135249460641806) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50031738707979) (lf 95668451065902) (lf 7748542345840383574084) (lf 50031738707979)) (node (lf 1459212463857246212) (lf 954862087652933662) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 761945) (lf 15839010924) (lf 761945) (lf 761945)) (node (lf 3440913) (lf 134150485868566) (lf 3440913) (lf 3440913))) (node (node (lf 828759099802173576) (lf 1117004868713644108) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 114912724082885) (lf 927836087010312236) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091627) (lf 9076473698983914684424) (lf 139104396091627) (lf 139104396091627)) (node (lf 3547567) (lf 137447141163034) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 873787397950750852) (lf 3457359) (lf 91266444738596) (lf 873787397950750852)) (node (lf 1433647) (lf 119859854393430) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 900822192135667770) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175161551) (lf 9224119709167897591816) (lf 16175161551) (lf 16175161551))) (node (node (lf 42333143965709) (lf 3506559) (lf 7748515307749944885286) (lf 42333143965709)) (node (lf 1107986675685179542) (lf 918833290231250968) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 102762974726248130400632900) (lf 9298140910026889052236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2039929) (lf 7453367388276404027404) (lf 2039929) (lf 2039929))) (node (node (lf 151734483877892) (lf 878304192522305566) (lf 16509747304) (lf 151734483877892)) (node (lf 17114325179) (lf 1144013271868620828) (lf 17114325179) (lf 17114325179)) (node (lf 1126021967399051466) (lf 91270269943834) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 14093889002893577273406) (lf 7748542316153569624078) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 52231030431771) (lf 138550546030716) (lf 945866979402203210) (lf 52231030431771)) (node (lf 1646665) (lf 8043699237328807100446) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 1107993271278157892) (lf 1925349) (lf 1925349)) (node (lf 3293467) (lf 9002902903167637831702) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1543577607) (lf 3539291) (lf 6979731492) (lf 1543577607)) (node (lf 3288702993) (lf 1117024659922944112) (lf 3288702993) (lf 3288702993)) (node (lf 13893197967) (lf 981896881033134156) (lf 13893197967) (lf 13893197967)) (node (lf 16175177937) (lf 882780300735184904) (lf 16175177937) (lf 16175177937))) (node (node (lf 6346382602072256233604) (lf 107212048089104) (lf 8707809049979369701414) (lf 6346382602072256233604)) (node (lf 12416524441) (lf 9298086838244058185752) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907539) (lf 141303082745889) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827377979483) (lf 82472901722126) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 87421443301523) (lf 837761900606865448) (lf 108858631045170) (lf 87421443301523)) (node (lf 96718788214909369626001440) (lf 8043681221830785957916) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 111061479538724) (lf 16980353243) (lf 16980353243)) (node (lf 2105593) (lf 1107967979624284182) (lf 2105593) (lf 2105593))) (node (node (lf 1319071) (lf 1144014371850010678) (lf 1319071) (lf 1319071)) (node (lf 119310502109321) (lf 9297996775047603634216) (lf 119310502109321) (lf 119310502109321)) (node (lf 860231) (lf 1157562557281550418) (lf 860231) (lf 860231)) (node (lf 3309861) (lf 115454224138266) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926016521) (lf 3506545) (lf 1107996566926999588) (lf 40134926016521)) (node (lf 20535754803) (lf 8043492064049366286352) (lf 20535754803) (lf 20535754803)) (node (lf 7583965201) (lf 1117012566435889242) (lf 7583965201) (lf 7583965201)) (node (lf 136905641320661) (lf 7305586270103599759372) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 81605370723245044522893318) (lf 918823944382414872) (lf 15838576690) (lf 81605370723245044522893318)) (node (lf 16778772667) (lf 711654508803112988) (lf 16778772667) (lf 16778772667)) (node (lf 5973385241) (lf 88520081489932) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034555501134042) (lf 7231871352502177021966) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 972865490711134344) (lf 927836092177694764) (lf 137447141605426) (lf 972865490711134344)) (node (lf 9445588753034933305504) (lf 8043537107742221467678) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 13288128545) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 7748380190965030502422) (lf 3178761) (lf 3178761))) (node (node (lf 100066833784994) (lf 981894680869027912) (lf 100066833784994) (lf 100066833784994)) (node (lf 8634058124478226456770) (lf 981883686356729900) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846266603) (lf 6124958618387998687240) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 13556596762) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900812294652502148) (lf 3244411) (lf 11140923430) (lf 900812294652502148)) (node (lf 65424633258023) (lf 7526974227183351070744) (lf 65424633258023) (lf 65424633258023)) (node (lf 185823505596499) (lf 8043735281518988918842) (lf 185823505596499) (lf 185823505596499)) (node (lf 8523817079) (lf 8707610877302113878028) (lf 8523817079) (lf 8523817079))) (node (node (lf 82208726765350394861289480) (lf 837759151358033948) (lf 134153707094086) (lf 82208726765350394861289480)) (node (lf 16980091053) (lf 774704903586414620) (lf 16980091053) (lf 16980091053)) (node (lf 50033349713947) (lf 1157532865903755278) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245789) (lf 909805195020877838) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1286173) (lf 100067639058486) (lf 945863680867319876) (lf 1286173)) (node (lf 125908377247941) (lf 6863008537417445982238) (lf 125908377247941) (lf 125908377247941)) (node (lf 663585) (lf 16510099574) (lf 663585) (lf 663585)) (node (lf 3178773) (lf 891795194289471510) (lf 3178773) (lf 3178773))) (node (node (lf 828759099802173576) (lf 113260637110350) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 130305886871749) (lf 900818893198131246) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 74770146426888) (lf 130307900154029) (lf 130307900154029)) (node (lf 3260741) (lf 909835981346619418) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90119) (lf 3490121) (lf 111057654333466) (lf 90119)) (node (lf 59927477723173) (lf 1135020366734786638) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323589) (lf 1135006073821823022) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091565) (lf 1107960283042971656) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1812062219) (lf 3391869) (lf 882796790993535014) (lf 1812062219)) (node (lf 93696104730989123407757334) (lf 7822131139562495524888) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1089987672217763986) (lf 9150566947541339553850) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 8523800663) (lf 111060070252556) (lf 8523800663) (lf 8523800663))) (node (node (lf 79724190736521) (lf 89620667351068) (lf 129755928952906) (lf 79724190736521)) (node (lf 4228341791) (lf 6862972507520915324956) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357895706) (lf 1062938032275816462) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664527037) (lf 1125977980355887118) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280076) (lf 112162266964044) (lf 7748542346939895201862) (lf 85837127663781805736280076)) (node (lf 8412670172895966150788) (lf 7379535385880762466334) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2105567) (lf 107762944606258) (lf 2105567) (lf 2105567)) (node (lf 3277079) (lf 1098960780235522070) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3293523) (lf 13288128548) (lf 4630585349)) (node (lf 105015105872015) (lf 138551552344150) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322848423588720590862) (lf 981886985428484154) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 17114685615) (lf 115457848393736) (lf 17114685615) (lf 17114685615))) (node (node (lf 42334217805837) (lf 756694357259911184) (lf 7748524314949199642662) (lf 42334217805837)) (node (lf 8120639543) (lf 1144013271600185368) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319301) (lf 981901273039814740) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955257345633878072) (lf 891789699013197836) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 17044108140551) (lf 954852741804097566) (lf 135256305746036) (lf 17044108140551)) (node (lf 17114325167) (lf 7527109337371195686940) (lf 17114325167) (lf 17114325167)) (node (lf 6241869901) (lf 108862456250394) (lf 6241869901) (lf 6241869901)) (node (lf 17114816703) (lf 945833994053369870) (lf 17114816703) (lf 17114816703))) (node (node (lf 122606218043535) (lf 918834390481076278) (lf 1098989367538286666) (lf 122606218043535)) (node (lf 57729796874309) (lf 9150566932148176764958) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 108862456528966) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 945838392099880982) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764852231) (lf 3473761) (lf 945863679390810148) (lf 4764852231)) (node (lf 11879702701) (lf 5829873768000938803216) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 981897980544761934) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 945830695518486536) (lf 16846332147) (lf 16846332147))) (node (node (lf 7527046286980976582788) (lf 734172511369134104) (lf 1098969576328986662) (lf 7527046286980976582788)) (node (lf 34638576115739) (lf 9298140881439586730008) (lf 34638576115739) (lf 34638576115739)) (node (lf 103367511432038939215151174) (lf 88519813054472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1702429936701104186) (lf 1098956382188814350) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 100065759912082) (lf 92369916182568) (lf 1062960569982206002) (lf 100065759912082)) (node (lf 2105535) (lf 8043708243428550230044) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 17248337958) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 891795194289356822) (lf 3260675) (lf 3260675))) (node (node (lf 1315075283132653572) (lf 102265520832570) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 972891882211819656) (lf 981877083784003624) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8121098345) (lf 1126029660020228204) (lf 8121098345) (lf 8121098345)) (node (lf 3506477) (lf 11140382746) (lf 3506477) (lf 3506477)))) (node (node (node (lf 79791760605869320014209028) (lf 3342709) (lf 1126015363751493668) (lf 79791760605869320014209028)) (node (lf 134153036562613) (lf 954862086713409552) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027432137) (lf 7822257256844736544822) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028021) (lf 909804095509053452) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 113811198828687) (lf 981891931351760920) (lf 111063828348996) (lf 113811198828687)) (node (lf 4094009373) (lf 9371657643955939688476) (lf 4094009373) (lf 4094009373)) (node (lf 16711885013) (lf 882782501436162060) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 107761669537806) (lf 2072701) (lf 2072701))) (node (node (lf 50029859676187) (lf 1116987276527599660) (lf 1126035154961088562) (lf 50029859676187)) (node (lf 1613893) (lf 6862972508620426952734) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 17248632906) (lf 17114587355) (lf 17114587355)) (node (lf 3178765) (lf 10066739222) (lf 3178765) (lf 3178765))) (node (node (lf 22542605918217) (lf 1135017070347386952) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 7822239236948668891180) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 6124994647185017716744) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 16509747226) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 1126029657402867738) (lf 1335429)) (node (lf 130304007577741) (lf 981901277938794580) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 900819993112412214) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 7231871349203642138632) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624254603) (lf 3506557) (lf 91266444836902) (lf 13624254603)) (node (lf 105015642742935) (lf 810742501127585816) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385299) (lf 9298276008120105762874) (lf 5973385299) (lf 5973385299)) (node (lf 136905775538359) (lf 134149814779916) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7674638256168252850316) (lf 1134996726765027356) (lf 14093713490) (lf 7674638256168252850316)) (node (lf 8523341879) (lf 900818891990171676) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066955) (lf 10067386390) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445872513900345000124) (lf 9076680867865308987406) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282853224588) (lf 116561320247380) (lf 945864780378947654) (lf 990895282853224588)) (node (lf 5839069255) (lf 837756397881344030) (lf 5839069255) (lf 5839069255)) (node (lf 2105565) (lf 909834887673495620) (lf 2105565) (lf 2105565)) (node (lf 3424537) (lf 7748515298953851863062) (lf 3424537) (lf 3424537)))) (node (node (node (lf 303109) (lf 3424599) (lf 15838576676) (lf 303109)) (node (lf 855780697969049742) (lf 1080983770423492698) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448519) (lf 109963243077704) (lf 14027448519) (lf 14027448519)) (node (lf 131957100495022) (lf 891787497708077064) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 112711552835723) (lf 837759150552727568) (lf 9076689888258703278118) (lf 112711552835723)) (node (lf 12416639157) (lf 819738700836945944) (lf 12416639157) (lf 12416639157)) (node (lf 990910679573217476) (lf 9150666044325327929434) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905641107641) (lf 7748542315054057996300) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 47832447000599) (lf 981874339568369694) (lf 909834881834975282) (lf 47832447000599)) (node (lf 516145) (lf 8043618171436002656284) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 141301337702426) (lf 8389369941) (lf 8389369941)) (node (lf 2105473) (lf 1062927584633618446) (lf 2105473) (lf 2105473))) (node (node (lf 999903581619609742) (lf 100066497577014) (lf 1062964968028962898) (lf 999903581619609742)) (node (lf 99135754527527676485861384) (lf 900818892795478056) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1597603) (lf 111061479784522) (lf 1597603) (lf 1597603)) (node (lf 3440927) (lf 1107967979624923158) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3244397) (lf 1126007667169984548) (lf 1122313)) (node (lf 11879686313) (lf 7822122127965194256400) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 981901279079645268) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 78074720927756) (lf 16846315731) (lf 16846315731))) (node (node (lf 43431850270727) (lf 774708756306296856) (lf 9076861025044543668262) (lf 43431850270727)) (node (lf 94905178124558541550665754) (lf 6346391615862070296604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 882794046778015752) (lf 1777753) (lf 1777753)) (node (lf 140204713140459) (lf 891790796242845710) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1677910025) (lf 1134999476013858856) (lf 115455700910130) (lf 1677910025)) (node (lf 2105533) (lf 9371900838335818137628) (lf 2105533) (lf 2105533)) (node (lf 1826911) (lf 945847192018108454) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 1098960780235407382) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 1116994973108994106) (lf 30239724216359) (lf 30239724216359)) (node (lf 50032947060747) (lf 819754099771097132) (lf 50032947060747) (lf 50032947060747)) (node (lf 8121032745) (lf 76974940848136) (lf 8121032745) (lf 8121032745)) (node (lf 3506479) (lf 945847186716147738) (lf 3506479) (lf 3506479)))) (node (node (node (lf 92919001391241) (lf 3424633) (lf 1108015258624950308) (lf 92919001391241)) (node (lf 1499191) (lf 7527172381168909221904) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 7822347328837284118582) (lf 14027399313) (lf 14027399313)) (node (lf 139104664461493) (lf 9395535884) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 927837191354318991) (lf 878288799225069596) (lf 134153572876356) (lf 927837191354318991)) (node (lf 12685107373) (lf 8043537106642709839900) (lf 12685107373) (lf 12685107373)) (node (lf 16711884953) (lf 1157554856002420748) (lf 16711884953) (lf 16711884953)) (node (lf 68727732019261) (lf 9530310670) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 32437673615371) (lf 837765199141748782) (lf 9002902928456405270596) (lf 32437673615371)) (node (lf 1459212463857270853) (lf 819754098831573022) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587295) (lf 852001) (lf 17114587295) (lf 17114587295)) (node (lf 3244303) (lf 115458787917846) (lf 3244303) (lf 3244303))) (node (node (lf 89464347826477860678582280) (lf 112161125482572) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100344827939109294114947140) (lf 7822338316140471222316) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 7305586267904576503816) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473729) (lf 129749620244506) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 882796790993436708) (lf 1597579)) (node (lf 129754184654988) (lf 1135023667417153620) (lf 129754184654988) (lf 129754184654988)) (node (lf 8707854109071898132620) (lf 100067638427702) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 747672311913824264) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 15944059559947) (lf 3408255) (lf 1125991174495420454) (lf 15944059559947)) (node (lf 855785096552431766) (lf 819754098428919832) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 7852433491) (lf 9371927884122838220872) (lf 7852433491) (lf 7852433491)) (node (lf 1144050661371822262) (lf 76972793675788) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 14094090387) (lf 107214464598046) (lf 137453047332946) (lf 14094090387)) (node (lf 12819325111) (lf 98966516187164) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 1062938032812687382) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093889002893577470046) (lf 891790798524825614) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 34636696870935) (lf 119859855130714) (lf 1098987168515031110) (lf 34636696870935)) (node (lf 113263121064130) (lf 9297996769550045495326) (lf 113263121064130) (lf 113263121064130)) (node (lf 2105553) (lf 1098986069003108385) (lf 2105553) (lf 2105553)) (node (lf 3195163) (lf 9224254824853300346902) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 107756703334436) (lf 13221568645)) (node (lf 3288719377) (lf 1135026965952036954) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 927853685504589900) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132188794928) (lf 7305793433487435923464) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 95118293049477) (lf 927831143100301328) (lf 9002920926362240368678) (lf 95118293049477)) (node (lf 12416622761) (lf 7822320290746845429784) (lf 12416622761) (lf 12416622761)) (node (lf 1098999269854716100) (lf 9298276037806919712880) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1153058410315055288) (lf 9076861010750892507148) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 47832446984199) (lf 98967322124328) (lf 1126007667169984562) (lf 47832446984199)) (node (lf 499745) (lf 9371783744745506291740) (lf 499745) (lf 499745)) (node (lf 8389369885) (lf 1318948) (lf 8389369885) (lf 8389369885)) (node (lf 1056881) (lf 747680004065935382) (lf 1056881) (lf 1056881))) (node (node (lf 270365) (lf 1080963977066709046) (lf 1108015258624950376) (lf 270365)) (node (lf 114912455614601) (lf 1144013272673927208) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 1062964971585765458) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 294938) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13745036271621) (lf 3408241) (lf 945866977925742628) (lf 13745036271621)) (node (lf 16174686377) (lf 6862900443329807499280) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 119858847760470) (lf 5436448785) (lf 5436448785)) (node (lf 204517216788564) (lf 7748272099076415275020) (lf 204517216788564) (lf 204517216788564))) (node (node (lf 43432789794823) (lf 837759151089598488) (lf 13556596786) (lf 43432789794823)) (node (lf 137451705696443) (lf 7526983236581629083676) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401625) (lf 1098966828892192776) (lf 5973401625) (lf 5973401625)) (node (lf 139105067229371) (lf 1107963581577854990) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 119307280507017) (lf 837764099630121004) (lf 129749620686898) (lf 119307280507017)) (node (lf 1450145) (lf 9298140883638609985564) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 13153894433) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 7231871356900223533078) (lf 3514795) (lf 3514795))) (node (node (lf 3691307015) (lf 954873083104755784) (lf 3691307015) (lf 3691307015)) (node (lf 1486237360290619402) (lf 927840490828185644) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 62129453998121) (lf 9076428662987640897544) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277107) (lf 409626) (lf 3277107) (lf 3277107)))) (node (node (node (lf 756688309946753156) (lf 3539321) (lf 108862791794726) (lf 756688309946753156)) (node (lf 34638307680279) (lf 5829873772398985314328) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033618231379) (lf 9298077849736501100602) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150688575524852891828) (lf 747674507313201164) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 26939175854093) (lf 98966986522652) (lf 115462009143366) (lf 26939175854093)) (node (lf 12685058205) (lf 7379472334386467536924) (lf 12685058205) (lf 12685058205)) (node (lf 52232909905995) (lf 10805690382) (lf 52232909905995) (lf 52232909905995)) (node (lf 114852675792889672121417788) (lf 137448483930126) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10404368998033204142090) (lf 107214061355054) (lf 909834883848290372) (lf 10404368998033204142090)) (node (lf 117111747322053) (lf 98966650404894) (lf 117111747322053) (lf 117111747322053)) (node (lf 761937) (lf 17248911468) (lf 761937) (lf 761937)) (node (lf 3457297) (lf 135249997512726) (lf 3457297) (lf 3457297))) (node (node (lf 101166882300070) (lf 1135019267223158860) (lf 101166882300070) (lf 101166882300070)) (node (lf 130306155323595) (lf 8043735273822407524396) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057873101) (lf 747672307484540936) (lf 132507057873101) (lf 132507057873101)) (node (lf 3178821) (lf 909834881834975258) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1089541) (lf 3162451) (lf 1062940778772611108) (lf 1089541)) (node (lf 1360121175547961358) (lf 131952334995542) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 52232104534031) (lf 918836590645182522) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114734799) (lf 9127215112) (lf 17114734799) (lf 17114734799))) (node (node (lf 42334217707533) (lf 3539327) (lf 882796793409601574) (lf 42334217707533)) (node (lf 1107989974220062870) (lf 954862087250280472) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311307530437) (lf 9371927886321861476428) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440393833) (lf 7748515293456293724172) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1243039678521868292) (lf 900809546275553310) (lf 16778215528) (lf 1243039678521868292)) (node (lf 12819292335) (lf 6863008536317934354460) (lf 12819292335) (lf 12819292335)) (node (lf 1126020867820241098) (lf 1318938) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 14093889002893308837950) (lf 909805197034340366) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 86441664369572614550798358) (lf 139650057658494) (lf 8707809069770579001418) (lf 86441664369572614550798358)) (node (lf 44535120453701) (lf 8043708244528061857822) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 1126007669787672644) (lf 1990885) (lf 1990885)) (node (lf 3326235) (lf 9076689879462610255894) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 135247849472036) (lf 2617319431)) (node (lf 7583703085) (lf 1135039058432458864) (lf 7583703085) (lf 7583703085)) (node (lf 14966972615) (lf 1135019268364009548) (lf 14966972615) (lf 14966972615)) (node (lf 16175177905) (lf 9224254817156718952456) (lf 16175177905) (lf 16175177905))) (node (node (lf 7526974222789667537028) (lf 981891930814890000) (lf 9002956955159259398182) (lf 7526974222789667537028)) (node (lf 16711622825) (lf 9371873814539030609944) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003847) (lf 137449759055994) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979451) (lf 9076473702282449567758) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 100615985504407) (lf 900812295390167080) (lf 1062958370958917682) (lf 100615985504407)) (node (lf 1564861) (lf 7822338307344378200092) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 10805379108) (lf 14832853149) (lf 14832853149)) (node (lf 2105585) (lf 747680004066017302) (lf 2105585) (lf 2105585))) (node (node (lf 1319069) (lf 900822190994817082) (lf 1319069) (lf 1319069)) (node (lf 972891882211819716) (lf 9371783751342576058408) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 860199) (lf 141303082745960) (lf 860199) (lf 860199)) (node (lf 3326245) (lf 6979616794) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40134926082057) (lf 3539313) (lf 1126010965704917028) (lf 40134926082057)) (node (lf 20535787571) (lf 810742500590714896) (lf 20535787571) (lf 20535787571)) (node (lf 14027448525) (lf 1135026964945403994) (lf 14027448525) (lf 14027448525)) (node (lf 139104664576213) (lf 675616916899020812) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 96217938927759) (lf 927831143637172248) (lf 16375513138) (lf 96217938927759)) (node (lf 1548349) (lf 8043492070646436053020) (lf 1548349) (lf 1548349)) (node (lf 8120901705) (lf 88520081571852) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034555501134010) (lf 747675610448707598) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 972878685320454294) (lf 954857689941966892) (lf 1108015258624950322) (lf 972878685320454294)) (node (lf 1614019) (lf 810742501530239006) (lf 1614019) (lf 1614019)) (node (lf 8523604047) (lf 13288874054) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 747680008495218710) (lf 3211529) (lf 3211529))) (node (node (lf 100067236438178) (lf 1080973872671359048) (lf 100067236438178) (lf 100067236438178)) (node (lf 8634004080183119200394) (lf 1080962878159061036) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 78074452492296) (lf 15906726091) (lf 15906726091)) (node (lf 3522871) (lf 14093533210) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 3277179) (lf 129753513033766) (lf 1138699)) (node (lf 65424633258007) (lf 7822122132363240767512) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410819158163) (lf 9298113878533520130106) (lf 120410819158163) (lf 120410819158163)) (node (lf 69827109511255) (lf 9076545758776975998988) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907356971112272592904) (lf 878304192388087836) (lf 135253218738246) (lf 82209907356971112272592904)) (node (lf 16980091037) (lf 8043555121041219354652) (lf 16980091037) (lf 16980091037)) (node (lf 67626072694811) (lf 891801246435426318) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245757) (lf 78072305303566) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1946378253) (lf 107214598996022) (lf 9076743947946906239044) (lf 1946378253)) (node (lf 8412670172896167502018) (lf 7379517371482252951582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106390194915959185433296928) (lf 17248993398) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277077) (lf 909809593067388950) (lf 3277077) (lf 3277077))) (node (node (lf 101166882300040) (lf 113262784593998) (lf 101166882300040) (lf 101166882300040)) (node (lf 112713566560397) (lf 918833291707645998) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091621) (lf 882780298319003656) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293509) (lf 945864778902454298) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 141837671120900) (lf 3539273) (lf 1062960569982205978) (lf 141837671120900)) (node (lf 59926403915789) (lf 1144027565989544014) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 1144013273076580398) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 1125974681820889096) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5033287691) (lf 3416479) (lf 891803990382493734) (lf 5033287691)) (node (lf 101717107859607) (lf 8043492068447412797464) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929206032956583854226) (lf 9298140900131284402234) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69826975031351) (lf 115458116829196) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 114910844559503) (lf 981874339434151964) (lf 134153975529546) (lf 114910844559503)) (node (lf 8523341883) (lf 8043564128240474112028) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439179) (lf 1098966829294845966) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664395965) (lf 7453367389375915655182) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719730829) (lf 112163273736268) (lf 909835983359918150) (lf 121508719730829)) (node (lf 1630279) (lf 7527109338470707314718) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 108862456250418) (lf 1826977) (lf 1826977)) (node (lf 3293463) (lf 1107967979624480790) (lf 3293463) (lf 3293463)))) (node (node (node (lf 106501) (lf 3342675) (lf 13556596772) (lf 106501)) (node (lf 12819226791) (lf 139648916504662) (lf 12819226791) (lf 12819226791)) (node (lf 114912858300615) (lf 1135009372759359546) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114456239) (lf 9127657480) (lf 17114456239) (lf 17114456239))) (node (node (lf 81000834017446539126980612) (lf 774708755769425936) (lf 891803992664358950) (lf 81000834017446539126980612)) (node (lf 3825541145) (lf 7379517368183718068248) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771141) (lf 1135023662652112980) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554777) (lf 8707754992490189996044) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 30238650343447) (lf 954870333990141982) (lf 137455329034356) (lf 30238650343447)) (node (lf 17114325151) (lf 7600896313666168111132) (lf 17114325151) (lf 17114325151)) (node (lf 8389369947) (lf 108860308766746) (lf 8389369947) (lf 8389369947)) (node (lf 17114783967) (lf 8707809036785230168078) (lf 17114783967) (lf 17114783967))) (node (node (lf 855771900802154638) (lf 927841589735833654) (lf 1107996566927245386) (lf 855771900802154638)) (node (lf 57729259970569) (lf 9298140884738121613342) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 1098987171535028294) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 9002956946363166375958) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617434119) (lf 3490145) (lf 107759119400996) (lf 2617434119)) (node (lf 11879702697) (lf 810733704497561616) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 1135020367875637326) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 9076743914961557405704) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 734173610880778264) (lf 1107976775717945382) (lf 1171471)) (node (lf 67624193450035) (lf 9371927857734559154200) (lf 67624193450035) (lf 67624193450035)) (node (lf 103366625961301253300994070) (lf 88519813136392) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1702428837122097210) (lf 747675606019506190) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 100066162573463) (lf 981877088682983464) (lf 1098989367538040882) (lf 100066162573463)) (node (lf 1548473) (lf 954848888681562140) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 882796797234806822) (lf 14832738461) (lf 14832738461)) (node (lf 3293443) (lf 909809593067274262) (lf 3293443) (lf 3293443))) (node (node (lf 160531382312964) (lf 981886984287633466) (lf 160531382312964) (lf 160531382312964)) (node (lf 972891882211803272) (lf 9298140890235679752232) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7584161865) (lf 1108019659557224564) (lf 7584161865) (lf 7584161865)) (node (lf 3522861) (lf 91262820859930) (lf 3522861) (lf 3522861)))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 134148204068900) (lf 92918464454789)) (node (lf 16376070325) (lf 981883684477681680) (lf 16376070325) (lf 16376070325)) (node (lf 16174948557) (lf 8043618185729653817398) (lf 16174948557) (lf 16174948557)) (node (lf 136905641205973) (lf 945832893064888332) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 783713206245908618) (lf 1134996726496591896) (lf 115461874925636) (lf 783713206245908618)) (node (lf 8389107757) (lf 810740302372732956) (lf 8389107757) (lf 8389107757)) (node (lf 14564368537) (lf 891801246301208588) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084845) (lf 108861181181966) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 32437539397643) (lf 1135001675037114412) (lf 7453376426261984362564) (lf 32437539397643)) (node (lf 46734412161093) (lf 7822203200455068467230) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 14093533217) (lf 14967070879) (lf 14967070879)) (node (lf 3293453) (lf 107762206408726) (lf 3293453) (lf 3293453))) (node (node (lf 57727112241189) (lf 1144024267454660680) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 8043618180232095678508) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 82472499068936) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375425) (lf 16778215450) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1126034055449444378) (lf 1597573)) (node (lf 130304812884109) (lf 981901280086278228) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629901) (lf 918834391621926966) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127393965) (lf 7305658325498614562824) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624270987) (lf 3539325) (lf 1062940778772709414) (lf 13624270987)) (node (lf 135802505322663) (lf 7527046284777389129752) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820755) (lf 9372062984415078187066) (lf 6241820755) (lf 6241820755)) (node (lf 140204444672183) (lf 135249326424076) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7674638256168252850312) (lf 1144003926019784732) (lf 129756465823826) (lf 7674638256168252850312)) (node (lf 4228243487) (lf 918833290499686428) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356819) (lf 882794047717539862) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445872513899808129212) (lf 9224254820455253835790) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282853224588) (lf 12080930902) (lf 9002956972751445442630) (lf 990895282853224588)) (node (lf 4899528711) (lf 8043618172535514284062) (lf 4899528711) (lf 4899528711)) (node (lf 1810593) (lf 945863679390810145) (lf 1810593) (lf 1810593)) (node (lf 3473689) (lf 882787997316579350) (lf 3473689) (lf 3473689)))) (node (node (node (lf 565253) (lf 3473751) (lf 16375513124) (lf 565253)) (node (lf 1450033) (lf 1117012565295038554) (lf 1450033) (lf 1450033)) (node (lf 14027448463) (lf 981894682009878600) (lf 14027448463) (lf 14027448463)) (node (lf 139653681889454) (lf 74773770420232) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 112709673787525) (lf 900809545336029200) (lf 9224263840848648126502) (lf 112709673787525)) (node (lf 12416639145) (lf 8043600154838469885976) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269854716114) (lf 9298239996915272777818) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1153058410315284696) (lf 945832894541742092) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 30238650327047) (lf 981891931754414110) (lf 945863679390810162) (lf 30238650327047)) (node (lf 1056831) (lf 8855274910680699322396) (lf 1056831) (lf 1056831)) (node (lf 6241820701) (lf 10805379098) (lf 6241820701) (lf 6241820701)) (node (lf 1056895) (lf 1098956382189453326) (lf 1056895) (lf 1056895))) (node (node (lf 8191210140627843072142) (lf 107214598225974) (lf 1098993765584797778) (lf 8191210140627843072142)) (node (lf 114912455614661) (lf 918833291304992808) (lf 114912455614661) (lf 114912455614661)) (node (lf 1089999767986520226) (lf 1098989370558283850) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3473695) (lf 9076861016248450646038) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13745036271623) (lf 3342701) (lf 945864778902454308) (lf 13745036271623)) (node (lf 11879686289) (lf 8043483056850111528976) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 1117009267901005908) (lf 5436465169) (lf 5436465169)) (node (lf 1126035163149394130) (lf 639588116256112652) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 25840603766799) (lf 98966986489880) (lf 9224434977634488516646) (lf 25840603766799)) (node (lf 11585104751533025091610) (lf 6420178592157042720796) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973401685) (lf 891801246032773128) (lf 5973401685) (lf 5973401685)) (node (lf 140204713140443) (lf 945833992576598030) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 3825410071) (lf 1144006675268616232) (lf 1098993765584617522) (lf 3825410071)) (node (lf 1515697) (lf 981870486714236956) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 409633) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 1107967979624366102) (lf 3416479) (lf 3416479))) (node (node (lf 30239321546759) (lf 1135009371618508858) (lf 30239321546759) (lf 30239321546759)) (node (lf 1486237360290627659) (lf 837768498280611884) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7047028777) (lf 630578717978099720) (lf 7047028777) (lf 7047028777)) (node (lf 3522863) (lf 91266444738586) (lf 3522863) (lf 3522863)))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 1126035154961088548) (lf 110511187435657)) (node (lf 31339772796967) (lf 7822320286348798918672) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948497) (lf 9371900852629469298742) (lf 16174948497) (lf 16174948497)) (node (lf 139104664330421) (lf 1062926485121433612) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 927837191354310794) (lf 756694358065217564) (lf 135253084520516) (lf 927837191354310794)) (node (lf 12685107357) (lf 810742501396021276) (lf 12685107357) (lf 12685107357)) (node (lf 1117012018828214424) (lf 1098966829160628236) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 114852675792889672658419804) (lf 129751902421006) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 50029859659787) (lf 918829992434565166) (lf 9076689904751377694788) (lf 50029859659787)) (node (lf 1459208065542299652) (lf 837768497341087774) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 778333) (lf 1319016) (lf 778333) (lf 778333)) (node (lf 3375377) (lf 10067181590) (lf 3375377) (lf 3375377))) (node (node (lf 97318121824393) (lf 981896879892283468) (lf 97318121824393) (lf 97318121824393)) (node (lf 100344827939109294114947084) (lf 9371864818334892130348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639378441600868428) (lf 7748308125674411048968) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3506497) (lf 134148203626522) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335443) (lf 3490125) (lf 909818389160312868) (lf 1335443)) (node (lf 129754989961356) (lf 1144030866671910996) (lf 129754989961356) (lf 129754989961356)) (node (lf 8707854109071898083468) (lf 1135007173736103990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 8707610875103090622472) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42333143932939) (lf 3441023) (lf 7305793449980110340134) (lf 42333143932939)) (node (lf 1107989974287311014) (lf 837768496938434584) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6241820741) (lf 8043735291414593568844) (lf 6241820741) (lf 6241820741)) (node (lf 136356019716278) (lf 1062926485121548300) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 1946361861) (lf 819744752982736926) (lf 15838576744) (lf 1946361861)) (node (lf 12819325103) (lf 981883685282988060) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867210) (lf 1125988427595989014) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 14093889002893577470014) (lf 8707754993589701623822) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 34636696870927) (lf 131953476264048) (lf 1107994367903989830) (lf 34636696870927)) (node (lf 13423403202) (lf 9371783745845017919518) (lf 13423403202) (lf 13423403202)) (node (lf 1712289) (lf 1098986072023400516) (lf 1712289) (lf 1712289)) (node (lf 3244315) (lf 7748524306153106620438) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 111055640870948) (lf 13221601413)) (node (lf 7583703087) (lf 1144034163059310682) (lf 7583703087) (lf 7583703087)) (node (lf 14966972619) (lf 954875283268862028) (lf 14966972619) (lf 14966972619)) (node (lf 13577380161131920359472) (lf 7453367386077380771848) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 112711552835717) (lf 954870333050617872) (lf 9076707902657212792870) (lf 112711552835717)) (node (lf 12416622745) (lf 9298059816646293913624) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254355) (lf 88520082333708) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153058410180837560) (lf 675618011847245838) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10256632915856673923078) (lf 107214464679976) (lf 909835981346619442) (lf 10256632915856673923078)) (node (lf 466993) (lf 7527172387765978988572) (lf 466993) (lf 466993)) (node (lf 14832853205) (lf 107762944606244) (lf 14832853205) (lf 14832853205)) (node (lf 2105599) (lf 10066542614) (lf 2105599) (lf 2105599))) (node (node (lf 270361) (lf 1116992774085738550) (lf 270361) (lf 270361)) (node (lf 119310502125705) (lf 819747496929968168) (lf 119310502125705) (lf 119310502125705)) (node (lf 134156258156740) (lf 1098993765584617505) (lf 134156258156740) (lf 134156258156740)) (node (lf 3227941) (lf 3355738138) (lf 3227941) (lf 3227941)))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 111057654333476) (lf 22541666230281)) (node (lf 16174686353) (lf 7379409277394614468624) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 138550545711190) (lf 7583965257) (lf 7583965257)) (node (lf 204517485224020) (lf 639588119879991308) (lf 204517485224020) (lf 204517485224020))) (node (node (lf 43433863667727) (lf 878304192119652376) (lf 14093533234) (lf 43433863667727)) (node (lf 137451705696443) (lf 7600770212876601507868) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973385289) (lf 725157614727577612) (lf 5973385289) (lf 5973385289)) (node (lf 140204578791643) (lf 91268994875406) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 119309428007063) (lf 900814494413422636) (lf 134148204068914) (lf 119309428007063)) (node (lf 2105521) (lf 9371927859933582409756) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 13154656324) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 7305658333195195957270) (lf 3547567) (lf 3547567))) (node (node (lf 100617059377319) (lf 954873085252239432) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416455883) (lf 954862088592457772) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500509225) (lf 5534662808028219293704) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309875) (lf 13153894426) (lf 3309875) (lf 3309875)))) (node (node (node (lf 900803498022609028) (lf 3187075) (lf 111061815083046) (lf 900803498022609028)) (node (lf 65425170161715) (lf 810733705034432536) (lf 65425170161715) (lf 65425170161715)) (node (lf 185823237144659) (lf 9371864826031473524794) (lf 185823237144659) (lf 185823237144659)) (node (lf 9298262528114529304756) (lf 7231871351402665394188) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 44531361898509) (lf 107214464581660) (lf 13288407110) (lf 44531361898509)) (node (lf 16980091061) (lf 7527046286976412385308) (lf 16980091061) (lf 16980091061)) (node (lf 67626341195803) (lf 88520215904270) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792886373586534460) (lf 882783596854001678) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10404369013426366930954) (lf 981880387217866798) (lf 8707773037675025088580) (lf 10404369013426366930954)) (node (lf 125907840344261) (lf 981883685417205790) (lf 125907840344261) (lf 125907840344261)) (node (lf 761889) (lf 16375881844) (lf 761889) (lf 761889)) (node (lf 3490065) (lf 137449020801046) (lf 3490065) (lf 3490065))) (node (node (lf 96768366002312) (lf 1135019269370642508) (lf 96768366002312) (lf 96768366002312)) (node (lf 114912724082829) (lf 9298140892434703007788) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639757) (lf 9127018504) (lf 139104127639757) (lf 139104127639757)) (node (lf 3195205) (lf 945863679390810138) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 872488965) (lf 3195219) (lf 1107976775717404708) (lf 872488965)) (node (lf 11142112670088899641358) (lf 131954482479190) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12322848423588720623686) (lf 927843789899939898) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 17114734767) (lf 107761266884616) (lf 17114734767) (lf 17114734767))) (node (node (lf 24740957888517) (lf 734170311808974864) (lf 9002893904764476096550) (lf 24740957888517)) (node (lf 1515577) (lf 98966247751704) (lf 1515577) (lf 1515577)) (node (lf 134704738771155) (lf 9372026965513663807564) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955258445950943320) (lf 9224254819355742208012) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 151738241974276) (lf 900827138461597726) (lf 134156257230956) (lf 151738241974276)) (node (lf 12819292319) (lf 7527091322972686172188) (lf 12819292319) (lf 12819292319)) (node (lf 1126021967331868874) (lf 2105370) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17114816759) (lf 8707773007988211138574) (lf 17114816759) (lf 17114816759))) (node (node (lf 86441664369572614550798350) (lf 139651064430718) (lf 9002956974950468698186) (lf 86441664369572614550798350)) (node (lf 57729259987013) (lf 8043735266125826129950) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876163) (lf 909835987185123398) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 9224263832052555104278) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 137447141163044) (lf 4764803079)) (node (lf 3288670225) (lf 1135043456478969976) (lf 3288670225) (lf 3288670225)) (node (lf 122609439662223) (lf 1144026467618766924) (lf 122609439662223) (lf 122609439662223)) (node (lf 16174948529) (lf 891787499989942280) (lf 16174948529) (lf 16174948529))) (node (node (lf 7527046280383705464964) (lf 1080953530431176720) (lf 9076743931454231822374) (lf 7527046280383705464964)) (node (lf 16711622809) (lf 954846689658306584) (lf 16711622809) (lf 16711622809)) (node (lf 47834326425623) (lf 725156514947497992) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727731871803) (lf 9529671694) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 100615985488019) (lf 918826693899681832) (lf 1107994367903711282) (lf 100615985488019)) (node (lf 1564857) (lf 8043699236229295472668) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 11140382753) (lf 14832804045) (lf 14832804045)) (node (lf 3162371) (lf 10066624534) (lf 3162371) (lf 3162371))) (node (node (lf 1319065) (lf 918836589504331834) (lf 1319065) (lf 1319065)) (node (lf 7969930299079227113608) (lf 918826688732299304) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 974919) (lf 134151224066152) (lf 974919) (lf 974919)) (node (lf 3424553) (lf 129749620129818) (lf 3424553) (lf 3424553)))) (node (node (node (lf 79790579942186610048679940) (lf 3178869) (lf 115455700910116) (lf 79790579942186610048679940)) (node (lf 168229171806259) (lf 7379472327789397770256) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448521) (lf 1144034164200161370) (lf 14027448521) (lf 14027448521)) (node (lf 134706483601589) (lf 9076473701182937939980) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 113810124972175) (lf 954852741401444376) (lf 16509747250) (lf 113810124972175)) (node (lf 4094124077) (lf 8855148809891132719132) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 141296639705100) (lf 5973286937) (lf 5973286937)) (node (lf 9372081034554964132026) (lf 9076545759876487626766) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 972878685320454280) (lf 94568939438124) (lf 1126029657402867762) (lf 972878685320454280)) (node (lf 1630403) (lf 6862963501421172195358) (lf 1630403) (lf 1630403)) (node (lf 6375989279) (lf 13288611910) (lf 6375989279) (lf 6375989279)) (node (lf 3260681) (lf 8707610882799672016918) (lf 3260681) (lf 3260681))) (node (node (lf 1384489) (lf 1080973874818842696) (lf 1384489) (lf 1384489)) (node (lf 8634058123378647646346) (lf 1116991675178090540) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2056427) (lf 7748272096877392019464) (lf 2056427) (lf 2056427)) (node (lf 3391803) (lf 851994) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006739467) (lf 3309947) (lf 134151559610406) (lf 1006739467)) (node (lf 65425170161703) (lf 8043483061248158040088) (lf 65425170161703) (lf 65425170161703)) (node (lf 133605361344659) (lf 9371900854828492554298) (lf 133605361344659) (lf 133605361344659)) (node (lf 69827109511223) (lf 9395650572) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 82209907429036952849072140) (lf 900809546141335580) (lf 137452242026566) (lf 82209907429036952849072140)) (node (lf 1564735) (lf 9297933718055750565916) (lf 1564735) (lf 1564735)) (node (lf 67626072629275) (lf 909815644944941070) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067180253) (lf 1062927584633176078) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 4093878299) (lf 102266662314042) (lf 9224317900536851087428) (lf 4093878299)) (node (lf 7822338331541218279556) (lf 7822239229252087496734) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827037) (lf 16778215457) (lf 1827037) (lf 1827037)) (node (lf 3293461) (lf 945838390623223830) (lf 3293461) (lf 3293461))) (node (node (lf 1417261) (lf 981897979403911246) (lf 1417261) (lf 1417261)) (node (lf 130306960629963) (lf 954862088726675502) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057823949) (lf 891787497707962376) (lf 132507057823949) (lf 132507057823949)) (node (lf 3342661) (lf 108858631045146) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p34719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce438547098e721c220f6c1ed06761fac43787be8fe30cec2be92230fe14a962a384108fcf1f9c19d52a386761fcc3f852a188820e6294fc08b020a02fa94ec10501d11db6042876c8f93224c3e4527d82260a623a2c745000d32ce39c873724f920be40d8859105d21f6428887c97931cec39b8c611966174c5e4529b8e7a1ce46308caf0d7a320a94cc08909fe0f5294bc6c10d7e1d3a63ac73900d631d435d8c7297ef2f9c35e8bf6a3af03440698b688edb064c02080db000e475c3b6465d8cba19ac2d743c3849e04321e0c3c10b220f0a94ac2fd0e1d4a4e23285390b3118de39a8636a52311b4086528f8cde1504386528d8e720ae433286b2831f06f40c7528b85d21bd2944c7ab0f114a1e2d98380a50b16cc1c252838afe160c20a52818bb218ba93fc36708a20fc25f7c57d17de068293ec6490db949a69348370a4f7192c8e6527987fa49de04680bc8ef31de43f98806a4eb216c3bbc8490eed49b6121845b01fd1d3e39b87390e9e318a92ec88d0f4f21243d34dbd8c8616ba644c3b300f52d5e1a6834505a12cd62da85ae95cb32245ab8b3502e22b92644cdbd172e0594644525986be044c32384888f671ce439b858d0b0a146c28b85db0c9a1b723abc7570f65323e1d98078977b318439d8737191e174c5de4dbd82d6058c5d44a618596479a528cdbd14a202945304dbd813602745804ced876601da65dc33b02a21fac3c6c86f0f19328e3f5833a98c31cdc39e874f18c1211e423833a99431e3443787728fbb1d5c3ee4c9f845a18aa3edc8930fb532760da81650aaa1e863d081848f2321243c84c91811e006a63bc73d0e6e08a43154bef8f5620fa3bac57d0f1a21bc42147538ea61dd23d5c8930f552f062ec862a96871cec39b86430d2529ce0e181f4910b0d641b7474f86a60d34130472d86e60d6692e81c6831b1d5c3bc406ba4b249b492c87370e76328439c8ca30e7a327c2c6835906ae0d4c1a68bef0bd236f42e885d319222f040fe804d00e201ac5398ced1686063439e8737193e29cc22d92590e72328c5f785e919760b9c11e872d012602fc64e8103011a1dc463b874f110a1bc2939c27323f149c61b79269a4ba071292cc737187e49a42d89258993b1cdc64e8c3e90af1d4c42b4c9d86a60d349374c778d721cdc39c8ca30b1a16141a6834505ae146c63b86bf193949be328826aa4db0d5c1a6821299db05ec0ff85e901320314676480390b2200a935c119163549a61a9834d04d5499e046801aa4cb0d5c1a981fca4c721ac930c8871109497e3ff874d039149763dd87fd907a1ff23c9c7570f251b7e2ef86dea4b7021c1e852598e7a1ce42ec8610a4af11ec411c007104621443a2475b800e018439f88770eb5495627c8478a4a7173c1b852518e6e15a42cc524f8a7a0632926c31903592bfe92682e305be2bfa926caf305ce2cca925c4d30e660a94184868324930cec35187510fd548de2329236a48f075c11652438afa490c38c52458afa47f4921d21d107d48d617a818a912306f429e92348eb31d6444891fca483091c0eb81faa47f22444498882831706f40c5523d837a0bbc18a835aa47748ac28b51bd869e0cfc8de52398c8a16ba91bc375077d48d62b18598a467138c257522586ba117c2b1922f244a16641eb84e30709485639e9214a4630dd429f84128c831cf4320522f8a6e14e41c2522d8c9248123f4c7e90675489622f92250b3148ae24184852453193428d438386ba0e0a90fd21f0675489e0e181f2835306ec0d4522587621112911c757109521b60eb82948ea31d4443647a18afa1e844438840908f1fa43e0c8870f811d563aa88470af948862c08444902f212440b521f8fce48764498890a4370f5c28b478390f21e0a832c1f303bb070c0ee505da0ca13ec82e521989d21ad290bc8210f2f219c3cb521588d61902909c5db0c2d337e66f8cdd06b5484632485aea41f0bcc1314159837e05620d3c1bb034d48363d3833b0eaa1fba82dc5670a2d354e6a98d5106b535166a08d4506b5207e23d881f0f05415e82d85b920ad482e2d985aea4130f4c903c80b10413a6e1ae83611d351c7639785590e3948162ef85aea4071c7c34c439586be0e52900c71f0bbe18a28ffc72f0aba1c728fec72f0e3947ee44387a0a3f31cd431b833b10ae21643f6487b90ce21ea415c5bd21b12096449882a9033224c40c439986be0e623a4c479104a195c3a488628f0b21443c251d9a3b20f523a1c743000d478e04591e28e8f001c3a48746a3ef19243494795832605e406d87950ed721e43b551f5806a006a40fc879103d202e433880a8feb1fd443b87d08f7b00c40e4474d8e9a1ef28f9c361006e0ff41c251f1a39e20728e2c007238a07223bdc8770ef547be040817d02ed47b632991e584ba479423c51eb907a20928f4c8511045479e23d825f23cb209441e87d6a3c700dc00d51e182fa009c09051df84f6097a8eec7d10f6b21dc3da476590ee1d923eac8510fa9476e1e991d9800e202c8ebc8670e85475601881c4a3a347441b7480f907a203a8e9c3e507a5474640491cf90ee1fd28e6c73b0e6e1a4a8e5c08b020a03aa8e4c1c7238f001c8e2c7b510ee1cfa8e1c02d0112081c1f4817d01514706045801aa37f00b40e451bd838608b28ddc4570482175431b51b986ae0d4c8dbc1d703e9) (ReplayFast.packedGroup 6 0x172c39e873b0b1a161428d8cac98b7171c39e873b0e72316a659c1b505ca02943d04c8d833a1d5c2be4c5b8b9632d25e4c03106e52f065e48dc2968707d403c435386a635c23d9c03124e10d4e9a78d65192a17641a98b5719662f043d98b431b0646e45dd4b4396ae32cc5a1873d0e761ce439b86950b3a192c3098d8317761fac6bc8d6b09f21cec39c873718b631748f68c5e8f672d5c9a787b286a70d5c1a9834d068a354a645c22903e92f262dc8dc8978f00c48e84bbd8b6216ba5ddcbbb177a4a5c5e44bbb8e7a1cec39c8bc7252e1aec6458c8d0ba62eea5e3c73925364d642e98bc70d7a2ee29acc73b0e7232c435e8c84a6af0d341a282d6992b16e46be4c938bb216ba638c7390e6e31c464a86bd19254d5699f8634a6a71cf439b8357068a08b421d8628a69f4d3c9a8cd610b7635c29a7c5dd26954d360e19210a4bf497c1b7534b8e7a1cdc2198628a69302143a35347827e06aa9a2d2610fdd4d0e27c847aa6830f5c28a40f380fe03ca8f6c6bd23d94cfe42b8898a67b1774046840307b92f0639e873717814cee2ee83dca6730acc35a53378a6e146a67dc323035901ce03982bb02bd33e667c8cfb0b314cd618e92a985620a5a689c21b255134466898d1106b54cce3799331a4c21fa2997c3e506e60f4c24584f1090d4cb613681daa657122c989532986320b42993c48b09014c9602093109a5b19041a487109a5734b4695835aa647191433786e0a643124432b531f84f6096a98ec4670c8139de1f483e51ced4c6e1b687f910164a541e8531989ce057296dc4c125b5487e90f871aa62f202c1e950a78b82429a1b6c36d262b0e6c1cb531387ca0dca988c74325ce202c8ee47f58fea0972987c25f018b1f543a240c1818a0024060530d885a4b4a985c03300f54c2617b8710a60f09f412f53058b72417a981c3b3072d4c06326829d802e121214dc29d067e0a6a97fc0bd048a0be410952fd894a0e0a97dc4f1090e122c966d2cd06e5406e2dc901aa5f30dbc8eed1dd07a14bde13d8de8a5eb11ac27183bc8a1314242878598a14f16fc2dc90a6a5e716d41c052f1894a4bbe24292ed80160e12975c64d09114ba68e7836ea5cf4b341b752e5807600843a252e387aa481e9038478a5c3177c59a52df892a11da96ec27d04b54b6e140804702711da63b487fea5b30e641cb8419073647441e852d7806a0ecc1c152d585561fc2969c3af07294aae0f292aaa523008c94852d18f620cea967c81b10814b368e78006a5970a5c1588142a593009c3a352c791261c6a962c10500f14b0e13681df03b54b0634e8654a57f00e43a352bd84fa4aee3a392b98fae096a95bc6450bbe1b8c37087250dfa0d6a95ac6cb0b5d4ace2a482fd031d21ae43592610de54ac6205838481e703cc05352af897a13047a252ad88c20954320487987ca124c43c52ab80460712954c26d03b94a9e1ea929588320e62948c03b0e8d4a3e8f587baa51708a40ec527f872a0e6c1b7522b88820e528eec39b08320e5264ec6450df61b8243bc49310ed323e8ee81c8991300a40e24b3586ba191459a48938eaa226a443c69d092a195243cc02f06e521de017847723e20dca437c3e907a121b612f87d91021219e20c83d490c313ec23d485f8c6a215c42048598a523272428c3632455213601a8c88909300d4647483d8a5649fa41cc73125151fce157886c8d4b1ccc35246a38e661a8a34fc7330d3d06160da81848e331cbc38c471b8e5e1c6a38ac72f0e291c5e397871681f706e407d40fd837203f2350c7330d411bc639886f0820706e408140ff837203fa319c7350c6518e639a863882a306dc0a846f38e621bca37bc7310ded1bbe39886ee8deb1cc437a46358e6a18d23f1c7f30fc51f3e3f987ce8f8f1fcc3e347a98fe61ea2418c8491071201642488308fcb212440247b190921ec23a5c7e50e951f663f287d88f3b1f943ce47818fca1e023b4c7e50ed11d8e3f287628f3720f43cd4787907a1e1a3bfc83d0efd1d9e41e87668ec320f43b0481b90b2206a40ac85910291f2e42c87ca8f8721643e1482d90de20b2414c86f105120064378800906f221c41b4813910e204a3efc8870fbd20d6449883490972144430479990a21e623bec8510ef92116433884c8ebb21e43ae484390ee217a2bec84b0af92106422857c907f210c2be47ef908215f23f6c83f0af90cee3f7833a8e7f1fb419d40078e7e001a3a5c74b000d1d063a08006a3c70d748f1419d836606720cfc1b3033d04060dc8100834306cc0d052878e724a3a90cc73b24314a1639c9294878707041e1527983824a42936c03724f1493e1ae9286a49b0d749425237837249b2917c35d245d48c62719236a44706f4927520f837649328ddc46524611fae15a920e82230704088410f8382043a1c0c35d070104360e0810c831306f40c443dd86c20f720d7c1bb035d06ae0dd81aa86ff0d741bf438586ba0e12242c3630909120e1b1848289030d8c24047bf8e6a46ea1bec35d06f90e5e1af8396890f0d8c243448986c612221edc36107b50f861b083e082bf06fc0af415b837e056a0aec1bf02b907660e181d887bf0d841ef47118e721c4235bc73b0d6d076e0e181da8d6b1cec35a46b38e761aca358c73b0d611abe39d86ae835b06ec0d6472b8e6e1caa387c7390e1d1c3639c870c8e17)) (q (ReplayFast.packedGroup 6 0x4e4e2f083e0a70300cc8e0525f801602f26c2c5bb19d532261038c889a8f06f40df8a8d02322bba69bc2c104b9348e24992969a2312fc13c91e69a1f07040dd80e89a1307040dd843501d133e60f287b294af33e467a8a570b2607040de834b0b2e0d5403e8d1d0102338c9368d571a12084c20185dd017a4e0401983bf14960322684c1c1037606f406083d701d133e60428d1c99c3323c12e4cc38c8218b2575c3a1019129c60dd81bf0226050a52bcd6301123472525cd5d0742332a521c03124bd032600e800b15d6338c01980c9038206ec52b81bf148606f4525835106960d541a1814314e204a46848cc31a1e0d640f58d1099b71584189819e99b30d2c1a182d6999b0ba43794b59887603a2064c0c916b12dc61a8835503f905860df81bb02850326671803315d6002c00e8cd9199a013c0a68d0f019206fc0dd814104da4aec6c240c9801606fc0dd8cd915d6338c0198ccd029a343c0a080570012164c2c3835103820d2c2cb858f02c209845b88bad0192075c0738cf899b30074004800b19c600cc66c80571995336666c8359037a0d441a58261161933660df81bb198e0534684814100ae0d440e0835519b22eb45b881f303ae039c5fd80cf19e133661a8834b04c10d6608c835895d700d401b8cbf19b2077c5754cd9806a00dc65f800b00120d440e081bb06960d540df8b59029a33640a0826114c62dc45d681f303ae039c5fd80cf19ad2bae01b834306aa0d441a58cdf15d607ac6754b5986a20d2c0df826115312bae1a8834b04c22eb20b0c351037606f41a583550686348c01b8cdf03e632fc67081e515d62d640b08cda9a470d440dd81bd06aa351c6668d3703e607945758b5902c2348a10bc77f0ffa1d1c08f805380a60dc210ac2150692085a9c8c24308b618da650c2ab09c205446508100a71f165c2c983bca71b033c18781a0a4830abc920538b85561a829c4c56d035d4e1e27e8478a70b138c1cb538388ee47c68f88370a50f0bdc9435381811e10d41ee537f8df21b729bec5e324214dee2f0937988760f72146c28d03b94dde25f8476a6eb1e043ff537388da043a9b8c3c7072d4dbe193856d03594db629d870ea6d70e7c1b753698dbe1b8c3228710a6cf0c8439553658c5218bc9b1c24b0c814d869a286f2a6bf151c0c74c7188f231c4960535d845207729add13b074244c29acc2f501854d5e17780ba8ec71d8c3ff5353857a07f29a8c14d00c14d3e2b18488a697144c975533b85664ce435b868d17794ade3fc880b24b54ab61fc83b105b54a7e2b5856d0c5d093612682ed05b14a6e24c83709a3705f468d529786e64a4e8f88478a4f71c7c34952718c5618bc95681d8a4d3144c1ef52658632159c0d5525d806249a2921c08b020a00cc8f680bd247b0be40c552258c5203843154dc985661ada6b8c5e91ae1370e089864b0909360e15e86b68f831f041044d798a6a02942f6818524ba1bd26bac13d02b935c611e86349ad70fec99d4d6589da0afc0af4a5f9aca026c0528a5e9acb2bd404e8a4a9ab313ac0a24d4989da0572573c4ed0d6d2a265448bb102322b9a68fc5130c9a0f7c0088486996314e429f8486995f030c05e824f021d036e020876b252a036a035c06b256d14260358508992b01ac949489180d648922ccc06b11210d6e035923c85b701ac2cc42d980d60d6a134c2d9067a0b6a133c269068e099a1abc74d23a901ae03583570b464d2c9a84c7396ae2e9a39ecc511546046458c473782ca2cca1abc06b06c20d5c39e87370bc218ac2d781c326a531c68f5886297834a3c23c4b6380620d661ac837096bf158418992428e730c4c38d458da43a1c6a2c2cb3f1736058c639434da4e22bda1a2cacd16c605ac5af406ba6a20d5c2c6858500d60d146e18516868b1ce439b834d068a0b4436f4bbb8b4e16ac16886dc80d701ac6c1474f820a01da39dc2ab09c21a8c2cac63706a7215c438406b80d649ec64a8d7080d735c41a98d7506ae2f042c686b90b0a14546b2935106a616546b584f926ae2eec94d8c710e76179c03584110766499239dc73d0e761ce43a74c758c6e49d40804bf784f2096a5abcc8702c62d521abcd4906ae35923a7ccb10b8a32ba1abc3571a9216342c2834d068a2d5c68f8d830a360b5c27f929b00d6372463885c71ae101ae39c806b19361af463a435786a635d46a4873d0e7216342c28357069a0d141f2874f1ab216d41098d7916ae360c373851b05ae347c27f8caf0bd62fda5abc7370e72166c2ce8b570db949c60b28b60a3db00cc94f47798ef20eaa8e6c02d038d46e627d84789b9335241a985950b1a0ddc2084dbb901636c604483d49b5300c41b74d7d8ea220fa6b0c7d504b535262ce859b269635848e685bf1af9298627e8a6098c321142f8474f98c2179c3a74d31811e03ba3cac08500821e52656cb8d16f604b45414b978d762e5a64fc08525cd31de04683fd07b9316e10980ba97831cf439b85950b0a2f0462d85df0c52111463b85bb0b7a352262dcbc118b616ec6d44bc198b6327c656927b178132b662d8c9f1b7616342c285151b62172c39e873b0b8e32b427d8d30993f327c3248c949b87193464fc35f0bbe327c6a9c1c30b5d327e39e87370bbe18a439e873706ae0d1422085df193d32d633c87188f43026c3d04c5b8d72171c6308c5b0d76) (ReplayFast.packedGroup 6 0x70453581bb171e0cbc2c993cf09ee0a9c1518bb918ce30949e893db19062b9422d85611b0606fc55981bd165a06ec5c781b10ca219a43328c7b16ae14bc26d9360974b03b42cb83550e6a4f5a27bc0ed27ce4f3c27b81bf156606f459681bb171e0cbc2c9835103621fa4930811918f62e9435b53e783762e3c0de831306162b949ed8c66a79f06f40768b2d03762e3c1a5858f05d230949f38b56a4df046463d4c818eee4f4a5d2c6510cc62d5c29a86f289ef0704535824327a2320a076c1bb150e13dc0b180ed16ab13545d04773837606f4180830717024f6c57240ed837613dc0b181c114b60b84543832f06a206c40de834b16aa2d6c02b823f054e320457280ed17461cd422d8cb906022e049ed8ba50ba64f3c081877316ee1d4493786a4a79f06ec0de834b06aa024c04c8219068932e6153823f00ae0cec3bb8cac81db07040dd8a5b0362187430f8b9d01da2da422791d7060632e49e74c81950e0a9c0e081bb02c6296c11f805705c206c4397830725460cec0be889d0eee040c2b8871a96ab06ec27b81630382296c543832f036206f41a5858f19022d5419582a305562e045d28b7727a22e8c22d93db15ca4f9433c8ba10ab21c6444d875527aa4f9e3328710a7cb164c1a886b4a7c7215c9c853db8b260d4434786b496ab13dc0b181bb16aa0c0c1808b6917022e7e0eb835106aa07d25aac4f702c607040dd8a5b173e090c5aa4b9f89ee058c0dd8b77150e06c464082e127a22e8c951888f0696163c9ed87110cde04645cf53db89ee058c19781bb037a0d2c1aa93d5174e20e42f4821306894f4e02c8459195b05f40814c8183761cd45aad3d1174519b63328b1689ef163c1a581bd09ee2d5438787110c8a24244838c810d9a2c5c33685ae990f024c0814c81837a13dc5aa858f06961c3c38886450bbe1b8a5a9c67b0e3113de0dd81bd15ba0c1454382e309ee2d4c15581bd0382293c0d8859706aa19045a8824308b647e40de83550b2e19042e28b5089ef0b8c0dd81bd15ba0c14197859306a213dc57286b50d6e19e43288717112a4984379852d162e1bb63348b4889ef1b942c9858706a20d0c27b872b0d66177c32286e089ef06ec0de8add150e0cbc0df868f1642051c093871f1a2d0cbe2c381bb037a0d0c0df86b927a61cac197868f028e13dc3768a871902058c5a78b210266342a640c1bb037e051c5c08ba1025a342a376c1bb037e163c1a586b90e1e07040d881bd0b2e0d545c78a6b190e2cb45598c8118ce1cc429a82e909aa156c151830b0c82320c121845b0fe113de35c858706861cac33c858f06961c3c0dd81b1037e13cc27e84f70dd629e439b87310dda05945418cad171a135468ac83f106720b426446ed8e6206ec0df8147038206c40de8ad314922c74595812705460c2c26a84c91a2a20cc41286ed0f261f9c3f680f902a11bae0dd81bd0dd50cbe9e9858f06961ae438781bb037a4f6c19786eb82e205ac35f8ae2865f1ae42c383430e5619e40e081bd16620cbc3758a8302ca292422d844f165e187459346eb94f21384155858f06961ae438787370e6213dc27981c1036206f42cb83550eaa21cc32086a10dd61fc49ee81651492090c59753dd838206ec52a824317210cbe2c7834b0d721c3c39b8a790b0e0d0c395867927ba0cba598c1bb037a2e4c0b28b308e6f06ec0de8736a7bb07040de8a8302ca0c3c5248b0508b6187c5974a83838206ec52a845b089e2e4430e8b8894f306ec0de81bf14f20594541432f865a0cac19784f709e606ec0d881bd0b2e0d54270875510e6216c32086a10dce18d45c88165165d4f6e35c858706864f4c39586790b1e0d2c38781c1037606c42cb8355037e19049ef93dd171e29ac6438ab3190a320c39882e905561384121845b27b60634951819727c305f491b53dd838206ec0d882c305922a1c0b18ba5174e296c9ee8ba2a7bf07040d881bd037e2cb45aa8b53149e29fc5a882c305924f7639882ab09c2090c22d92a327b721d442e86a10dce18d29eccb5302c62e929eac1630a6a2e9a543c1bb037a06fc543816314fd35f639982ab09c235f435153d38b1e0d2c35c870f038206ec0de859706aa2b949e593c914d64f4c12193d6a7a706f4596858f06961ae43878c870a6a0ba40dd8b8f0ac20c4c39781b10b2e0d549e992a3113a47f433c93d527af190464153d5836206fc55981c114d6164c1a8845b0fe2138435a8c84a7a706ec5c78561062606fc55981c114d61cbc2c9835103620aac6428c2527a2320c22d86b5276e19e463d91fd1902133c44953d18b2e0d5432053cf82024f363a9873ea5a3049c15192d103414f2e0dd81bd0d821af463953c9837606f435d87378e6e2e529e3c34b06aa084a62dc355069606f40e08c5aa78b14e464e53c38a7a062a825c4950926412a6ddcdbb10414dc69d79370a7830adc9dfc4e702bd4ef6014803107e14eee26885570af94ee6086930b021d4ede15c86690d6d4ed6042874a8953129c25482daa7670fec1ef53b185264d729d7c39708be0e629d6c2f304c12ef63218bbca7570bec1228210a75319242ed86e2a74f0f7c22e83e0a74b176c32286f90dc10dfe01a837ea7471d143be87d502424e860b5825ca73f124c9cec3710ff64e6e8f49394a73315b439552b1806e4ac29cbc671057219da9cac49308f1))) (q (q (ReplayFast.packedGroup 6 0x58c54380ed0bca06f40cd82a305562e046338b7727b62b941058c7327aa4f2c41c8883243a0d642ac8ba086b31c6433c93e4841703b42c9834b0b1e4a3433293a90e19066e0e081bb1a3a060c0b18a5b05c22a1c0d8873f25461fa419d87c3102a215c4478c81033632e45358b571a3a060c0b181bb0382296c17080ed0bca15bc31a8b51041631cc37a832f0c3a187c8eb8b9c841707040dd8d1d0306058c52d82e1150e03b42f281bd0c0a180c1a28b9b0132082c1f893bd06b129ae0d8818305c21fa40cd873f10ae1d4c0e081bb1a3a058c52d80ed0bca06f407f809901360d142c28607164e2d420cdc1c1037634740c1816314b60b8407685e5037a115422d858516a2181c1a280990f81060e68e80ed06a207040dd81b1037a0d0c0df89c9138e2e3c5598a6b276e49bc9eb8c670e6613849e885b1274a4d8457283130ac2066c64185d9030631e43108c09177a08d4067873f25a21f2c5bd821f03960a5a0c1c1b11a3a06ec5c781c114d606fc55993d718ce1ccc270926f276e06f407693d10b62271c4e493a526c22b94189819b190615849e785e5089e03440c1823b17ce181463985350eaa4f8644686f683071cfc3f88753030603fa9ecc5350ded4f5e2c983510d6e03b42d889c713924ad2937c1bf15660aac6338c2527ae19a493753d7837e2acc1558c6705462dec2c98dc8a79f309432893cea7a330949e7c351069609929dbc17f1a394e4e37b845526894da60de81c1149e2cb468e80ed0476090c57e860516a14d862c3834324921caa377c5270ddd4b5630193c8974734745d180ed274a19442f281bb037a23ec47e8dc515ca4b543328b0aa5ab06ec0de8ad30626155439b93c90a4e4b543774ba381da4e943288d1d0bca06ec0de816b02e223ac4768dc515ca1b042a9830717462b8c17186f125ab16344414ba3837606f43328ad08cdb06ec0de8d1d01da4e9448489071b8a2b9433693ca96a306ec0de8b5102c62e8a95ad3e52493190c6494dc58b0e0d0c3958d2f8bb22ef2633cd1d18ce3212639cd1d037606f46394d178b260d441a5858f023209942578c209a1f47843bd8006995b058c58b4c67837606f49ec4b7b9a3a06ec0de8c6716f6059458e4ba984f626825cfc08d07bd2e5e38f86e28c13176c30492b4972b189c36f4b338c961222595c43b27252c9e121863490bf090c22d885e95b7138496a4acb8bba023420183de81db03b468e47eb877e0322366ccc5074e34ba2e2c2ab09c24922197c32f0d7e1af45d4432f972e2e3a0cac08b1a1d03b62c98351038206ec0d881bd0696163c0df832f01da06540b8816b14ea29149e88adf0e6a116c59585c515ca2c9c183870f0e362b8c44a921d0a4e0b8c93087ed0de6138432886b715c1171659581bd01da06540b881c1037605ac52293d115be116c39a88ed11d606c41a5858f15b617149c8885b0eaa149c2918ae315b21c3c38886cd0cb91716076819502e205ac56d8b2b037a07040dd8a4527a22b7c22d8735065e164c1a881b10696163c2e2871f0e1e3714571852705c617a43f7834524c21bcc32886b715c2174c56587eb15a117160de81bb0b260d4435a85c515c12b6e0de81bb037e29d426a8ada96570654076817102d606ec0de854f15b506560e081bb0b2e0d540ca8a55172a165c1aa86410376065459980ed14f22cac59884e1037a2b4c29481b1173e1d5442d8b9127ba171431b4ba5831a32b25cfc0ed037606545c64b2b966606ec0ca80ed173e2e945958b8d8a9e2e32599c1bb032a165c1aa873516652e960dd819501da29e42c984db17164edc5b74b9f8376070452a859706aa2e5622d8b32965703b40dd81bd032a2b4c29481b10eaa22345954b338c822e42595c0ed037606f40ca8ad30a5229e4197859306a22cac32886b6965706ec0de8ad30696163c6668b950e22198c27bc1191715065e43986a4832b07040de80ed02ca29249e88b2f08b606ec0cb8ae50e5e06542aa8a79065e164c1a881b10696163c38d889b164e1c3c39b85270eaa138459884f70d6d2c9e1a5858f0bbe4da227bc89b036206f4293875509b62c2c3348b28832f06f407681650b2e0d540cb8641165d065e0ca81bd01da059453c832f0b260d440dd81bf032e13dc59893db163a051c0938d170e3e1ad227bc1c1037a05945248b05019e116c12187350aaa29e40d884e109ee1d543e6885b043e16f431b44f7837a0d2c2c78527166613dc3874197832a065c07644f78d9a13da0cbc1c1037a0594524845b0e6a155453c81b10c4a189c59380d109ee065c59893db163a2cac09384d517dd065e270819689ef06f447e88fb0696163c293852316662ca432e8710832f07040de8a4908b6090c39a85930362165c3aa87ed0afa216c40c818d0c6e109408085d1070e01341e28b22832b07040de80ed02ca292453c81bb065a0c4c0cb8195061e0c2c5728b05163a187c9ed8b2f1662116c6508057173e2ba2076c0ed0b2e0d5427b93d68e73158439c486b90d61a9227bc1bf01da2acc27b8c8509c20aac5d281bd165a070453581bb171e06c41a583550486116c9b0819b05ca084c5f35361837e2acc0e08a6b03762e3c0cb8195061e0c2c6508c0918ce013402b92411771066e0cd845b04862d5e0c087f08337090c0cd819906761ddc9f044f7974a03b40df8ab3037a) (ReplayFast.packedGroup 6 0x1ccc07685e50362082c572832b065e115422d844f170e2e445c486070c0618841a2873716ca0b9437a831126610cbe68e8183037606f4572832b0aa62b4c294819b14f2138439980ed0bca06c41a5858f0eaa223441c87370e1a176c371864d1a2d0cae1a5858f0d721c349e442c980b21164161cba50af9082e0c181bb037a2b4c294819b1a3a29e4270873301da082c0dd81bd15a6070452a85930362165c1618b910c3a2a0c30f8b890fda15f45b28819031a2e94069842527a601341c383c517090b0e2f281b110bd082e0dd8b8d0305066e0c18d1d0b260d440dd819b02ca05ac5c986b7033634740c1816b02ca06ec5c980ed0b6206ec48d89192569066e0c18d1d0b260d440cd8ba30d6d066e0dd81bd166205c457041839a3a03b42c98351038206f40c18909120e2cb4527820b0476090c57e8b510c02066c63386b724921ad20cdc183041606f40e08a4f058608fc5768235160e0cdc0dd8add037e29fc1a184e10336054409181270fe62c820cdc18304164da463981bd0382293c11d8afd01da3474596824316a2181c59f853108aa0ccc19c81bb15ba17940d8878b0f1a498441f86f50abe066c5a24199832606643ba8150858706f40e08a4f047e1082105c1bb037a060c56e81bf14fe07045278d1d06a20d5419582c90326033c0688b07168a189c1978331162e082c63384e1058610740a842c3837a060c16481bb15ba070452780cf160e03445a28627165a347457282c303320c142c68788865f06ec0de8d1d03060cac1648add0382293c0678b0701a22d143138ae50e5e0b0c0cc8193165a0c140df8a7f0b260d440d885790b0a319c19787e7194648743c6871902a219e426d86b30cc62d222c2c4e1055632ea2bcc1bd0306070452781bf0af229fa20ec04d00ae07f457642c3837a060c0dd8add1a3a0cac5968305037e29fc483890901da06c41a5858f05850b2619581bd03062cb468e81bb15ba0c140df8a7f120e242407681b10696163c16482c38d720b0c38686510b624d84572872f0cda319c27082ab19461d4420e42c9837e06f40c18a7f0382293c164857980ae1086576804d16e110769c585b90d490b2619581bd0306164c20e82c918ce4a3458b42c9837a07040c18a4f059206ec56e81bf14fe0d441a18ca10246049c14c8b20883b06f40e08183149e0b24080877703762b740df8a7f0842319c20e8ca088430cac0de8183165a06ec56e8305120e242407681b1065e108419d82df15fa2c5c2fc860b04161a2c2d74421837a060c59689071212347407681bb0e6a1cbc65e8b5115ca176c36583598bfa16ba197c1bf037a060c53f82a316422c5c9ed820a86570b240de8183165a34740dd8add02da0c140e08a4f18e60cac2b785310a5a16145a4832f06b22b9436f84210de204043b78579243a32d2378c1bf037a29fc0e08a4f00b201540278b3b25ce1bb61ba8d9c8af30cac19781bd03062cb463982e30e6206ec56e8305037e29fc07685e50b260d440d887710eee498419d86f1055619443598c668843060c0de81bb15ba070452780d1168a033c5838d1d06b22b94195832f05922cb407685e50c421ce49aa8b5086b306f40dd818315ba07045278359168a10840678627160d10860c181bd18e60cac0dd856f165a0b8c3988add060a06fc53f81b125a22c849ed8c6705560cec3d881a1083b04a45a74359837a060c639832b0a5a2d240dd8d1d0a6216142b78b2d05c61cc41648add060a06fc53f81c1149e06c406892d116424f6c63382ab0e7e1d4c40d810101fe013402c8093167646ec91883c9070e1082197cc73037606f40c18b2d120e242468e80ed0b0e0d0c35c86bd0dd22b9439585d9177a35da195c1bd03062cb463982e30e620b240dd8add060a06fc53f81c1149e34740d8832b0d7a2b940cd8b4501a2157c9688adb16424f6c633419b8d72161c1a181bb037a34746398183165a1af4572872b0cf2241c48480ed0b260d440cd8623177a1adc9ef432b837a060c59682e30e620b240dd8add060a06fc53f8d1d01da17942c9835103621bd4441888d111e487495182a305562c846338b1727b62b942b087190eaa19e426d86ed0d650b260de8183165a06ec56e8305037e29fc0e08a4f120e242468e80ed0bca164c0d885790aea115422d844f0b0a2d445a286070bea180c6398aff03361bd444792a305460aac590933b18cd066e68e81bb037a1af430e8ae48307347407685e5038206ec0c18a8702c6296c197835903360cac16483030ee6319c270841d18e64f5441c88891116223c3c687530f862e940a8817d022e113c3b680fa8f8734740c181630376070452d8a87065e0d640cd830316d20c043e18b80883b34740c18a8702c60cbc1ac819b0ee6319c27081bb037a0c1c572830316d20c045c081c114b60b8407685e50362187c5a8845b0f8a0d143078b9b013614cc535885b0eee205c3aa80ff07de10743138b9c94d707040dd8a5b0fd3116c59347c588b6026410487c50eee040c3e1c04d00ae49045ad4359838206ec68e818302c6296c07681bd0e6a1cc45a88ba70c0618145cd80c1013632da197c1c1037634740c1816314b608d41218b6916a2187c0e081bb1a3a060c0b18a5b04862d4407681bd04760d143028c730dbe0cbc6c0419b837634740c18163150e2d540dd8d1d0306)) (q (ReplayFast.packedGroup 6 0x296e16584fd23c9295620185b6949f12647944a49849608b247ec5810a31222e278888a91db10cc1cc488b87c60f7a42fc121237e05ec42ec1ff0185208e4118478907306dc56d4585836e16122e2c1b70b891f0617087c08fe706cc5af47db8a6632ca07cc2a101f1082e0dc820a8f8f06dc6be47c588964eea1d7c3af255901ae027806a868b090c1a240f3803e03ca3e1c2e71af11d3e019874e8eeb16d497843298cca0ca23b9c2bd0505015627080548e6f14d466641f98bba4eca0fbc1f9069e07da378c4e127151bb608984888dd70ac46ba46df8bc649a236ac5e31a3d19ee32492028cdb192493d465f8a6a20e231ac08f1a11182e19393988c130c9c9c445f989d2360a2fac2bf15cd163615f8d4880e713ac03945798a924a1228fc025074e0dc228ec2bb02b913de231810c89e70d7c6a944218b763b4220ec341069e0a521a2c45b01fe49d459343338a3e15fc28e432f85260772196c347069246da195c4dd0ba21a8a194c2f705721c342c486b6859314ec38642c3848a08b2141c4e50d6d06c617886d50e19066e11b86368333091c18e924683070d3c1a4826081f30c4426a812d0d0e0734076c151050a1f6c3c4405585561a8a027c1bb037a03b42f28d1d0306013c0b5817101f22b940cd80550ade15c42a88ad703322b8c17186f51116215c0de81c10376291430e8b2715bd06660dd81bd1a3a03e45728183009e05c40b580ed11d6070452288ed0332176c36586090b5e2b5430583450182027467141998696163c0cc419b837606f40b5817111d623b41a5858f0d721bac0cccdc50e1901560dd81bd1a3a03e4572819b0306013c0b581bf02e229d427081c1148a1ccc07685e5036206641948303159e0b0c02a8ae30dea22343aa845b0c3e2b7a02ac0ed03361ccc68e8183009e05ac0b881bb037e06f453a84e103320ca407c8ae505860b243e3832d038229142f281b100aa210442b832b15aa0cbc1418344865f0274104432b80aa17940dd81bd06550b0e0dd81bd11d623b41a5858f0a4e14942918ae315aa2b642fb86090cba1c320ccc1bb037a34740cd8183009e05ac0df817114ea13840e08a450e6603b42f2819910ba0b0c1a282df04760b242ba85270a4a2b8c56a832b8c0618d456f42c9911e17940dd81b1037a15f437a805515c50b0e0de81c1037629140d882c30afa115422d8ad50c0e2b7a161c1bb037a0b0a0ccc19b1a3a060c027816b037606fc0de817114ea0aac0e08a450e6603b40d8820b068a0664161c5270a4a2b8c3078ad4833334740de81bb0306013c0b881b103361ccc0b581c1148a06fc53a82ab04160d1427080ed0bca066457182838c0a217c56f420b85be08ec9514199833634740c1804f02d606ec0df81bd02e229d415584e10382291439980ed0bca06c417186f525462234121823b0eaa2b7c1a284550c0e2b5207cc19b1a3a060c027816b037606fc0de817114ea0aac27081c1148a1ccc07685e503621b042a9830701f22b8c29382e30dea223444787552546115422d823b15aa2b7c303834481f3013c18381830aa61b040cd8d1d02d606ec0df81bd02e229d415581c1148a1ccc07681b101f2149456a86030c1e2b7c1a2824305be487a07cc0ed1a3a060c027816b02e2015418385530d82066c0dd81bf037a29d4270873303621fb490e8b5280ab06f40e081bb148a115422d8ad50c062b7a027c19b0e66060c68e80ed0bca07040dd81b1037a29e4270820b0ca216c49d2804f02ca14a452a891912364d84572855300aa016422c82c901f21d54199823b111a1bdc1a286050e6d01560c181bb037a3474076820b0b624e9402781651232246c9b08ae50aa6070452a85290ca2066c53c84e10e6606c402a84550eaa21cc1414055830634740278165037606f4076820b0b624e9448c891b26c22b942a98529033629e42708733170e015407c85f516de04642d7865f171503e60dd81c114aa06c45c893dd08b60b0a02ac1bb170e2e142c98597009a0f1c1ba84f6809f03b410593a51a3a060c53c81c1037606f45248ad302de066402c8055009e2c8c07c85250a4613cc59292e70dda2ca207cc1831a3a06ec0de8ad30382292453c80ed041616c49d288fb11fa4d8457283130aaa19440cd82ab09c21ccc0d880f9065621cc43a87552546115422d8b25165e181c3018afe86571384141c67b271503e60de81c1149234740c18a790332015c57481bb15a603b410585b1274a23ec47e936115ca0c4c2aa819b09c21ccc0d8823501f22c143f687db050506660dd81bd1a3a03b410585b1274a23ec47e936115ca060c569855503822924328819b14f20aac27087330bca06c4197841d165e0664199823b15e6181c3028b2527261cda0ccc1bd036229e40e08a4903762b4c2aa841d165e0c4c0cc845506564b54592441d8486116c0cc432f9a3a03b410593a5030613cc6c04283837a060c68e8165038229240b7819b14f20aac1a88355009a015402781fb24821d1c0e58b7b0fae049c12e82828417060c68e820b02ca06f41a8834b04d62c2a0ccc1990afa0634080432b838206f452485e5036215d422a8b250c0e180c57f87372546223c37a420b8376070452a8d1d01da06f410593dd047608d41a28b650c0e2e1c22a861f065d082e0c181bb037a2b4c29481c114aa066c68e8a790556) (q (ReplayFast.packedGroup 6 0x447da8085149e12643eb92cd04ba0f8c16586df206543169208031008a491c0428a4f0e8a1eec3be90c4a48f170c7e2524180622d3c3fe8a4f09320dc41cf8fde96a7479c574802f205e044c5748b531fc63dcc920907e96a72ba45a98fe2a3cf0e34923838d23cd491e0189249169e491a924ca4f1fb9491e2dd85c3217140d60169034a48309e452792b8a18b12649668f2f87c6217a5a9ca4f23ad2ba62dd8387218a2d4c86c85b10b362ba421d8f2f0e260e342cd801107c213c48868513223a3f7c16588818d9222043ec825ca18b43146e251e78b76417a862c5bb21d216ec01890d90b76170c7ef8a4f1b3b475c83d4a4f808a4d221c6c5bb0b860e1c2cd838d0b6a0ff45278045218a367481550c5a0ce4314805802d2692455c8eb9066a3bb16ec87451d7805a2d3a1c6c5bb071a43a228fc10501750e361c3851f0b360e345cf802f09e2475c9ca8827008a1d2c0428fb4a3af166c1c683870a3e2e7c01884f1273e0e7c2498031008a2c943a580851fbd3cc62dd8fde871b0f8c798838d10ed3cc61f183870a3e011479885bb207600c497380851fd53cc61f185c30b763cc46d487ff0fb21cb412d81df265a41ea798c5bb070e147c022802f09262c949da8fbc9e5f166c9b2451f96a6147c6e24e03873e380a78cc1d903ba0abc0fe4d49a07607a48094a4f9e322d4a3fcc07700ea0e6c0ef87b28b93293c3d98da90b921fe2657c12f23cd293e2e785c723aa293c2f840b9801600441ee80b908c6043c65783491a913c8614981da8173002c00880bf017a0be405c4a558022166c5a98a5526f13c66008859b26f11cb601884930e59319e63b83fd173e158c0058c669dfb002c62dc01118b53be63ec888098cf141c23e8c6705b60eee1dd837e9de71d2c9d1882708f121e627d808907ca358443c4edfa51e473276ac02107424a6a769c74d239935f602484bf160d14766be857f0b061604921851d06ee0ef228ec10500161472766c5bb22193906248882389f602244114d7989f6022424a88229917002c00881051916039c2b581ab067a0d041098d08991704140058d7908ba10442c483bd191537162dd902a99171d3c03c82bb048e322a28ec74f0a3a01e26bcc1050016004497f91ec9a2f00b424c811f26ea2f22630cd1700e91d8e00887628ff331843fc4763820a35f42b380e88a3f10ec28f406180c2390228fc0311af10186249803103d600ec0a683a70a3e1d8c0304d7d802235f252ac3fd14a9367624a802d173e13c423c881d0ef61ed442fc00b0022217a6bec105239603a419181aa9af3124c008859b1aeb0f841ee84f107c64a5a6b0d3170ff1347e12782128173062c05c8d1e9a93062c0598d1f8a7a2e7a68bc15902ba13ac03c4d09817602fc2a3818a999b103c16d4cbd8ac64cda65dc0891d7d32e63fe880f23ba36a265bc7fd15ad2bb62e08aec996b079c0f28de099670f949884c8384a2095c05f4ba785e6084a5b1c3a703d62d8a5d1c1bd038202ea3b0c7610f752d560248746965b0bac1314ae780622d52527c8450f6d10865738421165a2e8c6418a4f11da00c4245859d174e2d3c40784991e4212042788cada52a36c2596c49916590f461d092e6871720441c583d09947089c0ee4c8389323b12640c2f105a131e618a82d894eb0fdc53a4c7388620e62633c08d07ee0f742318c25817a48f405f4ba789323c025d1c4991da5293e2498a4e96ef0c545d14b6f8b3a2e9a568cb6f184a2b440b58b76984b05c46564b6f961630940b28b6e97cf0edc1cb4ba7a70a12125d2cc1f0712306a5d1c31703b92e862cd822703ba0c843174b9d8afe160425a4b9b8b16164425a4b918e3e1b6a5c6c1f103b52e2e191862e96db30545b6812915292e262b381a8970f1a6499d869297032e045ba8127153d2e16158815c970304cc0968a8096f702f417c80be95c33bf42dc8f0288432b9c2108ae116e33bb45b4c5b91de52d6e76885b91da92b861cb839b16b600c41b88b630ffe1fec0ef87d91096076c136825b1e022b8477e4b5b8b3a3b4c765802f15ae1ffc3fd87d910962a0e12d8a830ca92cc6124810e88432cb4573842116d200c4598825b04da076c0ef81c716c61ee442586550b963bb2598c0310fae1f443bf87fd0f6a2cc408f8371038e3c540a5839b03be4c2c5ad4b699df216ec77e4b65838e2d7e6b087b8841f14ec384420d841e083416c4b5b8b760e846f04b458e9a1f645a24b5789f60e5c23c839b23e12cbe018931307ca1ffc39687d9165d2d563da91cf1086071c1b885d70ca92d4e59d8ee68d2b1c7c34a4b5189f60f4a5a7c7bb0fae2d1659781c6967716ec7764b3180621ed48e7925323992cbe0ef932d04b52cb678c85bb1e5d07b618081ec884310847664b27852619ea592c02f104e1ffc23b838d06e12c8e1da8394964314dc29f83de960f2bfc413886095ff02243a54afd89f636c2579caf30b8216e476e4af39dbe2bb62de8f3095d3023421483f707b92b9e56f8ed695cb14dc16d4ae38ffe2b5a570c5cd0ca92b7e2de8eec95bb16f478e4adb8f6a1f4412e4ad989f602248ed4ad7a62a0dc2569c3cd08f112ce0e8825a896312cc2c484b0959f16f477e4ab3818a0972543c1e7073e2d8a541c26d0d361a5a53fc25f0d9209b4389869894f312fc5304a7588020b6a535c519009d) (ReplayFast.packedGroup 6 0x3b5c83d843520ee02241f28497197238243dd91cd0392077c0ff82071ce64d240828d0900ea0d1c0ae4203a5423bf447682031dd13bf6476910301120f9465c91d69d8b07ac8e64ba1806201040428193000e1d043da8ba1239a077c06d940920f92e8604280310082001c3da87410326504c8e681df01b62cbe476907681b7036c0ec451d84e201145978ba11d8202241e4803106ca048c02285e521ee3b9c24b8e210a3a3a0c761c20723861d9c0e44ba184e22cbc0448031008a01043a38ba123ae3b0a5d0c27127da2cbc044803100824ed43ff88110b3a0f9498983d3091613c42404b2f808a3b042f28b2f0246011477390f320ea166c0088229087649c41f08ba101de15940d54ec3a15616c48544ec1a7d243e2597c031008a41d404280410f6f1d1c8eb443f887e0e622f7d2a11dd5172602290f484e309c42e48efd008a17bc13c87b707ca504c2de8ec104b61f5c3fe8da9108b0e6c91547b78b7a01142f788ed200917be2de8ffe8b9316f47f54497a52207ac3dd91cc84eb443c2d8911084e33f14a08935504e209d476292a11d8509d6a0893551fbe080c7ea42718062010404394130e8e475c7f64203a3ae1dfc0188a87101e1ff41f28b2f1b52172424b839b0b9e171c1028203072a473420c87b70f720f3c42287d50bde096c12e87310d7e09d41389332a82700c41f29324a8234d544768fdaa81f16f4815540d88823b5aa05c04520e95006248803115ce1f4440e9401000d50262d8907ea80f3ef47d9c5bd1f6550169508ec8a80714ec28b540188ee04d412d4ec58b623b129ffd24104bd2b4e00187fd23d62b4c1b953fd996e475a6b0cd6106e54fee2de91169e5b16f47964cad89f632b29fcc4fb01121d2c656c81119593bf62de8efca7ef10647f08dbb89f636ec9ca412b823e04ac12d53f58e962b8a9f9c2db27e310f41cc53ef8b623bfa7f6cfef0b623fb29f6c1230229451e8a385b122894fae0189024a7d316c487d51958b7a46529f3c0811ca54f967e293df8b7a3f7a952d2a5017502a610380a8a7bb16f48a153db8b7a461a054c081015110862108e4c815300bc1f5817d01520dca1b6c3e516a220248e7836ca77b0f949de53d78b7a404a9eac04521a54f4e08280bca7a310847274c9f8082327a9e7c03120553b169508ec4a79705e4099825ea7931e640bc40db8436036a9decb5125d30e5c404839b25d14c960439324a7334e6488153bb845a18b29dbc31d0459222e3fe91eb11160dca9d9c59b27462d3a65bc493005e32da9d1c0110ffa47ac9cfcbc91117222c23c50178b7a405a9ccc5bd20ed4e4e02093b4a713011481253798b7a41d29bac2cb21fd4da60b7847aa6c3011487b5355808a3f6221ac43507314d262c485910822490a99dd29f0355474e04484fb23a52d460448b50a61740e40898f40a5ab3de4089912ea5a3145c37152ad892a11e28eec25704aa01e28a7c02f09324b32766cf850226453a6bec02d1af935e618c81aa808b16ec86c80451b892c962de91ac80ab20544204045808a01540898ecc80ab477404b404580aa0114798802d092a4ab427d8d7908f2012c2dd8b24a5873dcc0899110a53b3d9c08990e6a4c716cc88b5247a58609628eec5bb25a2170c0168fdf01122d5492340558b760152833c1912539015602a91dd2231322e3e4821e8a3b322c28e4a87836a06dc08d405580aa00c46e240558b7601521c5d02d0b6240ba02ad2d126160e2c96a85b1150e417c833811309323ef402a8f4a950f4b542d892d126160e2c88c8499221a044c7ef8a8700ab02240248aff16aa001c43287d70ef6195c32a825b04ba048408f827d05960154931865ea6631e043ec932d82424c5e0b3825ca61716ec968930b20563f7c6bc91b900962c92985d2d525ff16c488c52f1a3d62d3a96ac38b222d402e0898f6e87173cc4968808907ca00bc2dd838b25aa4434089900aa413022427d9209237312448dc52d589260e3a968c04525594ae638f86dca56b47849ba83728ecf1d9c3dd52ad8b76440a1c5d2e70e960e2a937c6510b6d402e0248f6e808b01146e2476989322b9a054c7690151319e8aa85b122ad01166338113008a025e2dd8f6e808b012404b926f008a16ec805529789d60ef2805c029226216cc7f5900b22a94a562b581aaa4df16ec0228029252a49bc5aa500b8102402610391c49dfb402c2d89008812f2d4c2dd8efd008a00c494a877f0ffa025c5aa52958fae2d3c5fb907a812f1264090809706e53bf62dd8efca51f0fac10380a89dfb011488c85b10062012479880811dfa4712946cf430b6a3d32633cc6716a547762da91dc9a1f0204687528581021d2a93dc207237d49be0408f3087271dec3e8438f87260e3c9c15269845249c2929c2510c81492638f927098cf37146338029008b01142dd8e88a48f2d3c83d4c679e62319c08a50c587d64daa77ec207222d319e2e185bf0b76319a6ced07d040e39ca633d07b2236475c9d88a4f1dd92a1e7b7839f150e0dc47a887fd23ad2c968f58d9c871b01fc3a340b989262c92022c59b008a16d42d983fd1dfa4314063838d18ce02e2920c1790f361f5a8f3c4e309ce1d3a022c5bb008943161c38a54808b43a40228b538b764362574c26d26b91d8e008876307c10e361c68ecc808b2ba41c38a5523ce2d4c01790c5008a))))) (q (q (q (ReplayFast.packedGroup 6 0x440a65bc5c12291319e27f83d2984319d433986fb09592e861f2808925f12e363269204825f05e4097825e95cf1a4c190829495c700ec9a842038076080a3e0d1d7065e4c3c1cc856b19f5036e47680da8f1716e47f240db805e036c1f292d9010e4a8465d40db9fb6036c8134783802e014c00c922c81b70f9406d45c99e7609e47e8438b859640ca06dc02f01124b62029c04500a63f6402280db00a6434a06dc053008a43dc06d8113005e014c022859b0716172487a84930f063b04573881d237243ca1c5c0db022600bc02980450b360e2c2e490f509261e0e9d993a320ea1eec3c145c9808a014c812438b81b600bc1c5808907ca1e2c08980530b911e2e24984fb1ac10e2e022805321e5060627d808907ca358206dc05301b601147b4405380a63f540298181010a373a0c0c0531e5e0e2c0c0836d1df906061c58f2f09262b8c08992ff0062014c06d836518ce194476682670962295465b93f50f021d344318121023e47848df93210caa06040bf82a700a208e427081510f1649843e086f518422b2e35c826887170e642198ba11e5e124c0298ae3171a2b2c063838b0732106465b88631b76451c960914897432e345658f2f09262b8c0298e75086a2e841c58cb71e06218c9604e759cea3cbc24992ff00622d5a987c39923ae03941974b8d95963cbc571930f018e0e2c1b688ed00a62e32987cf2f06da23b473ac05325423bea565cf2f09264bfc029930f0b7a423c2d8909114aa2b9c3c0881d23c24e548dc8e7509e22b2c844530f9e5e0db402985bd11da4222797cf2f15c53df62dc9150871716748eb829307153cbe089805321ad3b3697f8031038e39663a68a5495c7014c06d8f7d25fe0454239805301b64c3c7c185b11d9a02242108e5909324bfc0188ae325b21e043a68f2ea61f014c06d930f1efb23b47be530fa5fe00c442352ff80a63edc06d805326160e6420c88ed1b7640da77ec3990866450a5c6c5b92291014e029802f171a4bfc52a8cb70e9a47347ef81e71df94bfe02992ff02263f7297fc05301b63cda937c59d0d2d2e360298fb487174dbc34c4275883236ea029c0db04ea17945c6805309320e2c017926f25224ad65a28ae2a4df036c5c682750bca014c2de900a971b0e2c13a85b10bca036c97f8cb914aa4ff43a6907f0f07079c8e6438b84ea179406d838b00a6445a13ac36524de1e0c5c692b5022609d49fb8398a56b2e3406d8f70a21b444c666c5b922190e2e1c58b8d805e1e0c423c08907ca4b621b6c49306d90a1e1438b8c842f00bc24c825d0fae1f443bf87fd042e210c8f0811f02420dc41b986550302137c22892b4841308241628d43108d014e65b886314aa1f643c08493005e036c9908655199a296c779811f0242097415584e102d6197c9ca8889103a1e348e7805302a14bfe13a92c3022616c47b852b5855605441f788150f1d402e805910ca52341e40898f508f0723b43c151179e7e044c8144783805e036c93f878320ee4ff4813478394aa445c3c1527f9ed6044c88051d785260e5c0ed8073028d445e02193b4999b00bc65b8a550fae1e049964a55805e124c57140db94aa036c88b8fb507161264666804128093336666802f15fe2b8a88bcccd005e0f9406d9325280942ae13c92baa15316e486f50938b7a4432802c279261d3fb61cb85f90d2d3bc684685b92125333652a80db11da409a52ac0db2711217e20c927e884300c42104407880e3332210c4991fd904de2de919a825716f479240d987c60214005801101b1036e06d8a55084204ac09b803110be12647f692a11de13fb61f392b49de319449e8485f81b62954095885f21a9373e138885f886a3b8a06dc421025604dc0188041272602143ff80db0062001c3bd87470f76002c24c8d0f038e4b341b8811f03be07941f1839b0296217c03d8dce81b701040188421010a001c3bd87470f761d049c987ff032629540958137001612640e38371023e077c1cd814b029a036c03d8e0a94ab04ac9ea41758b7a453206cc0bf018603c40bd80d9079605d2210cfd5025704dc328803102562954778804717ee1f5c3a385bd010a02040449103086a1082778ca55026e04ac32880311de202140408089084210d483b9103169e1dfc24c8ae702421f4498b4ef194aa04dc7788fed008204ac7ffd40d07313fb67788031169e1dfc020812b254219447ff84209de300c43a38007169e1da483d4a55a7be3f140188137169e1ff4095849915ad04ae022851d26aa3bc43288045025602040448e8314aa43ca095c04520ea00c49aa8045169e1dfc3fe8747093204ac8f08bc90fa20f8c7f64ef1806201140208ef10e8e1f5c5a78bf720e93ffe24c91e09fdb1ed4573885f1d493fae8c685bd21493bf65a78fc49de302147ec4ba1a7de3c02138c08921a904de1388ba1026e4a847714ba1826e2e842d890dc974304dc86d8271026e504c86a88ed04e304dc9ea4203874e4d4209bd3ed04e2080c5d08137011202143c1c5bd220610d477641379742011c2de81371dda10d43c18cb9a5fe445a3c1c0311966440a09bc04700621d2c3ff87410f061d0c3cb8ba104f216740c98137072e0e6c1b8848b090213c408c81749743011428ec5bd21ed080e138851d1742080c9508eef0b623bc2101c2710a3a2e8401883650246002c00885e50406) (ReplayFast.packedGroup 6 0x11c3c387850fae4c1c0b68173103d42ae8e392aa82db011c96d816d0f09401e27d8089059632b43ce87d9025e2bfa7f2c04721552a0e2488a829df3064c4974dbb810204bc59446c784ba3be43634c9183860d846484051a66236ec0288fe49b7701449d14d758df2484a0bfc5bf21bd01460bf8051092600bc6dd90d3227643520bfc0511b76434c0288493005e05fc2f180530032005c90890df21b212f41cf9382911716fc2dd911a902f43f40b3c5b921ed01460b3881700a2124c017913b204d205e00b801900a605fc2f1921102ce01441c7c5bf2061060625e903082cf205c028c167030200bc0288dbb21e613ec9789394830306040b3c493005e02e43c087d9024209740b3838e830301440bf8dbb00a6006400b90750b824c4c2ed818080a3124c017817f0bc6222c6ba90070f761f5c3c091cd04ba048408f816b00a24e5440e91cf06e60dc41cd913ea6f3119416d533180a6006400b922d02fd4c4e90890fc91170044445411d836a06dc08e4225851e08940ee52938bba43ca779c4f91de544fe1f1800b002247340e4811f0242077c0ff80a5029605ec061807b1b9905fe0bf8f31227d3f962df8fe4a50b16fc7e8513f9b7605fc7ec4ef3a5264c4a1c7c38f1de543262dd90c89aeb124c017900726623bca0bfc17f1aea16ec88e513d8b7e44a289dc38f1045401e3ff882700224e7a6bac17f1b7643fa0bfd00716a605fa642c5e11b7931f693086f698f716ec83d4b2980564a1247ed13f0b7244ea40bcdbb2049193e28e90748b971f5412e417f89fa36ec9ca882110f64ecc9da817f0d8e00bc24984fd272a20748e7837306e21ed46dd913d0bda173c0e2902482ff36ec9da8269005e13f49ca881d239e124c9d983710032005c239836502fe0ccc63d84b10b96173c6428bb9057a139469786b482ff179427e939510421e5c6dd93b523de09a40178493103a473c9d9837307c60dc42288473022a014c00c801700220d941e485dd1aea0f7c2b188fd0a32148429d853d07de184463e8b29102e18840bf888d0b5e1bdc328864f065e4de20c0c493005e43cc0c090f8a76b0b2c869513da00e44f29d9cdbb21ed4e8e6dd8fd8a31713ec88548fd8a6e23f272ec4fd231523f647e84ac9cb7396c1cf8e5c9b7711cc6dd4787808e1e1c3a3539da72632b278ec5b91e394e26248836c9b7708246dd9368a28716e48a15369873210cc86a4dbb873210646dd8fd4a21b010410bc0870e8d082610b82092219351e6a38bd6840700bc1015305a60a418a104c209042e4b6452a874d09671f6425991cca5b31704818478789821e1c8f592d8a473021416590049f8301ec03b825303e91e16260827d0e8a495c3c287d5027205c49834e758032005c73a4ecd8032005c91c4209892600bc10b80db1d9a3f0480d8a550f021d343ec91e1150e048408f91cd0392097412d817f054608e4104501ba036407a7e0d3fd1f7b40c42dc902a9d9b3b349fe8fc10b723ef291cc5db24714d56018849125694d4618d82d0a42f485c8f74d75892600bc6ba53338df219da996c5c1264b16f488d53218b72442298bc517009d4c3e01c93f8842f4fb410b52ff84b64be63ec8a54a5d31e0452a52e3895a19da1c9c39304b54b0e04480851e353abe2de8eaea4ff064c0bc520789f6481c5a851f18b7a41f2802c0472009475e3cb87d52795403627d8f2e9977021c65d436d86da0e627b7c4f91e5f1d2c40892a695af124456b4217805e085a3c1c8250995085e06d805306ca006400b87831e5e16bc324864309623f7488a82cb1ede0f2421a92c31dd6021410b4f6f86660b2c1349101258613fc24c8c7a9e5f036c3c185d9221d1e0e1cb839b073210640298019002e1e0c2d7864908663cbc7b790078926296a7b7cdbb22153cbe7f38f2f1fb51e0e2f08783072e0e647b785d901b610646dd91049edf17641cd80db201a401c797c49309f24e725d0d31514d52e362de8f6e96bf150c2564a6b892247c48dc485f8686163c1a582d514d50db627c841925c5093e1278ba681b723b406d42058b82437a06dd2a101b6081408990d51dc64ba47b2420581b6081486a836d21ad211614981148b933d4413e908081b723b42e48053108a217c2e4811301b600c410288770fb21f849cc487784ba096c1658f7704f2420a42fc0db006208145a287e10b9211cc02992a1108a49fc8858ee9059601040428ab28b9323b42e447e18ffe20445d045c98fc2172408a812310be444c2e0929090bf08141b68a55221241dc3ec931e8fc3036c0188205108e014c00c80172202124c52d922d2215172647680db00622d143ff881125f244043f083e510be496a102c8ed0409110613e85c8840b110410248458032005c5c64205840a044c79b480596be47323f0c3e501b600c45a287ff1dd621141b74205840a11061cc84411fb64ba475f42059fba3f5406d849300620e1c52a87810e9a1f6408f81c904b609747ed820506020f948eb8f2f059e21dc2a787e10d12135440284caa5f34ff406d52e987ca036c0189324a5b34da496d4f03810a01040c98f030e89475e27c8f2ea28f13f41658fcf810a01040c993c90e893cbe1f280db00620e6420c92e9079d3c0e3c281389dfb1a6431183989d9b3f3c2dc8fd09d83021c76b4e758bbe48e26e7d1fd03421d5c44e4d618b7a)) (q (ReplayFast.packedGroup 6 0x1f443bf87b502421f0c0e443cf838635042d5801707c6122483c91d7079e42042e486c320ee129c9bb86c523820b6a9bbc1c30d8641dc2d58017091241e41e785c920e2169c0a4814305620a5c19083150dc63f1484184fb25730b2c4e346c5838615ac0d283991dae41d420d84bd13f5129e421801703862b2c253907a8d87004c2d383e1274e070c2d58017091241e41e785c923ae0f8c4218d4120f61b1436184a7802e070c25381451ab205541cb92b920e9129e42181c320e216ac2d0826d04b61f5c3fe84a70ce219d4156933b85ee0982253c8430386404424584a726751b163628acb8d5a13b40a2814310ff0c7c14b46c585b64ce42b581488d8710dc16d43cf8386210c2d583cf0d261a9c8eb8d41228e44fc83a846527e50f3e56591d7038616ac00b848920f20f8c6a080130b4e1c4c362933120ee1c7c84186c309f221fc50c880f079e10641cc90750712276c39393788d8713e436146c583861c7c84192f10b56210c353869704da1c4c56581c320e2097c3e9887b0e3e1b148415331a74e49441f04acb838616ac2d386e515960b0437092f121052b2e37291d7038616ac00b848920f2350400985a71596271437089c708ea420c27c86bb138641dc4e893a707c249449c2913a95971b940e18acb21064cc437281c31596420c2d585a70db60c6c42185a126ee4dfc14b82ad056619ca9bfc8430b56005c2d0814526fa19cc17582b704c14df627682bf0d694dde37281c31596420c2d585a717214cee5e49072a66316ac2d386db0386005c24490790e3e17260e18f5120e2420414d85c9098226b2958d14720e9475e0e185ab002e122483c853f256241cc8eb849314194bc60e1907105963f128ebc1c323ae41dc808853f256241cc2d5884320e2005c244907907c6169c27c9083193a0b0412e87d70ffa36a41cd913ea3af14fc2c4857f038616ac00b848920f2350480883ff14ea4bc2541d07709f2420a425c2c10b56070c2d386e50d7e1b84841484384ce070c808884320e600c489f839b23ae41fc6a085ab002e263c998848b09c60dc43ff87fb0fb2212c32a869b150641e4244853705b615944ce86930cfa4202541c1c320e216ac541825b0d064202998c1c30b56005c242898b092241e2421c1c320fe16ac00b8843090a41e4133849513154c861659082a60f070c83885ab002e0ab415c82b7028a4c1c4d8531382d63f12983c6970b914ac60e180170b56121483c800d0b420e14808922f25621024978ce73042a41f4103896112ba11d44af4843838600342d080130b4e210c91784a11642099c83c907713264b6e27d8fc4908744fc27191d70386350416d8843076644ea43bc5650911210e89f8375038641c480885ab1c12008c42187d125b609b497885c90d321c8443b8fc4a5e3005c0e180130b4e05240a2856b0ace4f044c483e1132626141e590769087122c0e1901120fe16842d387b51086072432b81ff0dca185c83e85ed04ce261296dc1c304b641c2962c56305b521760e4885d1ce54ae60e1901103ee38241d181eb127949c64c089890712263a8ebc1c3238341ec0e185bb275e41d28a3c1c318f544fe0e18397227731ec83a50c587fa0e02803c1c300353f9610381c88f0b16f43c24f03805643123f9c72f0fe53b360e18dbc9c830d849be4ae380422b8a71fc5b11d993746226819a99db00d467647758c8e1dd26e5c03325892ef627583948f0b3f7c098c1310b764f3c098878520562d14413849326ed1e1609885bb026205b62e1907a82632ef40b68785038604c401280310056007400180511cda37e44308ec9032640ac81384fb1a6a070c1af83650b7232b41cb90310f3a0edc1da93f102f20b6c160838b0bbe484472086490e3e16dc37d86dc977b05b41af8131003a01443c281c3003600c4015808d1cd921861af91c08f0f16f47444785826200c480881310062503a0b9cdcb0b7a37420b6d3eb026104d670785bd1c7d04c689f813502da218404493bd026205cc950878514aa448489d8eee8f0b2ef45b480410f0a1e1a5ded11b22763bb20b9c13110c2401c0b984c104fa4a847818ef4826305b443093bd02620b045de92a11c824e747774e418c9211cc2ed871f27e24ea4657d4030db92ef69de900703860d7c89192a10bb22ef477a9127008239025abd3212205295632285db0b6213ca430d2a114aa3ba20b6d39910c205b4583d0810b7241ea0b6d39902da218609882cb05822184841864916ae124483f8fff272620448e985df0e3e4dfc83e486181123f92410c2ed05a104d640b81352726451c4138811104204c48dc91d3058243fc87d90f90c921be42ed92b88c9f1be436d41358c9e2084773902502620b2c87f90f705820224a0090fb0c92177c1148134904344fc87941358e3e1b7437c9270826313ec0448131160e1d0c8eb8744826313ec044813102f21e5c3e9882104be04d44304131826232ba89fd13f25b6295421a8b70a5b7205c89fc8ed227d29569c98a54a27f409496d913f010a3b9a89fc5e1227e4b6c77384930082001c3da9393104e4b341f1847909e20f6c20c876d043607640ef91cca5b7178489f82250246023c114843b267603ba0b6c16d2649484e125822d063a1a6289fc8ed0c9d44ee0208784a25317841ed4787a24a39048844173a252401c884416d8982) (q (ReplayFast.packedGroup 6 0x175c54447f99ade0e9c66540cb86aa0d2c10985b11aae08440ff8351038206ec03e808b116234d46bb8cf50ff209ac24c91c516e6032c53248b1805e355a3fcc5930b1e16c425a40b78b0e163c28d80b68f670f441a58355042608442068d568c1b0b4498b45fb807a42aa1e7c649079d0f461a58355015a084205bccd9009d02b605680b707a20f8c1a583550426100c2fd860d0f650f461b281ff07c6165c2c783c90822104c2f285fb0c1a181c05b80ad19f20f4469a447f838206ec48f43d188fe024c0e081bb07a21fe4458891f8452039a458c59706ca164c1df83c90b0e07040dd84451496247c45889df13a603441a243d19aa60f2469d403f807e0f4269dc5870b1e13cc91485870b1e145a279c34b0686367a23fc1c306be13cc00d80511ad20d2c1a1847e99f3163c2cb83650792104c05b83e31a6a07fc1a8834b06aa0d0c69d8d45199633e41d38d6e9a7707fc3fc47b383fe34ec3fc8d3b06960d0c6a581c30f660d7c279801b00a236ac23fc47f1b3f0b4402747b399a2367c1d087b303d636b23fcc1c1037e1fe26a5ccd11a76352c67c83a71b594a9e40792a6a57315240c752b18d6a139424252958e164db43fd870ea4ff0bc416b527d89ce1212917c2530221475e6978640a3830c7c0a281a8a32705140d551478d2e1caa368c6d10c153ff62ac86bd0e3248fc3794ffb895a4bcc257477989ba016c2eb8779020139767fe8ffb1cba46127fed003232613fc7fe500389f613e4801513f8796149485ec7ef106e141284fc0dd1b2941761c48424a0a718dc99f871a9ff3091c03a48d783860a5246ac8d511ae006a6c7c4750a05249e1b38d8e924b249c492801a9237246448d801a9fef120c240864b24f936de1b38d3e9b2b076414a4d4f9a9e363c24c8db69a9f124c24a8d94871b010c1c643939ab616ec6b6411b84da353c0db81b50726046c0168d328ff7128c3fd4c79855a31e27e6c6f90bb64e9436e85650a6e145a7e1c49514b50a36113828c96db2e045b64fb98a6e159416d4e59810a49fa6ced3a108f134fe69f8d439a8613ec27e91789a8745fc27f91729a7f3fe47fb84f91fe934de5c88fc31f7613e47dc4b91a0ba13fc27e905495074abc25f905290bb2a0c8608fcd09fe42c240fc53907ae146a09cc4c1103e04e2425c84b2136125484f484b8932124c85e484381ce4a5407547dd8fba22723e7c7cf11391fee32384868feb0c7412582d88f8713a435746c5829a008408f45cf8cda372433d45c98c8e129424243cf8bbe2e420f6c1c325624ebc0bdc3cf091605ec2788843038641c480885ab002e07b42b285670b9e41cc2529079005a11e440e88270ef61f6408f825b029609b40a186990b91173e0f681c3202200c42e781c302f607b42b1839920ea41c4287850d210609a47e2907701120b2c12e89c513821f5c1c887468b9f0d940bd8581079e14dc25641ed82f60f3c29b848b09e2210c0e18d3f1a863504838901109520b6c839849f270a00c483c907508f2479440e88270ef61ed48e787d9023e04840e481c706e2096c15182e104720e7c1d081ec8b330b2c2e544a7a67619c21e7c3cf02f6070c6a090110b56005c00685a1090a41e42e784a7228e41d49d7839705b6166464a922f0a761fd483980311cb20722253c1c3094d173e0e185cf02f51b0e17e818a879f210c2d580170b42070c1e786710cea0bdc13082ad056e0a7483c8697028a172214ec5ab05390f3e42185ab002e070c3538acb090a0f3a337c08307ce0f4a2e7c563094f0e6489d43cf8b9241e20bdc1c320e216ac2d385cf210605ec3bf87d7079e34dc37143cf82f61df43dc81c30b9e420c808802d0d8a1b0c00985a7079e0f7c83b88431a8200342d084a705824c8c9d2898520fa0f2c1f28989039241cc2b485eb070212a42358996894f05ec3bf87d703860974838417b8386404401690710d86122c09087c315b6210c36181c3202205ec01683cf094e19bc0e487f58386404400685a10026169c0ff80c30c2e3672253c1c30b9e420c808802d094e004c2d383cf07be41dc42185ab001a168433989850df241f41f4885c8f871b140e193128b9f070c83885cf0faa4bc412e45cf8386404436188430026169c1e783df20ee1b1427c9079094a41cc016848b0f721fec8e683710b9e41ea362c6c30916210c0e190710d8a420c3e19073094a41e497891e48f87070c362908310861b0c4c9866f079e27bc00985a707be41dc2d083e520fa185c17993ad067e0b4c97889c68d8b210c36189930b4e4c8c175930704c11b0e0e180130b4e0f3c1ef90770b56005c2439079108616842538671001a0e1483986c307ca41f437c908309f21f0c83846c383860f3c2d58017090e1b0c83c44a7879e210c0e19071202200342d0913f0736129c1c290730d8a19948e089ef13ea36a442587f4a3831b1415c88430cca070c00683cf0b42129c1c290730026169c1ef907707ca41f49d686168d8b070c2d58017094e121c83c800d079e16841c290730026169c1ef9077108641c433b86c507ca41f437c908309f21f0e7e2826925711b160e185ab002e129c2439079079e1b0e00985a707be41dc96d89ee894f0f3c4218669130a210c33486630916070c00985a7079e0f7c83b9071202216ac00b802d1326266c425848920f213e427d825d0fae) (ReplayFast.packedGroup 6 0x6fc00f8029004633ac0568cbe803f00ac1a881c106960d541a181bf19be34f400f8cc7015b33b42dd8b36805700ac1cd8397032900ae0b781950c6a3364015804119e900ae0b780ad070e100c0648d5707c64b9c018802b19b90e1e6ab816f0b1e165c0568417011a339c01781950c6a0d5c06483e3262a4b9a0cac16f015a355c1e885970b1e065420b808d19ce1fac5d141959aba03240b780ad0806355c0ca802b1b09065666c8049015a355c1f1874b0ffe4dac6b740c99a3a021467a816f01920204671416f832a0f1c52b847f1aae163c0568593070e194425a83e319b206ec0df8499029a345c5608a8502de346223fccc5011233421e3cd57070e065405683e319b2453c01d8cca870f02dc6bb85970b1e02b420885db1aae0f442098d0b1a762cd21abcd5119b106562cb81c10b1e02b42098033037e355c673807700ea0e6c04581df1aae02b41f181951b520d3676987fe832b355c05683e319b233c468c802f193d032621d8194815b355c05680310056032466e80cb838206f44ef40c9815a00ac00e81c1037a49dc6a640ad99b20d2c1aa80ad01260324065819304220862065c0c9015a0e1c065834d0dbe1b54004848b00fe3364020874b0ffe07040df8371073601dc366434d819633640648041015a01fc1a8834b06aa0d0c695874b104e0d342498476869b336425f88ed1a49032668e838701963364064808f14da34040988cf681930e1c06586df01922b3468040c981960e1c2f183dd0866032c66c80c9097e2b3467e40c981960e1c2f183df09e202b40408cd91aba012492b40ad99c6032c1c385e3011a02b457583dd0b26165c1e380c90866292a10cc21914a5032e0658d1c843307040dd81bd04322b5404c8a58843307040dd81bd014a027452240cb8196352c594881101020e1c0dd81bd0f6608640928d631ae634d41f38207069a0f4a10cc7b31a960204065821907ce453c6bb42198b26163c25a8081038206f46d78c6b02fa12646748a4c824b16c46ba40cb99b2011c6a080cb08fe336401d8ccb0012032c0e081bf00ee4a849c740cb99b201040248047070e33cc67e8cff19e2049410c8d0514aa341c065842119ad032e00480ca84333364020803b198206fc0e0800900ea077c678804919fa33fc1ab8d4a824b3364020804719e600ec6608cf1009233f41c3834b06aa06fc5758cd707ce354c52a82191a0a081c547812514a5354e67884211a0d0d5e10383570fc1354601d8041198135360188cdc9a9707040de89df19c52d8627f91da959b023c9bd4a53838206ec0de8b61159a026c5294d45803a401a532c02d24ad1fae52587ea870f0d2c1a182d3009e13c466c81c1037a02dc5328d511aae36046718d1d011a339c16580bd19960e1c00e8d5d1f9e18d467a4a6586960d0c1698d51016e013c2788cd9038206ec6ab8d811a3a00ac1658fcf14ca33d2673c03319ce2baa69dc013001a2e8a59ac6450b2e163c2d78b350b621042685c015001e2e8a681c5db06ba482a67cc5b1192533be01491c499d3027457c4ce787a22e8a66cc1611a1533562d993c697d307040de834b06aa16cc936821890df020c4374b5981024b223f5c0930b26165c01b87ea966f339c0148d3895d707040de803301792a06692817d19cd071e01881c694e316cc30b43878b26165c1c38a70815b07040de8ba3015a02f20b0c1611aa129c61df8aea819707040de80c1017a02340654a6d86960d0c2898d9e82c329c40b04a65811e2d6252fc1c1037a297c59b8a6d01322fa24efc7b3018118361fd924e84d7008c0f291c884cb097401180c482c309ac1328161002e011423dc85f1c821832135c34b0686367c13281bf0376051c136826b09e235a423d88270fb2096a23dc47b08f212f424a8dc684d709ac42f826519b2170c2cb817a916333041d18d0284d7217c0b0858f0b2612b413280450c8a0d440dd81bf11621ad40a3867104da1be412d87d70ffa277c028802f1b6636d49b58f0307c609ac67449df8b7e366a458c045002e277a132c35106aa09940b0801710be299445887c119b207d40058593038206fc03a9370916322c40b0826500a2217c00b8cd9150129960b088b100a2005c1328a651b112a066cd85b91b25299666c885e84cb3474458834b06a209942c78593095e07040de8355037e299424984951b2e369c6768cd5150229dc523805703fa2a22540c587038206ec0de858f037e04640be8a8119de05949368517154129960dd81bd16262dcc0b2816323c922c66d188b10f82299266ccb350bc6183242fc58710bd334e02e811e916322c46a649df9c82277a635cdaf229e36325ccd22d016d2df65cc8c6b02522df25ccc12d024e2e62532cdb90b7236ca4efc1130c19274e6bd85b91add247e2de8de0916316f46d9460d8b0e0d2c2c783430c191ece0e081bd06960d5410982110f66032c1ae85b3006e02f400988b084d707040de801124bd032e3d983550696084410981c1037a032c13580bd00260054458c0b70bb634ec2d747f9801a003c2d7426b86aa0d2c10880331aae024c2c98597078e1fe406440cb9aae1ecc1aa834b0422024c109859306a207040de85970b1e06fc2d886b7019602f401981fd078e12d413580c9116236fc6698499153a017454448b186a20d2c13581bd037e0e9c66a8499189e)))) (q (q (ReplayFast.packedGroup 6 0x40ca3b3c2eb04fe02842d585a10392099a378c5ab04fe02842d082670ce20ae4377c2f504c11b361f28e848d873a44334ce7f0596398a333c64112c518d64ac809b07d60fa4453810d159a43922e7c2d31f7d14262e18e5c89471afc7f3447f8026169c27883e10b1615fc21d861d021a06b44e588ad1232116c04c885885e705ac7f1427f84ce14ec2a280a10a920bdc0f086650e061bec13f826085a7398c1038fe084ff004c2d383df0b56005c243833f056a0adc15682d304fe238c5068119120d09fe00680130186070c69b885d04fe23cc48588ef118a23e447d8733047207940f3830105be1714140858484ff168400683851a7e0bcc23f827f014a0464466447f92ba02944f442f39a6e00c417989c302d639a47328e671de639aa179c017001a004c08c849311aa05ac733427f8232236a127c099013625620f0c26703c215142a48703049d078617980a10b5616840e4c6710572098208bc5a70c5902862d085a70a7e15040e481170126028410a82f30c220944108411788fe14dc13f85430a8214fc2d380131642168425182670c2e194433481ff275a0bcc19f829f056a0adc1568117120e2434462890b11f2142437788890ea21bc4341890482d301340a841178ca214842e78635147e1ccc08b82d11372253451981b50a42070c2d38c9d139e05a469b885d05c20c040c281e1241918d6328857f0a42169c17486f7022e222444687510f4e06141688c9d02d226c451786f10cf219fc3958a3682d3070c0b58169172221744d0893b039e47122e7c017001a004c47188e705d21bdc44687a7030a05ac16888d488ff150c29f85e508fe093e12782148b0f1544224913e8a131ae435f82d311f5128e2a1853f1d16093e0068013017a093c061427f802e1fec13341c98b1615fc10c8266814309fc29f895908fe169c2d085410c2e161c2d38013164216842a0853f0c2e11fc13f89590a12150c47980a1091645dc0e487bb0f721dfc3fe87d506e2099c2d385a10a8214fc30b8013164211fc8a281c32166150c13f88f312ce0ba424585210ca219a437b89651112047c26e931f0ea24e2a23fc54304fe23cc2a0853f12b2169c0068013018614dc59082670cd211fc25185cf07d60fa40be8ff48b9f3a144b385e712c625842d585a707ca0f2c74e895b09f23a7c30e86da8b2f0fac1f490e484ff09fc13345939d16163e882858787ce43aa284d04907ce4162279c0a51d1512a626a87ee84ff169c2d085410a7e185c00680130a86030c29b850904fe0bac64e84f3095227d451989cf014a05ac73444a99d1602944f784a9137d13ce483890d11f612a635f912284ff142433486510b4e16842a0853f0c2e150c29081c304c20a7c15a82b7055a12a4486890b11de231447c873105ce1bdc11c81b71112223c95187510de209fc13b908e8953098415682b50a12060c33486510b4e16842a0853f0c2e00340098543018614dc2c5852105ca161c74580a513de27cc254893f0ba613ca2c3c1c313ea25344dc80a503a239ea284c1830b4e16842a0853f0c2e162c28489f50bd6190451e45098a7e15040c185a70b42185c2c585ed0bd213ce32089f08953098419f829f056e236c270886b0d721afc16989be88ff162c2bf85ab001a168410c83850a8a19c223dc5ab03862b9c14d44079c2a392413d8e2e87a30aa42e986a2875f13342c881b702322f6c5e78bd717a22f742a7816b09ca1cd42be883f17be1ea43c9875110020aac2e881850656024c1d7815109860eaa1e3c24302010ebe026811117a2016452e4387856e05620f8c399275e158c0b041ef83de07c4079437b8a921b0a1abc6490bbe2e5a1aac485197a12221a8c9a71352006a1a5c59d01921bb200ec01d0fe90d0e00e933085b700747dc42d9803a31e2141c01d080d093600e8a74841b00741064219803a12a20e0c01d049906fe00e83ae837b007428441bb803a32520cac01d112105be00e925082c3007416d40f3803a0b62065c5c32049032600e83990ac64ebc2428b6f15c902de14981db0d2e0af43338282815b023c595404f803a14dc9d792c5073100ae3b380f2803f0d742da8ecc803b274c01585930b0e163c00f85b5009e007402285cf0a3623b46ae401d815a013c015801f06a216d41a58263038206f40df801d006a01dc1bb8cd506f2030401585b31ae634d40648ce2815b00ac00f85b50b26173c42f404f8696163c015801f0b6616d43888343009e0f3c16a401d815a00ac00f835106aa07f494583570b6a164c35b859d003a33642c381c1037a163c52b85cf090a1a5c28d837b06f209b49368be9072e02dc3a38ce30fae086452f88b10326096c69040c9840e351a05bc01d1a72361c6d28ccf03d62d92056c01f0056164c1a885b50d6e16740b08343052a1a5a00fc02b06ba05841a881c1037a0d0c00f8295015a49b405b864b0bc216bc06480cb11da2a02065c34302c20d4414a80c9005606f40e0926d19c6170c68d40c999b206ec0de81bf11f2231409388ea816f05841a88343003e0a5433d885e815b0d0c05b816106a2007c14a867a803f00ac1ae81c308f6192c2d785e100560d740e18b98803b070400f801d005606f493680cb081a316c00e801f005606f40e0926d01960d742c3858f037e02b403b8375247613ca056c021005a331a00fc02b0382) (ReplayFast.packedGroup 6 0x7dc49a458f9032107a253c5ab0b42099c15b84a68947005c0068013138e059448d440b838607da13fc9491296174449e41e1a38206b204fc40b013e00342d080130b4e09fc0f085470a7a150c4c2838507be408c1f2902683c3163c13f809f1336102c2d585a103c219dc4c5902f0dce12548199301205107862c7809f0a6e0784251458f8816027c2d58017001a168400985a70a8a14ec2a0838507be264c243898b09e61bec69b44f3a096411424c906083c3027c29f8537133616842d384f303c2185a279c09f0a8623d429f89850816003400984f312a2030c2f680a51cdd13ce0068013042a0bb4279440b881609fc2f2809f001a168400985a70a8a14ec2a0858f130a0f7c1c2821512a2081c163440b8b1605ec179827f0bca027c2d58017001a16844cd8593130a14e465885470a7e128c33b898b0582165c329850b1332102c1c185f9042a24d44a881e7040e3a222cbd111005a124c12e90ed0fa2102c3da8fe51d19164e04f899b04fe17942c585e70bda265c92989508b1f00340098549018602f417d8d1e89e7347c05e42f3905607b213fc09f09e6262c2d58017001a168413f82f30cee1c0c37d85450e0e4a541c2910f092643aa13fc4f30b56005c242827e8a97434487882cb1fad09fe04f84f31316142c13f8495221d142e24c849521cd13ce04f800d0b42004c2d3853f0a82150c29b898511ea128c0f089510c2e030c27944a3932623d44cd85ab0b4e25fc37084a285e716ac00b911f0a164444658854b090e150c179454ba1ba027c2c58589037a09a48938fe3059625fa179c09f11ea16842d385410a6e185c4c981e105e625fa285d11f013e16ac2d080130b4e142c590853f0a8214dc8838617132613e40f086e1224d142e04f898b04fe102624990ec88030bec30282d384a2084a0f0c5ab0b4e0bb40f08268858b11241e5842284ff00342d08409070908069db8976814307940f38e26813f16ac13f8267013e169c05093c505d614e40f0d3510db5028604f85390de20784200820105a61afc483817d013e14e4050840104020b4c35f8a0d03c2005c28585ab19623f74162840909263f5a162c09305890b4e10086f1013e14e4285826903c2024c00b85ab1962271c47d817d043a0ffc162c2d31f690806378826903c23f9c2a585210a16100417382670ca21bcc44781e11fce1cc40f68d7f21c240cc162802904021eca2a5c17d11f5100613f80a11426027c29c8a33002e1bc413485ab1962273c200890c83c3005c378809f0a7209a42d58cb104fe02840f0890d1426273c519840182d63f7423a8a2283c3027c29c8269014210040f089c309462832200c0170de2027c29c82690b5632c447d89070d7e3f9c748840108ff462c88a41e18a160b9c04f85390b5609fc05085a104ce19c415c857f0a42152c0f08261067a11fc35f86bd125a28dc18281630e560614347879f143226c43d5855b0266067223fc5ab04fe02842d082670ce20ae42a581e104c20cf428582e7013e14e4134857f0a42271c48c86bb0aaa05944e881850e561e7c33c868f104a27144d084750266133c264421d9fb613e47ee41e18a96027c29c826903c2087435f811911c5087600b800d0026046446a41e18afe1bc42d5827f0142168413386710572098419e81ad0a160b9c32881e10b1214840af858f08fe061410e87a70bca4f8223fc5ab04fe02842d082670ce20ae4130833d0306152c28582e70e62005c04f853904d232c433489c7138a1aec27f84fd099e274423f8eac8a97142c17380170de2027c29c82690b5632c413f80a10b42099c33882b90ca207842c4857f0a421cdc441888d104a1e9c0c2811904c20cf42a589c711c6058c0af892d035a3a442c7c00d0026147a2a5c017001a070c009816b11aa163409189c50a9e11d426784c70b864302285c09f0a721bc413f81e112ce142c13f809f0a7216ac13385a7278a1b6c17593508a17142c13489548a17258447984a382d6128a04fc6f104fe0784050858b001a168400985a7070a152c06186170ece027c4ac896711e625542c9809b114e142c2f3896304ae18d2285c50b21b6448c1658fe08a17142c2cb858e8b27078413f809f12ce1bc44ac85a70b42185c00680130186162c74585e70306199a04fc7670b4e16840f0827f0c2e003400986f1018602842a58385013e24344fa89cf014a3a2c163850b0d850b1e3668e80843b0b4c730409f8ece169c2d081e104fe185c00680130de2030c13386510a420b9c2c98901137e08742e786f71d16448c447809f036a0b9c39881ed205a436c10082c70f674a8c0f1826f16c9173e10e87670b261bc4480827f001a004c0f080c30b4e168430b858b0bd227c42e7824f1166095c32045cf937e3a447368e7f05960b4a10ec7670b2626fc378890104fe099c328800d0026078406185a70b42185c3d9858b0d721cdc44187c9043a17a44f881830c8108762e7816312424dbc0638e8b049e22cc06e896f04620c0c10e45938b4e16840f0827f0c2e003400986f1018602842a583850bda1fac28585928fd717b4050827f0de2003400981e10186169c2d086170a9613c43b387b30e26448c3f588fb014a220474b47eb8b9e0b2c86d47b38b56169c36e87b30bda448c3f584f3121d1fae2f686bd09e623ea3d9c9bf13f21af48918e91040e)) (q (ReplayFast.packedGroup 6 0x5740ac858d0b2213342758bdf17b22f443998133179a29b452e806d021a2eac04982a90bae06143d187a70f521d4419d87c50d4608cc5ea867d1796189c5f14a6d8e66031c5e7830502c606cc16e80cf08b22f2c3f791fb030a03d43f882a903322eaa52fc4510fde47ec0c280930136043452e4a59951a04645eb4a57819e08d40804a5394a6295c59e8523167d295e292852b1691294e29785330a52325a526c12705460542525c4750a9e34522afc55f17dd292609e8a458ada06aa51fc53f08ca058251bc033011647b417c80bc946713b415f86b2945f1a1c38c4a138aae4172506c1b709c21d524fcc389025a132a1e3c45b078d27a681290f9040e3a0a46fc12902a107e629386f6826b0bac18b80f281f335ac2d981f9032a183202bc2b30b56015c07c81350b0215a434c86ae8b2713a41e2c45f02c104d615c82b312f603e409a809f057a0ae415f83c502c2111c231845f08c2279c26d88a9132e164c2ea89808b2708fc0e18e1513d207344b444db8686136c44f43c5826a015c2d58017001a168415e82b3057e1aac27484e5028a01ec1c18485080e0f140a68592878b070c4d488fa81f304d404f801703860acc15f89f9078a283450988fb01f2058435589a9028a261207cc3c5026a284c47d8a0d13f2070c15c82b3057e160446f80f9130a0e5413c92711c1d284e4fc8057013e16ac00682bd05660afc03d84e90f8605843938698941b0ae4159897a9123224497b8df291bf005c0a24891838626a41408e308b27070c3c788d311be224442543c5809a27e409a809f05720afc1a788cf0b2601744548981021e13a40b084e9087e0f124fcc13505720afc4fc88cf0b260174454846d130127e615f82b9057a279c46782b312f604d400b8145131e04b44c249e9a37a031c63a49e7801a01d4236807a93bf16ac34c49d384f6273e7bd84bd1efd1aa6231845f114a165e02c893c80af015c09ac2bd057224d2059c93f1292229400685a10026169c05f89330c2a02742f58dd280af04d402b80b30d521ab415c82b3057e165a4d4c27d04f238624c2c1c3130a37c2203c1c312ee101c4c2cde303ce37924bbc1c30f1e224479e88e983d63d72448c1e51121165e04f8017038625ec46788e902c215ac0a08b6d131e1a1c7b18f4f0b2e37ca474c46308be11841a1898112ee265a09ac05701661aa435682bd05720acc15f893511d2118c22f8461026a0d0c4c0899712ee25ea474c09f0b56005c0e1816102de158c2b588e913760504244890b144e10f41e288b113ce017447d827b1be525de2ea8406912307a413d90688f1f35240f281eb2119015e15c82bf00ae233a26dc05b11b104d615f82b9119d015e15e82b9126a136c09a82b900ae22a226dc977026a02cc35486ad057a0ae4159829f068e0d3c4488663126a23ec04f81c312f622a44c489a91316113c11f8e1909b609f408c815111ea1e3c0c78753190d22462d5800d0b42070c00985a70cee273c252889108ca11ac1ee8611042602fc49a88fb135226147088e771c2d273e49a81c311f60e644d48e191c1e384c25e898e92ef04d405986a9057a0ae415989cf134624f41a18977080e26a40f38dfa939f273c02e80591149273e1ca8977135238c42df8e2c935325ec49a840704f6079c7024977872a070c70c85bf1c1d101e0e1840692df079c706839f1c1d24866ff8e031bf923ee4908dfa8cd30b2c715434380ae0174457413585720afc46786ad01660d0c15e82b905660afc33488fb072a04d24b0c5ab002e1222490c1c3124125769ad83a3074e44aa490ce0b03ce38ba334c09f08da0f14334816091f700342d092fc918b058c79c434381661ab44628469069e04440878399078a0ae404f81610026169c47d85650e460d0c4c992711cb923ee234809f0b5616842d39365244a103430192e2918b02cc15e82b905660afc46288cf072a16840068381026b005c0a292711302070c47d892100ba04d2490c939025a2512487c95b0712257a473c90b11f6239a485c90b135a049c494490b825204b448b48fb9f163e641d38dec91cf070c5be893d13b222c47a281e51bd9236e47f89050712240a462c0b30d5a11b407cc399078902ce35486ad057a0ae415982bf0166198c04f800d00f601d42368161009a0a7c4bd88cf126a266c46283bd11b625a41cc898f0ad203e44ce48dba54246f2462c731119e06dc4bd854d009a005c0e18375076612944c28531028a263c09684d502a21e34458883f039a11242298969131218844cb48b19eae3d8c25e8f5a9123027c0b083bd0cd212b2059c2bf001a0af403a82b9056602cc08291bd12f625a449a81cd03d902ce15f800d057a01ec03a846d0d5a168415c80b3070a0ef404f8161069e10fc93c40b3868e02cc447d35f110102ce0068075016622064c588f50232233a42fcbc30a562efa42cc55b0ac2289a3fdc5bd22b11fd62d3862e8fd7292431446f18b56005c37847b3a64a07b21c3ce2921be07b40e1829b1eea09e40a6897b070e234a3b3c5c321f91cde1588321052d1c0e2e181ec8de71b3c30846f189c61212287c50f0b42169c0de81bb0c76184436786288d9b10b40b046bf802e070c0a19335029119a62d58017269e0e62333c1c31ec618d62de8fac8b27070c02680570b25173e22e80be8b2f070c02681e50b27) (q (ReplayFast.packedGroup 6 0x297c2be80c70eae1e945ae85670ada15ac5ed8be317aa1b0489f40cd85ee0bec1788bcf05fa2bbc0cb85810a9a15fc0398bd1036a0b740668a5d01ee2d74182810f113a05640cf857d08962f540b7856317c62a045ed419f85ee0bec1788bcf05fa2bbc0cb85810afe2f443978be302de2f545ec8389072a349a0acc2fb05ee13445ec410f85ba0d243d48757030a1e9404980c7021903de0cb81b50ace15b42b58bdb17c62f545ec86c10e5e0c1c3e287e3059d033617b82fb05e22f3c17e8aef032e15340398bd1036a0d1c22c80cd01ee2a3426f810f16ba159c2b6856b17b62f8c5ea8bd90d821cbc1838389107e1d54400889b075616e438c410f8b0215342bf8305021e03445ea816f17c62f6439781291919043e0cf87af0f561d4c3f68339020103de17e82fb05ee2bbc1788bcf00e62f441a380cd08b215340da8349021e2d740ac80f7077e1eba087c5810a9a159c2b686eb17b62f8c5ec8bcd0d821cbc18384d1112628ba07bc4590b0215342bf81b501a205645ea87ab02de2f8c5ec872f09a21fb2066c581012b013402c815f151901ce17e82fb05ee2bbc1788bcf068e0b74039810f14ba0f5c0b08197087e0614049809b17a60254026815f14b20dd45ce8705082d025616e82f705f60bc45e782fd15de06d4039810f14ba0f5c0b08197087e061404a809b17a603342a680f717c615b40b78b5d17aa0c140cf844f0f5e1d4c1e38a5717ba187c5e540f785ba0bdc17d82f1179e0bf457781b500e6043c52e83d702c2065c21f8185012a026c5e980cd0a9a1cbc07b85670ac62d745ea8bd919b629b422787ab17be1fb426784d517ae067654686630be903de16e82f705f60bc45e782fd15de01cc0878a5d07ae05840cb843f030a026c5e980930a9a2f6c36080f70a0614141e4928323761c143808bd7092a403a07bc2fb05e20bdc5e783071062226c38d40cd804e024c0b0854d01ee06745ae85670ada15ac5ed8be317aa2f6418386c1019a114c41d88310fc6226c1668a2f257506760b0854d060a03445ea816f0ac62f645f18bdb0e5e1b04229883b106a20c43ab87ed1136067425c871888a7140c2828475079246ec5eb443f979e2bbc0b081970a9a1e7c90e87ab106a10fc2298b5d060a03440ce8bd502de158c5ec8be317b61b0438c84c10a05114e2a685670ada2f6c5f18307150110fe3cf88350f5648743d48bcf15de065c2a681b517b21e945ae85670ada15ac5ed8be317aa1cbc18386c10e32113c28184b70af90f5e17b82fb05fa0f5c57743bf8ea60f1c5ee82a78c061902087c2fd05f60bdc57783d705ee0bec23e82fd15de043c52c419782c605ac5ae856717b5043e17d82f70692043c08880711756013493c807302c211f454682fd068e0cf40cb83bf096a0dd45e986b717be1ccc270843f17560a9c2a68aef036a15f43c9815117b2048c0968129179a427c5ae43bf80e6058425283be887f11242218bd4877f10fc1de4197854e01cc0b0854d05f60bdc1a484ad24660dd432887050cc62f4c3208bdf17ba1ccc2e984e108a628340cb410f80e6058417b82fb08fa2a34049810f009a01c40828bab054e0bec17b82dd05fa2bbc1788bcf067a29d40c2879f0f461eac3c683bf16ba069c5ec812309aa05421dfc54d05f60bc417b8bcf060a06740948bd8821f01cc17b82fb08fa0d24087857302c225448f183be8ae701cc0b0808b05ee0bec17e8aef0016030c2b98a58877f10fc1df47a5860a067a2b9c43f246111f61a384eb08f901ce17e82fb05ee2bbc1788bcf068e0b742c485450a8214ec5e98bdb02d615cc3d2875314b2057c039804d00de2eac52e809b08aa08fc0814573830a026c52c8a5d08fb01bc0af43d789c613ac52c40f588761052070c2fb05ee03d45368bd505e22f3c18282fd15de058c39981b512a2254c16e83490a4215cc29785330a522f5c5e98bdb0ac60f5c0b08bd909ce138c5468bd102520aac0ce87ad0f561e343f388df009a016452e8111021e02bc05580e100362f2c23e82370a2a2f74380931c81eb0bec17882f7179e0c1417e8aef02c6160c2c880f50a6614a45e98bdb037611a4233845d17a229745ee8bd50ba203440cf93e30f5d03d622382fb05e20bdc17e8aef0e6606d437280f50f56053c3f640f5888e1ccc0da80f5107347ec3f7814f89a62f6207acbcf060a058c0cf819d0082111c547848b0e660b740c2807f004e05643a38a8d10c620e4270814f141a03d44398a5d08de11b45ee8bd10ba2195c3524a8f8e6606d45eb84d90afa1d5c0ac8a5895031b0438d4a6d85ee0bec5ec82fb05e20bdc5e7830505fa2bbc0b18733036a0d1c1a484d3151e1eac54087ed089a11245364a8186920d1c17b82fb05fa2bbc1788bcf02c60c1454787ad105a134c19e852f0a522f5c5ed8a810b02139c2718a8d17a204a41c484cb0cf219f45f186cf0e552a0617d82f705fa2bbc2948bdb0a422a040b04a8f89a61ccc0da819f033a031c068812302522974546810f00da01340378bab17a2175c22583890756200c420852f26322f5a540c2fb05e20bdc5e7830505fa2bbc0b1856517b22f8c33e91ff11361ec40ce8123026604a45e68b8515191ace33186b294eb058c0b58b5d17b6159c0d64a6d97a61d465ee8603263905665e7830502c606cc1a382dd069206740cf8123018e) (ReplayFast.packedGroup 6 0x133c5ec409580e60bec17b80cd17ba11ac5e8809509ba137c0ce8bde812b0bf417d82f715de01cc0668bdd08ce2f4c299846f14ba026c2308bd508d62f442c8844705e22f3c1a382dd067a0254070814f100e0d941d4838917b1053e19e82dd05ee0bec1788bcf05fa2bbc0398447019a2f742378a5d08ce2f4c04d8533068e16442358bd1012a03842308bd5036a2e6c3318bdf0e661f145ec40e18f5206340c280fd018e29d2066c0730b22111c17e82fb05ee2bbc0da83470e6a03345ed852901c211a4232845d14ba2f445ea855117b213441c4883f100202541d483ab06ca17445cd866317bd038617d82f7019a2f6c070854f17b1038617d82f717a60bc45e782fd15de03345ed816b0a521cd40398447036a0b740708bdf029e297404d88390309053e17b82fb05e22f3c17e8aef00e6111c2c88735019a2f6c0a78be302d614a42c581b512a2254c236846317a22f5426e85d107961d543f6885b106a37442808bcb08e6189432e84ae829f0bec17882f7179e0bf457780cd17b605ac29480730b22162c1a383070d82154c0a78bdf0cc61acc33c8719112a20dc2818473095d053e2a982fb05e20bdc5e786c1060e0bf457785290e6a01cc22381b50e36226c0a78754819b01cc17e82fb05ee2bbc1788bcf01c22f7c06686b90d9e2f8c183819717a614cc0ac8bd8832f111c234846508ba29745e88bd5048617442ae9052819b0bec17b80e117be01cc2c184470b160cf4066846908ca117452e8bd117aa090c26e85d1032e1c242f283f50c7214544298473104a2f641c48557098a19e433e872b17c5065e03985830b16146c17d82f7019a25444a983d90cb9033617d82f701c20bf45778bd30a66033433582fb05ee2f7c03985830b1625444a9833d17b205645f1872b1b7a178428d415989a61cd4039844705fa0bec17b8aef036a0bc41d78bce819b0bec31880730b161c2406685b3173503860398591068e043a066c5d90c2901ce17b82fb05fa2bbc1a380730a5e2f5c0668bdf09ca043a066c2fb05e20bdc0668be305fa2bbc039852917b614bc5eb853317a615bc290834901c22d742b3816109c6139c546875105562f445ec867d179e0c1c195875910d1033617d82f705fa2bbc039852917b614cc5e9852f17ae0d2416d84e309ca139c5e88bdf151a1d44155833d05f60bdc17e8aef0a522f6c2b286cf0e5619e42978bd70aea25444a985d106561cec438823710ae2f2c31986250bca1974107407385fa0bec17b8aef05e22f3c1a382dd00e62f440668159032e2f7416681610a821c1c29d86b717b62f7c2e8819b054e2f52166c2fb05ee0bf4577833908a60bec17b833917ae13341668be300e62f440cb8bdd08ae03340ac82fd15de06d419e8bdf0ba20efc3aa87ed10e6216c41a8bd907ae1cac33c8637066e1a8a1ebc2fd05f60bdc57782f1179e1ae43678bdb02d6363a1dfc2fb05ee01cc0cb8bdd06720b345f18bd905f60bdc5e88bdf0ba20bf457781b505ba0cf42ab855b09de2f545ae8627179608dc9258a4917990ce617d82f7059a2f8c0398bd1032e2f7422b80cd067a139419c84e717b22f7c3678a8d0ba21cac33c873b0f8e08dc2ab8bcb0c4e2f52166c2fb05ee065c5ee80cd00e62f441668161077e13945ef85d107ad0efe06682cd02c2133417d82f700e62f440cb8bdd08ae056417e8aef08a62f7c2e8843f077e17940da875510b618ca229c4ed14b10b360ac82fb05ee01cc5e882fd15de0bc45e782dd069215142a0853b17a62f5c5ed84d7059910fe17d82f700e62f4426e80cd02b20bf457782f1179e0b741a4843f02c2151429d8bd3059a2f6a21fc2fb05ee0bc45e7830700e62f4426e819717ba115c0ac82fd15de06d42c48bd90ab219f43aa889b10e61c6434f86b90ca21c221ebc2fb05ee01cc5e8819717ba115c066854102c22f6427385590cfa1f1c54643af860e156433e924483370bec17b807317a2065c5ee8457019a056417e8aef05e22f3c1a382dd069205842a2854117a62f5c1b384d7059a2f8c3138bcb0336216c3f283ad14b201340af433985f60bdc0398bd1032e2f7422b82fd15de0bc416e834917b2139c1d78a8c854f2f5c26b8457036a05ac2a887550afa216c3d487bf272206145d58a5d14b2024c036922e832f0bec17b807306920a9c5f1861d032e190417d82f717ae2f545e886030bfa2f4c1be836717b20e541c490e2832f0bec17b807317a20a9c5f180cd0c3a2f542258619032e2f7c26e815905fa2bbc0da895112a60d2419e854102c22f642738a8d0c82155c38085fd107e1cac2d7882d0cf21a444fc8bcc854f0bec17b834906720a9c5e9433985f60bdc19c83bf8ab22f6219cc2fb05ee01cc5e8845105e22f3c183819717be13740ac82fd15de06d43f6921d23fa19f45ec42cd88a206d40b586c10b0e154c52f8bd50afa031c3d487570f4a06145ae809b01be29720cfc553258d065e17d82f705fa2bbc1a383490c821c1435b85f509ca29620acc2f705f625444a987350e5e1ccc5ee8be317be0d2407b83470c82176438285af0d161ac207bc5fd0c81033617d82f700e62f4417e8aef05e22f3c16e83490afe16040cb80cd17a6056407b872f17c605bc2b28bd517b60f2c8948d2882b3160417d82f7068e135c26e8bd717be043e33186b681ef11440cb854d036a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19e419480c10b3a190c325868b0d1a17d40d885e50c0606141a382fd0d6e133427284e906fa015422940738e5e15649228307061a2c7202acd4f05fa0bc403980550a05114e2298c4a8a072c541acc119153d015602a8b1b161e2c3439785590f460d6202ac5030e5e156408c8a9b1532029402a4453953a30dc5898c1318a630ac0db8533061a0cee397855906750d66295833b88a249120c2c1b10c0a17d4194870d0b1215042a48d830d6e061452c8aee830b1c342a08549030a2a22164c30d0e3906160d8860305921c3429085410a920d6411c85050cf2061458b8b15162629dc5848553099e11d4186812d23fa0b5622984c8830b1cbc14f833f0cf206d417280a50676061416a87a30be64a8c08c889d189a154c8fe45f3954205ac54b433b8e5e0a7c19f87a7067649fc3d1450598a62c6c281c11915490d665878c3705af046454d40c1818206c4167c5f306b106c632083490e150306194819f0cc2198c8eb85af068208bc1a482510496095c2f985f70af24db430c8c850c3606c40608bd30cf230ec16b8c1d186a0c1c36091ff112a1f7c1678b0e81830304529867905ae140c28286590796307c1e58553060e1b048fe88950fbe2c44167c2df02d60b3a32cce85014a02745234505988a14141838311181114168ff88990ea6112458b8a671806029406980fe8a072f6c33c8553179e0c1c360865923fa225441b85050a060f2c5f9847517e119660b58aee8aef16f48d141b1818230fc5288c5f18920f2c742419f8e1e067c35a86b10b1219642d785f30c820d242ef8664833f1c3c1a78347053e0afc15c82bd056619042f285f30c0618142d786590f861abc2c484cd09ca1c340d8837d0d721b2c32686d30ee2067c2bb8c29176a30cc61f8c5f1832314c62c82df060208e4228852506ce153c23a8d910fe115de0db8aa4833f1e4c0cf85590e5e1e8c38d889b0aee1e845d98baf0a4a15ee22887548aef06dc2bb857b152a2a6c54e83670f3d1e8611c85590f461c6c44e872f25460b7c54b805d0f411e8e183830d18151e862ac872f0e36225c44e878d2546054416f812d1815067e397819f0472315461c8a9f1846154c2928451036e0c1c16f87f0833f1cbc5db8bbf10be2a2c5e2830d08a206dc0cf4793985a1cbc2ac8c0d18362eb454c830d05be08e40db921e8ee32f8c3c98a590ee11e4e5e88bd90f262f4a3cfc5590e5e0c343438d9924891e4e95c80930ab21cbc228805517ca2a445fa830d0d0e06dc292924480ab11446a7883d0a5601523b8caf115ee2bd45808a5315f62be418684511a9e1cbc2ac868724891c3e33080f7069e1ac2332c70d0e1e196467c45f78a8a17dc387426385721994131471986261c623afd2c103ce3b4c43243f387e605821e0ce2106ca37e40f681c31c4e07dc1e081e7073e24f23acc6450b624cca3abc00b05261a5c6b281448c9f19142ed864e884f109c96947499c5216e471346cd892a1d221e9c3e5178e0f4a2e5c2cb011213fc1ea85cb101911b60c182d8823b117c23680e8817316f4713400180020e4a032c3fd07bd018e21e86cc800302e46aa930319920084000875f0efa2a1a000c397036e06e41cd811d00ca000403147518a7e0582383c54702c104763838d3281731d446ad802f023a1e0405c47519a6600c4974811d89260472383c1eb1ad91ace2ef92010c5e092c9db46a38b7238c234fc031004a37e2348c0c106f6185a335c36124cd19763268363240918e601780211c7118de27e84ff220118ce2df91128c4b164491045fd8ace15f428c8333011e039429c83dc827309f409c4587848a084c99e82108afb159c67d4575891215ce2428399275e158c29b938502c1154642581e509e50ea603783a8895306dc25442d985d60b62294c4550f4114062ab84d5036e112c1c487ed104a131a26fc56308ba058226ec4e50d2d12e619e8349045912de1ab885c88fb00bc94d41fb848e08b419f81fa88a720b444b443f80f601d423683bc86e70dc41b983e71cb50f5e1d081e511090efe1f5820714850ebe1d381eb110902de2ce80b71b8503262ce80c909110eb61cc93af02dd0eae2898486875309249b9437f864e291219cc255055e03ca19bc71f0bbe18aa195c44b14250b362b080d71b9d0a9e8fe87cf043d083e1d98394833b0c94395415d894205720cdc611275618520cbc27b257506360f391c882bb1204241859d25d9056621992d3094212746398160829f0d8c1b08d37139224bc48481631f6904ee9c89275078d040e00c856b0285038617493d8819b157404dc44b0ea902560da85290ea901ce17d82f705fa0d1c57781b500e6111c2c8809517ae14bc066809b14ba11bc236846308d22f745e88bd517a61cd41b38a5902be04ec026806d10822eac40185d50759026e04a807305ee0bec17e82f101e20cf416e8347179e2bbc0668bd70a5e164422381b514b2057c026810317ba11ac230846717a20dfc5ea8bd301820d9c09d809b19ca03842be410394b20d1c2c8815f009a0574091833d05ba2f3c0668bd70a5e111c0da87350206026c5e9846508ba2f445ea813b0fda2104412880317b20e241d48493098d04ee2ab8bd88207090c39a8bd70a5e160c223858b036a254c07081030afa1dc48fd818502c605ac53a8b5d17b604ec5ec923b0aae10ac5ea40cd97ae) (ReplayFast.packedGroup 6 0x16a41b182b30c0e025433b86b10d6e17e426b85890b02133412b8517247a19e42cf85a90cee0d8c1ae8a530a92053c6a7899f0032003c00a837305e210244c18451130d0bc617f83070626070448d414f8032003c00a89d713d6285450b8a0f124a114435d87f2812b095432082b30c0e0d741af82bd00aa122c27292f50ee61ad417883a70a4215fc29b84d70a86025414982cc812b0af435a85490cf219442f2814f05fe267c397837323fa225444d926111ee038451289e513ee28d422884d101290dce2a98561125d053e15e86b5079e19e432881ff06c60d741af836103be083407981c105ba0e8c0a78d3f1cba00b48ea925d0f7619643fe8bc906e601243a383cd22050dce1af836106e63e822a4c31f03ea0a4c0d54543857a139435a84d70cc9140e1af836101be111227ac50910b9135e15e868f0c3e077416643a3946a272451c8a1b07463ff21d3c2550566190430384e506be0d7497a8363001e3fea1d1c9c9060e28e2178c363001e150c7fd42b38b3e095432085d900aa185c159859f0b5219dc2f942b386c60d7429f84e50959095e2d486990d6101561d182f100aa0af412a818516ee03ca02ac055001e0e9c27484ed06c20d741488605002a01ec159825702220dec06142b3874e13b42748055001e01ec13184e507460bc41b0835d0522181400a80bf09ae4acc4c689830566003c03d850285670acc00e81d909e90e9e1d183a704d1140e0ed84f589ea232c08c88f089eb0d741af81b109ea25bc71d44f580b6017445044d78d5a260a1d3c3a700aa0d741b1866306be0ef41b0829104c6169435c872309ea1be49b18641253e0d3c35a8679130626344c3899f122a135c228852b0fe513d61d387230a9a01541ae83630cc60d7c1de83610522098c35786b70cf20acc4c1898d130e267c4be8d4f09ae1144295830d08110e9e0b083a70df61bfc35b834f0c810e9e02a860506c20d7414881610a920d8c33182630a760d7c1de8015001e030c1b1835d06c2260c4c6898712a623dc4ca84d708a20d9c0528d4319ca3a6c74e84f50fb50e8e02a836106ba0a4413183630bee198c36585510746058429d86fb0cc10e8e02a836106ba0a441b185f70cc61b2c87485510bee180c02a800f06be0d741de83a300f2095c32086f90c361ad439385030c32098c2d283a7063a18bc2b1865913290e8e2fb805506c20d7414883630cc61b2c301861904c60d7c87486d307462482369c35d06be1b4c2dd8e348da707ac49b461b80aa0d742fb86030c32098c1af800f057e0acc30d86d28aa301541b0835d05220d8c2fb86630d96180c1af8263001e17d435b843f0566076c1d3898d126e154471d46638cc6150425542918a8a0a42369c2bf05661b4a365c05504c61ab430c4603857a09546c181850d6a140c113860303b9181612886050c811ab64c68367130d0e9e02a82630c3217dc36581610d5a1b4c9be87270cc90e8e1ae835f07460e9c82046d383b6003c1ae835f087e06c449b46ad8bee1b2c0b0861904c6015435686d306c60d8432c833313291b4e2d485a50e461b8c2b1862e8d9718642fb826300aa14ec4ca86590df60d5c357465986c60d741af83610cb11ab630c80550bee098c30f800f06ba0d7c332937d0c3710fc30d46658b521a6232ccd3f073e397230cc05506be0d742fb83bd04c6260a301c2b304aa140c14781848bef18642fb84e909ca16042c4805504c60d8c1ae83611306263432c82550c82180c37c89870a2a0d9c330cd3f1329196602a84ed04c6234427489830d5a0d741af800f00f624dc02e89210c3619640ec824b063a140a32cc01915960a6a30dc8d1126e01744c8801906ba0d7c0a2897d03b604b44b78df08c3317dc13180550032003c27484ed09ca16241b1835d0d6234b415e82b30c0601ec0ed8145130626444c688d1130e25f449b8367025a15446f545f784c6015427286a70be70d8c1ae80c11319141631e80f288131cbc922405580aa098e17b8262865310dc9b242918c06104202ac05505220ca420484ed119d102602b809f08110ca602b809f0652102635a872702c10ca60e18057059a24d4272898b02960034274807b002e015c0e183290d622b2c204805d130110260e1829b11f626144d4897a8653052c00684e900f616842728383002e16ac24281c30d1e1a9c0a2850b109626144bd827911f50a4602a81c300ae0b342d58017001a168419482910296102427284e90d4e12141cb838300f61414285898b130213cc4b78e3b09263912285c00d0b420e0c0e1805d0aa22752282c00d0b420e0c00b85ab090a03044a1440980ae043c1bd88f50232262a148c05508120a442fa4409919e0152166c25503e90a462d583290d3219e402b809f0d4e198c0b0854d0812048c148850304ae092c454898f131626744678969099e1bac1888913271a0b343d68989105a158c26484751325140e320870501e510262c688ce8653015c00b81c326fa1ad435892191596233c1cb898f03860a6c194812d12f50ca60e1829b12f626743438fad0b763e72167c5a726c906c60cf8921074e0e84828419f9bfa411c0f49014830b0af40fa40f78a56135c4208815107903062858409222101560cf80550c9203041a4834f01ee1adc2c482cf0e2103de02a819f0cc248b2060c055033e03dc9164055833e)) (q (ReplayFast.packedGroup 6 0x13a435385b1030a02ac2c087590cee03841cb81cb0c8e194426685890bca038c31081d7044e08a407982dd03f20b241718c63036e1cc429682e918662234624855701350b8e07982dd050a303460b872f036e14b4174888d019a3042142c687061a0a8c09682b30fba0a12164c2c905c62a9c55b82b3247e0ba2171c55905c6220c1748ab1158a0acc28a88990792206c16b8aba85d314b437b42e38ab2487440c82b315522abc1c4844b0a2a0f2420f42c9958e2b246198abd0a2a14b437b85570712112c1e4858f11050ace34382c883f303cc16e852308ea07e4631872f05662adc5588abb0d0e0e248c842b3856630c42808c468567048c094812d035e2e0a0fcc54f08ea148c39881f9110622244469261243a20a424d82e318660ba43aa84a91b420e2455e40e38bb2185c0e584cd0bca4a040ee81fd01c6148c23a854f027e0acc39881f911062224446921d1052126c1718c3305d2046c3aa42e9873a0e948c642e38a9e1aec3428714856711d463182b306b61cf2159cc270d82445209fc2dd01e60c5409f8be105be309a09fc2e705c62f3a071c0e318ba0b9c5ed40e398ba13342f287310a5a1bdc44192610f9230bc5508c0318be2f6c0db8311046215643f7821f08b2031c533862508060432055c2550b0219042d887590cee038432385d90c2e162405581d7250207f4625813f01c6313209fcc5105ce2f5a071cc5318a2153c12a86410ca2179435d81f91106487439c871b05fe0c4414c8b67027e038a0fec5810b124d02071c2550c8216c433b92810b56176430b81fd063e1624159843b0e9e038c8fa8412856716040d640ab84aa19042ec861726ba077431081fd19f6051c159810d015e02ac08a900685670d6403b8033006a0aca16bc3890896107a159c4130a320f820e0c129025a2dfa070c61f26ce077205ac255057a360c35a85b1016901ce00782550c820af430080e100e613346c180b50d69038612a82bd243217e405ac643012901ce12a86410c0e180400785e5057a0154039865101c2070433b86430d6a16249be80b505e2314461b8a9d1856312c589873105d21bdc0db8451111a1d542ac855718a6187462041c1857a196c04a415198a230dc5b98c2b18a614c42b0845108110386039865104aa190430386010bb2179415e8055091619dc1be87590c86191c9be86b50b1216040a880b504d2038205ac2f9016a063a070c1c1036a122c178811915362a8c54c8a9f0e6203842288367111222343aa88290976126a0e0c48b05e22c540e0936716361cbc2ac8b0f16322c3453b8b0b08a20b8c63e84a883832c5458486871636187415985150669054615e807300aa09543208601091619dc32186b50b0216249be86470eb2181c1be85d902a20bfc07981f505f207040ee86210566145416b41c184aa0bfc07982f90b021cac0e083a306760464549831115490cee58d830706222c120a8c2bd00e6015412a86410c02122c33b86430d6a16042c4937d0c8e1d6430385d902a214641cb936707860be40c78b9f074e0cea1e1c05504aa19043008073091619dc321815126fa181c17642d785ae0cd21d3c1fd0e9e08421d1c32d00390cee2ec8625033218ba176c48b05e2046c176811907462a7a176c48b05e22c6c58a83a706e502d605880b500ee07f20a8c2bd00e6015412a86410c02122c33b86430d6a16042c4937d0c8e1d64303837d0bb20544395861d067a0acc28a82d7057a1ad42c485810a2a0cd4176818e866b2c3c58b8db716190b5e08c8a9b154236dc54c42b38a320f6a0a8c5810b12095432086070c02122c1be85190bca07f4026833b02a20acc19a8c59186611d41b3917c85670cec0a8833518bd01ce12a86410c0e180400785e5057a01542fa86b10d6e1dcc33c85890b020df404a86490c961a2c346851903fa013403982f901e60bfc15982d70677148c296852b19350b5e0a882d7066b0cd454f8aa1153211d449383a2866b06dc198857108a247f46168c0d185e225c23a812d10650cc63978373248a154c62a42d798c61cc45528c5f18b230cc60c81b708a204b45254151987e30f461d85530d7647f444a889724c21e3437a833118722a6c607812d02a10ace61b82f901e60bfc2f282d7066a0acc058818e866b0cd46538ca519522afc3988553036e491219acc530ab20dcc8fe81b7066a22545608ac324c21aec37a42d78a4a14c46554257836606dc542407384aa190430385890b0214640fe804d0c020df452982d700e6070418c82ff04ae2c6c58a855906e647f444b878d161a114458f8a7b149a2b52039c33b1a9e2c6c58a8073074f2c3c2288b0c86770e9c53e8b3d168e2d3459c81b706750b5e12a86410c0e18041be82d705fe070406083a7874e0c041838c6e874f31fc1868c6485af095432085890b02146416b82ed07864d7416643a395362a6419d8aa485db083465181f485af181c52984530c0e09540fe858105ae01dc005803303ea08449ae82ed03c22b421acc00900ed0b5e1ac82d7036a0e8c1b98c5f18c629a42a7873105d214a21d1c4510745053e228814e874730cc531845506e7156420442f185e20dcc296852f16810dce1788b3d0a6a3262178c52b0a6214cc5a542b388a211545374257836606dc6a78a84829f0d9c1f6409594e6324a007c2550c820af402a83610b3e) (ReplayFast.packedGroup 6 0x15c2d585a108ca0b4417586b705920dd433b42f18b4e16ac34c86dd062a0b44175899c85db13441c4844b0f061fb2174c5eb0bda28f2171c9fb1246281c26887f285ab47dc2d385ab0dba1a6418a805711ae1b6c41085a10c2e005c0a184ed0386004c168834905aa1904230846f01d21aca16ac09f03860cdc900822d0ac60ae6217816085670bbc16842998a6214cc486416b894605ac0b1892c851f1cd43998a3a8363070c0d8828f03d6079484e428f838638ec4b7892084ab159c90741258322242c09988d280c3191437c87590b6219c403082b92759018632286f90bb60494030836106c6095414c856d051e1b849e28516851f0954092806106c20d8c14c83270bb616c437c86130c8a19c43ac82b9051d0a66327853920b5095632285b10df219c42ed861300c200643ac82b90566095416a86dd06421a3c14c42d585d60c5400e83391b290ace2ed86f90c8a05240a184ed05661b7431e82d885671a3c99c425584aa0aca164c4e907790ace030836306c2049415985390a2d0ace2ed85b10df2184c32286710eb20ae416a42558b621be432286710eb20ae42c087230d321ad20c1c4c1050226b2030c12500c2193c3ac86f90bb6191436e82eb030611cc1594061830604942ed85b10df2184c23383e30c8a19c43ac82b9059214e42b2816109da13a43538e3f0ff216bc30e87250c7a0e0c0e1839903ea03cc565807b05ea095417184bf09822a0c8b78061232d0b8e17184bd255e37b47cc8f8b03d61cb2171cdf31e9e3eb47c982d7804a0eba164c5db0b621be430982b90591060e2ed85b10df2184c32286710eb20ae40c182d58c9e0b269d2831b051f0bac28241838b6219142ed85af013e070c0c18e3f090a049437c8759051e1b7417582b385a20a1418b9280851f191471f84850bb616c43fc81250df2184c23383e30ce21d6415c856502c213b427486a7059a01ec1c18397159618e41478feb0986391c83191b1075e45f2147cf491eb63e5c7c683d71bdd0a1629c85632435095e7ce8fa308363af20e4c68705aa0aca0c1c1250bb616c437c861308ce191433887590572060c29c81c902c2159436e82eb04c107262ed85b10df21914338875909da072417a85af04ab28244708119120907263ac86450b621be40e441838572193c9d2831b05d6060c079423180ba089e0cf8e3b03ce38320fec20704ba00a464741f98bc6144c1ed41dd87f616cc30684e30709075e34793668383164c1cb418589fa485c9c34151978246fa0a7c2b72631051e7ae835f0b763d5a08dc02f005a4052071c5830bc20ca2070c08b020a210a05ac1c306be082400d40ab869a3b52051c1bf0709026e1b1864b1925025601192be80e701cc7c884931f4d01ce24a84991f19003e02a82bd04aa19042f2800f00e602d42c084cd09ca13b4274809b0d6219e405580a30ab2038c0e58397029e025431081d7044e08a433d80f7035e038412b811b15562ae455a8a8505660e24099813f912e20b4265411b850a07046368b7f18d20c4c225838906e63e6c3748f9e81c303cc29680f7035e0b742ac80e123fa225444b9261105a1bd435e8b6d099609a45d240f7835a051a070c2690f4502560a780e303960af435880ab0146156439784d70cf202d427484ed09ca13342c085e504aa0384197868d027e0a3c04a80f30bfe046c0a8818506220c1c5e58bfb17fa2fe422880f705de029458141858a5a046c2ac91fd0812225493086f50d7a07740c28c1c83bb114460d818585de0bb20a8c55917fe1cbc18891fd1136061411882a7018e06bc0a8418597da2fac298857a829f02d427480e3072e072c15e86b10156028c2ac84d70cf213b427285e504aa061494080e1065e1a3414780950bfe053c0638be1180a0c4411882a6829f15642c08625035e0f24628814f23fa0c4c1888b6a829f22544098c31187a14ac0a741858396075c60b82851545038e15e82cc81470af435884d718c60af435884d7016a13b455282bd0d6202ac26b80b509ca314c0db8731057a1ac426b8679016a13a426685810b1217942968be318660b9c05186211892155c1c4844b09521fb49308819104a1bd416b84c50d720f2423984750a2a317a051c2bd0d62135c12a85e517c602d42748c330b02077c9408c0704620384136868d012a16cc2ff935303ea30fc02681cb065e0a3c22880f301462de4071830318520bbc93540a386ce11440db87310ab604a407b8f431ef2028c5b240e3835e031c06f821f14d21f343bb810081c307740c240ab89ae31640558c56819b048c0d540ab816a133427284ed09d22a7c33c8255019a03846258255016a139406681b70cf213342c085890bca14b45ec82e70462038c2b8856106622dd405586f5247e1c5a055c6b90d7a02ac61140e3816a13a461681b70e5e19e42668255057a47f4922889d08a24a8c61c82a30bfe3054346809481c306dc3978c4b0a5a30b46008621188615742259244819b0af417f830d062203cc60a832d180102ae9328dc30a31026e12a8641001e02d427484ed09ca160403982bd00aa16c435386770eb2061432380e10156026c54f85e50ca231642ec85b10c2e315c0db872f099a14b45ec8c2d05ce0ba4441888d243a0334621862103fa300462a83110aa61aec38d409b80aa0af4007807304aa190405a84e509da))) (q (q (ReplayFast.packedGroup 6 0x3aa087c279207a079c8ac40b18246060c2618281209e46340f3893880e301c42c880b100ae043c35a434d8a621cd42f393450de90cd67ac841b1d710bae02b82ea86370034237830588d601e2175c1c3059902c6058866d0f65043e38f810e83e3004c073846301dd02c60878017038619e405881490e6e050a058c67900e24ebc058810f0b56005c0e1829b063611cc97584850db20bac09284c3060a0cd40f88fe9122e26840b188f8866b09f448b89a111f2058c7ec4305a7860d1c98c42eb8cf21a240e1829b0026245c4d082eb134e189c231896b1156039c0678eba85d7245c18281c3066a3aec06b82ea866b245c2ad8013018e04740d089a30f5a13441c4882d098d0c6e33c81c300e24ebc19a80b085d703444b588ab064a078e124822c80e302c42d5801703860bac0a4807103c60e5c18d84ed24fa1a5c19685c106610cee2d5801724fa070c19ac5c106590cc62d584ed0d2e070c00b927d072e1d9c196c8b1065a42b425f90be86370c6c087432d8982130c852428184f60a044e741e380e2043c04f84eb03c50ca60e188b113a6199a18dc09f03c50c1e329886a85ff3ea413d8f7e83c71c8c0b0407181620bac09280170292043c04f85ab001a16840e1807100ae078c39081610d4e1374274848507060aac03981f705f2250a0f1c057024a005c0a485ab001a16840e1921925621ad41cb84e511620e0c15581f705f2078c49e895d1bd10aae00681c31f81078e0e181f705f224e4464893d112209ec47383a11f2501c605882eb024a005c0a485ab03861a5c0f1807103ee24e4488894b09a61a0c1528f63055621a4350865104ce24d2155c55b104a170c26540718b560bac34b80b1024a005c0a481c300e23d8c2dc8f5c80e316ac17586970162049400b81490c6a01340f182eb0162049400b8149021e0c1c18b831b139e09ec48b88d3136e24e42ad84d50556237c038928905fd0c6e04f83b707590c5e00b92eb0de206f2183c2eb03c60c1c0588125002e052408785ab001a16840e1839700f601dc12981f5056a0c5c7bd8f81097a3dfc97584850d9e122c339875f1f090c5e13d897a860f01342d586970162049400b8149021e16840e18f4f1e823d2c13d891711a626dc49c855b09aa0aac46f869d0f123d343d582ff04a601c40fa8397056a4abc3398f490d9e4baa17fc9170386004c455938d12d60c94313824701d208b20f1c5ab05d61a5c0588125002e052400681df05f201ec17f8f3f002e052409282f9009a16ac34b81e703c63eb47c0827b122e234c4db84d511be1e4443986a50ca2099c4bd42ff802e0bac0a480b1021e027c0e182ff075a0584458856525d50bfe0e183b70de222c217cc1c3130a0c1c17f4125824a242c46342eb821e005c0e182f90562050c175430783ca23a217fc1c3130a3cf40f48f4a85f3043c190809f0b56005c0e18295052e050c390868f02c213ac93e84e702aa0e5c178c4a705b3102c49a81b18b4200341c189810b4216ac33a81b11316266424c84930bae46ba058c10f002e02c40a481c30642050c158871f052d05960e1816503d207ac763416583863b440f28edc8163043c38f81c3053626b40588a2102ca0b64176c1ed04f63dd216cc0b1144205940e18f870b823d4a0b2c1c3053626b449481270b1a23820a7c1b5135902c60e1829b135a02c40b289c51252043c176814f0d9e286416c81710881053e4c78a231252070c14d89ad024e238434d89c50b5616840a786ef141219c4482865302c611047f742ed816205944e2892905da263c37788c512090bb60e1829b135a2714494898f0dde24140b182e19e6a09ec79d40b1925205944e28305021e16ac006834f068e015c51082ed11c2263c15682b5135a242c34b894505ea0bc417082df120a257c10880b100ea101a17ac233048225cc30f8a1c85e31ccc4bb858485db0adc4c742d9938a24a40e18a1902e23fc479c82811f8d05961768929021e0c6c36c8a1902ca070c17882f505b226b217ac1ed0b5609b413c82810d2e437a178c1ed00ae235c4d682791fa90b6620e82d9131d0bb6494810f06361b6450c8f3702cb059416882ef12090bae38f829a821f043c2e081ec85c7274433e89cc85ab19f434189ba84c7290434389b683e3070c7bd8281210d04fe1cb84eb027d043e08787b2836b09e40f6413f813e07c2087c1b5027e47dc02b85ab0d32027c2d6801704c60c7446b814309da0b542b18161085248ec00b810f02850b562d58699027e098c18e85a719021b8a131c1b5027e47dc19b846100a906d62d586990b4e06d418e862e836b04fc8fb826300ae16ac34c867903861ae446b8123036a216417a899c836b47dc09f82631225043e2768057021d04fe8fb80570b561a6433c809f002e169c35c86dd0db60c5446b8123028613b416a84df07320bc415982eb05c60bb40da89e3144624c450284d1071204fc38c42ed91d6241417188db11fe1c64268813e85c715bc17141b585e2027c2d385ab0db647dc00b869900ae1b7418a88d7028613b416a84df073219e435c853505d606d4171c5710ab2157417189d8836b47dc2d385ab0dba1b6c34c8315002e015c46b814309da0b5404f84df07320bac29a81b505e21cbc091867903861ae417682f586261c6444d87b10342031c35942ed9252248c176891c85d7) (ReplayFast.packedGroup 6 0x7ce2d58693129e252c4528945119209fc49e867d00b2392202dc71f00b502ce47088d9016623320cdc90f12ad04062d085a70c2a029474589510b4e004c1ee81011d0a17ac1e58a02825b25242f58932814b027405288f2820327bc51585eb1d15027604e809902010276451809d1201040605288b281ff070c73d8e6f03ca374a052c24f014a229a036c1c304a601b40f940cd91e6236c4f440b1928a24cc4a080b31279016e03883270026082c11e80710202033402b805b147609dc1a3834f0162259410982110bca024c1a240b1819a015c02d8a3b04ee01c4193820b016227cc11d84652722278407f87bf04fd02c604e85eb0689016e13b81b9019a015c1478071064e082c1a3834f0b22111c04f8017001a004c096885b10ae1ddc02d83e3047e031c2178471054a02c426992eb0a1e1b3c10980bf031e0a6416340b1819a09dc096885b0eee016c11f80c7054a01c40c1842f07c6215c0dc8057051e0c9c10580b1068e0d3c9d78591088e003400982830336024c05f923703fe280c15b85570589066e1f181b9013e16842d3819b04221c441408531058f21042ab895b1406027491b42a5868e0d3c50e923701260274108895e8507027c26984d9095e282211fd36f00e1016e0968277019a01c4193820b068e0d3c11d805b12b227c410982110bca024c1a28101818e4dba02dc85b0eee214c40c84470b4e1174232862d237a031c02d80ff058e251207fc00d03860a9202dc347069e08fc07f81010126016c108895684772154930885b0eee09dc0388327041602c40668347088e027c0e185a70d7208ec141845d08ca18b48de80c701fe04040498099009a07dc0c788ef00b623fa163c941065624f2141c1ff013e00342d080130b4e27c405f86150e2227d42f482e70cbe1bd44808527244627ba096c27700e20c9c10580b1019a0d1c1a7809f025a28749c887e90ba217944ec82130e2211944af82e913d904b613b8071064e160c10580b1019a0d1c1a7859109a604b416382f5042608442f282830fd227c217ac96312b24e4423285d112ad0b1e1a38447013e08ec16393910fd235c42e885e50e2227d423289e2858f111c00681c30b4e27c422e84650c5a280c4ee91bd0712031c3bc8949054b0aec03b81f6825b09dc0668057051e01c4193820b01620d1c1a7812d054a0f8c1a3834f013e0adc3f485e70bca084c3888966856f0d1c1a785a10b4e258c51586f304250a961f1809f001a168400985a703fe027405f86150e220ba4745412d87c606e49d78447013e16ac00b800d0b42004c2d384f10a9e149424493a71082205415281ff013a02fc30a89e90e2204b4174836507e10a9604f82a50bca084c38889630bce259a152c5250b22111c04f87e912c6084404983f107de0d941e584ab1406284422f836713b909de0388327041602c413388a8841711bc10540b180e2004c058823d88c2187c075936e825b02741638276821f22e445388b5115e02ce1c489e8816319440668057053e0d1c1a793af088e16ac00b810f0d9e1be42448213016222e445f88c1114e134c11e80b30ba6229415782bb1156051444f8107825a0ca2059c5950d4902c608786f90d9e01c43688651019a0d1c1a78213002e16ac244805700e20c9c9d782a501660ab415b82b5028a279c30480c7016102ce1a3834f04260a9402b829f00e202cc4cc82f5054a0a7c02b899909a60a3c17c86830d4221d44a8810712fd0d364df846513790be62c1801712720aec8c942f58552265a059c99703860a6c09182b1055e0d1c1a7821300ae0a7c12180b313320aa626985d305521a92059c9e700ae0d3c22381c30b4e252c4a388c909a6153c17a80b31942117406393ba85eb06e402b828f088e169c35480590c5a250449e91bd08ca031c162893e85530d4c9c842a58372111c50e89c512be090c16f898f00ae288414f82ad056a26b44a283010ba647e2087c0cd00ae160c03883270b56005c2d08673055a0adc8c940b1802e0514058894b12722324341812d0ccd02c60e1832d05f202c408789b706b626d2105c5a708c6082c06e862c850316842d38615147a230c4fa828112cd033603880cd26dd0a0604e85eb13d209de75a84bd1d61082e0e185a708c6078c31641078602082a066c5910d6a03340e18071064e0a5c9d78447018e10bc08381f501e60b740c1861f01ba0a044d68a21128a287445c82a505ea174c1ad81b904ed0a0614781c305020aa44db8a3b1182429c1a64277a3f204ec13b878e86b31d4c40d885701fe108c1f487e8869b0d340f681b904820a840f381e9207a0f1c13993cc869b070c1ac42a9888e0aa41a689a70746280a154c2a9038622ac45f86830ba609046e090c724e645621a6c447069a11941b989a313ba0e8e341835a86e708fc1c4877886b7070c1ad434d8386004c2d383dd069a26941b989f0869b06e42ab84d30b06111c04f86b9058a0e8c367851708e60e9434189b5069a26e21d2c4d31a2a13242988825147a21a41e843a3838626c451583738d060d6e2e98359a18e41a40f2813a85030a3c22386b91272252c4a08949114a134c341855703720a04232893f069a253416286cf128d0b161628525259d0a0649e827f0712465a0c1c42f0026169c075846f0c59041e2178013020d03362c18071064e0332083c223020e)) (q (ReplayFast.packedGroup 6 0x4ea0d5c1b3036e231a0b9c00d00ee102a096c4610c5d04660c58880820f15840d040ff8e661712067c0170282244c4bd898b119e049c03940cd841609fa059c45d031602f2052c0e908860ae2038c919115a033c4b6405d8386078a02dc09f001a16840e1807100b60174066816102e6029427684e909ca02cc1c1831f052e1a9c09640b382e60334038809f0b56005c2d381e1028a0dfc6bc810708764b42052c07100ba19b407a817300b6027c0668161002e03fc13380b309d6356408c80a481ff01c402e866d01ea05cc02d809f019a05842d580170b42169c07f81ab0dfa4ca4130867509ce07840a2843b06fe4b420d5c5ab002e1684338867309ce098419e9192816701c402e866d01ea05cc02d809f019a058405980ff81fe041e2d3837f171606aa059c173019a01c404f85ab0b4e02cc08386dd0dc24dbc21d8516820f099c1cb807100ba19b407a817300b6027c0668161002e0c646bc919302aa139c16c40b380e202cc133839700e2017433680f502e6016c04f80cd02c206bc277810702aa0b620d7c17300b6027c066816100e216ac00b800d0b42169c27384b1028a0e041bf82850dc505ce02d809f019a058402e80710b56005c242927d0de2139433680f5028a0dfc10882ab070d055e19384ed0d1e464a096c2ab04ce07dc4c0898b126a233c42584f30462079c2498499235d04662d385ab00e20dfc0668d790dc606a402d809f02c216b400b9385086a48ea083c05b013e03340b084e709da129c02e807101ea263c19d8330814b16ac34b88cf014a263a080c523149503fe1cc8017028a356427684e702aa0bc207ac1c310fd033603885ab0b4e159c2b681af0db602ce18c8c8080bb01741a3833f00b601c404f9329035e05840ab81aa813b136c45285971191017602b8071067e005c1a39329035e464c157809d001a01ec15680b3126a260402e88ce8167266449a89810bae389a04ec09f068e01c419f8017265206bc8c982ad00b60584271831700ae027405980cd0182262a066c00d09c60d1c2d08385081a223a059c5ab0b421be433940b18b7a39f2052c10712f5027604e8347013e062a04ec347069e084c02b805b00e2027c2d5800d0b42070c00980a5019a0ab4058856b02c202cc12787110cea0864271807b01fe190405d81f309b6105c04e8172816702c406682ad014a016c03886b90166187404f856b02c203d427183470e2213341a7821300ae0a7c4a8899911ea24d44cd898b132e0b942e9811881eb0d1c04f8711001a0d3c109807b0c8203d407fc0df277102ce02d809f00e202c42b58161019a0ab40528347069e084c02b833f0b5600342d080130cea138c0d6807b01be190405d80b3013a3a2c6e684db025a24fa058c00d019a0ab40528347069e084c02b829f067e016c038809f0b56168400985a707324ca407f86510ce619d40d78161035a08642718641132e0b3c36783e10c5a104406e80bf0202043c05889f3055227b20d7c5ab0b4e159c2b686e281ff01c41a380cd055a02941a7821300b6027c388824f26de190407f41198a5e0c1a07fc00d0b4e18b406e807501eb004c00680bb12a223d449a8997133622a404c85e901fd03361a3833f00e216ac2d380cd067e01c400b9192814b0d1c038833f0b56169c05280cd8ace15b416886e2814b01c402d8017014a03341578145067e070c0d7810503ed03361a785a7021a037406f8cc2814b003400b82af028a16ac02b869703be0d1c1a78213067e016c03881c3002602ec052856b035e02cc04e837f04223a647388e7d1cbe09e440240b3813e03d2052c013001a0d1c1a7821301760cfc02d8071013e169c052841507c214440d540a58732004c0068347069e084c05d85ab00ae1a5c03881c3013a0dfc1088e7d0b863aaa02dc071013e005c00680130b06016c11e846108ce11bc23580b30476033419f8347049e0b4c38880bf047e02740528339232502960068077275e0292066c23d0c7e169c230805b00e2033408c86fd04ed046611e863f08de0034235823b00ee489c05984670b4e004c230805b275e01c42d586dd06320acc41080bd013a029605280b106863732066c23d001a11ac11d80b308ce16841c085a7002611841ee805b0b22160c04f85ad0b56005c06686db096a48ea066c46f001a11ac23385a1070211849d7809f002610043889309017e0bf405280cd02322e6c4c5423b847a02cc233846f00b601c404f826305020a0c200871105fa02740068467002611bc05f846b08c24ebc2d581c3059a17d418d80b10d2608ec1088eb31baa07ac73842838502098c11e846b08de119c230805b275e01c42d5800d0026169c36e8319165a0acc41080bd013a49c4741428184c608f42d3801308ce11841ee805b0b06027c2d685ab002e070c14086db24760b3418d93be8503098c11e863f00b601c437e85a708c209de5c580f284c702cc11e846b08de119c230805b275e027c2d5800d0386004c1a7834700ae0ac415d82130d26084405f80b1049e1c4411f809d1ce239f40f38eb2849f0d1c19f8bba816718ec11e40a58166237204ec09d014a256211fc09f0b56169c0c786fd05de1b7211ec05b0b0601c42d3862b0c5210bc67d423b83860c7c95442118422098c510421185aa289c33f89ac8417082c51d85d513c1082e2e985d713b9) (q (ReplayFast.packedGroup 6 0x14e407781a50a310eae2d0859f0b3a166c5c343a78dfe1bec2db43879642138c0b040b181620e1a1d2c13d01cd02c62dc80b087471ff423e439f867e06b21c3ce790b823aca064c04501910de602d922c86a700c49884317806619aa177cadb0f7907be3a1874b10161ffc9974135856a04d209ccadb1d8903de0f781d880cb3d247dd8fcf1d9d014e21c8160808b01141a98065205623b418b80650272014c07b8fb7261640dc2dc85bd072e0ecc17792a106f24a346f18eb7092a008401c882286f301943e0903c85df019480940f780ca0de47d98379062e019407b82ef06ef16f479e42ef86f20194089837681ef0e1c1bc8065027216d423982ef022a16e42de87d7203e096c13680f6870f0de44768065202d0de61bc831700ca445a1bcc06508e604542dc87c120610c5e18b806520410dde2de901886a70194812431780ca011481292a100ca0d4c18b940686b70b2c37384ff0d8d0d5e83585b920dd0c5e18b808927da0d4c0918331027216d4133930d00ca16741cb839926060ec41bc84190622056c24085cb170206f495d80211c0d0d4e0328ec9008204e4032835300424c0c6fc4353862e32ec03281390b6a167495d826d04fa076c7f69030862f23b4032902685cf10749db40d9886e0582032c0d900ca4f520d4d29f0351036606c80651fa905468aa85b922b9036606c806502723b8c0a88e1d076648aa0a8c065027216cc86d85b521ba0364771843521aa0544138849721b1036603281390b6a16cc18b90db21ba03640a8cf650226435c27d849502a21b342f6920681b304e403283170b66436c86c802d010a01040c99393092e1d043a191c505ce204470e876b0f2e07fc06c8e7e862f01949b440d9876603641ca841924b50c4618b804706210c5e18b8eb9007a375a18bc04300820c5a1a5c3b1072d0cc60d4856b07310b5616a915309fe450216ac4fb09fa452a169c0390f6d0196169806481ef16749f8926f25421a642fa872901ed019616a85bd00c90c5e01c8de48623010401d8dda85df022427d92a685cf02041734065a0f6019413c880503ca077c01680471fbe04e495d808926c20cc442688ed1c8501968058065103a209c3da84b280cb00b47ef8317062204e4022859b00220bbc95682f5239a49ec27881e50696461c0328ea4869704e42cd8011072e4c0c1bb83df1c850cc60918139072e4c0c1d8815a862f0c5c09c85b522310c5e2de82d4862304e42d991f124c604e216ac2d305a90bf604382f180720d5a169c2d305e223b409c92a1005a16d45a2886505fa04543e083112206441c880888722110c4641381390b6a0c446568ccc8623449417a911285fb04e408982fd1ed63aec044835700724c0c6f342fd85fa3ba4020808506ad0bf609c808906ae010401d93031bb90b4e17888ed25420bf40898f371fb60b4c75f42fd85e204543e082fb8f163f7a169c08705a50bc601681390b6a099c0228b4510ca0bc417e82fb1fb10bf602281390b6a43ec87b8113164e43d444390fc85f704e42da8267005a0114178859d1ed20bec0ef880504da09f490190fc85f701147b4928b03b63b9c13682e485e3011409c85b521f616cc87c800b002243fc3738fd904d20b2c0fe8c271d0615e438587090a8a0bec06142d5a81604e42da8267165e0b5483d9303254232ec94884971c110b5616a81390b6a41fa16acb2f092a0bc44138865195a0b5495692550cae13c437283cf1fa50bc601681390f021d3408f91cd20f6052c0ef81eb109a382216ac4950272209c43292df0caa1a049818397218e07dc1bc85cd176104e616a82f102710b560298fd6827304e4029833106220bf48398473010a4a74020835720450b4e020835682730b5417e82d30272014c02285bd212e23b484c8fc9195a16e43ec90a1062e09721a1ce590f3a32b218cc1e7005a472218bc2c105960b6485142d38272014c18b413985fa0d2c18c835306b610cc19883110686021c02990e700823f5c0c984fb027243bc1c382d31a264ffa1c3c2c105960b6487843738b723e4a1adc41906a50d5e01687b686a70e6418c434f805a408a1a5c31900a63d9c3e085b921dd0d0e02990e486772b6c8e6433180a6011495090e286534d74945826d03be201218dcedf25590c66029804521c50c5e2de909a8623014c77243078b7a421217ec05321a10be62dc913285eb13ec95642d98b3a166c16c42f18b7a0b52177c7b90faa1eec3bf849505d3367409042e7840e33ba172c041010a4aea170d2e50efa1b1216cd3f10e3e32bc1ab42d580a643a2169c4fb0f290b1e2de90e8858b141c0b042b98916018406042b780b60d7c159c64519f10aae339867709ca4ce2154c56b03c10a9e18f9346849309141248d08854b0a4c0a442a386220a9a080c4cf02010a7e7e6806081db0a8c07641c9853e0b8201fc55903910096012803e853f048c2204151892a054214cc08918cd0a461b08c84820f0c4c083428f8ad6140a142c46705210a0e32683aa85030c7c524427f80620dc213bc0372189098e29c84de849f044c1a5412f89c628fa000c0011acd0016002812e847f19146104027804e343a11ec0891f8908ee008822901dd05b62dd816c8463081c95542198ac6207a0a0c323063a0502105c2ad052d07ce2e190e2819b033471341e3840e3bba0d7c3a1073e) (ReplayFast.packedGroup 6 0x16c04f85ab002e49f401f816112c210a428d405d92fe244c0b88992807f16ac00b934e803b027c00e805d01a600fc04c821d1246058c4819235131100fe069803f00ba016c07c8333037627fa07cc05b1fce09a42d58017053a2624943887708a9034e00e805b0732108c02e82f301a63afc20d8fda81a7016c165910b08363bd201fc05d003a00fc0a582f300b6027c06980f907160b2c0f6910b1dea32ec20d9375072a2ef41cd8161261a0ed42a580a10cd200c41e640f981a6017400e805b1d7e3f6c20d83990845034e04f805b00ba146c4ff81bb013e016c02e851b12c102664ff814100bb169c00983e1003a00fc02d805d01c60e6428685650ace108c08682f30b56005c34c814902f6053c25f84c3222501762d3801307ba007402d809f03860fdc233846907ea119410a86c3072a108c08b84b9031e043c46d80990335007601f805b04d2004c2d389c1003a0f741f0805d12da03e407183f707ea034c24040f9803a004c2d383e100ba159431740e380b6027c2d580170a3249f40b040d383fe0e6400985a707ba0fdc23483f508ca043c06981e280bb169c009801d07c20f7402d8269138200fc0e184b90b0e255407180170026016c134800d0afa246c04f85ab0aca0c9428c805d24fa22b412683ff01a2078a071c05b04d2271400b8013001a169c00e83e10afa246c17985ab01c6268434c814902660bb200ec05b04d2270401f809f0b56005c0068013059e246c00e851b027e15944e289d101f2038c4d08699029204cc343825681f3007404f805b0a3615943fa401d802e0b3c2d5848901f2052400e80e30fe900761a8805b04d227044e280170b5612244e383991cba0e244de803f059e03e40a482b10026003448d81c30d1e27341e084b9075200740cc88ad139624ec06881650ba604ea1e0c351007e016c13489c1138a005c2d58489138e0e6472e8389137a13ac04f85a70c5a1c9c2154351807e005c16785ab091203e40a482b103861afc14b83210fe90b3e02d8269043a271c0a0c961037500fe2d3803f024e0504317421d80b6027c2b3851a8283005c0e185a702821faa093c01726de050a086c62f01c7070c2d384b9237a0074314403f81c6016c134809f002e003400985a7043a11cc167810d11aa246c09389c70a3615944e289d10252135431782e7007e2682093c0170026016c13482cf001a246c4e0812712da035c77a8ebf09fe3ba2093c0170026016c13482cf001a246c17389a1024e0cd602d8f6b1e6e13fc7bb42e783860b9a0bdc2f300b63cdc1658f76821b043410e847301c6016c04f85ab002e070c2d384890732146c21185650fea12e48de8629003a05ec2e1833482f7005c006801313f60d4450388dd09aa00fa086c21d059e038c179805b013e070c2d383c10a36160c2b2817b021a067a1e0c96104390b3e2d580171712122210ec0e30b4e03e49b78b8b034d03e602d833304d203e40fd420180b609a419981fb938e06ee02d8173043a3f9a0b9c63700b611fa07cc05b06660bcc07c82cb221644547bb8ef509f6064c49640f983da016c19982f303863f747f38f371fb63afc27c827913fe24b44d880d7083a0802071c0e302e603e2086c41d276e18ba07cc05b0026169c1cc83e1013e14642b285810b060f743fa8629049611f2071c0130b4e0f7400680f900ee0f8404f805b02e614642c180e304a604342018565059d067e4858279024a2ab207cc0e300b6004c2d3817307c2027c28c8565038607ec31740e380b6004c2d3817307c2027c28c856507ba003403d80e308661fd2071c09d001a01ec02d80130b4e05cc00b83e1013e14642b38143073213c407180f907820bcc02d81c30a9638d47068deb1a2238e2071c5a70026038c1f041738b4e004c1f083dd00b609a404f800d03861434225816107e606ec234839500ee05cc04e83c10a96067c49d444b8b56005c24d86f1072a016c225842304ce49c2225c6f1072a016c13489bd1382127c22583891389127e2d580170937127c2424481842a255223ec3bd07f64852238c4670c5111be00985a708be0e1a22cc05b013e158c28d44559382281c35e8a0488a7170c211444b84ce016c134842312fd111e0f08142882b070c20a44418d26372434c415b82be056c15883f88873177453844359c2639140f38e00885711ac0b043db8bc20f6c21480d8880b0b2c12e437588be05ba029c42b00a505661ba815887f3044c0a443c5858a0f7c0088488877712741dd43b18bc20f741ef842905890df602d865c86eb12741d883c516de0df20acc159084e0fe41628431080905662cd85a302b24bba088c64b09020dd41cb40af82c21394428406784a611a40578067022110ce2348b308847434c9ba8fd8883f12943238480882f11941de43f9884e0b141ed43c5801601141c141f987e612840fc83c507010fce1fc83f2880b05740b043b9880a0ee401a924e882b191c67c4401804617ea1f7c40121dd089e2de9046833f089c0cf83ef03d64272209d1830b7a428a208c5bd1e1510262e08f2a81c7159407144078e5608b431742c58a1a0b121ffc3ff07ea0582200c5b921d10fc62dc917a860f0c1c89843ef83ca067a1f6c5bd1c890f5e2de917a879b00e43ad41e39c9a078c76443cb820a28da1e3ca3302890f0e12391b6875f023c56680ad0876))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca402c800100b609a40e1801300da009414a80ef055e187c49d8241139501b602d8269138200fc2d5869b0d261c9c4e284d300b219e400080c7013e005c0098123051601cc4de806d00ba050c08e84eb02c101b611781c312da08cc0fa893a80bb000402d82690c3e03744e582431159016601f867900b609a400b800d002601744e8868f138a273402c828106fe2354145806d0c4e187c4e089cb089a1cec2e983c3127501b61bf812309a600fc39386790002031c02d8269013e060c0b0806d138201cc4de86f10a320ebc0fd40738aae0e24195882f099501b60db837f02461ccc01f86790002016c134843b0c3a037c22c89cb115a271c22d80d9020226f427189c280b3016c134803f00ba274434789cd138a134c00092a10e521c9c04f85ab002e004c03988d7028602640c180e702c201b493e84e709d6055402c81b11275026601f86790002016c13480130c4e187c4e080e9139601b4226893b07a2174c2ca407380b609a4039405d807e16ac389869300a7000402d826900ba25b4115803f0cf2031c00b800d0026015c46b89c50246156402981a512360c4c6e740538e26000402d809f0b56005c00985a701321224242851b09ca014c1ee84710589026600092a100b609a404f81c30a32271c05684f480bb1c4c01f800100b609a404f8017001a070c00985a70436060c317862b0876110c22c8161138e01742c982eb015e13b427286a7138a24ec03d88d51386142c23a843480bb00fc2d58692807f016c134803f00ba268407a8073855a25fa02ec05b04d200fc30589d1138a1a1c3d9403f85e6016c134809f0b56005c0e1805d13a201cc0ce83250b0215941d689c5007e1afc24489a1065a09ec3d9407380b609a402e89d1002e004c006891b00020bcc04f896d01de039c0f8843b088618740b7845926ce1cac4e584cd138e268419f8341046e15540da807180b609a44d0896d061e000406382f3002e003400981a10f5a1ebc3c687cb043e09bc0e6893b00da41940b488d480bb005c009805b04d2000404f81c30e26017403889a1053601cc07781f1088605844e2814309da0b8a039c05b04d2070c02e807113421afc14d407180b609a434389c480bb005c009805b04d2003448d83130ac2000406382f3038647f444d87b1020e048c14d81b51341016627384a6807f005c0e192cb053500960e1829b0b560dfc18f869300ae0a5200ec2610ce90006012801d086e0094000801d00b609a42d58017001a168400981e103560164038847312c21214278821908de0e0402e89c5123626fc03989bd0ab61144000805b04d20034009801711aa135401f82f303da3da475d8f371ece3434025808506d21d1c3a187d70f2e477c0bb85331a29017602d805900b901c602c80170002078402d826900e20174039c017001a004c06988d480e3070c01f801d0002005c0f0809f004a02640b0809d019a107417385a70026016c28c83df04d205ec4b6807307fa13dc0388eba80e70034009801711aa19e42d585a10386033c34989cd0c3a1ca44e58295046e0ab406c89bd08de270c33a807281b3115c2e8873a819f139435380731385033604f85ab001a168426e86970b261a9c1c18267019d027604f805b0a32016400b800103c200fc179826903860a6c04e817b138e26844e281c9065a0bfc13d84fd1f610276485812511c101664768024807f000400e8017007d00960008017004a02742c18cfb028607b400e8025013a10b422f846300020bcc02d826905ce016413c8453134102760f6805b003a0094313800105e609a42d58017013a15ac0a182e7033e1a640bd8ba90f6502760f6801d004a189c00082f3013e005c0e18445019a07841cb86bf0536164c0cf82110ccd0096000801d002e07b4012803f8552050a012c05b003a0004012803f013a0bcc13c84590b56005c0e183550376238c4d88a19053604a4066856b1259034e4e281291235033604f85ab088a0704349409d803a116402d826902f60cd44e3403f804a007422c8001013e16ac00b816f024e18949c28487007e05ec100403f803a027c012816f0c4a4e140f68001024e00742b4936f05e6027c1cb819f0b2611ec1a382ad0231009600e800105e6016c2c1846308be009401f8127013a075c02c819f03d90166006807700b609a400b801302f6379c46a89bd00b222b204ec001003a118c006845f00ee1184205809d019900fe00e84610b4e18aa012c01d08c2169c9b7862a8003000400e80250852027c06c81ed09d60e5c2e18fd8804b007402d803f004a01763818422804b10f42168024807f016c00e85ab002e0d54100400185e6007402d8269013e07b401f800108b205cc4e382cb22163bd488a804301a600942b5816b120e48d402e40d380b609a44e3800d0b42117c22e89db070227bc2a5836906ce208a012c09f02c211142758396800300fc0f682f3003a016c04f800d0b42004c2d3809901a60f7c1f1800105963bd488a808501c6058427384eb072e0e0c211854b0f0a00940bd81550cd1038e21b801c8003007401f809901a6016c134809f138e036401f800103da0bcc02d8269001a168427384eb09da0e5c4e289c3070626f44e6847521ce1ccc77590f506d60214527839d200a1f5c8ef810081a7158c071409980b6027c00985a70b0614649d3403f803a) (ReplayFast.packedGroup 6 0x208c2458061232a46e487140b1810a05ea053d0d5263e4422015c1b12499009e0a7819f004e02c4053802b1e263c6c7938e5501de377c1d98f2503ce32243dd8395101e106443740ef82323952015c0a70162009c0a7802a8123471c644402b964a3abc1ae813707d200ac048811107d9029e0588027029e03bc0b8818f029e067c0d08f2d040e0fa45a888090eca1ed405381c501e2077c4248cb482e33c447288f1707d22d444048765238503be058814f033e1e1c02187470f7603bc0b893fa81df15dc64481e7220502c601380b101de063420440ef8162009c0a7819f01de06340a7819f00861d1c3dd93030b8246c47628e4681df010c8e481e7231902c601380ef0396063405840ef804e03bc0c68aec81df009c2d9814f033e010c1c687d701de06340bb81b50372208c24592d7263e472408b81e71c9106e6021874523d20bd42de915682ef05dc0c6c649013905de1c687d7008632dc98f818d234d03be0cf80430e8a47a42d9835d01de06d417a837902ed03be1c687d70bb603bc8c4931f226d06de322829e82f7010c806417187d22b62013c02707ae009c2088027029e067c0218171201a16f48ba40a9829e3582013c17b06be053c0138043036e395478d84211e5206e405480731e4d06e62108f29091601847618f26836f010c0a781b71c9e394c27d9395103a209c3da87d9037106de0db80431df6124c8f0877d0efe1ee43eb81b9838e073c12d41b789f60f9c69141a1829e3ba2013c1a11d0e05ec0d08027029e067c1f392cd20120ae48874027829e067c003876506be3ab40be8027233e4a3c039919c8343053c0cf81a103574e6c3a241a1829e067c3a291e9000e1dec3a387d709f60684749849305d10686003877b092647820bdc17b029e067c3a58811034206ac751866f230906ae0cf87450e9620448f481ab1d4246e48e98ea91d4e06d603081b18916208a0d5c19f0e96204433790f28343053c87a84fb21e5067e044808527cd06762e190f48057081c0158230832b00dc0ca827682431254090419b91da40920ccc3610ec603620a7c5c3029d063e2de8e5683070554223417b80863b9a0bbc5c1233105c62de916a804f1264013416f806200a4740414f8b7a23b487b4111806a006a036cfdb02223ed40b782fb00da3cdc0a78fe702e213e49508cbb1d7e01040b9c02d1e5d05c61a5835d1fba192c02c8399019204562208623019d04467da816f00da04447ed814f1e6e11cc0b880831976398c01b811501e905c67ef8497260637da088c06d05f63f74088814e82df4f9417d87c1029d05ae326809880db01b47eb415d86be0372036cf3100d9055e2ef871f24d101b67ec8fdb00da4f9417d816f1f6901b69f2815705f605ac7da847306663f6c036900304d23fa421189c9021e037c800406d80da05720b5cfb505f64f947ed816b1fb205be01887c11e6e4a8465d8ebf00824c441f28fe082d74f940ab8fb51fb229540ae416987224d0a0b2c039010e3cba031c40f00c505767ea93551fc5055e7ee8fd705f63cc40ab8fd9021a3f820abc157008a026a0abc03f1fb1053e7988fd8828701141bc4141a21a2d3a09fc7bb0fae491c0e3406380c60e62099c03904c904a613e80412575049e1b18414824b00b45aa411d85b20de2088c0590c960d2c1cb93af073211040de811102ba0dd208cc2070801045e01e826a821f12448f2410d81b600fa083c0c901350006000866a8137000404d4101800233e207cc001052103d6000886081df000490840e38002390206fc0011a5d03760008c9281b300049c040d38002478a00dc0010035033e00085ae819b0f941a940b7806247240e892ba815f03241be40ad80020d742d98c92813f0004970409d8002340a04cc6ed022615ca039c001056501c6021821680db00042d8864306be324a02ec7bb1911016e000864b06c6044c6e18293016e2ccc34c85af0aca1b5c99b4059883e1dd41a582630731015e32381130ae64962029c02303ca09e45b2403f8c9615d2006c48b09e20032012c16100c62c8a00bc001062d004e22e8750801b044c2414001800216f40f6400180020bcc02d8fdf05964472000c00100b609a404f85ab002e004c01f802500a61c9c39480570306058400689cb0c3a03bc0ab9146801b016c134803f004a027c02987270002015c0c18161099a26844b682f3002e003400985a70c6208dc316843b08b2271c0f68279039a24ec02c88ad01be094c48d855500e20ad44bf405980b609a401289a105e6000402b85a70c6218b421d85ab007e027c02987270306058426e845903da09e44e38735138619e40dc845b0202271202bc2f300b609a401289a10002088c01f80530e521c9c2d5914700ae03cc16e806d0c3e272c39a805900ba037445681b914e624ec150873f04e607b2036c05b04d2000402c80dd115a027c01f80530e4e16ac0128729228e005c0ab816100ba189c4e089c50aae187c4e5844d018e206c1ac832b0699016602d826900a6189c4e089c50aae00fc39385ab004a1ca48a389a10002031c04f8017001a004c48d830b026606843d7881b065626f4274811d02c1014e01289df007d009602d826900a600944e64053807e016c134868f00a62742012c059007e016c13485ab0d361a4c01286270c3a25b411b89ca804b00fc2d5869b0d26)) (q (ReplayFast.packedGroup 6 0x23b408981ca80af036c476800300da0214016816b059604fc0e88113072e015c01f839b018a073c85b40c5832e031485a825d07461f5a062c043018a477a0cbd0990086065a0e8cf59039f010c559413f91da01b40b582cb01b623b400190e51ed60e5c02b839b220e0e8c09f416b81b6000c4768f6b02d6442a06dc00311da036c81341cb807e415a06dc8ed00da021402080db059607260168ab281b702144768003005a0724022837d025245e48d580db013646a20e4c003005a00fc17288ed04fa44220dac64b019d01be04282cb1565003678380db1e3d000e05780030732003408a84190c960f24036802f206a01bc016904c836300bc0108e0c822b192c1af8059022a00fa001c00d00064c0c017834e8007000c04c800d035b1a7c0d0ce1f0046408a001c1a12606000c5ad8003001a00c478685b91e150686001800d004200b46ec415f8b723e020adc3731f1d000e0068003005a3d3c2dc8f4a80070034001802d016d000e0af8357001a40c4001815a82bf00b4006415b879209f40368193014f0b2c0534107a26616e489840b7a07a16e481d40a789fe4ffa04cd3f102b5003600681070131003605382050019029e00681cb014e4fc40ad8af325b2021c02185c10b7a02dc8c040a7801a2bb40d680a681330684006815f0c9602645c6415f801a072c57981a1001a029c1cb839927e20e6c20c81b102b7044c981834b088e056c1cf815e836317042de91b523020f940da41a18342192c1af80c9019e06c41368efc83630034415800d15be021c02392ba834300340e581a115e61fec0d6d10d0fae2fda0d0c5c1001903560bc80d5253103de079822101ed04e60f58202801b02bc09c83c906be0034325839901920e5c20c80cf00da188c34c8693051213a435b8059034206b40378ef7021a026c77f41ad872e192c1cc835f0192033c311869309d21a6414486b700b23c3c086809b1e650686325839906be032406786230d260e5c274869905121adc02c839b0832026404381a1035a44d47c4903f0082073a0d6c087079200fc036864b01920e6420c809908e613fc8ec804125aa043404d8f828343192c1e4839906be032406786230d260e5c274869905121adc02c809904da01b420c806f03423e542a5910d0fae09620d0c0c9021a026c891406f89fe4a64165880d0faa21f453f400d801a2da4776800d8272072400681b10072068403786a326060be2037c6a3050e0e6420c8397073602642d1824f022606d42dc83e307ce0f9474c915d051a10f4106806f088d068602081a0801b072400681b1007216e4714930321dd00360e48039008204e40d880870b723dd41cb8399073610640da83e307ce0f9400680990b460e641278e291d1e0a1c5f3828d087a009410681ad0c2e0fe429d85411fed00362dc800d168a41b20e6c5b92241072609c81b12152085c2dc81c8801b1ffc4088faf001a41b20e4cb4f206101be0378690836b4adc1b74139815e04e20a6c5b900e6433209cc3c9036205340e48ed91db63b1c77093031bb606d409c4115808a0e641a58114839307243258099029a07441e4839900da10640e641d180820c449818f54839b021c8ec84ff210505360a68ed91dc20e649f284190b9505360e481cd0299073e3a591d90ffe13c4993827e839b192c04c835f007e011406d839927ca10640e6804101be3d7a0e6c08723b213fc04d90ce829b021c0e4864b0132073479e8041029a041c80e41cd8392021c0d88473039a00fc0e780412521073e3b48006839b021c32580991ec201040a68107219507260e49080801b0e5c1cc839b083209fc00683d4839316e40d841c588324a620e1c49d03f1070624e83c480bf00ec02f41838b02060a0dec349049106ee1fd8438826b091c09a41b988c60a3a0d9c1b30abd00160448db123b220343cc87d5000906c60d8907b07924c0c036808921b23bb481582f11c4d06d6165806c83630e6420c907b223a43a486c902b079201b41659299101e04fa0a6c0db03dd017e0a6805e82e305c486841a18b723e1a0cfc0451ce9063e2498b62804f170c2de8027254243da0c6c08900d9029e2de80a682ef13ec03641718e9620441f392fb0cdd053e01e900c804f053c013806c826f0de487e412d83aa074c402412b807a377a077c7fd23d62f2413f847701de11e208cc5c321e503be2a7852509a2114485e40b18b86434a013c027009e170c05840b9a31a45ec9818e44816300b40a78027016202e40958045001601442de8f151e1600ac01e93031bc102e60a780270162011400c83790112010c2e080ee816300b49ee8add008a0064021808506f202c2027c04506f9009e2e1804f029e009c56e8089022d009e0278027123d013e016804f010a02e40f28043239104462ef871f025a0cda077c319223502c618c8197234d013e2e180278a3a009c326932d16662f9c0278484814f17047d640618b7a38ba013c02d0b86424c56f80270a3a0214021874b1022053c6b0806115fa106410780a1239101860a78d61010a010c3a5881127f6474c163402b9046122c1c283e315b1009e0218027029e00ac01b840d249a122c411818d010a010c3a387d7014d00ae0a780270056053c05880850086001c8e785bd22ea0adc56b91a48057010c9ed8061006e10340154061a7b60214021874523d2) (q (ReplayFast.packedGroup 6 0x3d92075c10500663182047c105006601d2033cc91011e10ec1148acd01d6019c0ec414d892a047a09fc0c120a904c601e802a825300846fc411d80922bfa08ac36302260452086d02300a240a2034c2931e4201a40864115811e006a087c32f166615f4152406980d20512086c64b0ead00261fd85b30bba193436f86d5038200242c181c2820f0eec1d84001806e000207bc3c9031a0f2403692a101ee008c06687c1018213ec0b28f2f00763aea07bd2a1019a03041e4806d195a1e7427d87c1004a000c1af8ddd1bce3964160811d0cd1033606692a116e103760bb816481b713e40b240cd819a0304043803900461d2c1e48cad00d903361e480250e910306001902900060f24012806d01820f2483c8e25004e0794199911504d213fc16581f717710306001902900060f240128e2500da022417885ee80cb171c2f8402580da4c0c032802521a902de249809985960612032c065004a3582032c02500ca41dc87281311ed61f045ab4065804a000c8804025a6060092031c5bd004e417a02bc08b0a7214f49e94025a542000c012806501820b5402b8063021e02241af8031013202dc9c48397195a0e6c3a583d3019a010c56740cda122037c84740b780622b84044817b1de102660448f05212a010c0d540638006422c001817480af009400180c105aa019404480cd00ae1f040318ecb1e8201040948f2e80c71f04044835f0062018c9c483971e5e0e6c1e980991e02037c77f409986be010406d406386be3c147c49393104e1f848dc915f01be458a02bc02500ca0304066800305aa022406e8397195a0e6c1db80b715c20f4c018939302a24e2402b85d9027e16c404c8287051a03dc38280631d3216e474a40dda2ca16e48ad40cd8006435a060c065004a030413a83988183030427f8399083236c4064c5991019018e10680630c2d0306001911480cb000c0128d4300ca0c1c0608cad0fb2101420940c18112000c8228f092136010c0b94065800600946a1833300ca0fbc77287c1195a3d9c3ce854b1cb10196001917f1e1244bc165810d0f820cc47c6819304d22e3a012c0c100060d7c03280cd019203741bc82d905820d7c1bc8be727e200941d383cf04aa041c087d3d72075041e0288131020e052413692f904bd041e1bb8f4a81bb0324066822720290326066806509f60304001835f0f8203241bc82d9058203747a083431d9503760988f3e819b037401880cd004e03045f3835f020e0de438f88470756423a083c0dd0062019402880cd004e13ec0608be700060d7c098837927e2009416c83a705820f3c0878255020e052413692fe820f0d7c7b080df108e3d7a06ec0cd004e01940609085004e3b6c27d8be700060d7c1bc93f1004a011416c83a705820f3c12a80dd1eaa0e640a4841904da21b457e40dd82363f3a066c06509f60304001835f0f820324018837905b20b040668f651f9e3b8a06dcf8301be3e12066c35f00621f0409893551ee6037c4238f70819303043e0806509f6000c1af837905b20b047b38ee5069e3f3a032c0c117ce000c1af80c9208a417c2de90190f820de49f882d9004a0b041d383cf09e200bc03240c981822f9c001835f004e0de49f8871f05b200941d383cf09e203340648031108e0eac85d40cd8f820b0400180cd00623bac7e78f6c819b0b040018f8d1e1200b47e740c1819a037406080db25b2406a06dc3ef00a2060c06d82870006041a06dc08901b60f94249931a820f1ad4818902f020e40aa06dc35f0c8a040481640c181ba0fbc27d808906be009c060839707360f4c06d86450202053486140dba10241ec06d907e818303741f7803109f602241cb839b07a604540608a6b027f455c2dc9160818303741f7808909f60e5c1cd83d3018204562ef835f0ca2191408080cf039a32e2060c0310006030495a41078d3a12c40608267189d0376001911300063332066c0cd01ba041c08a8cad15c202dc0189393013104a60189020822b04c427d8f3f004e3dcc24893551eba31c47b1410781ba000c0838f7d2299041e0448003260a045401880270252041c85f41298b7204a4792410782823caa06ec00301ba32b43ec815b020e4b7487740cd81120d7c322810107de04fc06684fb15c232b41cb839b016e00c41e993931f0503360448003019a3dfa09fc089027e13ec0988397073605642dc8f4f07a63eba0accf4b07a63eaa09fc0890006033408acfa50b723ea2066c003022a16e48d99063019a3caa08ac0031e4a46b482f80cd80820332086c00301bb0fc48be40db892231c2064d09b004e4112053c089014d031601e8668815f020c7394003a542000a04cc15f1f0d0166337880d10221e643ea8dba80af0f9c8e8866e807f4dbc0d3831f0d3100360428fda800723b401f800d0006015c08a8f2280af031401fc00d00ae00fc001800d022a442201fc00d007e015e0ac8397073210c40df403f801a00fc089806d015e01640018057221500fe006806d007e172404c80578d7209a433c800321aa440c8838f6b05961a740c9834b06621abc5c9403f800602bc885400d800623b4006912d00ae00fc8a4405791da0d7c325810d019203748a2403f91da450a006c00311da015c00680db1e45003647680030c9600fc064815d0019036e47680c580063c7202bc8ed0006036c02b8f470006) (ReplayFast.packedGroup 6 0xd8c32385b5019d003600190248013044c0874001800237140168001167600240008b4f149e3cc2004cb5300030024812800100124082000c0091d920024476806d000209a400682cb00060ccc69b801f0f823ef200fc06d06622e3c0c98f3e801b002400090328013002486980091dce0004004800d21e60174211806d005a13fc043825d00de1f5c3cd880f01a9006e7628761027100360048fd90002002400690ff26ea021400f80350036005c08984050fae438c01880410e8d00d604683fd020e006a00fc0090002003400f8035002e438c02890f4806b000400493750035007e9ba801b002e178402f401b810a04cc7104007800e463a006c009001a43d487b805d0036388401a90e31d0600a45a2884f003e43e409390fb0ed21f442028fd8806b00247418029000200d421181fd19c243e40ff83fb077207740dd924d058a15041ed405d8012000487f400d8012000487f800d1d06438c05b8fd8801b00240068e2100373a0c03f80950f763b1487b400d8002002487f80351d0600341fd924d1fb2122c04c400d9d0600a44f4842319c100260068ee3000623b40ae800d001223b40128e1d21aa008c06d400980020034476914b004a38cc001915300123fca006c00d11da006a00fc3eb040e01941df400d91da009407b8091001a0bc2000c00121a6000477188ed21aa000c0418e1d21ae4084036800980464c3a000c001003e4094001810d00064c0c004813f1d9237e48138021010e00e43a58827033e40bc17a8fb4803f000400f802d008a01741be90f480bb011400c805d026d017e022801118ee0ff40ca83de80bb067c87d8b4510ca125402f401f8016004400180b5003e439c772805d004a43940d080dd1c3d01760088003001602d402280e307dd007e00485df008a00649a680cd16ad0026022800b0022178c213839908620e5c1c380a2800f01448b640018002409476480032052001c811819b204e00940438df90d3e00e43a587ff15ae40bc52a8cb32059001e0009025000640a476480830336409c0438df9007204a410b8007013e1f5c3bd902f04b61254136811f05c2052c0a28f3e800300040048ee721e600b40b390fd164e0172004c00302ba009400493fd014e3b9417e90e4801300941af80910012006e07b8ee8801300b4169807d010e01fc00d80371d09000647680012696438c87b80091c42005c741802d1abe0e4c1e486b921ea124c5a7877f23c203ba004c2d716c6063c1f1848b0daa43d2000c8ed21ee00047418fd902fa007c87a85c90506002413384a113d208540c48aee803f3a0c0be802d0bc616e487e801f169e43ec3bf8120814f000c70f93fd1c49024607b8e22810723b4012405fa58243da02ec1411ed101060208f688093049404e8225001e020c008811302a2017404883c900da0224114928b10863d9473f81df01e2012401680e10e82017c70e4091824a019c86a405d82a2003c0418113008a049404e928b01363d947ea81df21b601245ac805c81070494007809d0c960d8c05381512516019c7b281df21aa020c73f808b01b2034c6a28e1d21a20e840558ae321ba1d7406f84850fee4cac86d4083801e027405381251eca012403390d502a2192c014808302e2019c86a808300524a2c0ef864b015a024486d4151a04204961948dc4814f01a408a805a80bf1d7402f409d801e000c445881680cf057c033400fa542029c0078019008a0274092913906f2056a092c09d001e011400c80a726ba4a2c1bc826d03be0494827919116ca00c401185b901710496007809d008a029c00c83790c65027600780450032029c1bc809d11fa0064022837902fd027600780a7033e4a2c0ef815f013a409487990fb1fb213ec18d409d808a029c00c83792516077c9ae826d100a0e3a007c067014e0274092800f02a205fc47e4151a5164d7411485db0c92089419b871f06724a0438084430db6145c2c48440801f08a4945935d001e029a092c09d014e434c0ab817e813b02749ae928b04da077c8128b65006200a40a890e2801f19140db85b10df2056423683370ce618ec007409d814e3714092888b0c92089404e822926ba4a2c9d8833704da077c31e8f1901c205bc5b241598c8a06dc2d886f908da0aaa092c0a70452177c924888a814f056486b812502b205cc036935d04da445488082cb04be029c3eb8191101e071411d4159a54205cc092805102f60564871812500a2439486890f100da152c044816882f705cc092935d04da05ec87990d321fe13e47ec808926ea029c12f81910fae08ec407886682f705cc5a9812500da4d741368045001605ec27e8a61059612f425f825f0fae203c8f5847909160e141f182991ed64ec4884417ba6ba0494422913c82d313e4016825d0fae203c8f5874702d20f520acd02502e64d74136903300da40840ac818114c105ce0af812482d7012495e415f84524d7421d85e11a624a7c153415da1ae0304880413f827e40e20adc5bf22a10496950812521ea049487f806721e613e4869806d0846101452d87d709261e6c87191ef02a3034c741412580ce222c03681512052440488a90d7011210143eb812527623db20a8c067111601b40ac935d25164ec413681df02a2012425f815b09fa29841388a6482b735f48854159a06640849ae93b104da29e479f4151900a)))) (q (q (ReplayFast.packedGroup 6 0x472c00e814705360cb44fe89af1176113c07e876f243a206402a8a290c3e287c09d85bb210e09f485640558aba0c348ff85bf08490076009803f239608ac1118015020a03a40778363001e0d742d485a506c200cc07881a502aa054c07983cb003a18a435a828508ce030c09381611096015c50786db10b9007601f8013239608ac11180f102a603cc1e58155002a041407486eb034a03bc1b1800f00321694019860b003a0f1c02a8161030e4f14410808a80ab08ac11180f30dfa0f2c1b1835d0b52167c1b0858b08ca145c2568dcb00d604d433b403f803200fc02a80a5064e0c840a440a5817a00fc02a80b300260d8c00785a5006608b431680a502160c1205ec03f00aa02cc1b1800f026607d2052c013007e01540598363001e169401980a50b02101c0aa801906ba0d7c03d82c91ab2082c09b40a586ba0d7c05283bd0266054c03d40b380260d7400a85a506c200cc08480b30c5a18f464182510c7e4a92059c091048e055409240a586c6003c00c829726de0522048c363001e00cc192822d02123fe202ac03f01de0d8c0078ed700260d7c196860913fa24ac06b80d112ea22ec1928109045900fe0778363001e004c2d2862f0c5212e412593b7045a0cfc1b1800f06be098401f832d132100fe19180190291004e1b1800f003216941b0801300da024401f8055016602942bf929f0ac6052414b833d062a062c1308ad0816700fc02a80b302aa024400980ef06c6003c00c80150b4a00cc0828443085e039c0d1810702c2015c05e872b003a0f1c64e882126ae0b4200ec36306ba030c00e884b04ce263205ec03f00aa02cc0aa842f0886058402b83630026005408280e70346041c063809101de003c1ae80330d6a030c00e884b028225c450588b7142e26ac2a782350d0e0a8a02ac03f002603bc1b1800f012601540638105085e02f41b0806d06c60d741af861d0e3e0ccc134885d139222f4516854b2642108c1a281af2112404c13883d2817b005408280e706ba16a41af86990d2604f4164874e80ab0d84036801301de0d8c007835d06be169431280a50afe160c94f85630ad218ac25685a90d260d8c2cf85a506c2110402a86db0cee09a442e9235139224bc0b18908814b0d7c00a8361006611142c5846308ba309201fc09106c201b400980ef06c6003c0a380a502223b5c0c980bd0b5200fc1b1835f0b4a0d8414a8321062a18ac23084450ac612dc49740bd86c616a41b0867b0d320ccc42e8729027d02961b0806d002603bc1b1800f06be024c026829b065a25d405e80c7020a029205ec35f06c60cb40a385a51dae064c0d4892a81230d84036801301de0d8c007835f067e0d1c16880bd028e038476b81a7032604341b1835f06c203942b18091066503961b18361096e04fa05ec33f068e0b4400980ef06c6003c1b08033009a048c0a980b30cf20a2c0908129066621745188979139226cc47284e1060603b2059c103003203c422340a586c60d7c19688bb135e08d407d830919161dba03bc079057601da009c363001e00cc009835f002a0d8419181b901ca15ac16185cf0889004e1ae8363001e03bc08d835f06c2004c0858109020a111409c806c80270d741b1800f01de046c310862706be167c00a85a506c200cc03681bd027202cc0528013017a02fc5bd837b0c22084a009c0570b1203bc1b1800f0b52167c2d283610066151c20780130a8a022c5d386770db60542052c03306c200541af8363001e03bc1ae811b00da06f409c80b3045618842cf85a5014a145c921934923ce055c05d837b0c25055e1b185a90b3e0d84307820d10422e549cb815190ba0502059c4b9088a162c0594139843610641b1800f0032110c76b93b70eda04e20a5c36306c20ccc42e8994828b217409f414186c60d7442584b1141d04fe76b8147034e3be209cc149028d04de019807b06c60d742cf81370962138c11f413781de0d8c007835d0b52167c33a80dc825316a414581210d290436196892a81df04a406a836306be0d84199806d04d204dc08680ef0a12272209bc36306be0672078c10506c6003c00c808f028a04cc0788296803b16a42cf81270039030e1b1835d0b52167c00a84b116be12b429f854101864eb433941338032054c157814482574794895412986be02c2093c5a90b3e19d417b8670824b0d741af8015006604241228079082e02fa090c35d06be0af415f86ab087d047e2d4811f01ee1a5a08fc2bd057e023a088c5a9002a041407080e701e2043e1bf8698821b09a41b0836306660d7c27d84531391041e0828015074a038207bc2b1055e023a078c015063a0c7c073406780ce0002077c2cb2215038e064907481bf014483940dd9096263206dc00f202103562e18027006a1ae495080c88197410401391708193409401390fe816f101484140b5a14a16ec85c40af8006030485840ad9c3610146fa40ab8bc210ec0cc40a7807a2aca045c08b0a3d028e27d8178813b000c0f940998bc20d8c0da404b8096011c7bd4043808604aa04ac8ed22e5005e00b802481230444222408d8006032a043c0c90531021600180838b86147203fc5bd11da440a03ec8ed233501be001813e80d3044c0344065815e41da02bc03300ad0126024800080bf0274000405d87920092020c0030411003e0078000806b503c0009010803f) (ReplayFast.packedGroup 6 0x41d2002c005002d004600280f480170014009400781a600160028473003d00160028007003e000c0584007800e0014046801e800f00142e1801f00063f640038005003e000c0644007800a001c2de802d008e007c00182cb247207240298089010200f4752801f0006001c0918ee7015643ca002c01f000a0034024801f000a31ec0064005803e000c0118049000a013c87f40058046007c0248003000a019c036808921e500160118049003e000c35c842300660004003801100320f2403684ff001600c402c800508322acc025803b1c42419c74140198016008c01980450032007c02f864b019e012400192930062012400186b90846017c000800702462acc19d82ef0076077c4f481db1c420a24075403380ae007a011d071003e000c022802300da3f2c04c92848047007c0118033000641d402285bf01324202011c02d000641d4003802316aa42043eb803f016d008e0b59074803f4fb4003400b8016000c01180390106007a01ec0031c41007e022801f007a01242df809b210100f6001807920e9007e00f800320ea0ca4000401f808a01242df801f00da02647e8401f803e012483f85bf008a006483e908101320de483b835b210500e600190e3013a0124839402380162d4c00190d28017002c00781752115002e007800b217216ec02a90a48017170c00385bd00a602e2003c0770226001c011800b25aa00e48b480c10129002e01e80770226001c0ba800a807b0104005800700ee044c0ce40398b86002a011c08b000e01dc08980390b8601dc0898023000e43d201cc0b50047001c03b81130016018c9818399083223b4950800700ee044c037802d00da010c96187430e8a202c3ea8023228210148d0402381824a648a9400b80ee001c045811320f1001e005800701162cbc011800b0116001c01e8fc700ba382c0108075006b00e47ff4023800e008c015d2a10069008e00388ed000e002c045907700da033465687d909f60094016804500324a841bc8ed702ca02b2005c00711da00f400380250056008c036902100160182011c02b27b9002e022800b004604c2015c08b00ee001c01e802503ee044c06a806d04d20ccc03f84fb005637e41c5902b03d22ee2015c4fb01aa0114005802d014200ac0628bb8807b001c0288077009a4344038806d007a0224872403d804a06b4028806d007a410c0a78dfc807b01440368113004e34fc01e407191da001a01ec025005a009c0288071254e3cbc3eb803d080a38f2038c02d004e38dc8bc82cb014d013604580de800f0134045907b0b76001a026c5c3000f3f64028808b00ee044c047912b1b16425c065904109fa0b2c2028fc3005a01343eb87d3000e1234247879b101e21ec364809122ce0224038808701462bf418984490365024602880450b8203e48b7408fa1a6022c07184fd011e0b2c022840514b61f5c245879b23e647bc741408fa1e6023c81280b100160114016812d0055023e83a808b80ee044c00740778116000c23980771ed1022e5c6800f1ea101ee016812d1edd01e6022805f0136003a03bc5bb201501d6022800b005501ae839823d079205dc98a83d280af000c02490d2809710141659240803f191c2da84a5083e4bbc00f84a50b6a191c977841f0a72015c35c85c90432000c28d85670096046403590768097015c25285b50c8e4bbc1f1804b010e01b2025c06d00ae172408984a50b6a191c97783e30096107c35c85390a36159c10c80030532204403a806b202501d6016806b210e04747a9406b84760002025c003009601b48108089005a2d8202bc057013e000c02490fe80af015c04f8003219242ba02bc0030b86032200fc3d9003d015647680ae809b04ac8b4403f8032050a019c08920ed0076583907707ce00cc1af8643020211cc1b2801c806741fc476907724123f1200ed07d20e641e443c8fc4802b23b489d401381b20d8c00785a90b4a004c00e803f018e005431792130c51005601f80c7003a03bc1b1800f0e521c7c03c801d0e52015408480330e4e015c03b80f30216013438f803f018e004c0778363001e0d840aa8161002a4dbc42e8a0112f2035c497401586c60d742d4859f002a14e416d853b00d601d203bc5a902420ac434b4057803a1c7c394803f018e03bc1b1800f00ae01dc145807986c60d840368333028901de00e8057006604842d4869680af00743948055021203cc019805700f6042c393835d06be005403b826700d604bc164812680ef007438f80ef06c6003c0a540758cee0372035d3ad26b1015e2d28013009a18b400e8363001e16a416682af057a1a5a02ac5a500260134316801d06c6003c1ae85a906be00cc02b846b00aa01d416482cd055e1a5a02bc5a5002601343168363001e00cc8ee8077168501562d28013009a18b41ae835f08d64a5a026c01d0e4e1ca401f80c706c6003c00a8033045a091c1228091021201e405d80bf09d61194383403f803a004c0778363001e00542d28361009a3b5c08291cb01d200fc38f80550bfa217445e403f807e004c8e58223002a04140748363001e015c07b813d03ea023a02bc665003901561b0836306be169438f861f04d217f442e89c9145a108c2dd813a807f004c8e5822b002a0414074801d06c6003c2d4811f052a043a00ec01301de0d8c007835f0126013401f80c7020a)) (q (ReplayFast.packedGroup 3 0x2e00390728013000483c4007800e41d401588ed20ee02bc004800b20fe03340168679001a47148e487470e8a4aec55982df0472218c3be8301092a19540a685cd01fd00364768025006a3822005c00720ea4c0c7048021013e420c5978001000e41d400493031c1241e401a8f6e80130f240328ec1006e0042003c001001e05b2001d07706be01cc0368ba120fd0006009800300be001c024800121a5001e03480088003003400980010006001c74180290016077c5748b648017004c9458000800f000c0098001002e001c00590e31c42006c87b401382da004a00bc09700063da2004c05b022a0022009c0850006) (q (ReplayFast.packedGroup 2 0xca07802700ba16f40028e4b000e045a002c003000a001e1e4818c800b01eca074003800e41cc0008003210644ec01790790012124c0028e09002a41dc1b6925515a620743dd877b239e0dc406d8cd3038d002600090791ce623b400e40038002002c00480072276005401281b120ee000c83e806b01b5) (ReplayFast.packedGroup 1 0x2003c00185bd000a4362001c00320e1001600280830005001600080030b7a0014060807c800b00140548002800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34719 : (runProg 6 (evenMask 217) (s34719,get4 s34719 0) p34719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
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
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h9 h10 h21 h26 h50 h51 h57 h67 h77 h82 h85 h89 h107 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s34719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,(R Z7458 u77 77),(R u1 Z3 1)⟩,⟨Z1107,Z4632,Z1107,Z1107⟩,⟨Z1959,(R (R Z5515 u26 26) u107 107),Z1959,Z1959⟩,⟨Z2773,(R Z6799 u82 82),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z199 1),Z3872,(R (R Z7576 u21 21) u85 85),(R u1 Z199 1)⟩,⟨Z1380,(R Z4924 u26 26),Z1380,Z1380⟩,⟨(R Z2130 u107 107),(R Z5738 u107 107),(R Z2130 u107 107),(R Z2130 u107 107)⟩,⟨(R u51 Z3007 51),(R (R Z6972 u21 21) u85 85),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z378,Z4154,(R (R Z7660 u21 21) u85 85),Z378⟩,⟨(R u32 Z1573 32),Z5101,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2317,Z6142,Z2317,Z2317⟩,⟨Z3193,(R Z7125 u89 89),Z3193,Z3193⟩⟩,⟨⟨(R u10 Z678 10),(R Z4430 u26 26),(R Z7757 u116 116),(R u10 Z678 10)⟩,⟨Z1761,Z5253,Z1761,Z1761⟩,⟨(R u112 Z2473 112),(R (R Z6490 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3420,(R (R Z7347 u89 89) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3701,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u119 Z1181 119),(R Z4682 u107 107),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1999,(R Z5601 u26 26),Z1999,Z1999⟩,⟨(R u119 Z2823 119),(R (R Z6820 u21 21) u85 85),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z265,Z3976,Z7595,Z265⟩,⟨(R u32 Z1418 32),(R Z4986 u26 26),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2167,Z5815,Z2167,Z2167⟩,⟨Z3075,Z7001,Z3075,Z3075⟩⟩,⟨⟨(R (R u10 (R Z484 u9 9) 10) u26 26),Z4218,(R (R Z7680 u21 21) u85 85),(R (R u10 (R Z484 u9 9) 10) u26 26)⟩,⟨(R u96 Z1605 96),Z5133,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,(R (R Z6306 u77 77) u89 89),Z2348,Z2348⟩,⟨Z3249,Z7149,Z3249,Z3249⟩⟩,⟨⟨Z749,Z4470,Z7802,Z749⟩,⟨Z1822,(R Z5298 u107 107),Z1822,Z1822⟩,⟨(R u113 Z2510 113),Z6573,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3452,(R Z7371 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,(R Z7522 u82 82),(R u1 Z99 1)⟩,⟨(R u32 Z1219 32),Z4726,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2022 119),(R Z5625 u26 26),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2892 u116 116),Z6854,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z297,Z4038,Z7617,Z297⟩,⟨Z1466,Z5037,Z1466,Z1466⟩,⟨Z2205,Z5958,Z2205,Z2205⟩,⟨Z3121,(R (R Z7076 u77 77) u116 116),Z3121,Z3121⟩⟩,⟨⟨(R Z559 u67 67),Z4282,(R Z7705 u89 89),(R Z559 u67 67)⟩,⟨(R u96 Z1645 96),Z5163,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3319,(R (R Z7309 u82 82) u89 89),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4522,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1867 u116 116),Z5389,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6665 u116 116),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3528,(R (R Z7409 u77 77) u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z165,Z3847,(R Z7549 u82 82),Z165⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4812,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2064 112),(R Z5649 u26 26),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2983,(R (R Z6932 u77 77) u82 82),Z2983,Z2983⟩⟩,⟨⟨Z336,(R Z4098 u107 107),(R (R (R Z7642 u21 21) u85 85) u89 89),Z336⟩,⟨(R u32 Z1522 32),Z5070,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),Z6050,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3156,Z7106,Z3156,Z3156⟩⟩,⟨⟨Z620,Z4350,(R Z7730 u89 89),Z620⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5213,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2411 48),(R (R Z6460 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3357,Z7329,Z3357,Z3357⟩⟩,⟨⟨Z990,Z4578,Z990,Z990⟩,⟨Z1923,(R Z5441 u26 26),Z1923,Z1923⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6742 u116 116),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3595,(R (R (R Z7429 u21 21) u77 77) u85 85),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R (R Z7474 u77 77) u116 116),(R u65 Z20 65)⟩,⟨(R Z1119 u21 21),(R Z4650 u107 107),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1967,Z5537,Z1967,Z1967⟩,⟨Z2777,(R (R Z6806 u21 21) u85 85),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z212 1),Z3876,(R Z7580 u89 89),(R u1 Z212 1)⟩,⟨Z1395,(R Z4939 u26 26),Z1395,Z1395⟩,⟨(R Z2135 u107 107),Z5746,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u51 Z3019 51),(R (R (R Z6976 u21 21) u85 85) u116 116),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z391,Z4172,(R (R Z7665 u21 21) u85 85),Z391⟩,⟨(R u32 Z1577 32),(R Z5115 u26 26),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2327,(R Z6238 u82 82),Z2327,Z2327⟩,⟨Z3205,Z7130,Z3205,Z3205⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),(R Z4438 u26 26),Z7774,(R (R Z719 u74 74) u77 77)⟩,⟨Z1770,Z5260,Z1770,Z1770⟩,⟨(R u112 Z2477 112),Z6534,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3432,(R Z7352 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R (R (R Z7505 u21 21) u82 82) u85 85),(R u1 Z41 1)⟩,⟨(R u119 Z1193 119),(R Z4692 u107 107),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2006 119),(R Z5607 u26 26),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z6827 u21 21) u85 85),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z272,(R Z3998 u26 26),Z7600,Z272⟩,⟨(R u32 Z1431 32),Z4994,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,(R Z5842 u107 107),Z2179,Z2179⟩,⟨Z3082,Z7006,Z3082,Z3082⟩⟩,⟨⟨Z519,(R Z4230 u107 107),(R (R Z7687 u21 21) u85 85),Z519⟩,⟨(R u32 Z1627 32),Z5141,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2352 48),(R Z6319 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u119 Z3255 119),Z7155,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z772 u77 77),Z4484,Z7811,(R Z772 u77 77)⟩,⟨Z1840,Z5306,Z1840,Z1840⟩,⟨(R u113 Z2518 113),Z6600,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3458,Z7381,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R Z7526 u82 82),(R u1 Z103 1)⟩,⟨(R u96 Z1235 96),Z4757,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),(R Z5631 u26 26),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2930 113),(R Z6872 u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z302,Z4058,(R Z7622 u116 116),Z302⟩,⟨Z1482,Z5056,Z1482,Z1482⟩,⟨Z2212,(R (R Z5981 u21 21) u85 85),Z2212,Z2212⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z7083 u21 21) u82 82) u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z564 u67 67) u107 107),Z4298,(R Z7710 u89 89),(R (R Z564 u67 67) u107 107)⟩,⟨(R u96 Z1649 96),Z5173,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),Z6416,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3326,(R Z7313 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z908 u17 17) u26 26) u50 50),Z4536,(R (R (R Z908 u17 17) u26 26) u50 50),(R (R (R Z908 u17 17) u26 26) u50 50)⟩,⟨Z1871,Z5411,Z1871,Z1871⟩,⟨(R u51 Z2635 51),Z6712,(R u51 Z2635 51),(R u51 Z2635 51)⟩,⟨Z3536,(R Z7413 u77 77),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z181,Z3858,(R (R Z7555 u82 82) u116 116),Z181⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z4837 u26 26),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2071 112),Z5665,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2988,(R Z6941 u77 77),Z2988,Z2988⟩⟩,⟨⟨(R Z348 u67 67),Z4118,(R (R (R Z7646 u21 21) u85 85) u116 116),(R Z348 u67 67)⟩,⟨(R u32 Z1535 32),Z5077,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2285 112),Z6074,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3164,(R (R Z7110 u21 21) u85 85),Z3164,Z3164⟩⟩,⟨⟨Z627,(R Z4370 u26 26),Z7734,Z627⟩,⟨Z1725,Z5230,Z1725,Z1725⟩,⟨(R u112 Z2435 112),(R (R Z6466 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3380,(R (R Z7334 u21 21) u85 85),Z3380,Z3380⟩⟩,⟨⟨Z999,Z4594,Z999,Z999⟩,⟨Z1934,Z5464,Z1934,Z1934⟩,⟨Z2749,(R Z6768 u89 89),Z2749,Z2749⟩,⟨Z3615,(R (R Z7435 u77 77) u89 89),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3670,(R (R (R Z7489 u21 21) u82 82) u85 85),(R u65 Z28 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4658,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1971,(R Z5590 u26 26),Z1971,Z1971⟩,⟨Z2781,Z6810,Z2781,Z2781⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3880,(R Z7585 u89 89),(R (R Z244 u77 77) u85 85)⟩,⟨Z1405,Z4959,Z1405,Z1405⟩,⟨Z2144,Z5760,Z2144,Z2144⟩,⟨Z3038,(R (R Z6981 u21 21) u85 85),Z3038,Z3038⟩⟩,⟨⟨Z405,Z4190,(R (R Z7670 u21 21) u85 85),Z405⟩,⟨(R u32 Z1581 32),(R Z5119 u26 26),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,(R Z6270 u116 116),Z2335,Z2335⟩,⟨Z3210,Z7137,Z3210,Z3210⟩⟩,⟨⟨Z724,(R (R Z4448 u26 26) u107 107),Z7780,Z724⟩,⟨Z1783,Z5264,Z1783,Z1783⟩,⟨(R u112 Z2481 112),Z6543,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3437,Z7359,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R (R (R Z7510 u21 21) u82 82) u85 85),(R u1 Z45 1)⟩,⟨(R u32 Z1203 32),Z4700,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2014,(R Z5615 u26 26),Z2014,Z2014⟩,⟨Z2840,(R Z6837 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z287,Z4012,Z7605,Z287⟩,⟨(R u96 Z1445 96),Z5000,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2186 u74 74),Z5866,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3100 u116 116),Z7017,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z530,Z4246,(R (R Z7691 u89 89) u116 116),Z530⟩,⟨(R u32 Z1632 32),Z5145,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2362 48),(R Z6348 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7161 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z777,Z4494,(R Z7821 u116 116),Z777⟩,⟨Z1846,(R Z5345 u26 26),Z1846,Z1846⟩,⟨(R u113 Z2553 113),Z6628,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3465,Z7397,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z149,Z3823,(R (R Z7533 u82 82) u116 116),Z149⟩,⟨(R u96 Z1242 96),Z4767,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),(R Z5636 u26 26),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2946,Z6892,Z2946,Z2946⟩⟩,⟨⟨Z309,(R Z4072 u26 26),(R (R (R Z7633 u21 21) u85 85) u89 89),Z309⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z5060 u26 26),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2247 48),Z5998,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3135,(R (R Z7089 u82 82) u116 116),Z3135,Z3135⟩⟩,⟨⟨Z590,(R Z4318 u26 26),(R Z7716 u89 89),Z590⟩,⟨(R u96 Z1653 96),Z5183,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,(R (R Z7320 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨(R u51 Z945 51),Z4550,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z5433 u26 26),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2645,(R Z6725 u116 116),Z2645,Z2645⟩,⟨Z3553,(R Z7421 u77 77),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z186,Z3862,(R (R (R Z7567 u21 21) u85 85) u89 89),Z186⟩,⟨Z1363,(R Z4862 u107 107),Z1363,Z1363⟩,⟨Z2079,Z5712,Z2079,Z2079⟩,⟨Z2993,(R Z6957 u82 82),Z2993,Z2993⟩⟩,⟨⟨Z353,Z4128,(R (R Z7651 u21 21) u85 85),Z353⟩,⟨(R u96 Z1549 96),Z5090,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,(R Z6114 u82 82),Z2295,Z2295⟩,⟨Z3180,(R (R Z7115 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z634,Z4396,Z7740,Z634⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z5237 u26 26),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R (R (R Z6472 u21 21) u85 85) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3393,(R (R Z7338 u21 21) u85 85),Z3393,Z3393⟩⟩,⟨⟨Z1023,Z4606,Z1023,Z1023⟩,⟨Z1950,Z5481,Z1950,Z1950⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6773 u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3619,(R (R Z7442 u77 77) u89 89),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3680,(R Z7494 u82 82),(R u65 Z32 65)⟩,⟨(R Z1147 u82 82),(R Z4674 u107 107),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1977,(R Z5597 u26 26),Z1977,Z1977⟩,⟨(R u119 Z2815 119),Z6816,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z261,Z3884,Z7589,Z261⟩,⟨(R Z1409 u89 89),(R Z4981 u26 26),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u10 Z2156 10),Z5800,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R (R Z3051 u107 107) u115 115),(R Z6990 u89 89),(R (R Z3051 u107 107) u115 115),(R (R Z3051 u107 107) u115 115)⟩⟩,⟨⟨(R u10 Z472 10),Z4210,(R (R (R Z7675 u21 21) u85 85) u116 116),(R u10 Z472 10)⟩,⟨(R u96 Z1601 96),(R Z5125 u26 26),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2344 u77 77),(R (R Z6294 u77 77) u82 82),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3234,Z7142,Z3234,Z3234⟩⟩,⟨⟨Z739,(R Z4458 u26 26),Z7794,Z739⟩,⟨(R (R (R Z1817 u67 67) u107 107) u115 115),(R Z5271 u107 107),(R (R (R Z1817 u67 67) u107 107) u115 115),(R (R (R Z1817 u67 67) u107 107) u115 115)⟩,⟨(R u112 Z2487 112),Z6561,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3446,(R Z7364 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,(R (R Z7515 u82 82) u89 89),(R u1 Z89 1)⟩,⟨(R u32 Z1212 32),Z4708,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2018,(R (R Z5619 u26 26) u107 107),Z2018,Z2018⟩,⟨Z2866,Z6841,Z2866,Z2866⟩⟩,⟨⟨Z293,(R Z4026 u107 107),(R Z7612 u116 116),Z293⟩,⟨(R u96 Z1452 96),Z5029,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2199,Z5883,Z2199,Z2199⟩,⟨Z3105,Z7055,Z3105,Z3105⟩⟩,⟨⟨(R Z538 u9 9),Z4266,(R Z7698 u89 89),(R Z538 u9 9)⟩,⟨(R u32 Z1640 32),Z5150,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2376 112),(R Z6366 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7296 u77 77) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4506,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1857,Z5368,Z1857,Z1857⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6646,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3493,(R (R Z7403 u77 77) u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z159,Z3830,(R Z7541 u82 82),Z159⟩,⟨(R (R (R Z1275 u9 9) u17 17) u26 26),Z4775,(R (R (R Z1275 u9 9) u17 17) u26 26),(R (R (R Z1275 u9 9) u17 17) u26 26)⟩,⟨(R u48 Z2048 48),(R (R Z5642 u26 26) u107 107),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2973,(R Z6921 u89 89),Z2973,Z2973⟩⟩,⟨⟨Z322,Z4082,(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),Z322⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5066,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2254 48),Z6038,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3147,(R Z7096 u89 89),Z3147,Z3147⟩⟩,⟨⟨(R Z612 u74 74),Z4334,(R (R Z7721 u89 89) u116 116),(R Z612 u74 74)⟩,⟨(R u96 Z1657 96),Z5198,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),(R (R Z6456 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3341,Z7324,Z3341,Z3341⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z4566 u107 107),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1905,(R (R Z5437 u26 26) u107 107),Z1905,Z1905⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z6734 u82 82),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3561,(R (R (R Z7425 u21 21) u77 77) u85 85),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3868,(R (R Z7571 u21 21) u85 85),(R Z190 u67 67)⟩,⟨Z1374,Z4910,Z1374,Z1374⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5727,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2999,(R Z6965 u116 116),Z2999,Z2999⟩⟩,⟨⟨Z372,Z4142,(R (R Z7655 u21 21) u85 85),Z372⟩,⟨(R u96 Z1559 96),Z5095,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2312,Z6130,Z2312,Z2312⟩,⟨Z3189,(R Z7119 u89 89),Z3189,Z3189⟩⟩,⟨⟨(R Z644 u9 9),Z4404,Z7747,(R Z644 u9 9)⟩,⟨Z1752,(R Z5246 u26 26),Z1752,Z1752⟩,⟨(R u48 Z2468 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3399,(R Z7343 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z4618,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1955,(R Z5510 u26 26),Z1955,Z1955⟩,⟨Z2769,(R (R (R Z6794 u21 21) u82 82) u85 85),Z2769,Z2769⟩,⟨Z3635,(R Z7452 u77 77),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,(R Z7460 u77 77),(R u1 Z4 1)⟩,⟨Z1108,Z4634,Z1108,Z1108⟩,⟨Z1960,(R Z5516 u26 26),Z1960,Z1960⟩,⟨Z2774,(R (R Z6800 u82 82) u116 116),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z201 1),Z3873,(R (R Z7577 u21 21) u85 85),(R u1 Z201 1)⟩,⟨Z1381,Z4926,Z1381,Z1381⟩,⟨(R Z2131 u107 107),Z5743,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3009,(R (R Z6973 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z379,Z4158,(R (R (R Z7661 u21 21) u85 85) u116 116),Z379⟩,⟨(R u32 Z1574 32),(R Z5102 u26 26),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2318,(R Z6146 u116 116),Z2318,Z2318⟩,⟨Z3201,(R Z7126 u89 89),Z3201,Z3201⟩⟩,⟨⟨Z680,(R Z4432 u26 26),(R Z7758 u116 116),Z680⟩,⟨Z1762,Z5256,Z1762,Z1762⟩,⟨(R u112 Z2474 112),(R (R Z6492 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3424,(R Z7348 u89 89),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,(R (R (R Z7502 u21 21) u82 82) u85 85),(R u1 Z38 1)⟩,⟨(R u119 Z1184 119),(R Z4686 u107 107),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z2001 u55 55),(R (R Z5602 u26 26) u107 107),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 Z2827 119),(R (R Z6821 u21 21) u85 85),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z266,Z3978,Z7596,Z266⟩,⟨(R u32 Z1419 32),(R Z4989 u26 26),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2168,Z5816,Z2168,Z2168⟩,⟨Z3077,Z7002,Z3077,Z3077⟩⟩,⟨⟨Z512,Z4222,(R (R Z7681 u21 21) u85 85),Z512⟩,⟨(R u96 Z1606 96),Z5138,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),(R Z6310 u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u119 Z3251 119),Z7150,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z767,Z4474,(R Z7803 u116 116),Z767⟩,⟨Z1828,Z5303,Z1828,Z1828⟩,⟨(R u113 Z2515 113),Z6574,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3454,Z7375,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R Z7523 u82 82),(R u1 Z100 1)⟩,⟨(R u32 Z1221 32),Z4741,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2023 119),(R (R Z5626 u26 26) u107 107),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2921 113),(R Z6857 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z298,Z4042,(R Z7618 u116 116),Z298⟩,⟨Z1476,Z5040,Z1476,Z1476⟩,⟨Z2209,Z5966,Z2209,Z2209⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7077 u77 77),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z560 u67 67) u107 107),Z4286,(R (R Z7706 u89 89) u116 116),(R (R Z560 u67 67) u107 107)⟩,⟨(R u96 Z1646 96),Z5164,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),(R (R Z6403 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3321,(R Z7310 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4526,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1868 u116 116),(R Z5397 u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6672 u116 116),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3531,(R (R Z7410 u77 77) u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z166,Z3848,(R Z7550 u82 82),Z166⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z4828 u26 26),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2065 112),(R Z5652 u26 26),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2984,(R (R (R Z6934 u21 21) u77 77) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z341,Z4102,(R (R Z7643 u21 21) u85 85),Z341⟩,⟨(R u32 Z1523 32),Z5071,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),(R (R Z6054 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3157,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3157,Z3157⟩⟩,⟨⟨Z621,Z4354,(R Z7731 u89 89),Z621⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5217,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2429 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3359,Z7330,Z3359,Z3359⟩⟩,⟨⟨Z991,Z4582,Z991,Z991⟩,⟨Z1924,(R Z5442 u26 26),Z1924,Z1924⟩,⟨(R u113 Z2724 113),(R Z6765 u82 82),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3596,(R (R (R Z7431 u21 21) u77 77) u85 85),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R (R Z7476 u77 77) u116 116),(R u65 Z21 65)⟩,⟨Z1121,(R Z4652 u107 107),Z1121,Z1121⟩,⟨Z1968,(R Z5587 u26 26),Z1968,Z1968⟩,⟨Z2778,(R Z6807 u89 89),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z221 65),Z3877,(R Z7581 u89 89),(R u65 Z221 65)⟩,⟨Z1396,(R Z4946 u107 107),Z1396,Z1396⟩,⟨Z2136,Z5748,Z2136,Z2136⟩,⟨Z3026,(R (R Z6977 u21 21) u85 85),Z3026,Z3026⟩⟩,⟨⟨Z392,Z4178,(R (R Z7666 u21 21) u85 85),Z392⟩,⟨(R u32 Z1578 32),(R Z5116 u26 26),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2329,(R (R Z6246 u21 21) u85 85),Z2329,Z2329⟩,⟨Z3206,(R Z7131 u116 116),Z3206,Z3206⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R Z4442 u26 26),Z7775,(R (R Z720 u74 74) u77 77)⟩,⟨(R u51 Z1771 51),Z5261,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2478 112),Z6535,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3433,Z7353,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),(R u1 Z42 1)⟩,⟨(R u119 Z1194 119),Z4694,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2007,(R Z5610 u26 26),Z2007,Z2007⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z6828 u21 21) u85 85),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z277,Z4002,Z7602,Z277⟩,⟨(R u32 Z1432 32),Z4995,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2183,Z5845,Z2183,Z2183⟩,⟨Z3088,Z7007,Z3088,Z3088⟩⟩,⟨⟨Z520,(R Z4232 u107 107),(R Z7688 u89 89),Z520⟩,⟨(R u32 Z1628 32),(R Z5142 u107 107),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),(R Z6322 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3260,Z7156,Z3260,Z3260⟩⟩,⟨⟨(R Z773 u77 77),Z4488,Z7817,(R Z773 u77 77)⟩,⟨Z1843,(R Z5314 u26 26),Z1843,Z1843⟩,⟨(R u113 Z2519 113),Z6602,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3460,(R Z7383 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R Z7528 u82 82),(R u1 Z104 1)⟩,⟨(R u96 Z1236 96),Z4758,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),(R (R Z5632 u26 26) u107 107),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2933 113),(R Z6873 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z305,Z4060,Z7624,Z305⟩,⟨Z1485,Z5057,Z1485,Z1485⟩,⟨Z2214,(R (R Z5982 u21 21) u85 85),Z2214,Z2214⟩,⟨Z3132,(R (R Z7084 u82 82) u89 89),Z3132,Z3132⟩⟩,⟨⟨Z565,Z4302,(R Z7711 u89 89),Z565⟩,⟨(R u96 Z1650 96),Z5176,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2399,Z6418,Z2399,Z2399⟩,⟨Z3327,(R (R Z7314 u82 82) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z936,Z4538,Z936,Z936⟩,⟨Z1873,(R Z5418 u26 26),Z1873,Z1873⟩,⟨(R u51 Z2636 51),Z6718,(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3540,(R Z7414 u77 77),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z183,Z3859,(R (R Z7556 u82 82) u116 116),Z183⟩,⟨(R (R Z1359 u74 74) u82 82),Z4854,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u112 Z2073 112),(R Z5666 u107 107),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2989,(R Z6945 u77 77),Z2989,Z2989⟩⟩,⟨⟨(R Z349 u67 67),Z4122,(R (R Z7647 u21 21) u85 85),(R Z349 u67 67)⟩,⟨(R u96 Z1546 96),Z5078,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2286 112),(R Z6078 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3165,(R (R Z7111 u21 21) u85 85),Z3165,Z3165⟩⟩,⟨⟨Z628,Z4374,(R Z7735 u116 116),Z628⟩,⟨Z1727,Z5233,Z1727,Z1727⟩,⟨(R u112 Z2436 112),(R (R Z6468 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3384,(R (R Z7335 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨Z1005,Z4596,Z1005,Z1005⟩,⟨Z1943,Z5466,Z1943,Z1943⟩,⟨Z2750,Z6769,Z2750,Z2750⟩,⟨Z3616,(R (R (R Z7438 u77 77) u89 89) u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3672,(R (R Z7490 u82 82) u89 89),(R u65 Z29 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4666,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1972,(R Z5591 u26 26),Z1972,Z1972⟩,⟨Z2782,Z6811,Z2782,Z2782⟩⟩,⟨⟨Z247,Z3881,(R Z7586 u89 89),Z247⟩,⟨Z1406,(R Z4966 u26 26),Z1406,Z1406⟩,⟨(R u10 Z2145 10),Z5781,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R (R Z3046 u107 107) u115 115),(R Z6984 u89 89),(R (R Z3046 u107 107) u115 115),(R (R Z3046 u107 107) u115 115)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4202 u26 26),(R (R Z7671 u21 21) u85 85),(R u65 Z447 65)⟩,⟨(R u32 Z1582 32),(R Z5120 u26 26),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2338,(R Z6272 u116 116),Z2338,Z2338⟩,⟨Z3211,Z7138,Z3211,Z3211⟩⟩,⟨⟨Z735,(R Z4450 u26 26),Z7781,Z735⟩,⟨(R u51 Z1785 51),Z5265,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2483 112),(R Z6546 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3439,Z7360,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,(R (R (R Z7511 u21 21) u82 82) u85 85),(R u65 Z62 65)⟩,⟨(R u32 Z1206 32),Z4702,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2015 119),(R Z5616 u26 26),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z2861 u55 55),(R Z6838 u89 89),(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z288,Z4014,Z7607,Z288⟩,⟨(R u96 Z1446 96),Z5007,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2187 u74 74),Z5867,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3101,(R Z7025 u116 116),Z3101,Z3101⟩⟩,⟨⟨Z531,Z4254,(R Z7695 u89 89),Z531⟩,⟨(R u32 Z1633 32),Z5146,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),(R (R (R Z6353 u21 21) u82 82) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7166,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4496,Z7825,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1848,(R Z5347 u26 26),Z1848,Z1848⟩,⟨(R u113 Z2554 113),(R Z6630 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3467,(R (R Z7398 u77 77) u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z150,Z3826,(R Z7537 u82 82),Z150⟩,⟨(R u96 Z1244 96),Z4769,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),(R Z5637 u26 26),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,Z6893,Z2958,Z2958⟩⟩,⟨⟨Z310,Z4074,(R (R (R Z7634 u21 21) u85 85) u89 89),Z310⟩,⟨(R (R Z1514 u85 85) u89 89),Z5062,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2248 48),(R Z6006 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3137,(R Z7092 u82 82),Z3137,Z3137⟩⟩,⟨⟨Z599,(R Z4320 u26 26),(R Z7717 u89 89),Z599⟩,⟨(R u96 Z1654 96),Z5184,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,(R Z7321 u89 89),Z3335,Z3335⟩⟩,⟨⟨(R u51 Z946 51),Z4560,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z5434 u26 26),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2646,Z6726,Z2646,Z2646⟩,⟨Z3557,(R Z7422 u77 77),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z187,Z3863,(R (R Z7568 u21 21) u85 85),Z187⟩,⟨Z1371,Z4875,Z1371,Z1371⟩,⟨Z2083,Z5720,Z2083,Z2083⟩,⟨Z2994,(R (R Z6959 u21 21) u85 85),Z2994,Z2994⟩⟩,⟨⟨Z354,Z4130,(R (R Z7652 u21 21) u85 85),Z354⟩,⟨(R u96 Z1556 96),Z5091,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2305,Z6118,Z2305,Z2305⟩,⟨Z3181,(R (R Z7116 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z638,(R Z4398 u107 107),Z7741,Z638⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z5240 u26 26),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R (R Z6474 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3394,(R (R Z7340 u21 21) u85 85),Z3394,Z3394⟩⟩,⟨⟨(R Z1036 u82 82),Z4610,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1951,(R Z5482 u107 107),Z1951,Z1951⟩,⟨Z2762,Z6777,Z2762,Z2762⟩,⟨Z3620,(R (R Z7443 u77 77) u89 89),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3684,(R (R Z7495 u82 82) u116 116),(R (R u65 Z34 65) u67 67)⟩,⟨Z1148,(R Z4676 u107 107),Z1148,Z1148⟩,⟨Z1990,(R Z5598 u26 26),Z1990,Z1990⟩,⟨(R u119 Z2816 119),Z6817,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z262,Z3885,Z7590,Z262⟩,⟨(R Z1410 u89 89),(R Z4982 u26 26),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2157,Z5809,Z2157,Z2157⟩,⟨Z3052,Z6993,Z3052,Z3052⟩⟩,⟨⟨(R (R u10 (R Z480 u9 9) 10) u26 26),Z4212,(R (R (R Z7676 u21 21) u85 85) u116 116),(R (R u10 (R Z480 u9 9) 10) u26 26)⟩,⟨(R u96 Z1602 96),(R Z5126 u26 26),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2345 u77 77),(R Z6298 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R Z3235 u55 55),Z7145,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z740,(R Z4462 u26 26),(R Z7797 u116 116),Z740⟩,⟨Z1818,Z5280,Z1818,Z1818⟩,⟨(R u113 Z2507 113),Z6562,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3447,Z7367,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3741,(R (R (R Z7516 u82 82) u89 89) u116 116),(R u1 Z90 1)⟩,⟨(R u32 Z1215 32),Z4710,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2019 119),(R Z5620 u26 26),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2869 119),(R Z6842 u116 116),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z294,(R Z4028 u107 107),Z7613,Z294⟩,⟨(R u96 Z1456 96),Z5034,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2201,Z5934,Z2201,Z2201⟩,⟨Z3108,(R (R Z7056 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z539,Z4270,(R (R Z7699 u89 89) u116 116),Z539⟩,⟨(R u32 Z1642 32),Z5152,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),(R Z6370 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7305 u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4510,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1859,Z5371,Z1859,Z1859⟩,⟨(R u51 (R u49 Z2578 49) 51),Z6652,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3495,(R (R Z7404 u77 77) u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z160,Z3831,(R Z7544 u82 82),Z160⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u26 26) u57 57),Z4779,(R (R (R (R Z1278 u9 9) u17 17) u26 26) u57 57),(R (R (R (R Z1278 u9 9) u17 17) u26 26) u57 57)⟩,⟨(R u48 Z2050 48),(R Z5644 u26 26),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2975,Z6923,Z2975,Z2975⟩⟩,⟨⟨Z326,Z4086,(R (R (R Z7638 u21 21) u85 85) u89 89),Z326⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z5067 u107 107),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2255 48),(R Z6042 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3152,Z7097,Z3152,Z3152⟩⟩,⟨⟨(R Z613 u74 74),Z4338,(R (R Z7722 u89 89) u116 116),(R Z613 u74 74)⟩,⟨(R u96 Z1658 96),Z5203,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),(R (R Z6457 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3351,Z7325,Z3351,Z3351⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4570,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1918,(R Z5438 u26 26),Z1918,Z1918⟩,⟨(R u113 Z2712 113),Z6735,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3572,(R (R (R Z7426 u21 21) u77 77) u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3869,(R (R (R Z7572 u21 21) u85 85) u116 116),(R Z191 u67 67)⟩,⟨Z1375,Z4912,Z1375,Z1375⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5733,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3004 51),Z6966,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z374,Z4146,(R (R Z7657 u21 21) u85 85),Z374⟩,⟨(R u96 Z1560 96),(R Z5096 u107 107),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2313,Z6132,Z2313,Z2313⟩,⟨Z3190,(R Z7120 u89 89),Z3190,Z3190⟩⟩,⟨⟨Z671,(R Z4422 u26 26),(R Z7748 u116 116),Z671⟩,⟨Z1755,Z5247,Z1755,Z1755⟩,⟨(R u48 Z2469 48),(R (R Z6486 u21 21) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3412,(R Z7344 u89 89),Z3412,Z3412⟩⟩,⟨⟨(R Z1040 u116 116),(R Z4626 u107 107),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1956,(R Z5511 u26 26),Z1956,Z1956⟩,⟨Z2770,(R (R Z6795 u82 82) u89 89),Z2770,Z2770⟩,⟨Z3637,(R Z7453 u77 77),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3658,(R (R Z7462 u77 77) u116 116),(R u1 Z8 1)⟩,⟨Z1113,Z4642,Z1113,Z1113⟩,⟨Z1962,(R Z5519 u26 26),Z1962,Z1962⟩,⟨Z2775,(R Z6804 u82 82),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z205 1),Z3874,(R Z7578 u89 89),(R u1 Z205 1)⟩,⟨Z1385,Z4930,Z1385,Z1385⟩,⟨(R Z2133 u107 107),Z5744,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u51 Z3016 51),(R (R Z6974 u21 21) u85 85),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z380,(R Z4166 u107 107),(R (R Z7662 u21 21) u85 85),Z380⟩,⟨(R u32 Z1575 32),Z5104,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2319,Z6150,Z2319,Z2319⟩,⟨Z3202,(R Z7127 u89 89),Z3202,Z3202⟩⟩,⟨⟨Z695,(R Z4434 u26 26),Z7769,Z695⟩,⟨Z1763,Z5258,Z1763,Z1763⟩,⟨(R u112 Z2475 112),(R Z6494 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3427,(R Z7350 u89 89),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3704,(R (R (R Z7503 u21 21) u82 82) u85 85),(R u1 Z39 1)⟩,⟨Z1191,(R Z4688 u107 107),Z1191,Z1191⟩,⟨(R Z2002 u55 55),(R Z5603 u26 26),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2828 119),(R (R Z6822 u21 21) u85 85),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z267,Z3986,Z7598,Z267⟩,⟨(R u32 Z1420 32),(R Z4990 u26 26),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2170,(R Z5838 u107 107),Z2170,Z2170⟩,⟨Z3078,(R Z7003 u116 116),Z3078,Z3078⟩⟩,⟨⟨Z517,Z4226,(R (R Z7685 u21 21) u85 85),Z517⟩,⟨(R u96 Z1607 96),Z5139,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2350 48),(R Z6314 u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u119 Z3252 119),(R Z7152 u116 116),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z768,Z4478,(R Z7805 u116 116),Z768⟩,⟨Z1830,Z5304,Z1830,Z1830⟩,⟨(R u113 Z2516 113),(R Z6578 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3455,(R Z7377 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3761,(R Z7524 u82 82),(R u1 Z101 1)⟩,⟨(R u96 Z1229 96),Z4751,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,(R Z5627 u26 26),Z2025,Z2025⟩,⟨(R u113 Z2924 113),(R Z6863 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z299,Z4050,(R Z7620 u116 116),Z299⟩,⟨Z1478,Z5049,Z1478,Z1478⟩,⟨Z2210,(R Z5970 u77 77),Z2210,Z2210⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7079 u77 77),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z562 u67 67) u107 107),(R Z4290 u107 107),(R Z7707 u89 89),(R (R Z562 u67 67) u107 107)⟩,⟨(R u96 Z1647 96),Z5167,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3323,(R Z7311 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z4530 u107 107),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1869 u116 116),(R Z5403 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u51 Z2633 51),Z6686,(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3533,(R (R (R Z7411 u21 21) u77 77) u85 85),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z167,Z3849,(R Z7551 u82 82),Z167⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z4831 u26 26),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2067 112),Z5656,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2985,(R Z6938 u77 77),Z2985,Z2985⟩⟩,⟨⟨Z346,Z4104,(R (R Z7644 u21 21) u85 85),Z346⟩,⟨(R u32 Z1533 32),Z5072,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2280 112),Z6063,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3158,(R (R Z7108 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z622,Z4358,(R Z7732 u89 89),Z622⟩,⟨Z1712,Z5224,Z1712,Z1712⟩,⟨(R u112 Z2430 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3372,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3372,Z3372⟩⟩,⟨⟨Z992,Z4584,Z992,Z992⟩,⟨Z1930,Z5447,Z1930,Z1930⟩,⟨Z2734,Z6766,Z2734,Z2734⟩,⟨Z3613,(R (R (R Z7432 u21 21) u77 77) u85 85),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R Z7482 u77 77),(R u65 Z22 65)⟩,⟨Z1137,Z4654,Z1137,Z1137⟩,⟨Z1969,(R Z5588 u26 26),Z1969,Z1969⟩,⟨Z2779,Z6808,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z227 65),Z3878,(R (R Z7582 u89 89) u116 116),(R u65 Z227 65)⟩,⟨Z1403,(R Z4953 u26 26),Z1403,Z1403⟩,⟨(R u10 Z2140 10),Z5750,(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨Z3029,(R (R Z6979 u21 21) u85 85),Z3029,Z3029⟩⟩,⟨⟨Z403,Z4182,(R (R (R Z7667 u21 21) u85 85) u116 116),Z403⟩,⟨(R u32 Z1579 32),(R Z5117 u26 26),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2332,(R (R Z6247 u21 21) u85 85),Z2332,Z2332⟩,⟨Z3207,Z7135,Z3207,Z3207⟩⟩,⟨⟨(R Z721 u77 77),(R Z4444 u26 26),(R Z7776 u116 116),(R Z721 u77 77)⟩,⟨(R u51 Z1773 51),(R Z5262 u107 107),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2479 112),Z6538,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3434,Z7355,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3719,(R (R (R Z7507 u21 21) u82 82) u85 85),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1195 u85 85),Z4696,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u119 Z2009 119),(R (R Z5611 u26 26) u107 107),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6830 u89 89),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z283,Z4006,Z7603,Z283⟩,⟨(R u96 Z1440 96),(R Z4996 u107 107),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2184 u74 74),Z5863,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3094,Z7009,Z3094,Z3094⟩⟩,⟨⟨Z522,Z4234,(R Z7689 u89 89),Z522⟩,⟨(R u32 Z1629 32),Z5143,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),(R Z6324 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3264,(R Z7158 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R Z774 u77 77),(R Z4490 u107 107),(R Z7818 u116 116),(R Z774 u77 77)⟩,⟨Z1844,(R Z5342 u26 26),Z1844,Z1844⟩,⟨(R u113 Z2520 113),(R Z6606 u116 116),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3463,(R Z7386 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3813,(R Z7530 u82 82),Z141⟩,⟨(R u96 Z1238 96),Z4761,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),(R Z5633 u26 26),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2936 113),(R (R Z6889 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z307,Z4062,Z7625,Z307⟩,⟨Z1489,Z5058,Z1489,Z1489⟩,⟨Z2242,Z5990,Z2242,Z2242⟩,⟨Z3133,(R Z7086 u82 82),Z3133,Z3133⟩⟩,⟨⟨(R u10 Z567 10),Z4306,(R (R Z7712 u89 89) u116 116),(R u10 Z567 10)⟩,⟨(R u96 Z1651 96),Z5177,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2401,Z6422,Z2401,Z2401⟩,⟨Z3328,(R Z7317 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z941,Z4542,Z941,Z941⟩,⟨Z1880,(R Z5431 u26 26),Z1880,Z1880⟩,⟨(R u51 Z2637 51),(R (R Z6719 u21 21) u85 85),(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3542,(R Z7416 u77 77),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z184,Z3860,(R Z7559 u82 82),Z184⟩,⟨Z1360,Z4859,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z5680,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2990,(R (R (R Z6947 u21 21) u82 82) u85 85),Z2990,Z2990⟩⟩,⟨⟨(R Z351 u67 67),Z4124,(R (R Z7649 u21 21) u85 85),(R Z351 u67 67)⟩,⟨(R u96 Z1547 96),Z5083,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2287 112),Z6084,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3167,(R (R (R Z7112 u21 21) u85 85) u116 116),Z3167,Z3167⟩⟩,⟨⟨Z632,Z4378,Z7738,Z632⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5235 u26 26),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R (R (R Z6469 u21 21) u85 85) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3385,(R (R Z7336 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z1014,(R Z4598 u107 107),Z1014,Z1014⟩,⟨Z1945,Z5474,Z1945,Z1945⟩,⟨Z2754,Z6770,Z2754,Z2754⟩,⟨Z3617,(R (R Z7439 u77 77) u89 89),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,(R Z7491 u82 82),(R u65 Z30 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4668,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1974,(R (R Z5592 u26 26) u107 107),Z1974,Z1974⟩,⟨Z2783,(R Z6812 u116 116),Z2783,Z2783⟩⟩,⟨⟨Z249,Z3882,(R Z7587 u89 89),Z249⟩,⟨(R Z1407 u89 89),(R Z4979 u26 26),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u10 Z2146 10),Z5782,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R Z3047 u115 115),(R (R Z6986 u89 89) u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),(R Z4204 u26 26),(R (R Z7672 u21 21) u85 85),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R u96 Z1599 96),(R (R Z5121 u26 26) u107 107),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2342,Z6274,Z2342,Z2342⟩,⟨(R Z3232 u55 55),(R Z7139 u116 116),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z736,(R Z4452 u26 26),(R Z7784 u116 116),Z736⟩,⟨(R (R Z1812 u107 107) u115 115),Z5266,(R (R Z1812 u107 107) u115 115),(R (R Z1812 u107 107) u115 115)⟩,⟨(R u112 Z2484 112),Z6557,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3443,Z7361,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R (R Z7512 u82 82) u89 89),(R u65 Z65 65)⟩,⟨(R u32 Z1209 32),Z4704,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2016,(R Z5617 u26 26),Z2016,Z2016⟩,⟨(R Z2864 u55 55),Z6839,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z290,Z4018,Z7609,Z290⟩,⟨(R u96 Z1450 96),Z5014,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2188 u74 74),Z5869,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3103 u116 116),Z7029,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z532,(R Z4262 u26 26),(R Z7696 u89 89),Z532⟩,⟨(R u32 Z1634 32),Z5147,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z6354 u21 21) u82 82) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7294 u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4498,(R Z7835 u116 116),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1851,(R Z5351 u26 26),Z1851,Z1851⟩,⟨(R u113 Z2556 113),Z6634,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3488,(R (R (R (R Z7399 u21 21) u77 77) u82 82) u85 85),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z152,Z3827,(R Z7539 u82 82),Z152⟩,⟨(R u96 Z1245 96),Z4773,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),(R (R Z5638 u26 26) u107 107),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z2970 u26 26) u50 50) u57 57),Z6894,(R (R (R Z2970 u26 26) u50 50) u57 57),(R (R (R Z2970 u26 26) u50 50) u57 57)⟩⟩,⟨⟨Z318,Z4078,(R (R (R Z7635 u21 21) u85 85) u89 89),Z318⟩,⟨(R (R Z1515 u77 77) u89 89),Z5064,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2249 48),Z6018,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3138,(R Z7093 u82 82),Z3138,Z3138⟩⟩,⟨⟨Z600,Z4326,(R (R Z7718 u89 89) u116 116),Z600⟩,⟨(R u96 Z1655 96),Z5185,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),(R (R Z6453 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,Z7322,Z3337,Z3337⟩⟩,⟨⟨(R u51 Z956 51),Z4562,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z5435 u26 26),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2647,Z6729,Z2647,Z2647⟩,⟨Z3559,(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3864,(R (R Z7569 u21 21) u85 85),(R Z188 u67 67)⟩,⟨Z1372,Z4904,Z1372,Z1372⟩,⟨Z2084,Z5723,Z2084,Z2084⟩,⟨Z2996,(R Z6960 u89 89),Z2996,Z2996⟩⟩,⟨⟨Z356,(R Z4138 u26 26),(R (R Z7653 u21 21) u85 85),Z356⟩,⟨(R u96 Z1557 96),Z5092,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2306,(R (R Z6122 u21 21) u85 85),Z2306,Z2306⟩,⟨Z3182,(R (R Z7117 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R Z640 u9 9),(R Z4400 u107 107),(R Z7742 u116 116),(R Z640 u9 9)⟩,⟨Z1749,(R (R Z5241 u26 26) u107 107),Z1749,Z1749⟩,⟨(R u48 Z2462 48),(R (R Z6476 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3395,(R (R Z7341 u21 21) u85 85),Z3395,Z3395⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z4614,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1953,Z5489,Z1953,Z1953⟩,⟨Z2763,(R Z6780 u77 77),Z2763,Z2763⟩,⟨Z3632,(R Z7445 u77 77),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3697,(R Z7496 u82 82),Z35⟩,⟨(R (R Z1172 u21 21) u55 55),(R Z4678 u107 107),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1992,(R Z5599 u26 26),Z1992,Z1992⟩,⟨(R u119 Z2821 119),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z263,Z3886,(R Z7591 u116 116),Z263⟩,⟨(R Z1412 u89 89),(R Z4984 u26 26),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2164,Z5810,Z2164,Z2164⟩,⟨Z3054,Z6994,Z3054,Z3054⟩⟩,⟨⟨(R u10 (R Z481 u9 9) 10),Z4214,(R (R (R Z7677 u21 21) u85 85) u116 116),(R u10 (R Z481 u9 9) 10)⟩,⟨(R u96 Z1603 96),Z5127,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2346 u77 77),(R (R (R Z6302 u21 21) u77 77) u85 85),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R Z3236 u55 55),(R Z7146 u116 116),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z747,(R Z4466 u26 26),Z7798,Z747⟩,⟨Z1819,Z5287,Z1819,Z1819⟩,⟨(R u113 Z2508 113),Z6566,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3449,Z7368,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R (R Z7520 u82 82) u89 89),(R u1 Z91 1)⟩,⟨(R u32 Z1216 32),Z4714,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2020 119),(R Z5623 u26 26),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2870 119),Z6847,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z295,Z4032,Z7615,Z295⟩,⟨(R u96 Z1457 96),Z5035,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2203,Z5951,Z2203,Z2203⟩,⟨Z3109,Z7066,Z3109,Z3109⟩⟩,⟨⟨Z544,Z4274,(R Z7700 u89 89),Z544⟩,⟨(R u96 Z1643 96),Z5158,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),(R (R Z6378 u82 82) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7307 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4514,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1865 u116 116),Z5372,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z6656 u116 116),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3496,(R (R (R Z7405 u77 77) u82 82) u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z161,Z3832,(R Z7545 u82 82),Z161⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u26 26) u57 57),(R Z4800 u26 26),(R (R (R (R Z1279 u9 9) u17 17) u26 26) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u26 26) u57 57)⟩,⟨(R u112 Z2058 112),(R Z5645 u26 26),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2978,(R Z6926 u116 116),Z2978,Z2978⟩⟩,⟨⟨Z334,Z4090,(R (R (R Z7640 u21 21) u85 85) u89 89),Z334⟩,⟨Z1519,Z5068,Z1519,Z1519⟩,⟨(R u48 Z2259 48),(R Z6046 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3153,(R Z7101 u116 116),Z3153,Z3153⟩⟩,⟨⟨(R Z614 u74 74),Z4342,(R Z7725 u89 89),(R Z614 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5209 u26 26),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2409 48),(R (R Z6458 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3352,(R Z7326 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4574,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1920,(R Z5439 u26 26),Z1920,Z1920⟩,⟨(R u113 Z2713 113),(R (R Z6736 u21 21) u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3579,(R (R (R Z7427 u21 21) u77 77) u85 85),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z194,Z3870,(R (R Z7573 u21 21) u85 85),Z194⟩,⟨Z1376,Z4914,Z1376,Z1376⟩,⟨Z2116,Z5736,Z2116,Z2116⟩,⟨Z3005,Z6969,Z3005,Z3005⟩⟩,⟨⟨Z375,Z4148,(R (R Z7658 u21 21) u85 85),Z375⟩,⟨(R u96 Z1561 96),Z5097,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2314,Z6134,Z2314,Z2314⟩,⟨Z3191,(R (R Z7122 u89 89) u116 116),Z3191,Z3191⟩⟩,⟨⟨(R u10 Z676 10),(R Z4424 u26 26),Z7752,(R u10 Z676 10)⟩,⟨Z1759,Z5248,Z1759,Z1759⟩,⟨(R u48 Z2471 48),(R (R Z6488 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3417,(R Z7345 u89 89),Z3417,Z3417⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z4628 u107 107),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1957,(R Z5512 u26 26),Z1957,Z1957⟩,⟨Z2771,(R Z6796 u82 82),Z2771,Z2771⟩,⟨Z3639,(R Z7454 u77 77),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3660,(R Z7463 u77 77),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1114,Z4646,Z1114,Z1114⟩,⟨Z1966,(R Z5520 u26 26),Z1966,Z1966⟩,⟨Z2776,(R Z6805 u82 82),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z207 1),Z3875,(R Z7579 u89 89),(R u1 Z207 1)⟩,⟨Z1394,Z4932,Z1394,Z1394⟩,⟨Z2134,Z5745,Z2134,Z2134⟩,⟨Z3018,(R (R Z6975 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z389,Z4170,(R (R Z7664 u21 21) u85 85),Z389⟩,⟨(R u32 Z1576 32),Z5110,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2326,Z6158,Z2326,Z2326⟩,⟨Z3203,Z7129,Z3203,Z3203⟩⟩,⟨⟨Z717,(R Z4436 u26 26),(R Z7770 u116 116),Z717⟩,⟨Z1765,Z5259,Z1765,Z1765⟩,⟨(R u112 Z2476 112),(R Z6498 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3428,(R Z7351 u89 89),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3706,(R (R (R Z7504 u21 21) u82 82) u85 85),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u119 Z1192 119),(R Z4690 u107 107),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2004,(R Z5606 u26 26),Z2004,Z2004⟩,⟨(R u119 Z2833 119),(R (R (R Z6823 u21 21) u85 85) u116 116),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z270,Z3990,(R Z7599 u116 116),Z270⟩,⟨(R u32 Z1430 32),Z4992,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2176,(R Z5841 u107 107),Z2176,Z2176⟩,⟨Z3081,Z7004,Z3081,Z3081⟩⟩,⟨⟨Z518,Z4228,(R (R Z7686 u21 21) u85 85),Z518⟩,⟨(R u96 Z1608 96),Z5140,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2351 48),(R Z6315 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u119 Z3254 119),Z7153,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z771 u77 77),Z4482,(R Z7806 u116 116),(R Z771 u77 77)⟩,⟨Z1834,Z5305,Z1834,Z1834⟩,⟨(R u113 Z2517 113),Z6590,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3456,Z7380,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,(R (R Z7525 u82 82) u116 116),(R u1 Z102 1)⟩,⟨(R u96 Z1232 96),(R Z4755 u26 26),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,(R Z5630 u26 26),Z2030,Z2030⟩,⟨(R u113 Z2927 113),Z6867,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z300,Z4054,(R Z7621 u116 116),Z300⟩,⟨Z1479,Z5050,Z1479,Z1479⟩,⟨Z2211,(R Z5974 u82 82),Z2211,Z2211⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7082 u82 82),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z563 u67 67) u107 107),Z4294,(R Z7709 u89 89),(R (R Z563 u67 67) u107 107)⟩,⟨(R u96 Z1648 96),(R Z5172 u107 107),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),Z6410,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3325,(R Z7312 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z907 u17 17) u26 26) u50 50),Z4534,(R (R (R Z907 u17 17) u26 26) u50 50),(R (R (R Z907 u17 17) u26 26) u50 50)⟩,⟨(R Z1870 u116 116),Z5410,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u51 Z2634 51),Z6702,(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3534,(R (R Z7412 u77 77) u89 89),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z179,Z3854,(R (R Z7554 u82 82) u116 116),Z179⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z4833 u26 26),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2070 112),Z5658,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2986,(R Z6939 u77 77),Z2986,Z2986⟩⟩,⟨⟨(R Z347 u67 67),Z4114,(R (R Z7645 u21 21) u85 85),(R Z347 u67 67)⟩,⟨(R u32 Z1534 32),(R Z5075 u26 26),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2281 112),Z6066,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3163,(R (R Z7109 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z626,Z4362,Z7733,Z626⟩,⟨Z1723,Z5228,Z1723,Z1723⟩,⟨(R u112 Z2431 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3378,(R (R Z7333 u21 21) u85 85),Z3378,Z3378⟩⟩,⟨⟨Z993,Z4586,Z993,Z993⟩,⟨Z1931,Z5459,Z1931,Z1931⟩,⟨Z2748,(R (R Z6767 u21 21) u85 85),Z2748,Z2748⟩,⟨Z3614,(R (R (R Z7433 u21 21) u77 77) u85 85),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R Z7487 u77 77),(R u65 Z23 65)⟩,⟨Z1141,Z4656,Z1141,Z1141⟩,⟨Z1970,(R Z5589 u26 26),Z1970,Z1970⟩,⟨Z2780,Z6809,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R Z7583 u89 89),(R u65 Z233 65)⟩,⟨Z1404,Z4957,Z1404,Z1404⟩,⟨(R u10 Z2143 10),Z5751,(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z3032,(R (R Z6980 u21 21) u85 85),Z3032,Z3032⟩⟩,⟨⟨Z404,Z4186,(R (R Z7668 u21 21) u85 85),Z404⟩,⟨(R u32 Z1580 32),(R Z5118 u26 26),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2333,Z6254,Z2333,Z2333⟩,⟨Z3208,Z7136,Z3208,Z3208⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4446 u26 26) u107 107),Z7779,(R Z723 u74 74)⟩,⟨(R u51 Z1775 51),Z5263,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2480 112),Z6541,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3436,(R Z7356 u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3721,(R (R (R Z7509 u21 21) u82 82) u85 85),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1201,Z4698,Z1201,Z1201⟩,⟨(R u119 Z2013 119),(R Z5612 u26 26),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z6833 u89 89) u116 116),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z286,Z4010,Z7604,Z286⟩,⟨(R u96 Z1444 96),Z4997,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2185 u74 74),Z5864,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3099 u116 116),(R Z7016 u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z529,Z4236,(R Z7690 u89 89),Z529⟩,⟨(R u32 Z1631 32),Z5144,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2361 48),(R (R Z6326 u77 77) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7160 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z775,(R Z4492 u107 107),(R Z7820 u116 116),Z775⟩,⟨Z1845,(R Z5343 u26 26),Z1845,Z1845⟩,⟨(R (R u113 Z2521 113) u115 115),Z6618,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3464,Z7390,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z146,Z3817,(R Z7532 u82 82),Z146⟩,⟨(R u96 Z1241 96),Z4763,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),(R Z5635 u26 26),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2942 u89 89),(R Z6890 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z308,(R Z4070 u26 26),Z7626,Z308⟩,⟨(R Z1490 u21 21),Z5059,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2243 48),Z5994,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3134,(R Z7088 u82 82),Z3134,Z3134⟩⟩,⟨⟨(R u10 Z568 10),Z4310,(R Z7715 u89 89),(R u10 Z568 10)⟩,⟨(R u96 Z1652 96),(R Z5178 u107 107),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,(R Z7318 u82 82),Z3331,Z3331⟩⟩,⟨⟨Z944,Z4546,Z944,Z944⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z5432 u26 26),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u51 Z2638 51),(R Z6720 u89 89),(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3543,(R (R Z7417 u77 77) u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z185,Z3861,(R Z7566 u82 82),Z185⟩,⟨Z1362,Z4861,Z1362,Z1362⟩,⟨(R u112 Z2076 112),Z5692,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2991,(R Z6954 u82 82),Z2991,Z2991⟩⟩,⟨⟨(R Z352 u67 67),Z4126,(R (R Z7650 u21 21) u85 85),(R Z352 u67 67)⟩,⟨(R u96 Z1548 96),(R Z5089 u26 26),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2292 u107 107),Z6090,(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3179,(R (R Z7113 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z633,Z4386,Z7739,Z633⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z5236 u26 26),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R (R (R Z6470 u21 21) u85 85) u116 116),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3392,(R (R (R Z7337 u21 21) u85 85) u116 116),Z3392,Z3392⟩⟩,⟨⟨Z1021,Z4602,Z1021,Z1021⟩,⟨Z1948,Z5480,Z1948,Z1948⟩,⟨(R (R Z2755 u50 50) u53 53),Z6772,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3618,(R (R Z7441 u77 77) u89 89),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3677,(R Z7493 u82 82),(R u65 Z31 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4672,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1976,(R Z5596 u26 26),Z1976,Z1976⟩,⟨Z2785,Z6813,Z2785,Z2785⟩⟩,⟨⟨Z256,Z3883,Z7588,Z256⟩,⟨(R Z1408 u89 89),(R Z4980 u26 26),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u10 Z2154 10),Z5797,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨(R (R Z3049 u107 107) u115 115),(R Z6987 u89 89),(R (R Z3049 u107 107) u115 115),(R (R Z3049 u107 107) u115 115)⟩⟩,⟨⟨(R u10 Z470 10),Z4206,(R (R (R Z7673 u21 21) u85 85) u116 116),(R u10 Z470 10)⟩,⟨(R u96 Z1600 96),(R Z5122 u26 26),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2343 u77 77),Z6290,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨(R Z3233 u55 55),Z7140,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z738,(R Z4454 u26 26),(R Z7785 u116 116),Z738⟩,⟨(R (R (R Z1815 u67 67) u107 107) u115 115),Z5267,(R (R (R Z1815 u67 67) u107 107) u115 115),(R (R (R Z1815 u67 67) u107 107) u115 115)⟩,⟨(R u112 Z2485 112),Z6558,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3445,Z7363,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R (R Z7514 u82 82) u89 89),(R u65 Z68 65)⟩,⟨(R u32 Z1210 32),Z4706,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2017 119),(R Z5618 u26 26),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2865 u55 55),Z6840,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z292,Z4024,Z7610,Z292⟩,⟨(R u96 Z1451 96),Z5019,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2192,Z5879,Z2192,Z2192⟩,⟨(R Z3104 u116 116),(R Z7054 u82 82),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z533 u9 9),(R Z4264 u26 26),(R Z7697 u89 89),(R Z533 u9 9)⟩,⟨(R u32 Z1636 32),Z5148,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2375 112),(R Z6362 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7295 u21 21) u77 77) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4502,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1853,(R Z5357 u107 107),Z1853,Z1853⟩,⟨(R (R Z2574 u82 82) u116 116),Z6641,(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,⟨Z3491,(R (R (R Z7400 u77 77) u82 82) u89 89),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z158,Z3829,(R (R Z7540 u82 82) u116 116),Z158⟩,⟨(R u96 Z1247 96),Z4774,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),(R (R Z5641 u26 26) u107 107),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z2971 u26 26) u50 50) u57 57),(R Z6895 u116 116),(R (R (R Z2971 u26 26) u50 50) u57 57),(R (R (R Z2971 u26 26) u50 50) u57 57)⟩⟩,⟨⟨Z320,Z4080,(R (R (R Z7636 u21 21) u85 85) u89 89),Z320⟩,⟨(R (R Z1516 u77 77) u85 85),Z5065,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2253 48),Z6030,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3145,(R (R Z7095 u21 21) u85 85),Z3145,Z3145⟩⟩,⟨⟨Z601,Z4330,(R (R Z7720 u89 89) u116 116),Z601⟩,⟨(R u96 Z1656 96),Z5186,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),(R (R Z6454 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,Z7323,Z3339,Z3339⟩⟩,⟨⟨Z967,Z4564,Z967,Z967⟩,⟨Z1899,(R Z5436 u26 26),Z1899,Z1899⟩,⟨Z2648,Z6732,Z2648,Z2648⟩,⟨Z3560,(R (R (R Z7424 u21 21) u77 77) u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3866,(R (R Z7570 u21 21) u85 85),(R Z189 u67 67)⟩,⟨Z1373,(R Z4908 u26 26),Z1373,Z1373⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5724,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2997,Z6961,Z2997,Z2997⟩⟩,⟨⟨Z357,(R Z4140 u26 26),(R (R (R Z7654 u21 21) u85 85) u116 116),Z357⟩,⟨(R u96 Z1558 96),Z5093,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2311,(R Z6126 u89 89),Z2311,Z2311⟩,⟨Z3184,(R Z7118 u89 89),Z3184,Z3184⟩⟩,⟨⟨(R Z643 u9 9),Z4402,Z7743,(R Z643 u9 9)⟩,⟨Z1750,(R Z5242 u26 26),Z1750,Z1750⟩,⟨(R u48 Z2464 48),(R (R Z6482 u21 21) u85 85),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3397,(R (R Z7342 u21 21) u85 85),Z3397,Z3397⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z4616,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1954,Z5501,Z1954,Z1954⟩,⟨Z2768,(R (R (R Z6781 u21 21) u77 77) u85 85),Z2768,Z2768⟩,⟨Z3633,(R Z7446 u77 77),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3699,(R Z7499 u82 82),(R u1 Z36 1)⟩,⟨(R Z1173 u55 55),(R Z4680 u107 107),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1998 u55 55),(R Z5600 u26 26),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 Z2822 119),(R (R Z6819 u21 21) u85 85),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z264,Z3974,Z7594,Z264⟩,⟨Z1413,(R (R Z4985 u26 26) u107 107),Z1413,Z1413⟩,⟨Z2165,Z5813,Z2165,Z2165⟩,⟨Z3073,Z7000,Z3073,Z3073⟩⟩,⟨⟨(R (R u10 (R Z483 u9 9) 10) u26 26),Z4216,(R (R Z7679 u21 21) u85 85),(R (R u10 (R Z483 u9 9) 10) u26 26)⟩,⟨(R u96 Z1604 96),Z5129,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2347 u77 77),(R (R (R Z6304 u21 21) u77 77) u85 85),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u119 Z3248 119),Z7147,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z748,(R Z4468 u26 26),Z7800,Z748⟩,⟨Z1821,Z5293,Z1821,Z1821⟩,⟨(R u113 Z2509 113),Z6570,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3451,Z7369,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R (R Z7521 u82 82) u89 89),(R u1 Z92 1)⟩,⟨(R u32 Z1218 32),Z4722,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2021,(R Z5624 u26 26),Z2021,Z2021⟩,⟨(R u119 Z2876 119),(R Z6850 u116 116),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z296,Z4034,Z7616,Z296⟩,⟨(R u96 Z1458 96),(R Z5036 u107 107),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2204,Z5954,Z2204,Z2204⟩,⟨Z3115,(R (R (R Z7070 u21 21) u77 77) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z550,Z4278,(R Z7703 u89 89),Z550⟩,⟨(R u96 Z1644 96),Z5160,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),(R (R Z6401 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3317,(R (R (R Z7308 u21 21) u82 82) u85 85),Z3317,Z3317⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4518,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1866,(R Z5384 u107 107),Z1866,Z1866⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6662 u116 116),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3510,(R (R Z7406 u77 77) u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z162,Z3842,(R (R Z7546 u82 82) u116 116),Z162⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4803,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),(R Z5646 u26 26),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2982,Z6930,Z2982,Z2982⟩⟩,⟨⟨Z335,Z4094,(R (R (R Z7641 u21 21) u85 85) u89 89),Z335⟩,⟨(R u32 Z1521 32),Z5069,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2260 48),(R Z6048 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3155,Z7105,Z3155,Z3155⟩⟩,⟨⟨(R Z617 u74 74),(R Z4346 u107 107),(R Z7726 u89 89),(R Z617 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5211,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2410 48),(R (R Z6459 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3355,Z7327,Z3355,Z3355⟩⟩,⟨⟨Z989,Z4576,Z989,Z989⟩,⟨Z1922,(R Z5440 u26 26),Z1922,Z1922⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6741,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3591,(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3871,(R (R Z7575 u21 21) u85 85),(R u1 Z195 1)⟩,⟨Z1378,Z4916,Z1378,Z1378⟩,⟨Z2128,Z5737,Z2128,Z2128⟩,⟨Z3006,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3006,Z3006⟩⟩,⟨⟨Z377,Z4150,(R (R Z7659 u21 21) u85 85),Z377⟩,⟨Z1572,Z5100,Z1572,Z1572⟩,⟨Z2315,Z6138,Z2315,Z2315⟩,⟨Z3192,(R Z7123 u89 89),Z3192,Z3192⟩⟩,⟨⟨(R u10 Z677 10),(R Z4426 u26 26),Z7753,(R u10 Z677 10)⟩,⟨Z1760,Z5251,Z1760,Z1760⟩,⟨(R u112 Z2472 112),(R (R Z6489 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3418,(R Z7346 u89 89),Z3418,Z3418⟩⟩,⟨⟨Z1095,Z4630,Z1095,Z1095⟩,⟨Z1958,(R Z5514 u26 26),Z1958,Z1958⟩,⟨Z2772,(R Z6797 u82 82),Z2772,Z2772⟩,⟨Z3641,(R (R Z7455 u77 77) u116 116),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34719 ok34719)
