import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s19946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7231862351899992031258) (lf 57349) (lf 57349)) (lf 12148170917) (lf 15906676933) (lf 3539327)) (node (node (lf 113810124972175) (lf 7748515306650433257508) (lf 113810124972175) (lf 113810124972175)) (lf 4094074909) (lf 9298276040563618513108) (lf 963872585778118714)) (node (node (lf 981886983952621706) (lf 909824986230341682) (lf 981886983952621706) (lf 981886983952621706)) (lf 1663051) (lf 3350935) (lf 7748272096877392019464)) (node (node (lf 19998916652) (lf 1126034055449444462) (lf 19998916652) (lf 19998916652)) (lf 12617996333166656798742) (lf 3293509) (lf 801718806379905038))) (node (node (node (lf 11074084997) (lf 7231925402294775332890) (lf 11074084997) (lf 11074084997)) (lf 105015642841255) (lf 16846266603) (lf 810737553593761820)) (node (node (lf 10537345157) (lf 9002956954059747770404) (lf 10537345157) (lf 10537345157)) (lf 4228341791) (lf 1693423836756377656) (lf 1117009266760155220)) (node (node (lf 270361) (lf 1098976173398802482) (lf 270361) (lf 270361)) (lf 130305886871749) (lf 3211543) (lf 6125057697579801018376)) (node (lf 4228243495) (lf 67626072694811) (lf 3293523) (lf 1125977980356378638))) (node (node (node (lf 40133315338247) (lf 1062934181703106586) (lf 40133315338247) (lf 40133315338247)) (lf 12416639157) (lf 9298240007368015970476) (lf 810740302842593320)) (node (node (lf 47830836371463) (lf 7748515307749944885286) (lf 47830836371463) (lf 47830836371463)) (lf 1564849) (lf 9298289549712696230074) (lf 7600869300864496861228)) (node (node (lf 1368103) (lf 1062957271581818948) (lf 1368103) (lf 1368103)) (lf 5436465225) (lf 3227941) (lf 9002812823478508863496)) (node (lf 3288703017) (lf 1794205) (lf 3178861) (lf 7231871356900223533078))) (node (node (node (lf 5167751185) (lf 7231871364596804927524) (lf 5167751185) (lf 5167751185)) (lf 94905178124558541550665754) (lf 16443662515) (lf 1144008874291871788)) (node (node (lf 10268893321) (lf 945847188595556390) (lf 10268893321) (lf 10268893321)) (lf 8412670172895966150788) (lf 14093889002893577273406) (lf 97863917256737)) (node (node (lf 97318121824421) (lf 1126029657402867782) (lf 97318121824421) (lf 97318121824421)) (lf 48933972369477) (lf 3227955) (lf 9224470989938833129480)) (node (lf 168229171806259) (lf 12987084340326780502048) (lf 3424633) (lf 9224254824853300346902)))) (node (node (node (node (lf 1597573) (lf 8707601877799440515098) (lf 1597573) (lf 1597573)) (lf 12685058213) (lf 15369543845) (lf 918823943845543952)) (node (node (lf 783713206245908618) (lf 945846087204782116) (lf 783713206245908618) (lf 783713206245908618)) (lf 12685107381) (lf 9298262528114529304756) (lf 1144016570873266234)) (node (node (lf 1286299) (lf 1098976173398474802) (lf 1286299) (lf 1286299)) (lf 181425459019851) (lf 3547567) (lf 5682272789415183171592)) (node (lf 368677) (lf 5973401673) (lf 3457353) (lf 9224254820455253835790))) (node (node (node (lf 13221798021) (lf 8707664928194223816730) (lf 13221798021) (lf 13221798021)) (lf 105015642742935) (lf 1941613) (lf 954852741669879836)) (node (node (lf 12147990661) (lf 1098968476817408036) (lf 12147990661) (lf 12147990661)) (lf 12819325103) (lf 69827377979451) (lf 1135026963804553306)) (node (node (lf 1466531) (lf 945863679390826564) (lf 1466531) (lf 1466531)) (lf 1695823) (lf 3244315) (lf 7748371176069194350600)) (node (lf 7449468943) (lf 14698569931) (lf 3359067) (lf 693636810684973078))) (node (node (node (lf 92919001391241) (lf 909811794506760218) (lf 92919001391241) (lf 92919001391241)) (lf 12416622745) (lf 7584210991) (lf 1134999476013858856)) (node (node (lf 10256777044238889312262) (lf 909818389160575014) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 104466222612656) (lf 68727329366077) (lf 7600977387255553949740)) (node (node (lf 3154436103) (lf 1126007667170328644) (lf 3154436103) (lf 3154436103)) (lf 5436416017) (lf 3211559) (lf 909801896486158344)) (node (lf 11879702673) (lf 2072781) (lf 3285391) (lf 9224119716864478986262))) (node (node (node (lf 1206988891270283268) (lf 8707610890496253411364) (lf 1206988891270283268) (lf 1206988891270283268)) (lf 138001528610971) (lf 16846315731) (lf 837768497676632116)) (node (node (lf 32437673631771) (lf 9003074048749571244070) (lf 32437673631771) (lf 32437673631771)) (lf 4899528711) (lf 1056895) (lf 111059332055110)) (node (node (lf 97318121824393) (lf 8707809069770579001418) (lf 97318121824393) (lf 97318121824393)) (lf 14295916741) (lf 3359035) (lf 6125012664882062114830)) (node (lf 1089973376486105250) (lf 1876131) (lf 3244411) (lf 82470754631702)))) (node (node (node (node (lf 1089541) (lf 6567788572444494970906) (lf 1089541) (lf 1089541)) (lf 1499191) (lf 196819963920422) (lf 774708756306296856)) (node (node (lf 1187857) (lf 1125990074983956516) (lf 1187857) (lf 1187857)) (lf 12685058221) (lf 17114521783) (lf 1117002669690388552)) (node (node (lf 86441664369572614550798358) (lf 909824988646293554) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8634058124478159274122) (lf 3244301) (lf 675614715594063880)) (node (lf 130304007577765) (lf 8120901705) (lf 3293515) (lf 78072708120590))) (node (node (node (lf 4764803079) (lf 882790194058133530) (lf 4764803079) (lf 4764803079)) (lf 1515577) (lf 68726792233005) (lf 1116982328255512604)) (node (node (lf 116558702772356) (lf 801731997835083814) (lf 116558702772356) (lf 116558702772356)) (lf 12819292319) (lf 13946306041455445753914) (lf 6641602564839673528336)) (node (node (lf 1315075283132653572) (lf 1126007667170000964) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 52232104534031) (lf 3391773) (lf 747672309632122888)) (node (lf 104465417232550) (lf 16846119067) (lf 3375457) (lf 9002704744784033169430))) (node (node (node (lf 900812294115631236) (lf 9002956948562189631514) (lf 900812294115631236) (lf 900812294115631236)) (lf 1531963) (lf 69826438094895) (lf 900814494413422636)) (node (node (lf 118209782161559) (lf 1098969576328708134) (lf 118209782161559) (lf 118209782161559)) (lf 1613893) (lf 139105067245805) (lf 82472029700118)) (node (node (lf 95668787273890) (lf 1098989367538040902) (lf 95668787273890) (lf 95668787273890)) (lf 185823237144659) (lf 3195179) (lf 1098953083654291464)) (node (lf 16174686381) (lf 6376087639) (lf 3482023) (lf 8707664925995200561174))) (node (node (node (lf 1171471) (lf 801730898323456036) (lf 1171471) (lf 1171471)) (lf 1126003273486450842) (lf 68727597867093) (lf 981883685752750132)) (node (node (lf 1270064574955225115) (lf 9224471006431507546150) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 5839052807) (lf 3162371) (lf 137447141326881)) (node (node (lf 97318121808009) (lf 1126010965705211978) (lf 97318121808009) (lf 97318121808009)) (lf 16443416787) (lf 3440961) (lf 738668408912248846)) (node (lf 33538661834789) (lf 1990851) (lf 3391869) (lf 9002920917566147346454)))) (node (node (node (node (lf 303109) (lf 7748380193164053757978) (lf 303109) (lf 303109)) (lf 101717107957927) (lf 136355549839560) (lf 734173611149213724)) (node (node (lf 82209907429036952849072136) (lf 9002920925262728740900) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16980091053) (lf 139654218825910) (lf 981896879892283468)) (node (node (lf 104464276209806) (lf 9224317890641246437426) (lf 104464276209806) (lf 104464276209806)) (lf 7315497035) (lf 3244303) (lf 693629114103578632)) (node (lf 129754184655012) (lf 67626341195859) (lf 3162451) (lf 945833994456023054))) (node (node (node (lf 2617434119) (lf 882790196742488090) (lf 2617434119) (lf 2617434119)) (lf 3825639465) (lf 1639378441399271468) (lf 878304192522305566)) (node (node (lf 1237015) (lf 801732000519438374) (lf 1237015) (lf 1237015)) (lf 17114325151) (lf 139105067163867) (lf 7600869293167915466782)) (node (node (lf 8412526040113757855906) (lf 9002920942854914785348) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 100949364644900102929432590) (lf 3522845) (lf 7231925392399170682888)) (node (lf 3288719405) (lf 138003407790235) (lf 3490145) (lf 738672806958759958))) (node (node (node (lf 13624270987) (lf 9224434971037418749978) (lf 13624270987) (lf 13624270987)) (lf 3959840795) (lf 16175169712) (lf 981879287706239020)) (node (node (lf 117659959279767) (lf 909818391576526886) (lf 117659959279767) (lf 117659959279767)) (lf 1459212463588810756) (lf 16980598973) (lf 84671052955674)) (node (node (lf 26940786663461) (lf 1098993765584617542) (lf 26940786663461) (lf 26940786663461)) (lf 1089988771796639938) (lf 3326251) (lf 9224317867551502254088)) (node (lf 1466419) (lf 6376054863) (lf 3309941) (lf 7453367393773962166294))) (node (node (node (lf 43433863553039) (lf 801730901007810596) (lf 43433863553039) (lf 43433863553039)) (lf 4094124077) (lf 1675405039931916340) (lf 1135007172595253302)) (node (node (lf 837756402579759242) (lf 8707746006181656166450) (lf 837756402579759242) (lf 837756402579759242)) (lf 40136939708425) (lf 3260675) (lf 5534662808028219293704)) (node (node (lf 6789194545579406164104) (lf 1126015363751723090) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1761367) (lf 3547567) (lf 747675608167006222)) (node (lf 101716973740197) (lf 2007269) (lf 3539325) (lf 1098960780236013590))))) (node (node (node (node (node (lf 17314136068) (lf 738675005982015514) (lf 17314136068) (lf 17314136068)) (lf 134702322573477) (lf 15906676901) (lf 734172510832263184)) (node (node (lf 113811198713999) (lf 8707745998485074772004) (lf 113811198713999) (lf 113811198713999)) (lf 8389107765) (lf 9298276040563618513076) (lf 981886984287633466)) (node (node (lf 1286173) (lf 945853783786176562) (lf 1286173) (lf 1286173)) (lf 50033081294923) (lf 3449251) (lf 639585921259388936)) (node (lf 19998916654) (lf 14430134423) (lf 3342661) (lf 882783596988366862))) (node (node (node (lf 13221568645) (lf 801725400765317146) (lf 13221568645) (lf 13221568645)) (lf 12819292339) (lf 15906726091) (lf 837759151358033948)) (node (node (lf 12147990681) (lf 9224317882944665042980) (lf 12147990681) (lf 12147990681)) (lf 4228309039) (lf 2040053) (lf 1135023665269669972)) (node (node (lf 270353) (lf 1125997771565678642) (lf 270353) (lf 270353)) (lf 15906480331) (lf 3277079) (lf 6567779555349635563528)) (node (lf 3154436111) (lf 67626072629275) (lf 3342675) (lf 9224470993237368012814))) (node (node (node (lf 40134926016521) (lf 84669777887258) (lf 40134926016521) (lf 40134926016521)) (lf 12416639145) (lf 9298226494919463764140) (lf 837761900606865448)) (node (node (lf 47832447049751) (lf 8707745999584586399782) (lf 47832447049751) (lf 47832447049751)) (lf 1548473) (lf 9372076526007534436538) (lf 7822230229749414133804)) (node (node (lf 3154452519) (lf 9003074065242245660740) (lf 3154452519) (lf 3154452519)) (lf 7583965263) (lf 3260709) (lf 882780298453483528)) (node (lf 7583703057) (lf 1745101) (lf 3244397) (lf 747680006213517334))) (node (node (node (lf 5167620101) (lf 747687702794911780) (lf 5167620101) (lf 5167620101)) (lf 138001394393267) (lf 2056435) (lf 810743601377476654)) (node (node (lf 12416393353) (lf 9002956955159259398182) (lf 12416393353) (lf 12416393353)) (lf 5302198343) (lf 14093889002892771967038) (lf 97865192816690)) (node (node (lf 101716168335525) (lf 134148204118086) (lf 101716168335525) (lf 101716168335525)) (lf 64327135158341) (lf 3277107) (lf 7231799294908138962958)) (node (lf 102816619602099) (lf 1925349) (lf 3449251) (lf 909809593067552790)))) (node (node (node (node (lf 1335435) (lf 738675008666370074) (lf 1335435) (lf 1335435)) (lf 16443220149) (lf 909383) (lf 981874338628845584)) (node (node (lf 927828394321764490) (lf 1062939679261245476) (lf 927828394321764490) (lf 927828394321764490)) (lf 12685107373) (lf 9298276040562678857908) (lf 918844286085726280)) (node (node (lf 1548445) (lf 1125997771565350962) (lf 1548445) (lf 1548445)) (lf 8634058124478226456770) (lf 3178761) (lf 6124994647185017716744)) (node (lf 7315234853) (lf 5973385289) (lf 3162443) (lf 909805195021041678))) (node (node (node (lf 1006706695) (lf 801725403449671706) (lf 1006706695) (lf 1006706695)) (lf 12819292327) (lf 68727060930637) (lf 963859940924637212)) (node (node (lf 14295474309) (lf 1125990074984284196) (lf 14295474309) (lf 14295474309)) (lf 12819325087) (lf 68727731871803) (lf 1135039058432458864)) (node (node (lf 1351717) (lf 1062957271447289924) (lf 1351717) (lf 1351717)) (lf 44535523139599) (lf 3277083) (lf 738665113061720072)) (node (lf 91277957943850287122137102) (lf 14698569883) (lf 3391835) (lf 7748326147769501958166))) (node (node (node (lf 110511187435657) (lf 9002920919765170602010) (lf 110511187435657) (lf 110511187435657)) (lf 16711622837) (lf 62129856700463) (lf 783720904101576748)) (node (node (lf 10256777044239291965446) (lf 945847186716409894) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1614019) (lf 14020102025499227619388) (lf 9371873829932193398836)) (node (node (lf 3691307015) (lf 945866977925742662) (lf 3691307015) (lf 3691307015)) (lf 7583965201) (lf 3309863) (lf 945830694041993224)) (node (lf 16174686383) (lf 1679517) (lf 3375473) (lf 7231925400095752077334))) (node (node (node (lf 1207006483456327684) (lf 747687705479266340) (lf 1207006483456327684) (lf 1207006483456327684)) (lf 138001260109979) (lf 16846315699) (lf 900818892459933748)) (node (node (lf 50029859676187) (lf 9224434977634488516646) (lf 50029859676187) (lf 50029859676187)) (lf 5839118407) (lf 1056893) (lf 7382548513)) (node (node (lf 11879653543) (lf 9224317903835385970762) (lf 11879653543) (lf 11879653543)) (lf 1745107) (lf 3350935) (lf 7231817309306648477710)) (node (lf 1089973376620322978) (lf 1990891) (lf 3277179) (lf 1098960780235685910)))) (node (node (node (node (lf 73733) (lf 7231871359099246788634) (lf 73733) (lf 73733)) (lf 31339772796951) (lf 16712081577) (lf 900809545872900120)) (node (node (lf 1140973577) (lf 7748542328248197529636) (lf 1140973577) (lf 1140973577)) (lf 12685058205) (lf 139654621708502) (lf 927853684363739212)) (node (node (lf 86441664369572614550798350) (lf 9002920932959310135346) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1679437) (lf 3293453) (lf 675614718278418440)) (node (lf 130304812884133) (lf 5973286937) (lf 3342667) (lf 1098956382189174798))) (node (node (node (lf 1543626759) (lf 7453367395972985421850) (lf 1543626759) (lf 1543626759)) (lf 3825655861) (lf 1639378441600868428) (lf 1134996726765027356)) (node (node (lf 116560313417880) (lf 7453286337776762372134) (lf 116560313417880) (lf 116560313417880)) (lf 17114325175) (lf 1702428837122097210) (lf 7600842263873569800208)) (node (node (lf 1315079681179164676) (lf 7748542345840383574084) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 61028197556239) (lf 3440925) (lf 7748380183268449107976)) (node (lf 96768768655502) (lf 138003407855819) (lf 3408225) (lf 9224065673668950442006))) (node (node (node (lf 900812294652502148) (lf 9224317877447106904090) (lf 900812294652502148) (lf 900812294652502148)) (lf 4228341811) (lf 1974385) (lf 918828892922937388)) (node (node (lf 118209782210711) (lf 1125991174495584294) (lf 118209782210711) (lf 118209782210711)) (lf 46734412161093) (lf 16980599029) (lf 909809593067249686)) (node (node (lf 100066833784994) (lf 1126010965704917062) (lf 100066833784994) (lf 100066833784994)) (lf 185823505580115) (lf 3244331) (lf 1125974681821167624)) (node (lf 11879653521) (lf 6376087631) (lf 3506545) (lf 801723204426416150))) (node (node (node (lf 25839664226311) (lf 7453286336677250744356) (lf 25839664226311) (lf 25839664226311)) (lf 1126004372998078618) (lf 68727597867061) (lf 1116991674574110772)) (node (node (lf 1270064576834273307) (lf 882803388197666866) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 12027664488512367419398) (lf 3195139) (lf 137447611514950)) (node (node (lf 101716168319113) (lf 1062964968163213394) (lf 101716168319113) (lf 101716168319113)) (lf 1745093) (lf 3473729) (lf 8707601871202370748430)) (node (lf 64324987412517) (lf 1990819) (lf 3416479) (lf 9224317875248083648534)))) (node (node (node (node (lf 565253) (lf 747682207921127450) (lf 565253) (lf 565253)) (lf 12416639155) (lf 136355549839528) (lf 756694358065217564)) (node (node (lf 9731948680) (lf 9224281854147646013476) (lf 9731948680) (lf 9731948680)) (lf 16980091037) (lf 2039929) (lf 1080976071694614604)) (node (node (lf 104464276177038) (lf 1062947375977168946) (lf 104464276177038) (lf 104464276177038)) (lf 5436448837) (lf 3293455) (lf 7748326140072920563720)) (node (lf 129754989985965) (lf 67626341195851) (lf 3195219) (lf 1062927584767868942))) (node (node (node (lf 4764917767) (lf 9224254827052323602458) (lf 4764917767) (lf 4764917767)) (lf 3825639449) (lf 132507057627309) (lf 918823944785068062)) (node (node (lf 47830433718279) (lf 9002812839971183280166) (lf 47830433718279) (lf 47830433718279)) (lf 96718788214909369626001440) (lf 140204578660539) (lf 6862999537914772619308)) (node (node (lf 8412490009117514285188) (lf 9224281871739832057924) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1695946) (lf 3490079) (lf 801715505160667144)) (node (lf 3288719401) (lf 1794261) (lf 3514795) (lf 7748371183765775745046))) (node (node (node (lf 13624369291) (lf 1098962979259269146) (lf 13624369291) (lf 13624369291)) (lf 8254873651) (lf 2007283) (lf 1080958479508570156)) (node (node (lf 1253401) (lf 9002920926362240368678) (lf 1253401) (lf 1253401)) (lf 1459212463857246212) (lf 16980549869) (lf 91268122722342)) (node (node (lf 31338833174565) (lf 1126015363751493702) (lf 31338833174565) (lf 31338833174565)) (lf 1089990970819895490) (lf 3359023) (lf 1062924286232985608)) (node (lf 32439284441139) (lf 6376054815) (lf 3342709) (lf 7748515298953851863062))) (node (node (node (lf 9961593105863934074886) (lf 9224173767756588924964) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4094124061) (lf 1675407238955171892) (lf 918836589504331834)) (node (node (lf 981871590655615114) (lf 882803390882021426) (lf 981871590655615114) (lf 981871590655615114)) (lf 12101460473106039095304) (lf 3293443) (lf 7231763262812585050120)) (node (node (lf 3959808045) (lf 9224471030620763357266) (lf 3959808045) (lf 3959808045)) (lf 48934106587159) (lf 3178821) (lf 7453232281387094294542)) (node (lf 12416622771) (lf 1876165) (lf 3383707) (lf 1125982378402889750))))) (node (node (node (node (node (lf 1138821) (lf 7453223280784909303834) (lf 1138821) (lf 1138821)) (lf 16443154611) (lf 16443547845) (lf 774708755769425936)) (node (node (lf 96217938911371) (lf 882795694300626980) (lf 96217938911371) (lf 96217938911371)) (lf 4094009373) (lf 9298276040563618382004) (lf 1116994973108994106)) (node (node (lf 1279055281669775386) (lf 1062947375842639922) (lf 1279055281669775386) (lf 1279055281669775386)) (lf 181424653697099) (lf 3482023) (lf 9002650693891923230728)) (node (lf 1417261) (lf 14430126230) (lf 3211591) (lf 8707745986390446866446))) (node (node (node (lf 1351813) (lf 7453286331179692605466) (lf 1351813) (lf 1351813)) (lf 12282388647) (lf 16846250187) (lf 900809546141335580)) (node (node (lf 14295441541) (lf 1062939679395774500) (lf 14295441541) (lf 14295441541)) (lf 8523341871) (lf 2056315) (lf 1135024764781297750)) (node (node (lf 1351843) (lf 9224471013028577312818) (lf 1351843) (lf 1351843)) (lf 15906480325) (lf 3408153) (lf 7231862342004387381256)) (node (lf 7449468967) (lf 12765696389844703002650) (lf 3391829) (lf 6125012669280108625942))) (node (node (node (lf 79791760605864921497911300) (lf 1098962979258941466) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12416639129) (lf 9298240007367613317292) (lf 918826693899681832)) (node (node (lf 47832446984199) (lf 882796793812254758) (lf 47832446984199) (lf 47832446984199)) (lf 1548465) (lf 2072701) (lf 8043591158634331406380)) (node (node (lf 2751782919) (lf 9224434994127162933316) (lf 2751782919) (lf 2751782919)) (lf 5436448841) (lf 3309861) (lf 7453367386077380771848)) (node (lf 11879702701) (lf 2072789) (lf 3309933) (lf 8707610882799672016918))) (node (node (node (lf 5167751173) (lf 7453232293481722200100) (lf 5167751173) (lf 5167751173)) (lf 138001394393243) (lf 1990867) (lf 837765199141748782)) (node (node (lf 101165338640520) (lf 9224317884044176670758) (lf 101165338640520) (lf 101165338640520)) (lf 43435608825863) (lf 17114816703) (lf 1125997771565187105)) (node (node (lf 92919941079177) (lf 137447141654598) (lf 92919941079177) (lf 92919941079177)) (lf 64327403610181) (lf 3309875) (lf 675618014128947214)) (node (lf 837769598330101922) (lf 1990885) (lf 3187075) (lf 945838390623387670)))) (node (node (node (node (lf 1597579) (lf 9002749782979330211866) (lf 1597579) (lf 1597579)) (lf 16443154597) (lf 909351) (lf 1116982327450206224)) (node (node (lf 927837190414786698) (lf 90167336026148) (lf 927837190414786698) (lf 927837190414786698)) (lf 12685107357) (lf 17114800343) (lf 918844288233209928)) (node (node (lf 1302559) (lf 7748542335944778924082) (lf 1302559) (lf 1302559)) (lf 8043708269824413548682) (lf 3211529) (lf 6567716504954852261896)) (node (lf 892973) (lf 8120901717) (lf 3244363) (lf 945833992576876558))) (node (node (node (lf 1543577607) (lf 9002812833374113513498) (lf 1543577607) (lf 1543577607)) (lf 12282290327) (lf 68727060930605) (lf 981874339434151964)) (node (node (lf 14295670941) (lf 9224471005331995918372) (lf 14295670941) (lf 14295670941)) (lf 17114325179) (lf 69827243499579) (lf 1135043456478969976)) (node (node (lf 29140078370853) (lf 107759522070596) (lf 29140078370853) (lf 29140078370853)) (lf 61028197556295) (lf 3293467) (lf 9002749773083725561864)) (node (lf 97318524477583) (lf 16846119115) (lf 3318163) (lf 8707556839604143472662))) (node (node (node (lf 756688309946753156) (lf 8707809043382299934746) (lf 756688309946753156) (lf 756688309946753156)) (lf 12416524441) (lf 8523735087) (lf 810742501865848876)) (node (node (lf 100615985504407) (lf 1062940778772873254) (lf 100615985504407) (lf 100615985504407)) (lf 1663171) (lf 14020102025499227553852) (lf 74771488579592)) (node (node (lf 10846928735012546469894) (lf 1062960569982206022) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 1728595) (lf 3424553) (lf 1062924286098456584)) (node (lf 11879686313) (lf 2072733) (lf 3408241) (lf 801723201742061590))) (node (node (node (lf 1207006484530069508) (lf 9224119724561060380708) (lf 1207006484530069508) (lf 1207006484530069508)) (lf 855787295844221082) (lf 16309182643) (lf 918833290969448500)) (node (node (lf 50031738724379) (lf 1098969576329035814) (lf 50031738724379) (lf 50031738724379)) (lf 47834057990151) (lf 1056889) (lf 134148203790369)) (node (node (lf 12416524455) (lf 9003074068540780544074) (lf 12416524455) (lf 12416524455)) (lf 134704470319301) (lf 3375425) (lf 693632412638461966)) (node (lf 1482805) (lf 1925315) (lf 3309947) (lf 1125982378402562070)))) (node (node (node (node (lf 2483101701) (lf 747682205236772890) (lf 2483101701) (lf 2483101701)) (lf 34638307680295) (lf 16174882985) (lf 918823944382414872)) (node (node (lf 5435957263) (lf 8707773020082839044132) (lf 5435957263) (lf 5435957263)) (lf 16980091061) (lf 139654621708470) (lf 954875282128011340)) (node (node (lf 87421577519247) (lf 945853785665323058) (lf 87421577519247) (lf 87421577519247)) (lf 59928551710789) (lf 3326221) (lf 9224047651573859532808)) (node (lf 103365905588388) (lf 8120901657) (lf 3359055) (lf 1125977980356050958))) (node (node (node (lf 2617368583) (lf 7748515301152875118618) (lf 2617368583) (lf 2617368583)) (lf 3825655849) (lf 1639378441600868396) (lf 774708756708950046)) (node (node (lf 116560313385092) (lf 7748434242956652068902) (lf 116560313385092) (lf 116560313385092)) (lf 12819226783) (lf 1702429936633724986) (lf 6641602571436743295004)) (node (node (lf 1315079681447600132) (lf 8707773037675025088580) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 61028197523471) (lf 3473693) (lf 8707610875103090622472)) (node (lf 104465417232526) (lf 120410684874907) (lf 3440993) (lf 6125057705276382412822))) (node (node (node (lf 900812294652559497) (lf 1062934181837635610) (lf 900812294652559497) (lf 900812294652559497)) (lf 4228341787) (lf 13577380161132323012656) (lf 927836092177694764)) (node (node (lf 100066162573463) (lf 7748542329347709157414) (lf 100066162573463) (lf 100066162573463)) (lf 46734412128261) (lf 139105067245757) (lf 801725404724740122)) (node (node (lf 100067236438178) (lf 1062964968028782662) (lf 100067236438178) (lf 100067236438178)) (lf 185823505596499) (lf 3260715) (lf 8707773004689676255240)) (node (lf 16174686377) (lf 8523604059) (lf 3178869) (lf 9224173760060007530518))) (node (node (node (lf 43431850270727) (lf 7748434241857140441124) (lf 43431850270727) (lf 43431850270727)) (lf 1548349) (lf 68727329169461) (lf 1135006073083625524)) (node (node (lf 1270064576834289691) (lf 7453367409167124955186) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 1646665) (lf 3227907) (lf 134148204118049)) (node (node (lf 12416524453) (lf 9003074072938827055186) (lf 12416524453) (lf 12416524453)) (lf 2007253) (lf 3506497) (lf 738668411596603406)) (node (lf 64325255864357) (lf 1089999767986520226) (lf 3441021) (lf 1062931982814380054)))) (node (node (node (node (lf 4630814725) (lf 9002758790178584969242) (lf 4630814725) (lf 4630814725)) (lf 101717107859607) (lf 131956697792680) (lf 774708756574732316)) (node (node (lf 11812348046) (lf 8707809048879858073636) (lf 11812348046) (lf 11812348046)) (lf 4228341815) (lf 1693423836756607064) (lf 1117004868713644108)) (node (node (lf 270367) (lf 9003074055346641010738) (lf 270367) (lf 270367)) (lf 7315497029) (lf 3457297) (lf 693629116787933192)) (node (lf 129754989961380) (lf 67626072694859) (lf 3227987) (lf 9003074035555431710734))) (node (node (node (lf 4765048839) (lf 909811792090808346) (lf 4765048839) (lf 4765048839)) (lf 8120639541) (lf 9298240007368016167116) (lf 981874339568369694)) (node (node (lf 47832447000599) (lf 882796791127900198) (lf 47832447000599) (lf 47832447000599)) (lf 1564861) (lf 9372081034555501134042) (lf 7379508371979579588652)) (node (node (lf 8412526037914533249156) (lf 945863681269973060) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13893189774) (lf 3522847) (lf 7748434226463977652232)) (node (lf 3288719377) (lf 1794253) (lf 3539297) (lf 738672809643114518))) (node (node (node (lf 3020136465) (lf 1125984577426145306) (lf 3020136465) (lf 3020136465)) (lf 67623924949019) (lf 16846332147) (lf 1116987276527599660)) (node (node (lf 10330573028833030774806) (lf 9224281855247157641254) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 8412634141899923931268) (lf 1139548161054703804) (lf 97861232902177)) (node (node (lf 22542605918217) (lf 129749754937414) (lf 22542605918217) (lf 22542605918217)) (lf 1089990970954113218) (lf 3162419) (lf 9003074032256896827400)) (node (lf 168228903354419) (lf 8523603999) (lf 3252619) (lf 8707745990788493377558))) (node (node (node (lf 9961593105864873598982) (lf 882795691616272420) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 8389107771) (lf 139104933028021) (lf 927848738104918074)) (node (node (lf 981886983952629915) (lf 9002893911361545863218) (lf 981886983952629915) (lf 981886983952629915)) (lf 13490495625) (lf 3318163) (lf 639585918575034376)) (node (node (lf 163831125229612) (lf 1126029657402884204) (lf 163831125229612) (lf 163831125229612)) (lf 52232641470487) (lf 3227973) (lf 747675610851360782)) (node (lf 103915996995749) (lf 1876133) (lf 3473791) (lf 6125057707475405668378))))) (node (node (node (node (node (lf 1335429) (lf 7748371185964799000602) (lf 1335429) (lf 1335429)) (lf 12416622757) (lf 16443547813) (lf 900809545336029200)) (node (node (lf 113811198828687) (lf 909817289648947236) (lf 113811198828687) (lf 113811198828687)) (lf 8389107741) (lf 9150688575524852891828) (lf 1135009371618508858)) (node (node (lf 12684861595) (lf 97863917420594) (lf 12684861595) (lf 12684861595)) (lf 181425459003467) (lf 3514795) (lf 9224011622776840503304)) (node (lf 7315267629) (lf 5973401685) (lf 3342663) (lf 882783599672721422))) (node (node (node (lf 1613957) (lf 7748434236359582302234) (lf 1613957) (lf 1613957)) (lf 12282388631) (lf 137454793089226) (lf 918823944650850332)) (node (node (lf 14295670937) (lf 9003074047650059616292) (lf 14295670937) (lf 14295670937)) (lf 12819325111) (lf 69827377979483) (lf 1117012565295038554)) (node (node (lf 1368227) (lf 909834881834991684) (lf 1368227) (lf 1368227)) (lf 129756131049668) (lf 3424537) (lf 738665110377365512)) (node (lf 7449600047) (lf 12765696389844702937114) (lf 3359063) (lf 6567734527049943171094))) (node (node (node (lf 79791760605869319544422404) (lf 1125984577425817626) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 12416622761) (lf 7584211023) (lf 981877088682983464)) (node (node (lf 10256632915856673923078) (lf 9002893904764476096550) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 1515697) (lf 68727732084845) (lf 9371756731943835041836)) (node (node (lf 3691372583) (lf 1098986069003452484) (lf 3691372583) (lf 3691372583)) (lf 7583965261) (lf 3326245) (lf 882780301137838088)) (node (lf 11879702697) (lf 1745053) (lf 3342701) (lf 747680008897871894))) (node (node (node (lf 5167751197) (lf 7748380198661611896868) (lf 5167751197) (lf 5167751197)) (lf 138001528610995) (lf 1990835) (lf 927848737299611694)) (node (node (lf 1269787) (lf 1062940778907402278) (lf 1269787) (lf 1269787)) (lf 5839069255) (lf 17114808510) (lf 111055641034785)) (node (node (lf 11342766245) (lf 1126034055449444422) (lf 11342766245) (lf 11342766245)) (lf 1531287650886656068) (lf 3326259) (lf 675618016813301774)) (node (lf 1089971177462849698) (lf 1876163) (lf 3219847) (lf 1062931982679851030)))) (node (node (node (node (lf 106663500660868) (lf 9224110711864247484442) (lf 106663500660868) (lf 106663500660868)) (lf 9002857885867424759972) (lf 581671) (lf 1134996725959720976)) (node (node (lf 927837191354310794) (lf 1098968476817080356) (lf 927837191354310794) (lf 927837191354310794)) (lf 16980091067) (lf 16711868599) (lf 954873083104755784)) (node (node (lf 17044242358287) (lf 8707773027779420438578) (lf 17044242358287) (lf 17044242358287)) (lf 8634058123378647646346) (lf 3178765) (lf 7231799291609604079624)) (node (lf 7315234853) (lf 5973385241) (lf 3260747) (lf 1062927584633339918))) (node (node (node (lf 2617319431) (lf 9224173762259030786074) (lf 2617319431) (lf 2617319431)) (lf 7010591510958326464662) (lf 62129722466349) (lf 1080953531236483100)) (node (node (lf 98966516727940) (lf 7231925408891845099558) (lf 98966516727940) (lf 98966516727940)) (lf 12819292335) (lf 1702429936701104186) (lf 1144052854756982908)) (node (node (lf 10773132750418941878276) (lf 1098986069003124804) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 43435743043599) (lf 3375389) (lf 6567788562548890320904)) (node (lf 105015105872015) (lf 14698504347) (lf 3342687) (lf 693636813369327638))) (node (node (node (lf 900803498022609028) (lf 945840591525789722) (lf 900803498022609028) (lf 900803498022609028)) (lf 16711622825) (lf 7449731119) (lf 837764099630121004)) (node (node (lf 118208171548823) (lf 91266847653926) (lf 118208171548823) (lf 118208171548823)) (lf 1728707) (lf 14020102025498824900668) (lf 74775448305672)) (node (node (lf 819750800968704162) (lf 111058056986694) (lf 819750800968704162) (lf 819750800968704162)) (lf 50033618231379) (lf 3162411) (lf 74774173237256)) (node (lf 11879686289) (lf 1135026967093543068) (lf 3457393) (lf 7453286328980669349910))) (node (node (node (lf 1207006484530167812) (lf 7231925407792333471780) (lf 1207006484530167812) (lf 1207006484530167812)) (lf 1126004373065261234) (lf 2007157) (lf 954862087988478004)) (node (node (lf 50031738740763) (lf 1125991174495911974) (lf 50031738740763) (lf 50031738740763)) (lf 5302181895) (lf 1056881) (lf 134149076582470)) (node (node (lf 11342766217) (lf 1098989367538335818) (lf 11342766217) (lf 11342766217)) (lf 14295916741) (lf 3408193) (lf 693632415322816526)) (node (lf 31339638579237) (lf 1925283) (lf 3342715) (lf 909809595483504662)))) (node (node (node (node (lf 4630585349) (lf 7453232287984164061210) (lf 4630585349) (lf 4630585349)) (lf 30239992635415) (lf 16711753897) (lf 1116982327987077144)) (node (node (lf 3288473609) (lf 909817292064899108) (lf 3288473609) (lf 3288473609)) (lf 12684992669) (lf 136355683942582) (lf 963882481382768716)) (node (node (lf 104464276209814) (lf 9002956961756329164850) (lf 104464276209814) (lf 104464276209814)) (lf 5167996997) (lf 3211535) (lf 7231817306008113594376)) (node (lf 1062952877965025444) (lf 1794139) (lf 3457359) (lf 909805197436993550))) (node (node (node (lf 4764852231) (lf 8707745992987516633114) (lf 4764852231) (lf 4764852231)) (lf 8120639543) (lf 1639371844329504812) (lf 837759151492251678)) (node (node (lf 116560313417860) (lf 8707664934791293583398) (lf 116560313417860) (lf 116560313417860)) (lf 17114325167) (lf 140204713140459) (lf 6641602572536254922782)) (node (node (lf 99517145063557) (lf 909834884250943556) (lf 99517145063557) (lf 99517145063557)) (lf 100949364644900102929465414) (lf 3490077) (lf 747672312316477448)) (node (lf 104465350049934) (lf 138003407855771) (lf 3473761) (lf 6567779563046216957974))) (node (node (node (lf 10403045515) (lf 9003074042152501477402) (lf 10403045515) (lf 10403045515)) (lf 8254906427) (lf 13577380161132188794928) (lf 954857689941966892)) (node (node (lf 117659959230615) (lf 8707773021182350671910) (lf 117659959230615) (lf 117659959230615)) (lf 1459208065542299652) (lf 139105067180221) (lf 84667093229594)) (node (node (lf 1384489) (lf 115456103563334) (lf 1384489) (lf 1384489)) (lf 981902380739748034) (lf 3309867) (lf 909801898902110216)) (node (lf 16174686353) (lf 6376087583) (lf 3277173) (lf 882787995034877974))) (node (node (node (lf 25840603766799) (lf 8707664933691781955620) (lf 25840603766799) (lf 25840603766799)) (lf 4094124085) (lf 1675407239156768852) (lf 981884785264377910)) (node (node (lf 120407194820747) (lf 7748515314347014651954) (lf 120407194820747) (lf 120407194820747)) (lf 48933166964805) (lf 3252619) (lf 134149076582510)) (node (node (lf 11342749833) (lf 1098993765584846930) (lf 11342749833) (lf 11342749833)) (lf 16443416773) (lf 3522881) (lf 7231871352502177021966)) (node (lf 64325524299813) (lf 1941733) (lf 3506557) (lf 9003074039953478221846)))) (node (node (node (node (lf 1122437) (lf 9224119719063502241818) (lf 1122437) (lf 1122437)) (lf 12416639143) (lf 136354744303784) (lf 783715955829489692)) (node (node (lf 11812348040) (lf 945846089083928612) (lf 11812348040) (lf 11812348040)) (lf 4228341807) (lf 13872528070710125068344) (lf 1135019267223158860)) (node (node (lf 270365) (lf 9224434984231558283314) (lf 270365) (lf 270365)) (lf 13758980293) (lf 3490065) (lf 9224065665972369047560)) (node (lf 1433647) (lf 50033349713947) (lf 3277139) (lf 1098956382189502478))) (node (node (node (lf 1122313) (lf 945840589646643226) (lf 1122313) (lf 1122313)) (lf 8120639513) (lf 9298240007368016167084) (lf 774711505823563816)) (node (node (lf 30238650327047) (lf 7453367402570055188518) (lf 30238650327047) (lf 30238650327047)) (lf 1564857) (lf 9372081034555501134010) (lf 7527082324569524437036)) (node (node (lf 8412526040113556504708) (lf 9224317900536851087428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5436465229) (lf 3178789) (lf 801715507845021704)) (node (lf 7583703087) (lf 2072795) (lf 3424615) (lf 6567788570245471715350))) (node (node (node (lf 5167620113) (lf 9224470999834437779482) (lf 5167620113) (lf 5167620113)) (lf 8254873627) (lf 16443662547) (lf 1135001675037114412)) (node (node (lf 10330573028833030774792) (lf 8707809049979369701414) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 8412670170696942895236) (lf 2089087) (lf 97865192489010)) (node (node (lf 10920724719606218145800) (lf 1099008059235991622) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1744981) (lf 3195187) (lf 1098953083654619144)) (node (lf 168229171789875) (lf 105785658223678075989245982) (lf 3408249) (lf 882787997719232534))) (node (node (node (lf 96216999387275) (lf 7453367401470543560740) (lf 96216999387275) (lf 96216999387275)) (lf 4094074925) (lf 139104664330421) (lf 954865386523361338)) (node (node (lf 981886983818403978) (lf 9224254840246463135794) (lf 981886983818403978) (lf 981886983818403978)) (lf 13490487432) (lf 3326211) (lf 7453124191697502322696)) (node (node (lf 19998818348) (lf 9224471044914414518380) (lf 19998818348) (lf 19998818348)) (lf 47834326425623) (lf 3260741) (lf 801718803695550478)) (node (lf 12685058227) (lf 16443613413) (lf 3506559) (lf 6567779565245240213530))))))
set_option maxRecDepth 524288 in
private def p19946 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c42654a4d88f216c42ae4a4b812601b2524c1ed03bd291e10285d0948b00540984a4384220552520c309137e16d251fc39f138216d251ec4f50006260c29f8a3b830204d42ddc2510b7528e601684fa946f144c2ab4a35842228be0aa8153033e055c5174a33945204d4108854102aa260c0cf817e94630e7c2da82590b3a267c4c182110306067c0aa4a2f89ee05fa516c02b0126004c27a851100d928ae0f98a2983ba266409a4a2784b215b250ec57d0b6610e250bc58b0b2614fc2808131140705fc4efc157033e05424edc0190261272e12c89b783be06042f9c1ed030a04fa2f3c28b033517961b183508bc7038405845dd88120b822ebc40900520b822eac18d063210e22e8c46b04d607a22e4c029027d170e1a889a905b516fe092845d136d16f618c83048b7707b40f445b5873e0d5206ec12101b916b608f8a168af313ac50e456b89da16d222bc4ef08ad128627684a0893b13b424e4105823e0412270c4e909c1127e276849e81bf048406f44cb89d6132a267c4eb099d133627584cc8a7315e429c453b8b7614ea27fc56b09fd159e2b585668a2b15ac28a452d8b5a14b2289c5ad0a25165e2e885968823178c20845ab8be616aa2dbc5c90bad14ae2e4852a8b6717742e145118bba1442286c5e70a1916c62f285d4882316fc20843e18b7a0f822d7c5b707c115d62d983e089e316c41f043df8b5e0f7a15dc5750575000e278800289ff13fc00144f389e6000a088c11d0221044e08e81128133048c04c42df80520b7a2d3c1250b4d26d609489de8a3b0a0c28e456f859615ba2e7c025136916e61658a028b4b0b2c2d24221824e08822bbc2cb13b515c601289ca85bb0b2c16e42e185960b821acc2cf06b10d5e167835686b70b3c1ad435d859e0d72185c2cd06150c46166831082a3049c0a8430d859a0c32187c2cd061d07ae09481ea82a7049c0a9414f824e053a09dc125027504f6092813c8273049409c413f824a04fa0f3c12903cd079609481e483d304a40f4454d8596173a0afc15f057615c42f1854c8adb07842b181808ad30aec1f085b90aed098615d82610ad215b24f9c2bb0af215da4e4c1e10306158e4e485628117045404541b7822a27ca047c057011d06ce0d982c1036d17ee2e5855b8bf6156a512c21103c113e627c80029447024c03d451b8b5a146a050c0a101a917ae2e485ea94430e8c1844a1f896a26e41aa408f822a023a0e7c1cf013911562778454943b0a1c26645cf80460fec2e7456f88020b82119c28309d606e421882330ade14724f3c11f04f603b408245a7804a279a28ec4eb08ea133a11fc45f059e0dc41ad40dd847e0e541f0851d01b915ce0d08572870317ec2d383808a3f174c2dd851e9437116c50cc3f907e926b609289ac942f0a1c2678105142b17dc29bc5bb0a6d284e22d83f48adf17c42b7453d88c204a410281e88a13142429e4a1184be0602507c01f001d2836013800e85bf102416f45278bc6149a505c5710575115e0df845693ff016400740d181a203922dac47313fd147629385e30b691416282851c81ef03dc0074a098596100450145a5804e1692503c407090527d61d089f493f327e416c4a05824a101c09e45cf85fa0b722c4c2db13f204ca222c5050b9d110622283e30881122e2e88588890b122c1f284849407009c1704a0180b6003a4ffc283099d27f62ef85f18be617c24fdc01d05b6160c2a3813493f315142c0c5ad0b0127de094846b04d607aa4fac25b133d27ce02b810093e30d542cfc0030b3e172427c49ef822a03ea4f6c355030627ae4c1859c8a17000c02384f10bca142a4f4c057001d0a8e1ce835284670a8c11982ba8b4b0fec170436787c216941b349e787fa04f24f2c2cb07760ef417049e38ade0aea4f0c125024e05e24efc46703d1277623184928bc3096c0f045b98a1216f2281c5030bc116962d985f30b49141e28385b907c114862f3852082ab049c0aa489b91460e7c44d45298bba14a24edc3fb05bd276621084428443099c110846b03d5275e23183f493ab0a4410749d388420fdc1fa49d18a6e0aec2838574939f06a445c49cd854e09b24e5c125040e058c09e49bb859626ea2cdc3550b3614824e4c5c90aa9271e182898d931a06024e2c40107e9270e1a989c1860e26fe2c6859c937b03d4259852d0b5a17b228cc5dd0a3115a62fd856889c713a427145318be614c22b9c4ef08aa0aec2e785d10ae526ee1b7835a937316742f4c5dd0bd116a61f085a90bf616c24dbc40707e9168623383f48b2b172c2fd859489fb168423d84fd0bb117062f285c0936b0ff4106813e8a471724291499193220c224d9c9b1030513d627a80028ab3068c0c145018a0215624d8c55709f7000c27e84fa935f0c244c681828a2f179c28b49ad804a003a2cdc5e70b3516362ee858c8aa7007409a44f78aa604c427b85408a8f14042a349ab8a7e153a4d4c57b0b31269e1b18352930b000c4c28134934b077c4cec99d06a5268e2d685a0934317242cf499f86aa07844cec5a10b5a15924cdc025016d26662ae853f8bca14fa4cbc1f303bd143e2f2850e932b17242b14993860e2646001858d0bba13d24c7c01d026126362ab85918b5a16424c5c315060d26262c5857b8bca15ea4c3c003130b14fc2f284f08b0b179c2c249838bba154a2a4c5e70a91) (ReplayFast.packedGroup 6 0x7240da4bc985d213ea581c1331606150a5e3c40b0f012f1615b84e695c7067c57144df89be1252566c5470ace2b325e1c1f315992f062058798977f0e7c12c89a4977b0e7c1834bbb8a8a2ee62b28acd959a04ca5dbc57f13422d3a27ec1f3003a0d4427e85990a7e15ec09a843115f92b360ab8acd03b91e7e205879e976b08940f34bb38b46160c1a882e705b12ec63be840b0ef12ebe2a28132975b10343c84bab87760f0c1874ba989fe168c2da4b6d873e0c22023c0db008d2cb65b68b2c974f14fc2ae8996974b0e7c4c94b0d83e62c322cfc59f16ad2e0612c8a95132d26ae0c589ab17012e8e1bc82110936125a5d0c565072e16041878b9f86262bf25cec1f3173709741d089a4973303940574b97872e2e5a598c03b06fe13fc5984b9786260c3a5b7c59f06a511ee014847a87b30d041ec4407880e2dba06ec4ed01b911560df8454824700640914b71824a2dc2525c013149516b627585ac9707108c5c14b5988da0d72599c03716b12cb62128b2c89770ff459942b9855a12ea08dc2b902352e5623681ea95bf102456f4b9388da07a25c8c2c1058e08ba5c7c22d02a92e36233822703cd11562258454897712ec2734b8b8036297a5c4c46907e913f60f984fd06a12e1e0c285cf824a173a5c2c177027510661fc84a30831106e1fc84a3083529ce19981a914e52bae57581048bbf177c24f4123831204c2034c11f024601a21ecc38907b20f825c1c321061d2e060c5818096ff06044d5c9ab02692bce22d8af295ff2bfc0c14b7d8842117426884c096f7063418c898c96f310241b785b89683005c5a04b7780560ccc4c84b758ac216740ef835303da2dce1af80b696e3066432949ef800a27ba5b7c2a7027e0ac45024b6d88d209ca16fc2cb05bd26e61a989b909652dae0b3841c96cf0bd45b34b698946120a5b3c157083d132e14384ca96cb11840f34b63853e0aea5b0c2470482054a5afc2010b4d2d761d08354833b073c026419983320b140ce4b23838e072c5914b5b83860d2c22a4b59806a00ac3984b5787420d4a5aac19303220b224d4c35113520b625a9c42513ad2d461148154969f0dfc1a84b4d82ca00841fe8aa1027a2bec5a5c153055e090455d4b49881204f25a3c24502a504de09b815081070724041809c968b0c5c16b4a7b873a29ea0b9c02102e604f25a1c02102ca04ec148813c96830be416b4b3f849a035259cc39d16712a1e1d98a86967b05bc0a84b3b86660c2259cc309137e0d52158c2431669034e15880d302352cde194809101192cd60e6828b05912cce0b3841e9663168c1a84b2f93520d4a596c3b3061d2cae23581e896530c541824b2788d6079a592c38308ca0d620ebc1d7013d28de0c68aa3146e05fa591c3e708352c861d9846906b509ce1de83c306b505b60b6821f02a509c613882bd04e52c3e0c58b0e958b096c56245d985b616042ec4b1f831a05fa58ec3630b852c6e0c68180963317dc58bc537020928960cf8a24962b00a409d4b1393460d4a588c25f03052c3e00a8a2e961b085c0ee408b80ae022a585c25b13912c261cf8352960f007416b4b0586c60b62581c99503b926364c68306960316cc21b4aff8a3601f257dc02115f52bf600e82da95f7059409d4af985ae2bde2bd854e95eb26a41a84af387fe0fd2539ca7306092bc609389d68b1300742c44aef8bd61552576c12508060fd2575c4450a692ba6189835f0bad2b9e1ce8354933b26740ee49db831214fc4ed4ae582ca0542571c98303052b8612d856c949311ac5244adf80520b720cdc29703352b760e5845882330ad408c4a8b88d22a2a56dc2f508392b660e4809e95af067c5214ad5865a0c1228ac5150b252b4e2f889e2950308445404ad1862a2b3e16d830706be0e5c1ad4acd8422054a565c9b103012b260b38152958f067c562c2111391292610081e88bbb292409f447b8812061409f81ed062610c42ee835f08f52b0e1fe83f495830a241364abf859e27a255ec05701fd2aee14881c505912ae619c859508a92ade1cb830688ff117423f84c0956b26c40bf4ab386c611ea529c211156107f623581fd14a52ac609e813b03da06140ee856302fd16a60e88458874b16a41d24aaf830a04ea556c58d060d2aae10181e69553040c0374aa794b62a962ab856513952a8e0c6806c9543059c0a84a7394e6164a512ca2502a92a7e12c89c88aef0bf42bb4a9d86be0d6a54dc017005a13d253fc03114fd2a6618a82da952f078454ac99509f12a4e2a0898303012a460c0856303bd2a3e1cb8313060d2a361cb835b06be297e52f82da95170edc1ad4a8986d60d6a543c46906b92a164e083549507297c16b4a8183da077253fc02b0ee129f6289806e94f70c244df835294ef007453b4a7982d6054250cc45d143129061cf8a4094ef00543a3451b8a36155a53ac5150b0529ce280817e948b05745224a71835205fa2bbc0230aed29be00c81348bf717ec0d54a6d802a28e2535c46b03d529a612880f894cf0b2c1fd83f494cb038400f805294c726241824a6183e6077252fc57b000529760d1817e94b700a44d18591073e0c1c1a9831306be1772064c0c90a4613e252cc02b09f5295e27d856503b9295627f85930609294e13181e884d3099413445c988121722134c26905912946104813e949f09440c045df8bbe)) (q (ReplayFast.packedGroup 6 0xdec37986f104b22f7c2c182db05b20d142d7848b05f628e42ab8565181e060c0f081df04fe06e40d3856891e309745ab85a30ace07840628ce291bb1034469444d881a234c1d0825d16ae16744c185e9096a1134588441988320b3450f8952883321b420c44fd92ce13f44b0486d999a0d4220cc40d11e210641f7800b10da287c46e486d881a21b457a8d1106260c3c5d583bf19e923c61a885a30ace16744c188eb804a272a432c25d017d1066206841911ba21941d0825d17362e744dc81ed11b6131420fc45b16d11066206886d13520bd457988eb11e2128c20c8a1b083e075467448eb973a13f447548f1881a287c4784af388462bcc688486d881a287c4364d1191a22e7446949d989a2276266eccdd05b5343e01a8764935300744d44c87884a321a610c4251841343620588d89a0b34144854d0b85ea126c20f4d0989f630724dbc983132a26da090c22b035e0552063c11d0242031a683c40d12b92f1667688d0892b05545e28494965f2cbc54c4d058816248a477c40b11dd340e20689649a0316744c18189142133fe20588b899fb0bc45ae4cfb8846286a67cc40f081623b265cc9a30a5a32e46564aaf8ada05dc5574cf788b6128c24b84930456139a67ac45b19e7128c2404cf199222342677c45b193f26542f58c9f03bd33ae675896299db2d2c4474ceb881a234264fcc9f096533a6211845899cf286c4b14ce58b3a168c2948cb709fd338e00d84fe99c3253c20688c899bf0e844a94cdd830a336e189844299b300cc27d4cd784ba323a66ac25b0066334e0d489b299a311744e94ccf96ae33364d18c6c999712f426082ad04d928e600b8a38999313ec6364cc786460c3a64ac52d134613ec65c802d0ec1323e01c8c8e992300e46484c6d8aca155c64a4a9b805a2a6c27c89f10a5226546364cc59966077a2b4c2130ad1330e18b818913192a5e12d8a9688a3114425a4cc1873a096c4d74c9983e632625cec363173932fe2068978997b103442e4c97806a096c64b4b77873a2dda65dc39f11b932e61d0825f16ba32de06080f4944f062c5134c2b98562a0a65ac1db026932ce0f6848699630e8412e8c6b8066043c63584f8896f0fac25189dd096e120a2d9c1ed0b6532be2518419083e075422c4cad803613ea50fc25f07422d7450f859d130611340c14cab930606146074a258a02159c5124ca988b6121a300c5090c01121e251848699432d5c242c59d1942168a20bc20d0b9e04f40c28439098a105c2424c31803630c2653c45b0946124a5a1c3a3060d2b962518487078a120a0b2cb4315ca059457d8153027a07141578b6196c20b225a5caa102ce04f45a5813a817f03d405f81e0994b2d8455d4ca3856608ba650c9830ace272a64fc4c5193d2e262128b88993f07b42444b87970e263264ec40d12ad317e1fe8c5e99370e7c18a8aac94bb00d452e4c9986c62efa64bc9b10ab1325612c8a249927139c24c4a57842e295a648c259191f085c54b4c8d831605fa3cec3f70f39298e5318b06990b0fdc6424c8b8666255a644c0c503b92ab655682da942b28542bc4c8787720c3a3cec3f90f392f560c48bd4990b0fe44af4c8387ee2532640c3f7111531fe0c58a0294bb13ec52e4c7d8072297a63dcb0105b531e60198c7783522ad263ac8b318e710344884c71881a241a637c907081a22c2636c0f501860782635c52b01e92e5e5cb82da98d310344464c67881a202a632cafd172f2e5c1a94c63831a303a630c3f912a1317e1fc888e98bb062c6074c5b803a2f5a62cc3f912c5315e01984fe98ab125c15984e698a7063c516498b873e262a628c3151381313e2da82eb0611305e1fd8c16989b062c2b1c259181e158c4cb4c4587ee3112625c25b0305311e1fb8c4685db0bb42da4c4984b22b2a622c3fd1889311e1fc88e8988b0fe44534c4387ee0fe44b649c1873e2704620c363161130fe205896e987b102c4054c3b86c630b253aca7500dd30e61fb83f9123930de00c8189130930d61fb83f910ad30ce20588fa98630c7452f4c2f97ce096460d4c2d85e20ba44d44c2b972e27c24ccc99903bd30a61dc84c0984f00ec3da4c258816216a611c40b12292bfe01d83350352043c57f4c2187720c4260fc40f10d516ce26285b2944b28940c14c1d831615142ab8a039406263a60dc557030129762ab8a5c983300dc27d4c1787f20fdc4a14c159076096447f4c1388161f7a608c40f0f8114962d58524981f09640c04c0d82de3002605c259158f05bc0a98ac702a12bd657a8afc9813087c0aa4c07881e301620588c49807221420088a489fb0d8c27e4c01845a054a5ffc40b0f0d2ff6446840d10c517be2b385ee97f7168c1a94baf94da2eba5fcc03b06fe2ea25dbc2f906c62edc16c4bf7873e2dba5fac39f13212fce1fc895897e30fdc4aa4b01960215f25f7c25f15952fb62058978955b2ab42be49c3873e270a0cbc291032d2fae12480e497d3040c0794be7807613ea5f2c24901612f8e26384b28b6704d421c85b30a812f86207878c97bf09642b384ff018a07825eeca9503bd1dbe205876e97b70be45414bd98f260d8c3c64bd784b2062c5eaca2f042215b25e9c259135527361f283e30922130c25e828f13992f4615382c8979f05bc0a94b3f854e2f3a10ec21d167e054a5e7c2a902a92f362c182da9797) (q (ReplayFast.packedGroup 6 0xfcc1f4810f0172218c40a81890a520d7c1b188d1069a121c25181ed083228a2294c41115ea14041898181190e096c46944b183462722245c02509610df601087308273007c398410f8036043c2cc8139021e2fe45988363187d04e62948127021e0b341be83fd169a059c5a9848b0b86286c20d84230b522b7409bc139026e04ea2e1cc950aae1594475437d8a52043c1be83f907ee170c24587a30ec21cb23d1c3e300760dfc17c84ff13e22a0c2c3839706260bcc194830a8ec32f5c3ae437d859a14a4093810f05a22d4c2e1837d1436108c378c2ff195d0df601d837f06fa122c45683a113e10df6245837f0ec20be4378837d1962102c4c046f190ca1bc42118bd712fd0df61be87a290cb00ec1bf805918551bc61bf86f08ec31d84378cd0116b9170e60585288b6b09640ef85611306303a294c01b021e14a42ccc3f908b62cc412c8be706be15946624529821e33e4245c363166112161fe8b4a889b0b3409384251431105e4c38a4484ff07cc37b41a7890a3102087c0b9021e069c13f844d0a52004400e801709460fe41cf859909160c544c584df1386162c393835f0b82105c25d4529889a09fc0d38463021e0e7c05c85290b32128c1fc802d14722ea45fb856506f20d7c24b8a81090d166624584df0e9914a61fc839f062a262c5978ba50b1e0d7c4ca89a1090e16d40f68c8889bf05bc0a88add0835122e1fc812708c60d344e984d1001233d4294835f0422122c0a9816f0b31113613f810f089a004400e801709be302c2cccb4b0e4d113613f81a7021e11342cc85c30de231444478b4d0ea11bc64458b4d0e99170e26f81270282118c1cf89d300122f1446e8c40889b0e7c226459984fe043c6058c990ea114a61fc8cf5083e0d7c0f6899c84ff006c13f44df87fa0fdc62f8c51111509fe05c810f034e09fc294802d00720fe426f88630e6205dc010820d027914a625183f908c607645d48bf706f20d7c4ee8497090e1394120822e89bf09fc1fc81a708c6043c05c80390a520d7c2438cf503da134426f4529869a326c24588cc889b096454d42fb824a274a13fc10f19e20d8c62085990af60c5c16d41a7821e1bc400d827f073e14a462f886d08b6069c1af8487089a083444841a7834e2fdc01682fa8a530e7c1b18c4117ee16742d1802d0a52159c43282fa84ff006c1cf85c304fe0d8c6208bf70b3a168c01c85290ace219446946f1821e0e7c00e86f1193221b41fc845b11e20d7c24381ed089a096454d81df0ea625f62b0816f15c60542226c3f9089923c61cf835311bb09646728a3090db259c12e8a9b0ea205bc0a9821113ea07842b2852d196e13ea378c01d0de209fc2e1c3f908b60e7c2e1835f090e07b437b88d3089b097422646f78072295a2e1c1a70b851bc600e8363173a170e5fb803911a509fe4b38cd711a1043e087827f0b860ff46308c83189a221a2e1c10f04fe170c44386f111922d343a48017005a096427a898303061bd60cf8aa08de700245a546f1842e09646488011002e2abc3a445c3821e09fc05c834d003a324446485c312a22f5c4a684d109160d7c67a448b8842122a2e1c01d1922232412c836303e6265c5c085650aba00b42c085b10e920b6423c816f1a1516fe1b181f308f20d445d181dc89fb06242b644b58b46160c5cb427f859a109413f8a19024e16fc5fe82cd084a09fc50c812707f2118c00e84b506be121c67a81ed09a2324426fcbd3119912d600e82cd084a09fc50c800b096a0c4c1d6830e8917128c1fc846309a2107c0f6837b083308441c2849686f700740ee8a290aca06142c08b9f088509fe1bd83fd07ee09fc24583630831122e13f84190916222c00d831d096b0b6c2e18bdf0b0512c600f8726891700742458c4d170200cc3c7448b884a016412c81f3134a2e844cb4419990a316c62f44118b46160c632437b884a0b344eb8125024e09fe675827f10c60a960c4856284ff00e45fe8213803a2e020dcc1770b4d069e251845b04ba0e845ab8b9b0b3a168c0f685e90ace107c0f084c50422137c25840bf817e338a087c10f07fa0fe41fb81b9034e22ac4c08c4d12f9069e0dc810f07ee0fe41fe896711220d8c00e81a709f906e608781b907f2084c667836318b1084e1bd836312c506e608783f907fa06e44438b9d12a106e61fc83fd03720d341098363190a317c0c5801d18f210642d78bd8842723c443641b9881a218c5ce88d0821f043c4b2810f0916050412e83a1199e0d7c1b1844d04ba0e8437b86f51972155c2b285ed082228440c181df03c212d40dc827f054a084c505448b84ba0e841bd835f06c611344b1437b84ba2d5c2d1856703c2085c467410f86f60d7c1b1810f11ba254c166812712ce116c5098487084607b41068961112200745e9410f86f60d8c1af83a104ba043c4a8844d88b6121c67a81ed098a077c2f784b286fb09741d08a9b0e09043e1be8a1f06f209741d0836306be1134008801d0b5e122c08789bd098a33d467645af824e15a616689fe889b0df450f837904ba0e841b1844d18d6122e67b8792889b049c16680590242003c20c845b0946139c249441984ba0e841b1801f15361d421bec40d06be02e40ec8a1f06f20df422d84a3090e125c249824119450df61b188d086f7106422688f1034e007400b82fb91222d343a941a786fa) (ReplayFast.packedGroup 6 0x140c425865f0d5a1a8c1c68851095a1abc413834f0d4a124433c82370941209e094882690a3049442c818b101d212e09284ab10b2203c0c5865708e219723c2c6870d0a11c433f44db801604a40928063000e02c4124820f05120e5c07f83ef07e60aac26082bd032e1e14416864f0d0e139c34484a709b520b609480ed10be096c416478587de0fcc1cb84c1024a187431986230956136e4bf818f115912764258851073a217a23ec18b10ad0aae03180070252049414a83cd05562f9410742ab877e0fbc00583c9061e0fcc031835b079a065c237847d09a6136c3c2849d01f60aac07f449d82520494138849c906f18a416986268f0b0fcc03183bf06b60f242698197052a0f34237847d0252049426d83ef00160c3c13780ff093b166424e86558312187224ec1890cae1974327838d13ce14cc281849c8a87019c33d44db8cb21a64033862c858f017402f8652832f0494163819709b60662163c291025204944ea82c70329065e14880dd052204940ca8197039a106a24fc1250331065e09281d10876065a06ec3e907de049406e8198850b10a40cc406387d20fbc09283c3078a0dcc03182850331037606e843c850b10f414880dd83a20652041c3d3067e127a031c285078e18741e1865300be181456e83bb0cb20fbc1f483c50886002c0938063062e0c0c46186550106192c0d18785010218d407d80eb106d018e09283ef00162eac1f483c50786110c56e82850ca6220c1e3861d00c60eec32c835f03da049c09488d7121e24d418d81350a8a150c4d189950b6e0dd44b6836b014e2c344b4861108f203741e8835095bb0f1c142861d078a197c1dd83c30ca6002c1f78bab03da0dd41b983f307de049418e831900c621fc49c89ab098e0944260893a850b002c1e383c307760f141f78bab06e60dac0c683ef07d2110c1428627155f04940c4888391060c5c44a4285824a0fbc1f48443050a2abc03386990312227444a839f073a28540824aaf80ce1a7a555c6330862189a0dfc1bf16c52a6e0e180988823009c1b7841081a70edc4fb80d30ba103de09382cf08ca08b41c18b2501ae03641ae80a501ed2a561ce8cc29527062409a4a8581f60a341374a8192da07cc44a44f789ee0602502c2cf1409101e0128406904f214c12d88268d1b1a2c34683f494af0d8c5564a45802e2eda51cc39d1509124e1138492944710845784a1f89fe161c1794a1b88122c5250cc0230ad1284e19783048b9307b42e44a0b865a2882502c46913a528062368371040a12224ffc189145920d6167883493fb07cc61b49f586fe00ec4f849dd872e107a4ecc31714bd272e1ff89d88c73008431c49c7803e15a24e2c1891526048a4dec01f01610d861b084f493732f9c60d49a995ae17824d2c25915fd26762ab85c5163e112421b4987831205fa499c42105962712478c02b186d125e231849691d706244e348dd802613ea099c01d026523560938a669137265c00a8a9490db118c17d4865860627c241ac46905f50026003800907e9105e017841690670dfc4f8481980622f6a2d0c1290b41205e23381e688c3118455548058b622aca3bec02507fa1df23fec76902aa0ad416447a3862e2ab23bec5a7166a04fa3bdc2250ed3054c0e381548ec305a40d6815089bb13741df823e8e5b119c5da41d383a6027a379c77b0efa0cb43bc46db84be096c3ff463987fa2e12131c263165518de31b883d19be252a31bc5ab12b60e8c41f45ab873e0e744234575859a280224fc303074f15d42d583a6890f007c1eb4297852e0652122c6370c72003a101c9fd093d078e2308203090d066e0e6819a81a7078c5ac8525015a03f407f805701a5034612280d0848309045e8421b87762df20fdc21b03f6079a0cec01f01c206722e1c3f906e232a22cdc59b0b860e7c1d0893a8b8724fc1d189328b3720ec41a839d106516662cc880f100e0e74402459991360e8c1d088928a9700a45a445298a52239440c83a311a914a629483a1073a205a294ccbb103d1496236835a8a33166c06544b79012131c40644b588da079a249c46703d5121e20381e888ab0abc0e582c8883f0c5c183441984e209bc15580fa88230b841de835a87af049c00743618a32288a159c17716bd01a600d806884ff0d8c25a41f1841a2812034c40f00d2049408782cd081a210c0128a0080d3103c6348069042e10340f88425084625744b2818b15c107c6003827f059a103467340698282103c03441ef859a2e220bdc2cd16a5057e1fe86f281c70fe420f40db87f233d2064c465176903161a184548177016c64340b580b63082034cbfd00d2057410b802d1472323c2a2854b148a05ec0a64069821e01a4005805b00b202d43fe8769031231e440d40b5821e319c37b81ed191e0c04166810f03de07cc206825b016a0de442d885d14360fe425b40b5807213e429184ff0b46085c08789f101920d44065836107ae0e9c29280de80d30b3400780b5017613fc1f780c506be0d8c03483f307d2218c4478cb30ded01a6001853f09ea260c2888189186e048c034817f030207bc0f881bb02860a7c36d815e818b10445fe40bb86f20fcc05c81d9007202ec06288630e62062451588d10946124c24b8b91056608bc16180e3032a184205ac4190072085c37b84ff019207b42d180db06a20d7c05a441987de)))) (q (q (ReplayFast.packedGroup 6 0x129426685f913e6068402f864b03921812125c6590cbe0fcc1f781290cc212f42538271123e039c0f985ac84930a0c156812708b206c432d864b068e06942b94245801604a420c41c58312033c31f40cd83820eec074806107e6002c1f78129098203fc0e286410c92186c321864701da12ac41781f301990716030815902b60714118812d0496193a0e2c15b02b20eec03081c50cea1884334828704aa094c12441c5878605640ad8245049607140a186648497002c1dd80ff07de0fcc2608277049207cc12c825b06ea217a124c00b01fe0fbc1f984c10252092412584eb04aa18b425584cd0dca2b4a12ac4eb023e278c2f885310af2097c082424b825218cc354811f01da279c36a89d08493095412b882e848b0af406e4237800e0fa419282e0838b049c0e281b0819b04a409280cd01ce09640c486430c7e0a2c13682c10329045e030867507e6049c00583ef077619c41188117046b0f0c0674231831219320bcc0610cda099403380dd0c99045e260866901fe12ac40f40e980c2049c09480e9022e065c0bc8375117505e612c83ef00162eac08b812706ea0dcc1b588c711c6236c1cf8cc2822f0184003812700160fbc0948117116e07cc05b836b06be2eac46f8bbf11ad045e030800707d20fbc0bc8443022e02dc093812900160fbc5d588b306e60dac45788b5045f0c5c4e0411780c209640f980cf0cd103a603083f3024e002c1f7812901d2045c0bc80dd051607041dd84c101fe207c408825b03e619a20e0c061032f001c05b417980c2057600380ee822f01841f4812707de04a40c4864d0cbe07cc23a88b70cae0f0c22140ef878602da074c0e900c2001c09388e906ea02da074c061000e0fa4093800b07de02dc1ba83c30776207422180ff019f0a2c06e40cd8c9216b430d40a381aa038404f406391f20c5c48740618556018c1f983e919e60aac0cb806307d20fbc094812500c20a4c1e583c10212028c1078443057e08c4125824704da033432f86590c22195c327865d09560e3c13e84710bbd03361f783f30982002c187835b07d2001c1708127024a03a407780cf019a17d455785270d2a1a6430a86450a5216641c7815d01bd03be1f7800b061e049434f86a9155e063c2cc40e987d2001c170867b048a2aba067c3ef00160c3c13c80cd155e13342558698819b0fbc005830f024a063c21885990d31018609281290556065c03183f3000e0fa41f780b10492083c1628289019a13041de844300c2197c34f80ef085e11643554061800e065c1f78129024a018c0588249041e0a241f982ab019a13041de83b100c209d416282bd019e17dc29b8105058e05e4033867b0c1203a404f81170c7505e6327860501d2027c31a811781c2045a067c3ef07d2065c1558129024a018c00380b10492083c14483f3019a13041de8443094a01841628579019e05e432940cf886210b422c869a819b01840668129024a018c00380b10492083c1448275058a0af4155819707d2002c06789e50381033e03080cd02520494031800701620924107828904ea0b1415e82ab032e002c06783bd03831aa407f86590d0613ac0e0805d0c15070608f81270252027c0708049045e045c32386770c7a070414e823501d22c5c15d40cf819e063411b42458d0e10c433d4237819e0fbc1f481970556110c0038129024a018c0588249041e0b14329865f02f310ac22c865a819f0fbc1f481970556110c00380610252049403180b10492083c14482c5019e194c32b864f00be181404f804b0ca20b4c4a2825b11f1033e1f783e9032e0aac221800700c60f3c0308129024a02c4124820f051209d416282bd0a86017403386090d3e027404f804b09d6033c07080e701d2045c31d40cf87e60fbc1f4868d023e002c08280cf0a7203e41d58081022a1a4c1c283d90d2d01860668129024a018c00380b10492083c14482c50556065c1f483ef0c3a18b431183bd13ca110c3138aab01de018406783af155d03be00383e913ca0eb455740cf824a06244044061800e02c409480cf106e018431240cf928a097447c40618c4e033c0258060819f027c030c0610c050336094812500c6001c0588249041e0a24155819707e6002c1f7839706b60f3c26080ff019a331c19285990b3619541f98063072e0d6c1f78129024a09241078289055613040058cc70b32065c21480cf01d6062432740eb81da20b41b18826819f1a8c33f89e709562852066c00b025204940318007016209241078289072e03fc1f783f3055613041e782c5057a065c11b80ef019a195c351867f01da12ac42840cd84920fbc0948125041e0a241f982ab072e1304031835b032e033432f868701da209c428834f095a1a9424686ae819b09241f78129024a083c14483f305560e5c260806306b60af40cb8007001605e4327847d01d6091408b80cf019a324a23ec12510a2129c25b868908fa12342638681069e21320bcc3f3072e0d6c09380ed105a12ac413881f06c620ec18f840f0c6d03be005839701fe0fbc1f984c106b6001c0588127024a187431986290c4612ac42880ef0c32045c07080cf02f218ac30d834f11ca228c0ae8758846f002c094812500c6001c0588249041e0a241cb80ff0556136c11b86310c6611c4314423780c60aac144878507de0fcc1cb84c106b6065c07689e70a66) (ReplayFast.packedGroup 6 0x18e06187d680c3094c1ee825904b6044430084e080bb0e5c07f40498312006455a400b803a27e409a400787de001c1e283e90786017403084430092049c092800b10d2103c445400b800e0dcc02e806107de002c0038bab07860124092818d0ca60c7418c887e80bb001c1b5805c80c3001c1e2823480bb0fbc005800717560f1c1e283bb00920fcc07f84c100ba019c341400780c2001c0778061000e018c05b406782520494057406387e60fa4024800700160fbc094812507960f04170830f06b6018c440886f10fe0424085880101ba09641cf84430d322dec441406380ce018c1f983c106b60fbc00583cb061e0fa400382e100c2122402481250212042c06e8443113a229c40488831381018e1f7800b07820f2c18783e900920494031889480cf0fcc1e0835b07de002c1e5830f07d201842448049024a019c44c889306c60c7434a406787e60f041ad83e90796018424480670092049418a869f0d321a5423a88a102120e7c406406781d2012403083f300160fbc094812500ce03341e583c1061e19c41ad81090216332c2cc40cd80c2019c0cb40af8db604a4092887b04b2203a033c04900c20fcc00583ef024a0eec1e380670cd2037c07f84c104b2096c407406780c20f1c31083c307760fa41f78067019a110a033c061078e18841e1866d093e019c326405d87e6002c1f7812501fe13042cc404980c20494024842900ba062c0cc864c80bb018400380eb0092062c02e81f3085201841f9800707d2002c1f7812503322dc4074865f0856196c057811705c2122418e8939061e0f0405b411788522dc418e8125085206641e3861d07de002c5d582c70c0a075c2a68375127102be057804881d30184003811680bb018400380e900ba045e1e280ef879a02da074c04900c2062c074864c81d70f2c07740e9824a0a1206fc6690c4219d41f9800b07de04a433880ff098203b4255882e815f10a40c7831916e101760248061000e0fa400583ef0252017405b810b07960f0406e82e1061e02bc18c831d11e902be0c5865280bb017425283bb078e0f0c1f7800b17560124094837506e60dac05784c70d3e1aa406f890d03160e8432f882502b603fa06fc315073a23da057c12911fa244c48b8315073a1a6202ec3ef00162eac094805d015e0dd448940af82520dcc1dd835f00920fcc1f7837511fa24940c580ae80bb07dc0fa805c819f007454c405d8092062c1dd83c707860fbc0058bab06be0fcc094837306d6017448c890d11ee02be260801d04a2060457b8a9880bb049c0948c75024e04a402e88af081a23ea02ec18b003a0c546288a9918f6189c2be84ef023e04144c18537030206fc0bf404987d20fbc092804907960f3402e8063887a110c0e8829680bb01241e583ef00160f0418783f3078e0d6c1f4800705c201841e68489024a018c084819900ba07cc540897510ae06241cf865880c701840928199046101260308007016e018c07480cf00c201241e183bb015e033411840af8ce219d41f9800b07de19a426080ff01da12ac42c4063809203a406783e907de018c1e183bb088602bc066c3f307de04a41458245097a0ab409640af80c2012407480cf07de018c1dd8671001619d41f98669098203fc07684ab197a045a031c0e9019e01840248675019a0fcc1f4812707de049424482370cde037c0e68195015e0af4031843d0cda104c20a86730cd606c423882d30cc6231c0d2894680c701841f98273077a0c8c03140df80c2012411840af824a0734145819480c719c41f9800b07de19a426080ff01d6166a024c0cf00c20fcc1f48b690092033c030800b07de0494031819717560f0c1b9805d03e62a044a18189062e2dc202ec12900b9018e030800707d20fbc077843c80bb06240318b70809303a406780cd03aa037c057824d13c20124307812500be017434f865f08760662057c061000e02ba06fc0cd03aa03a40678061082610540ac869102f206842fa852701be057434e40df80be18340e9803f0092185c11d80de83430a0400383e900160fbc094851d0af2133c35084a503e62eac1e183bb05ba1a7435384ab0d0a0914145844300c505e607480cd07160e4c35086170786093434e89e10092017c306415b851609120acc15907220e541c686130d1e09341e189e10d16012402f860681d30334030862101d2033c3198413082a18c4312839102b308f42b58473040503a60308621019a0fcc1f4800b07de04a409280cf0c6603a421e843f078609cc1de8323039a1224314862d032a11d414584c101fe188c24e84ab04b22492074c0610c42033c31982830c5e033400583ef0252065c5d583c30c4e03a41a382bd058a0b0c4f0854d02b217342f884cf03e6018a0acc12708ae06c430f40e980c218840678633019a001c09480af016e0dd412683bb0c5a03a412286230956247c0f9897e81d30fcc1f784c1097a0ab459a8654819b018400380cd078a02da067c007078a018405b40cd80c203a40e083c30776033406786750c421904143811f02b2056c0bc81a1048a0a2c11841a180c219d427583f3024e0fbc25284bd099a0ab42fc89f3034206c4331417980c2188409482c1058a0914096c17904d9033e06681c107760f0c1f780e907d207140ac815b025a033c221865f0c3a194c2758283023e092c12482c5048a)) (q (ReplayFast.packedGroup 6 0x18436544b788ca104220bc015082d12c618e8488893b006c18e849c895b0c7458082d6894f305412f825b10410d6612d8358894300ac024449f803629d416b449d95f22c7a24cc01900261c92246c02b0a15122600d82d682c7276c2a741278aae153c28985c100da049c21b416182c2058c164447d8312151c2808a0288ef062418b8043130d11d612185b301b511ce3f583630fc911c616d89fb0afa07b44c18a4f1725010e00c85570a9e144c2c0853f00da2c1c021813088c3154c4fd854506be164455b852488b330ec22bc4ff1765027e0e6809e88a3008409d424b830a07b4125444b81c226f208ec01f023911060f68b0280ff001403f804c887f033c18a8a1c8153001413585d1077202a407f443d80b62cb2065c37f01950fa60f983dc823b0fa41f389e881e3047408f80f0885b13ac276847686af10b4623817d1886311460b801d062e321421885810b220d5c16b82e585ca0c12218c5450aae048c4ef8986885b10b401e8c84885b0d5c216442f93ba0d6a216c5570a8a31140918143130d0d5e6228c17003a13ea0bec42d085e0fa40be8c4706ae271c3ce4357988a06241ab8c1682fb05f4218879d006e321221dc9990aa510c6216842f07ce016424341e980b6121a0becc45031210b42178c17003a0fa41f2800309ea30dc29f898303da048c0ab8151033e05f412881e91872096461a801f0ae910b62168c45182e0074642840f188e1056001853f082910be1fc83f70eb910b60188c84885713d427f858d075b160c56841e7875a079a123c2a902b609b2074c24701d110661ff848908860d7c5cf44158092104e4ef8122880f0ff464043f3866606a44d743ef806200f439043e39352312a03dc51b00f509361268b4687c300ac1ec43dd8316092a1ecc00309f614fc5dc43d5948617821e7ca27106106961e781a50eed0f3e0d181a9118902c605880b6879b128c62a8ca6878f0c7454143ad853207aa1d5c1ad043e09521cac22d01b10d2601283fd025308041388b5f102e04a409f40538046014a10dc21b05710d0e00b8818850f0a1c1a14041869201021c9c20d080d0e4600e82d882cb00840b2424387f232a2094c24302510986251845b07f2120414a8ca88473286c014856f15be0f1420a844083ef0b2c50641bb803a062c2a28557131e04d40c0817f047206ec0f981f7053e09821c7c40b10550e362058848870b0e1424c438b8816206a1c0c319073a264a169c18905a50dd617c812686e709644d941a5834a1e1a1acc21709610d5e00e8a5c86872c6426543399036102c40a43238f7e103c3e6430d870213c2185c79b063a1e1a184c2b7055212fa179c2a915750ae626880da85370634525405585fa15dc0dc817700a9090623685930a02162c29f818b14750896113849307060ae412040c98192089414d424188da1262115c4ff0b0e164c1208bb2843f08ac10f82c885bf007c55f42dd840a0dc411f83c101650b4e0c68772858f11941ae40a786e616e202ac0a700a90b163e182c388161f1a15fc31714ad0aee106899a856b16f400983190126162c2878aa2856300c446e42ad802a2962155c50f0af601bc16d810316e501ce0c783191495010602081bd00e60262150c02909090a765248201013a2c9a052c22d014a035a14dc299172906560ca8411004e0fcc2ba429985122cfc3b48b6084c70fec20841ff83fe098a14bc05916590a4e0138409040202740f34285844a27da141c31313950a06236841084fb11a4208427985f2005c01882f306120de41cb82d906be0d5a13bc0e101a909d61028b8c84e708145b24125824a2b0a138c201136903760a9813d02a2037409d4257873e16444d18c4e84ab04843b482c8835f06bc5a8425388161cfa125c25b15210926205879680a305bc028424586f20362120c2f3069e0c220fdc46703f61cb4112877b03d603a40aa423d8512090211dc3fd024a057c1fa409d854e04fc158813c80a3054416582fd004601441eb807f80fe027211bc31714c508d618e818d087108c623283a906b5080e18e8b4083eb07cc00c81f1831228a20f1c33303af0c5c18240538a96014c05382de83ab00940f841d181260c6451b41c996a208a415a80d4832f16040cb41c5872e2ab2055c0ab01fd07064bb81f3113d06fe44481f312b106c61d58a8883430dc454541978b222b42058cbeb016106561f283e3076a016c0bccbab06b505761a18ab8818b0d0c22580c50b2a0ce20adc2bd058a06d204ec1c9013905661b4815905c20d6c00283eb02b505661b4815882b70c3c19d415987ca0d6a096c30b061a0f8c00282e082530a9c59a412796b6147c085411383c6118204fc24f0591020e22f805f86e20d62025c299052a044c363812905320a5402586bd05361ad414786bb058a0f241e283bf0d7e1b0c362838b00bd020612d893080bf0d1408f80ed095a020c1ea81270d820f840388509013e1adc02f80810d6104a614a829909d21b1c089c2bd09b2139a04fc2a10225012e14d8299052a0b141e483c5025202cc025809e82531ad435f805f0d61049e02f809d0d61045e4f789e882170d2c54d40eb8312063444540e985120aa416440df932a26842f581df06a611d425940dd855e3292066c39d04b629ec1a9859d130617a42288182815f23b40f988b880cf1cac39f81f30ebd) (q (ReplayFast.packedGroup 6 0x14c20b1c1f309a9050e00c8142828b11a41314143828a048e27d85450092050c0914145829205140b1898686a315141a2c58113462bf41c8835106a60f441c48345074d063e001850f09fe171c18c818f0872261403781f3050d1826206840f1259181e5be8a8f1395181637086e3123623ec49080cf86c6033a301c91b06ca23ea300c3050bf3262416d40238596008a184c42108ba134418445f794be168c18183528beb100420845f1862e2f321a7c1ed069d0b865fb835f05c20c4c5d245e78802108416585468b9b0c645d2454d8a9a000a2d5c2511985035627f80d48153016c16680a9001d169643e810f0f71161e1fd817a899700442a5434f86be0d3c265454d930a07b4155417d82fa05ea26acba7026912561b882b8890700740c4831708e110160c48a3c874b005401888328047008c007428187f60a02030c0610a9a0e3420285a509aa120c2c383a500a216ac1ce84950076102c41980150e39125612d80510e320054016889b152e2114108845b094612521d2c7b30f520e9402887088b0f173402885ab04b6179c1d285868bcf20fc38c836d005a226c42245cd8f661eac3d4825b00a20db438487b10062226a241c54d03f6120a2d5c8470b13102c42e457984b6173226ac5a5080a01842a684630a4e014426a85870e31135600a84d5031615e43d4840b0f5d15e6536851f8a8a155c09889df191913562bc8840880b01842a6838d171e11640cf851f0b1205ac2f384d5080a16ac0288b8f033e1c7c660832d0e3916ae0188048880b211c1f585ab1896155c2aa89a301be0a8c422835f080a33ba26ac83f09aa0e9442945e782d6120a2c4cb8f033e203c40388030b123304196880a8b1307ec3ff451f845a118c29385a50a3e162402885868b132c3c2bc451f90822c3c028871889ab014438d4483871e208a120c25b002a09021d2c25b002a0d0601885ac82b30624537406186820e341d2815909aa01842a681fb0816217441582b7873a0ada1d2c4d500c205642a68483071a007428f840b07490b8e18a82e2890700740fd84830a3f102c0fb885a89ab30f4030c54d02b20184401838d0b5607ec1f58cc2856f096c661420f873a11f406ac593083d0186401854d071a018406a420b8592135410580e281ab07ec411884103160074517821114560d9442240618a9a056440180610f5207ec4118421003a0fdc241884506c607cc06a82110a3e298206ac153179e055c5d7871880c315340ac880303f602e41168b8f0b120354126876d0a9a1da44118463071a056c19e8247108606d43fe821b066614e415b8845041e19f40f980608b1300741168a2f030a30040ab81fb104610840b683f704aa120c26b884508860d8c0f983130b11178e23185388bbf06b453c45cd805600542d643e183e600541f0415982b213ba2d9c03b0b59120e1fb84630946086c2688483167e2b02277c84f081620fa0acc1590681090601685ac82b309042a684590b4a16cc277801d02b200ec205882b10ba16e612d85ac82b300743d987a704b616b401881590e1116ce00e8459108e1ea406483eb104616b4016871902b305645e745ad952e2b5c4d944ef81921532120c241068320e42058830848315342d2838d059e119429c801d094a116412084ef06ca062c60e8a1709f62ca417786d90dae0d0442244ef859e119429c801d108220a4277840b0a8a15941d28bc310ad13be4208be70f5911661c184ee84830e3422c840b0481169661e8802832f065c60e4241848221522cdc1810b332bbc5f1459584b6327a2a6c475067102c6232802706de26ec59283c1016113362bb84cd0a99105e0c484168b0f102c38e4579881621521dfc2fd14c90db6232836d01b60efc1ad457586be2c922b9c3fb096d1166120884083ef0d8c22c4007800e07da16fc00705bd045e00381168ad7001c50c4569800e15d22a5c0070ad1151e00389d683df001c0f7417b800e05ea2a1c007141d14e600389d28a6f001c55f4533800e299a1fac00713d1003e003800e87a7001c1fa43a586ca2152067c0cf0b0206ea1b2c18b087d08961c1822486830c540dd85810b22033c5838b29060e0d941a083d3074911d6207840d108510fe18a801d08ea0d7c21f89fb098a14c60f680e28a53062c20b405f8706017a25cc00707f20b3c4eb8371047e12e406d4527800e24ca062c3d3018909060c58315003a0904238830706be0e5c292451f86f61574262880481af0c5c5c540d582320352023c0d702ae011a0b5cc01171e2e34249816b01d114760038cd08a3707b4121450b841a14261bb82428527119c138c29304e1140e202802306ee0b841e585e287930ddc2d283c901b513f6106824289e30d7c12143c584860f1407144ef964a0eec16343c38aee0f0c2a6409d804a080404e4225844a2d6225dc2f907210bfe17f84ba871b0e3441e44b5804a121204ec4b5013a2e4a276c007059a33ea187c3c9061d13a601380b689c3102c4734101950a040226dc18900322b2a26cc40b0e6d133e0c48ae082f311940bc44cd86260d7c18389bf0545056610884fc825b0ea40ac812c87d70fac12c825f12150fae411825b108d0c461f5831087af008c1eb41cd839a179a265cbe9016d12f60038a04838b2c941c1835f038a0b1a171c5930b060c1417182d6875b164c1d640618d72) (ReplayFast.packedGroup 6 0x312a30ac1151122096c0508397171e0e540cf837913d917be116802d0f990bb62c889a309f60bb451042838816244212bc25718d906de08a8057050606da2e6c40b0fdd146601887128a1b00c401d8714891b102c3fd43dd98ba31fc47f43d5805a10521b0c71305c700c420a428d92620f74495428b88fa23da142c03b06fe1462141c0fb051a19aa114c3b900b62e0c07541c984da0a2c141414f84b62b1a05ec02b06c1023e0078bfc8117022c04740478bde1782022c5810405003e2058285008e003c0a78775110a00dc0228897003602f20a7c88500360a5c44b80bd007611643de40bd88d202f2022cb2106be30c402240bd8856011625e88a4801f011c336840b11560a1443c800f0eea2214022801b04b6325c563886a808b2214317872b05f200dc12d8c97183213cc4d9886b0aca14340cf85e1171e08443de814f02ae123402280bd00f2287a007c40b115621e412d800f007a00c44358ac70e55003e20588ab10f20a144428047001e225c052c4650c89003e02c82cf0a86096c317800f0f7a323c5f383d510d5003e167800f014a307a0b5c301072e0edc30c83f281430fd408a81b7022e0a3413782a70141003e02c800e82330e0c5c78119072902961c180a51649011e14280470816227c0b587bd039208a443c840f03f621aa114c885003600ec20784ff09f62cc4435859305c6155c1b18b3d114a22a40cf85cc8393011c2058285113e05ac60f87bd110a225c0e481fb10f10726166810f00d2202c0f4886a82d7102c60f8c0d008d013600f80e1179e05bc59e8229179601320b4c0e1045a2e3c6008169039209dc08a81b4808f0a142058885113e18bc395803105f2011c0b587bd04560d0c18189f482d71cac17c80310c2a05ac43c461589ea13fc4c1858d0b060b8c58288a5115217340cf8b8f183d1736625818302fe18544554047850a102c44f8897008e1cac44287bd148a22a41fc84ed0de1011e205889702d60a1420588850e560be4018862f113e21e4023880b04b213fc27d85830aca2c140ef88a903da13c45d9404788160a14442872b05f218bc2e68329081e21ac01884f3143e14341bc80468b9b102c43c872b00620a1431780b51156096c32085cd171d190605a88ab04b621ac64b8775011e17360cf89b2808f08b40238c008b430b3421183f70b410a1620585cd050a1904336c40b0192307a320c40b0e560a1432088790ce2307c009806104b200c423285b90cfe19b4455467188160a1439580310c82225c01385370eea004c1978991072e0ad623289ba850b102c44f82b50b9a102c32088970e560a14405816b0f7a004c5fc428588161cac32088970ce2307c3de801306fe00c427f85a315ce0a144554671881605ae0b58c1e856b102c43c82b50b9b014460f42b58816227c32088970e5600c415a880b002617345fb8ba5114a0d7c1898a08856b102c32088970ce2227c3de837f0e5619cc59c88ab0c1e1dd42318527056a2292339c32f0c1e1dd2338c40b0e56307c01880130562155c5c785b9033e22ac58f84630cdb149c45242c787060b1a1b0c01306c10c86190867b000a0dbc2b7464185a2102c338867310f21a0460188a50596288c20586710ce621e433688ab0d06096c00982b10c8119b601b80310cd91a0e028872a8d030144165872b0d0222ac21283fb15e11a06018825b0cff2c6c00989b08cfb0da4590467b87522e0a1eac55704b6060c1ea84f88cf30d7c5ab467786ee282233ac36f141119ce0fd86718816307a337c03d184d19b6395856b0ee9022e56c808a8cd72cfc137466983122a42332c31313fd08ce0ef8233096519660c486588cc7041c07c44a183521282330c19f1589197e5138211161d19760c4801908fa307418e85c70a2610e4143806e8cb70c5c53941238032048a32cc0190caf28d40fa46558b222eea2eec185132a177206ac01b01a9194e0c481808ca3006420a464f8066315c66c80030b26155c28786228c9b01d4036464b949a077a324c14b02922722225c103089510c621885910b79191e00d8b44857f006c15f45ab8746097c5bd4461862e0d7c230852503da0e5c2d58b928c8b006c26a40ab876e02ac545445180361e8a0b8c17108a1190e3a38621129102fe20f858f0b2614ac4ca80be8913107c18b858b0af61222126c0ad0279039612680e48c8326cc2b289a88c7f11941e9463d876a08fa31dc25f136518d60c48a2f04222b82319c25919a518c612d8cd28c5f221400b872a8c5b0064430462b8c56007400b87228c5721bc00a87388c53006c00986fa8b4f004c385419b881209f209ec13d033604fa103c2070b4d189e1fb83d28c4b336c18346238b7a0c6458f80791545188601685b88b9315942ab825b0302077c0c285c88a3f0ff404e44f78316147a17fcb4d05fd12b622d84f6863f006c2564001800230b202fc46500bd04b618f812c8933006c24c461f87f228020e3c3fd16d503a60e380e88557006c15544f787fa2b9222ac18909ed0f560cf899507a9056e0ad84548c3b06240b1461b803e0fd230cc25900c1185e0c485b48047015c0114615830a09443034613881e31c22d4c5a9083518460c4831713f5183e02b80068c1b05042078ce08a9b062418b854c8c172aa407f41d78b26075a26ac4ff0b260c5c546841e87230d7c589426389a2))))) (q (q (q (ReplayFast.packedGroup 6 0x554059815704221102078c0d900ce003c2d7887110fa004402c842501e2200c12c844d111e289413f40f18242118c1dc8059084a0c3c26082650bbe05b416440d9804e16ba05bc03b0829022e205891a810b2d5c4f58a1080cf0214045806700c202dc0fd811d01b2252c1f586371985036607880d8823b036412f80f11206252c4948637054a06245bd8959131a2554189867681e3006412f86530aae164431a89151416243206cc95b12f225ac48c801903120a941968259189230bc4bd88eb00621fcc18b87590a0624fa05bc0850141022e0428067014216bc008808b03f613bc05b8635120502de12f8189145e102c108856d1229022e5f6895a810b07ec03380b7010a022c06c863707d603c400e863519862402078ccc312a50366042808b016e019c0788061003a102c06c8635122103c605b806700c2102c491825712e1022e033808b010902de0fd85af003e0214033808b01e216bc008801f016e062431a8415145e17bc39d40b785a218d420580b681e316bc00880f112160fac5ea40f183121054517822d0a19033663680cb806213ea060c25b0ca5022e168800f10e20fac40188910b4a0e845c7819f1622155c2aa89a301be2d5c447835f0c2902160fd80670116030406580610742097c066808501b223cc0c4865316f626342ab89050626268c33c8a08810b097c1d0890111ea0064329800713ea155c3e789a3171e08b45ae80850489036612f80190ca60bb42ab40cd84be0e84636852d0b22268c07a80f116ba2d5c0868379072a036412b8a2116860cfc06640d98742097c07a80d90186133a06cc7d90cd2009c1a740cd870e0de41ed810d099e0a9410880c306ce036436840cb80ce022c06080611a0a096400c8bd4818316bc0088027003e032c25380cd0182155c32940c1874214b44d184fb01ea2d7408680c106f20e543eb82b10e1d033638b8831006226c432940cb9262102c4a4408b80ce022c00783eb10e2200c43e888d0742009c2d78887019a2dec1af888b0ade0c4c5a1858f0b1a14ac5f48b748117003c448406783f6019c02b8007023a022c481890d10ea23dc14583170b262b5448a408b8116015c065811d00ce001c00f81ad036e006c31a895b12d61fcc01d854c836f24a43ed893f04b600ec00c85ac835b222445188810f76096c00d85b28117019c08e8057000e022c481890d0e7a23dc43a82f911ee0a2c2c186468117022c0db806700ae001c24c81ac8117047404541b780ce015c003888911461ca4440825b002e0d0208ec067023a06be6118902823b019c0508057000e0b342a18499023a06b631a895b0a1a105208ec057059a150c08a8067043a06bc0e981ad0592041c07c82511802055c4e280a1801e2222033c057000e019c0508543059a032c08e8871121623cc1078900823b04740db81db0076007420a41db8faa083c3e741b790f61edc439837f062e28e208ec86f11fe1f2c47a837f007600641ce89f08143015c00380670142241c05bc62b10f20b8c39f40a180ae001c033862b081621c439d8189145e08b41ea87cc80cf02dc1cb80670196048402b87610142047444689650267006431a411d801e05b45e782c90422041c0db40b780ae048403380cb0a861d841f8801f0142139c1c28211043e041c07f82510512078405b856506be268c0f8800f169e04ca065c115045a09da033c0a100ce0e5c02b800709320474146800f02420e5c02b85df02da0ebc1648107036e08f41bf83550b46159c56681db019508f631a87fa836f04cc1bf8285133e04345344133899e1fea08ec057000e126408a821d045a0e5412a8379020e0d5407c85a304a20a24147856701c6032c080c00f1119032e4cb86351301019e0508057000e06dc24c80670266224439386210f71019e06580a1001e015c0908101021a001c0db85df02da0b2408380ff04a20a2414780e309320474033821102aa067c11e803b0ca108f63f784770e25019e03381e08197015c0db81210202028427383110422032c0f8c88d099e2592065c057024204040db800f0422043402b80070932177c10f810701fe094411e828f03c2038c033c55f0a4207c4007806703e600c406587f8851b223431a8964826725943f482410e9d047632187de8143028402b81330a860fb43b0811d003e04841f3800702da2f3c1648211020e102c19d81ed052a0a440ee855d0a7e0ef422180eb0aa60a3219dc3bb016d028602b81330a860fc43b081210142139c1c28211043e041c07f825112fa0782099c0a107ce04cc08483bb01ca02cc0f68057000e12641cb83af08162b3419d848b0b46269a099c0a107ce186402b8007093205b41d5810701fe0944144828f01c6102c245833b03e60d8c4cb8163159a192c2ae80eb0b06126c29f83f7160a2d9c099461980ae04842ef815102ae05541088c09000e1264164810701fe0944144828f03c2038c2ae853f0816122c09981f30675122e49887d704821d0a1d7c3bb0c290c460aa8385010e0c4219dc63512cd074e02b808903a60542050c0a102d2022e19d808a81430b341d780a087cf015c003800f112221f41f387b90916221c066835f06c6223c30ac1210bbe05b413082c8891716bc008862109150f9e448825b00ae001c43e8615059a0f9c1f88887073a03341af8363111e2e3c64f819f0aaa) (ReplayFast.packedGroup 6 0x21c12c803b09b5021e22c8465016603ec25e8086823b0c5c1554087803211940c4811d010e303a08ec7f50fba045e19680f2810f155c2c88501075a021c3ef40fb84b2149c4dd836d03120e5c2b1898d06321fda059c297054a02cc3f840d9809602c41db80d8816f00ec12d84da816302dc0a780b0816f003c025801908b202dc24640b1801e012c22c8117016212642dc803b01f5045e02584590a1a02c424c8414816302c4025410780b2041a086c059000d041e21183a902f103ee018840b0e2503e612c8454819f0b3c22f83f907a5019e08a80f88097012c033822108d6177c0f3821903fe0b22050c18b0871018e15c89088097018c0d780630142033c025895701f624a400e894b00ce062423e80f3145e164c108841f089e0e5c06c8a9f00c103ee03384630a4e03ac4aa801909ee28bc11687e514da01443a540cf80c6033c05040f388fa075a067c0f3081619644bb40c3803a11f42f84087865a16f2031c0cf00c6012c03380c3010e041c079890901f623cc086822f00c10436090846311e60d8c00e84210bbe05b40d682c904d21cec26b81c909821f341cb802d16dd041e03180c3020e03cc20588fb03b62482083c0cf00ce03ee1658401144503ce0598066810f018c0258086819f018c0258067094a021c06180f301f6241448480cf020e0182067c6dd0dbe039c30780cf11e503ee033810d01f60182086c4a501ce183c205860481e7018c061804b010e03cc03080fb120a041e00c8319022e13da07dc40b1236006418c841505e228fa079c0630186012c04380f3120a183c1b288f281e7018c061804b01e503d627d84f681e7021c307840b0c05030e0078870810f0a0c480406380ce012c079806100c6021c07d84630a4e0e7c12c8a3118da041c1bc852d0b22268c07a8b6d06a604341ca811d021e030c496844f153d047623987d6822f16445de4107873e0ae41af89c306a60c4c2ce8cab139503ee033804b01e6018403184210852021c443825918da160464184630242177c0b688d5158e0b2408b892701f6135c4a8856306c63372079c063010e012c03380f302aa06dc08e801d08c6048421085df07ee05b413482c90012135c2608397020e28cc56681850b261892083c1ed020e0cea08ec4630a4e04720dbc1210bbe05b413481c10591055602b800710fa02cc447836300ae001c43e80d900360e5c3d140f381ce129444386e90dce118c2938927003a03cc4a881f306c62b341a285a30bb615942df40f388c6149c493801d08420ae426881b680c7021c025815500c2074c0f0839f04b231b4518852d0b22268c1bc80f301ea0d4c081810d06be0e540f880631256043c3f34063944e262c03141f181d616d40f684e883c30e7c445825916f5074e443894d189a197c4a884df0e910556033816d0bbe09a409081550591036609080570bbe05b4164826901b102ce09085df02da082a043c04b0166021c12b8060810f021c03380b303a6003a0edc01d03ed074e23185270242177c0b681ad04d20b240e484630842135c26083970382102c0e98a7713ea07dc3ef41d38ebe0e943fc41c980ae045433141c188c6108426b84c1072e0ae4071835f05220d4c4df8606822f086c0e0826c8167021c03384630a4e0484007804b016601842058937021e1fbc606893701f61d5c08b83430392086a08bc757022e25ba0e0c4d704360a2407140b3810e019c007804b035a019c231852701f602ca0dbc35f0bbe05b4071826903da11fc566839717f503c600c861c81970bac5fa40878096003c03380f100c20964636825701962b1c04387548197005406540878cbe021a078c1ad01e1055602b8154835b1d8402b812102da09a41648155820e0ec407f40fb803a00543a240f180ae04842ef816d04d20b240038107093203e407f8115072e102c4fa83608167102c1718756810f102c3ab404b810e06bc0438067084a0b34059804b08522fc4578404b810e02cc2d780a10022019c21282cd12aa062c231812115e211342ef816d05922fcc0df804b189a058c41f82511851036608380fe816716bc04380a10022019c21282cd0816118c090816d089a177c29c82c9038225cc4d58bd303160944427804b1851021e07880d90b5e004402c80670166021c4798425059a11f42c180b5120a147413f8908816b0c7416d8363089a2422043c5af0022016421282cd016a03ec043842902a9021e07580b50b5e0044252808717aa28bc12c8211108207d432e40b5859a02d428e811d8cb224ba05ac1890b5e00444958a2f0422021c1e740b3816603c406c85af0022016403382cd023a10a428e801f016a06b40fb8740835b1094166803109fe09fc1ab854682ab0d5c578411d816603c406c85af00220164033801f084a02d4226811d0062094a08ec4ff09f609fc60e891c816b1ce401882b10092151420940b3816603c406c80b50b5d045e0188b80816b02d403340fb83e62b3413f40b5816a039616685e2816b004400f840b016a102c636858109f600c417484b10eb502d63a3865f128102ce07880d90166019c2d7801f0022102c415873f11f602ec17c847d0626160c16b40b381e2036403382cd0816178c2d7801100b21094252808710aa20e432e847d04fd021e2d7801f0022016421282cd077202d45d5810901f6045c04380e502a2)) (q (ReplayFast.packedGroup 6 0x38602680e701c20182073c04d01f6040401b844d0b12096c3188acb0316039a080c0fb009a00dc27c8003132a14fc5e18c2481f7038402640e789da2152070cc1918d9036e01886f8817b00dc018870680eb00c4031c40b0e050136031804d0ee201d405e801f0ad2221c448887104b604041f98397073a22240b482b50f7221f400d8cd4817b01d4026887100c62244401807f84ba2b1a03ac04d10e2018c448872714fe013e00985b8809b013c0c480190efe241c2508c790e7601343e6404f80c6013c0998794809f01d40a7806300fe02f403a804f029e254a027c9650032013c0f980e701b5013e00c896701c2117c02784d500661fb2073c65503c503864b3836d126101ae035874280eb0064031863500ea1d4a039c5bd0a2a01ca05ec0e1029e02f2070c0bd00c6039c05e8063082a00cc02687ec817b02f407085790e95038605e806300fe03ec00c839d01c200ac52c8b7709fe155c2b285ed0dd6168c2c98c4b0bc2096c151830704662b2a07dc9530af21d22075c25b0cd1039e00e80da81c30e743a780e1066607b40f98a7b09e21d42070c74f0caa2cea06dc05112610366423863d12b501fe0998063017a01440b78bcf167a24c4108819f055e07d44b383f900fe256c0678423036a25840e58adb093901fe166848700b601fc42380e1021e1fb205ec0630ea60ab42ab818914e22592035c74b06da1d42031c06b00c621c205ac0130c9d018e035877f017a23cc00e80b51202018c4818469097a065c482406380d61dfc05e88f3016a240406c890500c6030a06cc189016a240406c8363087e242206cc31d15fa11f42c140b5920e06a405a8903097a24146468b210aae0d7c2c0831d15f902d648382cd003a062453885570b02118c05a85391209018e1af836300c502f603580510e761dfc03ac02b002a1052035c06b00ea02f44438771067a22340d4833301b2147433384a306122c8c0da40d9911a221c44580e706ee134c06d40bd80ea02f4444877100d6221c234888d02d60d6c4dd835f01b221f205ec07500d6223c3b88887111a02f443e836301b3006c06c40bd8ee2223419981a900a202f439340e790fa0c540758a7280eb01ac03a810708ba1e2c1fc81630f1e134429c8527001a1e0c07d853101cd058e0c583650f06014437e8015146605560f68508820f01d432c879281f7007400a87830dfa0b2c1eb40e785720d7c268842114662b341bd81850b26160c10886070532106203ac10701ce01ac03a80fb097a19640d740fb8cb2062400c84a502fa11a407d84df0312058c0158c49031d03ee0c4895f01f605545e7407583120064493894b097a0664193894d063a0cf44a786c90352342403a8a36835f24a44ac82b906be030a0bec9290cb6255a0b1c743032e1d320aac3190c9e29cc0be40fb8cb203ea073c06b020e05540c4846f003228cc0f680e701e7134407140e78312006425281af01ce058c0c781b1179e2cf420a819f0066261c0db8557062e03cc289864c831f00ac516818f062e24aa0dbc22d0fad06c63a6865d0e85058e493865d1299055625280190312055451981ed03e624bc18b8a2d0ea22cf400f819f0556153c4c341558dce1ba4493895103e60d8c0b1855304b20d42083c06b020e117416580510a72062400c8415145e00cc015817d0e9205543a641af80c209645ea417d845a1fa207dc0fb12a20c644af41078032062402886570ea212844b1406b820e1dc403581f30032062409a85450a26058c12882590eda0ee405d805b0626182a083c107089a05f443e81af111210f40f7880304b212f420380eb063a2b1c5168726835f05f443e888f059a06bc3938c0b03d2200a0d7c363084a0b340158c31080e151a0bec0510e4e06bc0be8802835f004c0158633111905f605d82290361041e226817d037e041c5e78211035e0ecc21e81ef139a2a1a0d7c1f512b1041e08381af097a06ea0d7c189035e07040db802b03e626120e0c74b087a1c620dfc05102fa0fec0f781bb837e23c43a5417d889a05f20dbc751108a199405d41b1862628b20d7c259035e058c4af41af989a31743a882ad0aad06b644d895e82fb05f45638259035a007c2b441ad8cb221120bec4250b0e041c0d7802b035a13fc0be892d12c6210c02d827e82fb0ab42ab81a9191a0f840be41af859a0c0425287430d9e1b343a8836308c614e43a68c4d068a06ea0d6c02b002a18cc5c0896282f306a419980bc82ab0ccc2184117877202ec02d83cb01fd041e00e80150e8503ee3a88c5312bd03d6645878c80d711343c9404f81c2007c18b80190666078c11b858b05ea143c2bd804f05b602441af844b00d5036618b85f903c502ce019802d0df902c62328116810f02c401d804b01b202cc007808708ca006407a84fb09ee12f408340f58a4e102c07a891a8163012c22c80870161036602580b3052e021c14140b3801e0364059804b08b2021c07d4117818611f41af8593085d03ee07d803b0032119420584d511f5041e48d811711f103ee3e981170f9503660258459010e003c058803b000e102c02b882b1246097c26d40b3810e03641418087001e012c2d7810700220434059803b000613ec29f855701f628440c5808a81f70f7448f40d9810e012c1c78465036102ce22c80b188161f4a043c0b100960a5c06c8061001e) (q (ReplayFast.packedGroup 6 0x160c2ed8523132a2a942f28353160a10b41e8838901be085c2f080c7074d037e369830c819b00d43c540b98172006c1b18a5f09fe0c6c2d185830bb617941a98b05085a0f441c486e706190196011840f11e6103c011892f004624a4051825b019a0e7406f858f0aaa014c625818100ca052427c40cd8046249a051c02300aa24c2044c109022a015c06680e904de022416082a70145042602b810900cd057600d83c682ab0aac2a7412d8b021644096405580aa05541fe81ee82ab015423482cf0046103c20682fb0c1a24b44ae801b029a0eb40a484fe829b006c58f8501075905161b882ba825b006c18b8ace80ab0154207840d120e0ff4012829c8253009409440f380360aac001405580aa0834079802300aa07540bb83fd0de103d631c8177033903a609683fd004a0aa40aa80e905e604ea02ac055081e3274012854b027a10344b18363129e03d43f4801b062e31f207ac02507fa04f42068963129e069c1b18475022a006c0a280f50e9e00bc4ec41458292276209ec0230c1103d61fe802502ee294c13b405587fa05ec0a081b300460cf402a860d081e10841fe8547175a00d40d1866701ea0ccc496896306c6006c27f85f680ab008c207840d0c121e444b1895712ba0d8c01a8c308047008c0a280550286030a02ac0550046103c0538c70817b2ef45748b0880ab008c02a840902f501562078c9d0046118c293860d004e01540b7802705960fd423a40558c1a103c02a840d0f22257405e874e819b0af41048154814f11ac13840238ae6008a03ec03d0072343a011c0a7019a04ac011807c819b103c206895d018603340c5840d081e105c00c874f0ad629743c840eb83e603aa066c3c3019903160628306819b0334061840f027a24143a689610792096c01781ac827b0f2429487510e760fa43a940cd88ce109c29940bd834605aa03ec40f1a0d014e1ce8306804701f4061850b004604342078bac808f05dc17e805280470334011813d197e103c206894b12b2240c3f284c704b6172410b85910bc215b42ae8561030e17042d885e908f612cc182843307360572011c0cd027a008c2078027017a183c31b83eb029a24044a880470fc505360a6816f0f52011c422414d9212208c5f18a5b0bd904462c889a3060e2ba415140bd80aa02f2011c0cd027a04b42148409004e103c3f6879512a6242c0b7884700461d4c00986f703da044209ec12d081210a401382010566044609e8b98819b033401382cb197e2f841fa840f129616ac41f40cd804e0b2c0b681110526103c05e83f50c6e0fac5bd80cd0e9102f63c586fd005e02f2088c02705960a4c08883f5081e254c423816f121504462078794808f085c0238be2819b00bc33f40c38282023a03ec07100fa018a05ec0130701015631c81cf00a901f606180bd0a16033403e8612817b068c20480350852009c1008b5f027e055c0c2817f0aa215240a68211039a079203ec40f004e10344ab81a304b6060c2aa899506b210240ef8b0b03da085409f818512c6068c0c185550bd6153c2e085510a2e00d426380bd095e10e421a83990742138c1a385fd0bfe165c29d8337022201f2066c40f1a05030e149840f0346142c06180cd1206256462584c70a9e17042ea40cd997e030e149850b081e068c0ba839d018605f464b825b0b9202f42c889a30dde1bb4066417d834605ac39d417583461024013890b02fa1fb410b8ab102ee05d20bec16d02eb05ac3a9416f88122a9a0b6c177077d05ae00981d081570014055416988b60f320adc01b0c590556096877c816700ec05941338096219a043c087007d04b60ba820682330da4096410f825600fa025c04b007d040600e847081ef06344ce40e7801e218a053c401014d03861c88242819b0e74660830705462b9c198832b070e0b541b340c3873a133205ec5990ab1029e19280a680ff100425b4063807e023a026c4830312118201fc1fb009a003c00c80e1019a030c07380e1017a018c026803f00fe102c058879680ff1e2403f80c10aae2f9c07b8762807f039c1678465007e03ee2118626807f013403180bd01c2030c01f82d308161e84185879b024e0302061c0fb01ce038405e804d020210f4545835f17fe030c124410181ce0384026810100c22f5c08c410180c6039c21283b308d22a1c5e78b3d0922091c26140e782020384031804d1782039c0fb879e8203013405e80e117fd01fe03f876a81cf05bc5e78b3d02da056c20d40bd80a2018e00c804d01ce05a40708101017a01340aa81330342018c20587a10482043a099c16b0266102c3cc817d0f0d04ce099870682d7018c018816a82fb00c417c822b06860bac432416b88161e1c1b2879b04c60f620aac04d02020384031803102aa0f620b4c0e102020134124844d081604cc3d041638946117c240826109b9053e155858a8233102c25e879a821f03dc3b34101809a038432c879e817b02f4080801504a60132083c2eb13e1040605e80fb809a039e0708bc680f700dc19a81a900f629c2070c04d006e1052066cbc7009902f600c804d01c21dbc070804d017a039c0668cc881cf3324018870104ae1bfa066c03b0062116437c40bd81c2013407380cd01c201342268cc9006202f43808c6d134633f2066c0e1019a0132073ccc9007600c408c86f8819b033412c861d0e09) (ReplayFast.packedGroup 6 0x23340488307072e063404685c50b8e144c280862300de2c6c3bc810301da094455e8814811b063418b8305011a10da048c8cd062e162c2c985c10a02063458f84370892233a046c447119d01a6204841080cf089c0d6400d81a2023403380e50019019e1fb842100ce01b40af854680cf02a40688cff01a20234004c0a9001222c2006c00d012210840338069003607dc0ce845d09a2027a034c0910bce301a033c091106a06c2006c18f0bce0244069800d033a301c0ad81f7081612f4470400d8bce056c07e849505720d7c26880910bce230459887c10bc6038c00681ed015a01a4033866881fb0ae41af831715fa11442be839713062df4128865281a7003c04840bb896a012a048c009011b0fdc25a806d80960b3c51140098176232c00488630806179c45e801b01a606741b180250112063c18b8b1d05b618041bc857d0b0615fc28889830ace16dc0368185027e07b40ee84790422126c24b406d865201b40bf809100f2067c0468bb081a7134422e8421013f075410685cf140e06440c9824f013e09a427284be8177002441a88628013179c45e8009119610f4545818f06be18440f98495033900262f388bd094a00240c780bb062606240a382cd13f607cc28e819c8013179c45e8421094a034c0ce80ef07fe11741af84510c220e5c0f68b7d04a2002408e40d38bce22f40f983630c2102a6235852701a2034c1358a490096051407e80d304d6292402580a9062e063a07ec0d304d629240258a47033a02a40c785d103da108407e804b02b6218454981890a8a15042898591130601b4182898701220ca403c819f011a1dda07ec04b02b602a40c785d103da11ac135811b072e130c26080fd098a040c0e08133031229f409e41c186c61764559411b8096056c183858b0a7e2a4c025813314ae218207ec26b01fe03f402b8493023506fe16689ac837701543e341b787861cda0dac8ef11a506c620588e081e3067407880e680f7233403d88e6835f03440c741ad88ce00640c4881703d607b41288b7e834f097c40a41a586c62e2a0cec19d11d9068e17484fe833b102c46841998026019204bc18d002e31ec16d857d0a22260c5518a4b02fe2c6c04b8b5b053e17ea0cbc1a9119d061e0cb81871191065e19a832f11b101a60d982cd067a2ec416588bf034a01a4333418f9a1a23220c3c333119d05860b2803e82770094201857116aa058409d4183840a0f120bbc453038d05d60dc824b0c7101d60ba8075007e2ec203ac07502ed036e05980db0ec901d61fe8835030605940b382a115422b240cf82af036a072c20e82f500ea1e3c24e87828307060c0c3878302ee00fc41a878f02fa1e2c234801b0855061e0bb82a1007d060e2058177007e0b3c436817d0f2e1e6c1fe81650e060c6415083430f0d05f60bb8173884a05ca0bbcbb102eb014c0a1806282db00c40b64161880605820b9c469052e08ec01f416182c22d54528417188060592046c057011904462e4839d022105b6015877882d700dc27f4163873a2e1a0aac37107f212e40b1414f806e00cc3e1414b86d608c20a4c8b9081622c20a3c35f06c603ba0a2cc071179035624482e901a903be46882b911a503460a180c280cf094403340c380a6030a041c27301de0b74041801f01a104f62ab85450312194c2dd855281df081430f837101dd04760c48653023a153a079c01109f613fc27a85570b2614440794125804215a2062c18d0632000c27a8a550b82260c2c68437018a2c7a08ac403024a07f408a8267044629aa094c2cd08462bb2092c1f902e5045620182c916aa05c2084c1770b5218e207acbdd0be62b2a079c005163e0c642de819f166e2a8a074c005165901561d982c680a7014c28f805481c32c6c0c6831d02a9031e21180c681bf07b42da40cd859e18fa02ac0230c12103c206890700aa103420780cd12c9035e11f83c10289031e16784650249028e00d831703890226012856880d30cbc199892c80a70d24029840f1939014e09e8053011200942a5840f00d21dfc31c818500362972034c0250a9601a402a80c70036028a063c0250a9603d2044c089041a12b2044c40d00a6022400d8055004a152c4908781124615a41b180350b3e20aa044c05300aa00940118088814710343fd8c970ecd0226206840f0a960ff40448035005e1c0a044c54b014602240f6813f030a006c56540a384b62592044c1df0aca15844c185590c5213ea032c4f909ea096c4db4053804a014c0898065081a245402a8023127a006c063897880cb019402985cf030a08340128023081a02241ce80a311f6107c18b814e81470e7412d818101c2155a044c20d0b9e0614207802501460c5c07982ab0292153c0bf406580a610342e78185041a015401181b900ca006c4b88c7304b62b2c01e802f0e91019647a893b0e8a096c01780131595014e1fe812900a6103c484840f00a60194481808918e502e61ce845080a7019402a840f0172014c4bd80cd8036031a029c951004a0c5c066825b073a014c4c685dd0b1d033602a89668173019420780b900aa006c4ad80c784b6192412d8a97028e26ca05cc0b901130d8c02a801b057e0c5c06b839d18fa00d431b879501121fb205cc025017200e406687e30292052c4e4825104b204241c640b980360d8c52f84ff09f213ec05c831b0b46)))) (q (q (ReplayFast.packedGroup 6 0x10f41c58563185e06741b6815a808f00ac00e8015008e0c842018075081600ec03488c480eb0b3c2f181b4808f00ac00e80150232011c603825b0076006c565818d09c1011e01d8301017206d45d8867d087a2c841af804718621382023c813134a231200ec015003a011a034c01b004a0192023c0470036046445e404780d2096c02388631596063406388cc80d30c0446980b90cfa10f40be88bd102a006c0cb8372808f00640c484db1892096c40a843d11a5007600a802b059e00d401680590a861cc200ac02b002a03440c7801d10c601a440a8047006a00b41be8536808f01a440a80750e62008429b8bb1010a006c02388bc810b193c4668403001a03a203ac069102a004c27d8075036a172405288bc80eb004c27d8557001a2a2c1db88cd0c9e2c6c5d8825107fa015c079824d01fd01a6034802d002601d2034c731004201a41f28469154a06d42c8808480d3096403488bd01da02fa03ac4fb18920634466840308ca2a9401486451179007600c80d1031e00540158189119e31e45d880750e6200b4536801d09b6151465a407582560b7c40a82590c2e03c40f6836d003e047445e401d805a13fc2c1859314da159454b8a6111a60674234836d117a2b4424a88cc802b103c0158075002a15cc205819d031e00ec603800f08ca07cc109801d00c22f74215825b00e100560c78015015a02ce2058c070e6e036c0ba81b4815b102c00a81b680eb00ac01d845f06da063c3228c06802b00ac01d80ad002a11bc1b6845f081e01d400184f309ea13e4205857b0b0a1634462827915a20be406782d705b20d5c473842106060d7c2ca81b480eb0db400b8c04802b00ac05680150076004c27d80030af601d405940e980ca06d2059cc0705f2191a03ac0530812172413e81b4802b003c207819d007600540f9889b081626145c0825b03160184038c1b5001a239a015c07500e2173409d813f01f6006c09a80750056102c05985b90ff502ce03a813b026a00ac09f80fb003613ec0ec808701d210f463680b2827f01d409f8c11026a04ec015814109f6051c12d85c915960624031414780ea103c03a87c9081606ea0a0c0230b4d04fe09f811902e61f8209fc1d900ea0484043413580ea0a5c07d81d9010e102c09087fa81f701d420782c300eb1fa409d871101f61fac1b687d7002e01c43f18135052e01d421e8140826b10343e1815f02761c4407d87eb06da1f5c00b80710fc61ee401f8297026903ee3f4813f00e21f8c16781470f7200fc14b84650fda0fa407d87e6828f1fa409d871100e21f8c00981470fce06340a7815f82421fb20a7c29700ea00ac63b414782761c4400987e900e21f8c09087ed052e01d40068141805618cc3d4413b82761fa409d814100a62d343e3414182760764043840f0f8d04ee205813b00a62d343e1413b80e2102c3f187b9081a1f0c01f8297003204d631a87ec822710240b040b9831e0a5c0da4071822602e409d816508ca050409d80b9026a01c40a781470172050403885190b71053e2058070828f0b3c3fd8713144600c421587f48283006c09a413b87fa044a09ac0b9026a304c03841358542044a05cc0b90589044e038840f03b201c404382c28173103c038c11303b2050405c83fd00e104865648661154101c603881138f86014c0a187b880e307640a08071017302e400c818901621f5c1b686570fd501c6038876508ca05943888013022616042c881210fce2b440a34121824204ea089c2cf0aae159408987e710da0f8c3f641138dea2c7a038c7e9035204d40c2817f0aae01c43e18a5d0036044a038c071007e05943888a590036051e25b87d6826b04d409fc40d0f8504d6038803f15f605e438840b380a602ca098c45112a203ac4a9411b81a222f203ec0b118dd00d601a807d176104560688860807b00f4337803b009a1f02089c0230fad04260098752820f0e74083899081fb15f416b80ef85d213d2065c39f0196290417789f081970bc4065409f86c6027a076c3a30011038e18e88cc81b7036c20580e5062a0d0c39b40db8816008407180ed0a6e18e40dc818503da206c2da80da81db102c18b80ed08160424470819d06c600040d240ed837207b431c8185022a003445c85b51035038e18b80e281cb20d447340e3976200dc5098ce30b25036e15988b881af0c5c00d85810b2213ec172864681a7061c379402f805e05b201ac035029d02f626c873081731ed404387b8816712143d240ad881e063a015c02b01b5012e242804a8153044c0ad4091805a1012046c5450b8a04c409a843702ae07cc229841b033900ae0388037016600ac388408596860c4c04688cd010a0c5c45e4085847219d42eb818511960d7c042408d811a2344054825104ba0242054c08d11a2035c46580a90aae173c0c28180815316444d1898b017a22f2046c3a304be2f8c2f6859113460c1c1898315117a2de405e88ca800b232c046809f119213b4465808d013e232400285a111610016465808d07ee027c46482cd0bc6234c12d80f1037e001402d8ca11029027e05c8008811b0d7c1b188d101de13f44318189011a15044c1818101820944048c53d1161023600d835f06c6234427e88630a362a4a004c3170036234c04680090b1615ec16d835f01de0d8c0484009801220545de8091897a232a046c3170036) (ReplayFast.packedGroup 6 0x6d435980eb139d00760c4801907f6009c01182e1005a00c43e183c900ce06742b18c6e802b062401183fb02f606d400c810d17622ccc5f780270ad20ce2005c0070046238420588ca800f005400380290016034467f401581a2001c14080290816001c00a88e7003a2312014c0c9000e021c150840b000e002c00a891b003a23ea003c029002a032422c80070ae623cc0aa84b5121221c400a890500fa11f418e89010b8e02840b984c7121500a60148c6f08b2001a015c0530286023a014c01501a200a4068802b0692218a015c01501a223340c685730236013407181af02020d7c2928b21072e0ed446981a70b35008606888b8803b008400e840b006e2c7c0158b1a806f063418e801b0aae153c28985c1154601bc11a843716b61324575402b863a006c015829f0816103c0c6831d003a006c551806f037a09ec082852f0a6a156c282844503562d6c14d8095006e0c7a010c31d00360634010849f00de14440774021863a007400d8021046a17142c08bc905ad00860108286806f063401b85570a9e30642e0810b086d00de0c68b1f037a010404c84fb14e217145ad84368043063418e801b006e2a8c010831f086e068c2e34037863a006c015c51101f9008618e801b00420b5c0158037163500ae00d831d00420b5c01580379792155a015c4a90956006c18e802105ae0bdc0c68b1f0056102c1ba402b869613ac08f8a7100f201dc5ad85d30a0e05ac17383de8043070c18e801b0afa160c2c0898301ee2c7c58d829f01a22d6c2e5855b02d606aa00ec459000e008400a80c9010e00ac01d8cad0b8a0074045402b810e1f4418e83430055008601b8021000e03440da82d1007200fc01d80350f7e02e401e80d70aae2c6c1288a48807f00e401080d1036a11a400d8c3108560d7c590818e8073008400380d1036a11a400a88b70f8a00ec656813d10d2102c072403781a200840da80a300aa063a010c459004100a60aa819c804300a4003801504be00843e883231636021c2ab8581040600ae5a6870c8043097c068801b002a00ec31d8bef09b6067c0c2818d10ee008445b40298192097c06880291636153c2e08235098e020c0ce402981a20054270402187fa059c09b4011802202a200ac02100560054014846d001e062400c8a3c8057005406480d1044a00a401d82c48053034400a80c9002a11b401088630bea046c026814b035d008600a84030139005600a80210056014c6378007164a0d7c163839700fe22f42288028805700540108c6f000e12f41fb802b058e2c941c180cd072e0d7c0b484230262023a015c021002a01fc08d402987ee008400a80cd08463382010c01500fe12d422c800711e621c41fb80cd084601f448040158016034467f8465010e0054205817100fe1cfc17c8129122212241cb8ac900720d7200ac07f1865002e2078029002a002c007802b007e102c39b80210c7204942a581850036206c5d88037189100fe015800b001e00a416880150166063a015c02905f200c400b800709fe160c2ba82d880170054014840b000e07640c48b2500be0d7c057800b05d230da014c0150056003c014840f09b200fc0ce836d180d00fe01889fc805300a41b78576805700ac0144033831e2ec4069803714a900ae1fe84b68053301c00ac1d90051001e0ec8015000e00a625a8086803b063418e815d086e0bd40bb4007800e005401582cf003a11a401980290036011c01f806d052e222c44383ad0c8a14040168c630e4e186c4014047802a059c0198015004a037201cc48f05fd00a600e80150066001c01c802900560b3c436816503de24ac3a18927005a004c05a80c4807312dc43e4033800e00cc1fe83fb10f900ce00e8469000e005401583fd02e6101c4438645029a00b40cf8b3d0e4d00a60cd801d800e005401581d9003a00e4448804700660124498819500520fac2d780f502260422024c02b002a007401c8007112200cc02480c712c1012600d80030a1e063418e8c491596211c128805b076a182a019c033005a1e543a980210b5d011e003803907fa224201cc015000e011c015401d800e0054015801d0072011e12d8121158e1c9c016804e8073001c00a802b112211945a682a10ea624c40168644803b254c003888702420052003c015069a001c01c81f3008e094412c825b003a02044b380b101b2254a00ec10f02560b3c14b801d00c1011e01c81f303da0054003802b008e043c14b834d09b600b40248749016201aa024c01f0092170c4974049859e038408e894d0a3a2542023c03903da00540878007003200ac16784db005a011c2a1801f00b218d4498811d12a5011e31a8752807319a400a8039009213b4023800704b6020405889528093011c00a80070032076423286690c6a056404083eb12c21514096831d0b02254c16d83b51539011e33480150072043c14b812b04b206840304039802a043c1678019031219a430b8635145e09441088a2b108a259c00ec0ab07e9001e00a802b06da001c0ab815102a6067c1088051009207d40168750800f0054087836d003a07cc003801901f2015c422401d802a0db4015805100320624097854514da195c3a840158056005406180390245005600a802b003a011c034800f016e01d2034c03b060201a403188690172063412d84cb159501a60c480b7036a)) (q (ReplayFast.packedGroup 4 0x56c0fb400d800e063c45e809f1195002e005800308ce034400688bd0e62005c1a4886300ce02443e1400d8692002c0688013081600342d08183033a0d8c00080150e4221a418e8096802b00546188734802b119c25d85810279004e0018144801b001c06884670016000c4608733119616841a488df0266011409e400b803e152c00582b300c5002e00f854b0032019c23380350809000e1e18007004e012c001800d0046009c1fd817b036a002c14980150e6231bc00980650a9600ba00ac023004e0034001800b05260fec0bd81b5081600545d88b33017a06640104015804e152c001400b8a96018a001c023001a000c00581b50292029c073400b8006002c6378023001a0a4c431400b800600340058023002a1c84149872e802b008c00e400380160034011818f000606d4088872110c6004c1f78014803b004c01880148007002c00680230596023c05e85e30046063c01382cb02de0ce400188cf02f20fd45d840038026063c205803111ce19fc00184ff031a0c64128850f0b2600cc037830700ae040c02e4015820e063a006c1890032008c05e800d08ce019c00a840b0f8600b451e4015919e00c451e400d802a04ac0058023031e02f400e80610046063c0c4802705960f241fa819d176206cc19e80d3012601cc03d800d0136) (q (ReplayFast.packedGroup 3 0x16003800b18de232c00188bd001e218c002818f001a0c5c004819d04b6058a002c00f10c600940058c6f000622f4044881500220014466401184b2063406f80e0800b001c002400f801631bc00188bd001e063c008825104b609640da8117102900460038003117a002c6378189087607b400286530312233407180e1008604e2007c00711960adc004400b800e000c00580d1031e004c139853d0726094400788bd1196218c54a8008801f004c29e825104e60e4c13a800b01a2000c0c784670022005406b813d001d005608a87c1031226e2009c00301a205140038003001603440ce800d081623840ce80030692) (ReplayFast.packedGroup 2 0x380bb0056001c002840b11c200140018c070012000c000815b000a07dc0ce83f90816023c0c4800b09da05ec47381b5063a023406083431832049a005c40b0312063c06580d5087e01841ce807080130014205800b117100060018005180e006c0fb819d041a090c1af800108ad))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19946 : (runProg 6 (evenMask 217) (s19946,get4 s19946 0) p19946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h99 h110 h116 h119 h123
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u6 (R u1 Z200 1) 6) 21)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s19946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7401,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u74 Z1341 74),(R u113 Z2554 113),Z3886⟩,⟨⟨Z335,Z7524,Z335,Z335⟩,(R u32 Z1531 32),Z2993,Z4530⟩,⟨⟨(R Z670 u73 73),(R Z7697 u99 99),(R Z670 u73 73),(R Z670 u73 73)⟩,Z1871,Z3328,Z6741⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R Z7850 u119 119),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,(R Z2214 u59 59),Z3639,(R Z7124 u119 119)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7434,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1397,(R u113 Z2712 113),Z4138⟩,⟨⟨(R u74 Z496 74),Z7549,(R u74 Z496 74),(R u74 Z496 74)⟩,(R u32 Z1575 32),(R (R Z3077 u52 52) u59 59),Z4662⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7727 u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1956,Z3424,Z6793⟩,⟨(R u21 Z1159 21),Z2314,Z3704,(R Z7169 u119 119)⟩⟩,⟨⟨⟨Z148,(R Z7456 u99 99),Z148,Z148⟩,(R u96 Z1440 96),Z2784,Z4262⟩,⟨⟨Z530,Z7590,Z530,Z530⟩,(R u96 Z1645 96),Z3156,Z5435⟩,⟨⟨Z936,(R Z7759 u119 119),Z936,Z936⟩,(R u48 Z2035 48),Z3491,Z6836⟩,⟨(R u32 Z1212 32),(R u112 (R u110 Z2378 110) 112),Z3810,Z7322⟩⟩,⟨⟨⟨(R u6 Z263 6),Z7491,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1489,(R u113 Z2928 113),Z4366⟩,⟨⟨(R u74 Z593 74),(R Z7614 u119 119),(R u74 Z593 74),(R u74 Z593 74)⟩,Z1763,(R Z3234 u59 59),(R Z6517 u119 119)⟩,⟨⟨Z1016,(R Z7790 u99 99),Z1016,Z1016⟩,Z2138,Z3557,Z6882⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u48 (R Z2471 u46 46) 48),Z3860,Z7361⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7406,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u74 Z1350 74),(R u113 Z2558 113),Z4014⟩,⟨⟨(R Z347 u67 67),(R Z7532 u99 99),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u96 Z1546 96),Z2997,Z4550⟩,⟨⟨(R u110 (R u74 Z704 74) 110),(R Z7702 u99 99),(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3339,Z6764⟩,⟨(R u21 (R u6 Z1101 6) 21),(R u48 Z2247 48),Z3656,Z7136⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7439,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1403,Z2734,Z4162⟩,⟨⟨(R u74 Z502 74),(R Z7561 u119 119),(R u74 Z502 74),(R u74 Z502 74)⟩,(R u96 Z1600 96),Z3109,Z4702⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7734 u99 99),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1977,Z3445,Z6799⟩,⟨(R u21 Z1164 21),(R u110 Z2326 110),Z3733,(R Z7298 u99 99)⟩⟩,⟨⟨⟨Z184,(R Z7464 u119 119),Z184,Z184⟩,(R u96 Z1451 96),(R u51 Z2794 51),Z4306⟩,⟨⟨(R Z536 u9 9),(R Z7597 u99 99),(R Z536 u9 9),(R Z536 u9 9)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3176,Z5473⟩,⟨⟨(R u51 Z955 51),(R Z7765 u119 119),(R u51 Z955 51),(R u51 Z955 51)⟩,(R u48 Z2048 48),Z3500,(R Z6848 u99 99)⟩,⟨(R u96 Z1235 96),(R u112 (R u110 Z2388 110) 112),Z3823,Z7331⟩⟩,⟨⟨⟨(R u6 (R Z268 u5 5) 6),Z7496,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,Z1508,(R u113 Z2936 113),Z4426⟩,⟨⟨Z621,Z7624,Z621,Z621⟩,(R u51 Z1775 51),(R u48 (R u32 Z3274 32) 48),(R Z6571 u99 99)⟩,⟨⟨Z1021,Z7798,Z1021,Z1021⟩,(R u110 Z2167 110),Z3589,Z7069⟩,⟨(R Z1305 u73 73),(R u113 Z2510 113),Z3869,(R (R Z7366 u99 99) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z35,Z7412,Z35,Z35⟩,Z1360,(R (R (R u51 Z2600 51) u52 52) u59 59),Z4062⟩,⟨⟨Z353,(R Z7538 u99 99),Z353,Z353⟩,(R u96 Z1556 96),(R u123 Z3044 123),Z4578⟩,⟨⟨Z747,(R Z7708 u119 119),Z747,Z747⟩,Z1923,Z3375,(R Z6770 u99 99)⟩,⟨Z1134,(R u48 Z2259 48),Z3668,(R (R Z7141 u99 99) u119 119)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7444 u99 99),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1413,Z2754,Z4178⟩,⟨⟨(R u74 (R Z507 u73 73) 74),(R Z7579 u99 99),(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,(R u96 Z1604 96),(R Z3128 u57 57),Z4800⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z7740 u99 99),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,Z1992,Z3452,(R Z6809 u99 99)⟩,⟨(R (R Z1196 u85 85) u119 119),(R u110 Z2331 110),Z3758,Z7304⟩⟩,⟨⟨⟨(R Z190 u67 67),Z7471,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1466,Z2807,Z4330⟩,⟨⟨Z548,(R Z7602 u99 99),Z548,Z548⟩,Z1712,Z3189,(R Z6259 u99 99)⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z7773 u99 99),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3519,(R Z6853 u99 99)⟩,⟨(R u96 Z1242 96),(R u48 Z2402 48),Z3830,Z7348⟩⟩,⟨⟨⟨Z300,(R Z7513 u99 99),Z300,Z300⟩,(R Z1517 u85 85),Z2958,Z4450⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z7631,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,(R u51 Z1785 51),Z3317,(R Z6597 u99 99)⟩,⟨⟨Z1027,(R Z7814 u119 119),Z1027,Z1027⟩,(R u74 Z2172 74),Z3616,(R Z7086 u99 99)⟩,⟨Z1312,(R u113 Z2518 113),Z3874,Z7374⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z7416,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1388,(R u116 (R Z2675 u115 115) 116),Z4122⟩,⟨⟨Z378,Z7543,Z378,Z378⟩,(R u96 Z1560 96),(R u123 (R Z3051 u115 115) 123),Z4602⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7717,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R u6 Z1934 6),Z3385,(R Z6784 u99 99)⟩,⟨(R (R Z1144 u70 70) u85 85),Z2307,Z3697,(R Z7154 u119 119)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z7449 u119 119),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1424 32),(R (R Z2759 u50 50) u53 53),Z4212⟩,⟨⟨Z512,(R Z7584 u119 119),Z512,Z512⟩,(R u96 Z1608 96),Z3139,Z5239⟩,⟨⟨Z931,Z7745,Z931,Z931⟩,Z2002,Z3458,Z6829⟩,⟨(R u32 Z1203 32),Z2341,Z3762,(R Z7311 u99 99)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7482,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u21 Z1483 21),(R (R (R Z2890 u104 104) u119 119) u128 128),Z4350⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z7608 u119 119),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R (R Z1736 u33 33) u50 50),(R u110 Z3194 110),(R Z6315 u99 99)⟩,⟨⟨Z990,(R Z7779 u99 99),Z990,Z990⟩,(R Z2133 u73 73),Z3525,Z6868⟩,⟨Z1254,(R u48 Z2406 48),Z3848,Z7354⟩⟩,⟨⟨⟨Z310,(R Z7518 u119 119),Z310,Z310⟩,(R u32 Z1521 32),(R (R Z2970 u50 50) u57 57),Z4506⟩,⟨⟨(R Z665 u73 73),Z7692,(R Z665 u73 73),(R Z665 u73 73)⟩,Z1822,Z3323,Z6732⟩,⟨⟨Z1036,(R Z7829 u119 119),Z1036,Z1036⟩,Z2189,Z3620,(R Z7098 u99 99)⟩,⟨Z1335,(R u116 (R u113 Z2550 113) 116),Z3879,(R Z7392 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R Z7402 u99 99),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,Z1342,(R u113 Z2555 113),Z3978⟩,⟨⟨Z336,Z7526,Z336,Z336⟩,(R u32 Z1532 32),Z2994,Z4534⟩,⟨⟨Z671,(R Z7698 u99 99),Z671,Z671⟩,Z1873,Z3333,(R Z6744 u119 119)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R u123 Z2231 123),Z3641,(R Z7128 u99 99)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7435 u99 99),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u123 Z1399 123),(R u113 Z2713 113),Z4146⟩,⟨⟨(R u74 Z497 74),Z7551,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u32 Z1577 32),(R u123 (R u116 Z3080 116) 123),Z4666⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7729 u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u110 Z1958 110),Z3427,Z6795⟩,⟨(R u21 Z1160 21),Z2315,Z3706,Z7171⟩⟩,⟨⟨⟨Z160,(R (R Z7457 u99 99) u119 119),Z160,Z160⟩,(R u96 Z1444 96),Z2785,Z4270⟩,⟨⟨Z531,Z7592,Z531,Z531⟩,(R u96 Z1648 96),Z3157,Z5436⟩,⟨⟨(R u51 Z943 51),Z7760,(R u51 Z943 51),(R u51 Z943 51)⟩,(R u48 Z2038 48),Z3493,(R Z6839 u99 99)⟩,⟨(R u32 Z1221 32),(R u112 (R u110 Z2385 110) 112),Z3813,(R Z7323 u99 99)⟩⟩,⟨⟨⟨(R u6 Z265 6),(R Z7492 u99 99),(R u6 Z265 6),(R u6 Z265 6)⟩,Z1499,(R u123 (R u113 Z2930 113) 123),Z4370⟩,⟨⟨(R u74 Z605 74),Z7615,(R u74 Z605 74),(R u74 Z605 74)⟩,(R u51 Z1771 51),(R Z3236 u59 59),(R Z6519 u119 119)⟩,⟨⟨Z1017,(R (R Z7791 u99 99) u119 119),Z1017,Z1017⟩,Z2144,Z3559,Z7058⟩,⟨Z1281,(R u113 Z2507 113),Z3861,(R Z7362 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7407 u119 119),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u74 Z1352 74),(R u51 (R u49 Z2587 49) 51),Z4030⟩,⟨⟨(R Z348 u67 67),(R Z7534 u99 99),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1547 96),Z2998,Z4554⟩,⟨⟨(R u110 (R u74 Z716 74) 110),(R Z7704 u99 99),(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,Z1918,Z3351,Z6766⟩,⟨(R u21 Z1102 21),(R u48 Z2253 48),Z3661,(R Z7137 u99 99)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7440 u119 119),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u123 Z1404 123),Z2748,Z4166⟩,⟨⟨(R u74 Z503 74),(R Z7563 u119 119),(R u74 Z503 74),(R u74 Z503 74)⟩,(R u96 Z1601 96),Z3115,Z4714⟩,⟨⟨Z883,(R Z7736 u99 99),Z883,Z883⟩,Z1981,Z3446,(R Z6802 u119 119)⟩,⟨Z1173,(R u110 Z2328 110),Z3735,Z7300⟩⟩,⟨⟨⟨Z185,Z7465,Z185,Z185⟩,(R u96 Z1452 96),Z2797,Z4314⟩,⟨⟨(R Z538 u9 9),(R Z7598 u99 99),(R Z538 u9 9),(R Z538 u9 9)⟩,(R u113 (R u65 Z1695 65) 113),(R Z3181 u46 46),Z5631⟩,⟨⟨(R u51 Z956 51),(R Z7769 u99 99),(R u51 Z956 51),(R u51 Z956 51)⟩,(R u48 Z2050 48),Z3505,(R Z6849 u99 99)⟩,⟨(R u96 Z1236 96),(R u112 (R u110 Z2389 110) 112),Z3826,Z7343⟩⟩,⟨⟨⟨(R u6 (R Z269 u5 5) 6),(R Z7497 u119 119),(R u6 (R Z269 u5 5) 6),(R u6 (R Z269 u5 5) 6)⟩,Z1511,(R u113 Z2937 113),Z4430⟩,⟨⟨Z622,Z7626,Z622,Z622⟩,(R u51 Z1782 51),(R u48 (R u32 Z3280 32) 48),(R (R Z6585 u99 99) u119 119)⟩,⟨⟨(R u116 Z1022 116),Z7802,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u110 (R u74 Z2169 74) 110),Z3613,Z7072⟩,⟨(R Z1306 u73 73),(R u113 Z2515 113),Z3870,(R Z7367 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z7413,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1363,(R u116 Z2672 116),Z4082⟩,⟨⟨(R u6 Z354 6),Z7539,(R u6 Z354 6),(R u6 Z354 6)⟩,(R u96 Z1557 96),(R u123 (R Z3046 u115 115) 123),Z4590⟩,⟨⟨Z748,Z7709,Z748,Z748⟩,Z1924,Z3378,(R Z6775 u119 119)⟩,⟨Z1139,(R u48 Z2260 48),Z3670,(R Z7142 u99 99)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7445,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1414 32),(R (R Z2755 u50 50) u53 53),Z4182⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z7580,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u96 Z1605 96),(R (R Z3130 u53 53) u57 57),Z4818⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z7741,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,Z1993,Z3454,Z6811⟩,⟨(R (R Z1197 u85 85) u119 119),Z2338,Z3759,Z7306⟩⟩,⟨⟨⟨(R Z191 u67 67),Z7473,(R Z191 u67 67),(R Z191 u67 67)⟩,(R u21 Z1477 21),Z2840,Z4334⟩,⟨⟨Z557,(R Z7604 u99 99),Z557,Z557⟩,Z1723,(R u110 Z3190 110),Z6261⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z7775 u99 99),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3521,(R Z6855 u99 99)⟩,⟨(R u96 Z1244 96),(R u48 Z2403 48),Z3831,(R Z7349 u119 119)⟩⟩,⟨⟨⟨Z306,Z7514,Z306,Z306⟩,(R Z1518 u85 85),Z2959,Z4458⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z7688 u99 99),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R Z1787 u33 33),Z3319,(R Z6599 u99 99)⟩,⟨⟨Z1029,(R Z7823 u119 119),Z1029,Z1029⟩,(R u110 (R u74 Z2180 74) 110),Z3617,Z7090⟩,⟨Z1316,(R u113 Z2519 113),Z3875,Z7382⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z7419 u119 119),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u123 Z1390 123),(R u116 (R Z2676 u115 115) 116),Z4126⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),Z7545,(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,(R u96 Z1561 96),Z3052,Z4606⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z7723 u119 119),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R u6 Z1937 6),Z3388,Z6786⟩,⟨(R (R Z1145 u70 70) u85 85),Z2309,Z3699,(R Z7163 u119 119)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z7452,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1425 32),Z2776,Z4218⟩,⟨⟨Z521,Z7585,Z521,Z521⟩,(R u32 Z1642 32),Z3147,Z5432⟩,⟨⟨Z932,Z7747,Z932,Z932⟩,(R (R (R (R Z2024 u99 99) u104 104) u111 111) u119 119),Z3465,(R Z6830 u99 99)⟩,⟨(R u32 Z1206 32),(R u112 (R u110 Z2375 110) 112),Z3763,Z7313⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7483 u119 119),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u21 Z1484 21),(R u123 (R u113 Z2921 113) 123),Z4354⟩,⟨⟨Z565,Z7609,Z565,Z565⟩,(R (R Z1737 u33 33) u50 50),(R u110 Z3201 110),(R Z6415 u99 99)⟩,⟨⟨Z991,(R Z7781 u99 99),Z991,Z991⟩,(R Z2134 u73 73),Z3536,(R Z6874 u119 119)⟩,⟨Z1255,(R u48 Z2408 48),Z3849,Z7355⟩⟩,⟨⟨⟨(R Z323 u5 5),Z7521,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u32 Z1522 32),(R (R Z2971 u50 50) u57 57),Z4518⟩,⟨⟨(R Z666 u73 73),(R Z7693 u119 119),(R Z666 u73 73),(R Z666 u73 73)⟩,(R Z1843 u52 52),Z3325,Z6738⟩,⟨⟨(R u21 Z1044 21),Z7831,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2193,Z3632,Z7099⟩,⟨(R u74 Z1336 74),(R u116 (R u113 Z2551 113) 116),Z3881,(R Z7394 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7403,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u74 Z1343 74),(R u113 Z2556 113),Z3990⟩,⟨⟨Z340,(R Z7527 u119 119),Z340,Z340⟩,(R u32 Z1533 32),Z2995,Z4542⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R Z7700 u99 99),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3335,Z6745⟩,⟨Z1095,(R (R (R Z2237 u99 99) u108 108) u111 111),Z3644,Z7132⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z7436,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u123 Z1401 123),(R u113 Z2724 113),Z4150⟩,⟨⟨(R u74 Z500 74),(R Z7557 u119 119),(R u74 Z500 74),(R u74 Z500 74)⟩,(R u32 Z1581 32),Z3105,Z4686⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7731,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u110 Z1967 110),Z3433,Z6796⟩,⟨(R u21 Z1161 21),(R Z2318 u46 46),Z3708,Z7294⟩⟩,⟨⟨⟨Z164,(R Z7458 u99 99),Z164,Z164⟩,(R u96 Z1445 96),Z2786,Z4278⟩,⟨⟨Z532,(R Z7593 u119 119),Z532,Z532⟩,(R u96 Z1649 96),Z3158,Z5438⟩,⟨⟨(R u51 Z946 51),Z7762,(R u51 Z946 51),(R u51 Z946 51)⟩,(R u48 Z2041 48),Z3495,Z6840⟩,⟨(R u96 Z1229 96),(R u112 (R u110 Z2386 110) 112),Z3816,Z7327⟩⟩,⟨⟨⟨(R u6 Z266 6),Z7493,(R u6 Z266 6),(R u6 Z266 6)⟩,Z1502,(R u123 (R u113 Z2933 113) 123),Z4378⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z7617,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1772,(R u123 Z3250 123),Z6529⟩,⟨⟨Z1018,(R (R Z7793 u99 99) u119 119),Z1018,Z1018⟩,Z2150,Z3560,(R Z7059 u99 99)⟩,⟨(R Z1301 u73 73),(R u113 Z2508 113),Z3866,(R Z7363 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7408,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u74 Z1353 74),(R u51 (R u49 Z2588 49) 51),Z4038⟩,⟨⟨(R Z349 u67 67),(R (R Z7535 u99 99) u119 119),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1548 96),(R u123 Z3031 123),Z4556⟩,⟨⟨Z724,Z7705,Z724,Z724⟩,Z1919,Z3352,Z6768⟩,⟨(R u21 (R u6 Z1105 6) 21),(R u48 Z2254 48),Z3665,(R Z7138 u99 99)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z7441,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u123 Z1406 123),Z2749,Z4170⟩,⟨⟨(R u74 Z504 74),Z7565,(R u74 Z504 74),(R u74 Z504 74)⟩,(R u96 Z1602 96),Z3121,Z4722⟩,⟨⟨Z894,(R (R Z7737 u99 99) u119 119),Z894,Z894⟩,Z1989,Z3447,Z6803⟩,⟨Z1180,(R u110 Z2329 110),Z3756,Z7302⟩⟩,⟨⟨⟨(R Z188 u67 67),Z7469,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u96 Z1456 96),(R u51 Z2805 51),Z4318⟩,⟨⟨Z544,(R Z7600 u99 99),Z544,Z544⟩,(R u113 (R u65 Z1704 65) 113),(R Z3182 u46 46),(R Z5993 u99 99)⟩,⟨⟨(R Z957 u17 17),(R Z7771 u99 99),(R Z957 u17 17),(R Z957 u17 17)⟩,Z2083,Z3510,(R Z6851 u99 99)⟩,⟨(R u96 Z1238 96),(R u112 (R u110 Z2390 110) 112),Z3827,(R Z7344 u99 99)⟩⟩,⟨⟨⟨(R u6 (R Z270 u5 5) 6),Z7500,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,(R Z1513 u85 85),(R u113 Z2939 113),Z4434⟩,⟨⟨Z628,(R Z7627 u119 119),Z628,Z628⟩,Z1783,(R u48 (R u32 Z3283 32) 48),(R Z6589 u99 99)⟩,⟨⟨(R u116 Z1024 116),Z7809,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z2170,Z3614,(R Z7073 u99 99)⟩,⟨Z1307,(R u113 Z2516 113),Z3871,(R Z7369 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7414 u99 99),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1371,(R u116 Z2673 116),Z4086⟩,⟨⟨(R u6 Z357 6),Z7541,(R u6 Z357 6),(R u6 Z357 6)⟩,(R u96 Z1558 96),(R u123 (R Z3047 u115 115) 123),Z4594⟩,⟨⟨Z761,(R Z7714 u119 119),Z761,Z761⟩,Z1930,Z3380,Z6778⟩,⟨(R (R Z1142 u70 70) u85 85),(R u48 Z2261 48),Z3680,(R Z7144 u99 99)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7446,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1418 32),(R (R Z2756 u50 50) u53 53),Z4194⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z7581,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,(R u96 Z1606 96),(R (R Z3131 u53 53) u57 57),Z5089⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z7743,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,Z1996,Z3455,Z6813⟩,⟨(R (R Z1198 u85 85) u119 119),Z2339,Z3760,Z7307⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z7479 u119 119),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u21 Z1480 21),(R Z2865 u52 52),Z4338⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z7605,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1730,Z3191,Z6307⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z7777 u99 99),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3522,Z6858⟩,⟨(R u96 Z1245 96),(R u48 Z2404 48),Z3842,Z7352⟩⟩,⟨⟨⟨Z307,Z7515,Z307,Z307⟩,Z1519,Z2965,Z4462⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7689,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z1818,Z3321,(R Z6689 u119 119)⟩,⟨⟨(R u116 Z1030 116),Z7824,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u110 (R u74 Z2181 74) 110),Z3618,(R Z7091 u119 119)⟩,⟨Z1322,(R (R u113 Z2521 113) u115 115),Z3876,(R Z7388 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z7420,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1394,(R u116 (R Z2677 u115 115) 116),Z4130⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),Z7547,(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,(R u32 Z1573 32),(R (R Z3073 u52 52) u59 59),Z4610⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7724,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u6 Z1943 6),Z3395,(R Z6789 u119 119)⟩,⟨(R (R Z1146 u70 70) u85 85),Z2312,Z3701,Z7164⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7453 u99 99),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1426 32),Z2781,Z4234⟩,⟨⟨Z522,(R Z7588 u99 99),Z522,Z522⟩,(R u96 Z1643 96),Z3152,Z5433⟩,⟨⟨Z933,(R Z7750 u119 119),Z933,Z933⟩,(R (R (R Z2029 u99 99) u111 111) u119 119),Z3467,Z6832⟩,⟨(R u32 Z1209 32),(R u112 (R u110 Z2376 110) 112),Z3764,(R Z7316 u119 119)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z7485 u119 119),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1485,(R u113 Z2924 113),Z4358⟩,⟨⟨(R Z588 u10 10),Z7611,(R Z588 u10 10),(R Z588 u10 10)⟩,Z1761,(R Z3206 u128 128),(R Z6497 u99 99)⟩,⟨⟨Z992,(R (R Z7787 u99 99) u119 119),Z992,Z992⟩,(R Z2135 u73 73),Z3553,Z6875⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u48 Z2411 48),Z3854,Z7357⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z7522 u99 99),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u32 Z1523 32),Z2985,Z4524⟩,⟨⟨(R Z667 u73 73),Z7694,(R Z667 u73 73),(R Z667 u73 73)⟩,(R u116 Z1860 116),Z3326,(R Z6739 u99 99)⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R Z7845 u119 119),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,Z2202,Z3635,(R Z7103 u119 119)⟩,⟨Z1338,(R u116 (R u113 Z2552 113) 116),Z3884,Z7398⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z7404,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u74 Z1347 74),(R u113 Z2557 113),Z4010⟩,⟨⟨Z346,(R Z7531 u99 99),Z346,Z346⟩,(R u32 Z1535 32),Z2996,Z4546⟩,⟨⟨(R u74 Z703 74),(R (R Z7701 u99 99) u119 119),(R u74 Z703 74),(R u74 Z703 74)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3337,Z6747⟩,⟨(R u21 Z1099 21),(R u48 Z2243 48),Z3651,(R Z7133 u119 119)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z7437,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u123 Z1402 123),(R (R Z2731 u85 85) u119 119),Z4154⟩,⟨⟨(R u74 Z501 74),Z7558,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u96 Z1599 96),Z3108,Z4698⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7733 u99 99),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z1973 u70 70) u104 104),Z3434,(R Z6797 u99 99)⟩,⟨(R u21 Z1163 21),(R Z2319 u46 46),Z3716,Z7296⟩⟩,⟨⟨⟨Z165,(R Z7460 u99 99),Z165,Z165⟩,(R u96 Z1450 96),(R u51 Z2793 51),Z4294⟩,⟨⟨(R Z533 u9 9),Z7594,(R Z533 u9 9),(R Z533 u9 9)⟩,(R u96 Z1652 96),Z3163,Z5442⟩,⟨⟨(R u51 Z954 51),(R Z7763 u119 119),(R u51 Z954 51),(R u51 Z954 51)⟩,(R u48 Z2044 48),Z3496,(R Z6844 u119 119)⟩,⟨(R u96 Z1232 96),(R u112 (R u110 Z2387 110) 112),Z3817,(R Z7328 u119 119)⟩⟩,⟨⟨⟨(R u6 Z267 6),Z7494,(R u6 Z267 6),(R u6 Z267 6)⟩,Z1505,(R u123 (R u113 Z2934 113) 123),Z4392⟩,⟨⟨Z618,(R Z7623 u119 119),Z618,Z618⟩,(R u51 Z1773 51),(R (R (R Z3261 u111 111) u119 119) u128 128),(R Z6569 u99 99)⟩,⟨⟨(R u116 Z1019 116),(R Z7795 u99 99),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R (R Z2162 u10 10) u46 46),Z3561,(R Z7064 u119 119)⟩,⟨(R Z1304 u73 73),(R u113 Z2509 113),Z3868,(R Z7365 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z7410,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,Z1355,(R u51 (R u49 Z2591 49) 51),Z4042⟩,⟨⟨(R Z352 u67 67),(R Z7536 u99 99),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1549 96),(R u123 Z3035 123),Z4562⟩,⟨⟨Z735,Z7707,Z735,Z735⟩,Z1922,Z3372,Z6769⟩,⟨(R u6 Z1114 6),(R u48 Z2255 48),Z3666,(R Z7140 u99 99)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7443,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1407,Z2750,Z4174⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z7578,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,(R u96 Z1603 96),(R (R Z3127 u53 53) u57 57),Z4730⟩,⟨⟨(R Z904 u17 17),(R Z7738 u99 99),(R Z904 u17 17),(R Z904 u17 17)⟩,Z1990,Z3451,Z6807⟩,⟨Z1191,(R u110 Z2330 110),Z3757,(R Z7303 u119 119)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z7470 u119 119),(R Z189 u67 67),(R Z189 u67 67)⟩,(R u96 Z1457 96),(R u51 Z2806 51),Z4326⟩,⟨⟨Z545,(R (R Z7601 u99 99) u119 119),Z545,Z545⟩,(R u113 (R u65 Z1705 65) 113),(R Z3184 u46 46),(R Z5995 u99 99)⟩,⟨⟨(R Z984 u115 115),(R (R Z7772 u99 99) u119 119),(R Z984 u115 115),(R Z984 u115 115)⟩,Z2084,Z3517,(R (R Z6852 u99 99) u119 119)⟩,⟨(R u96 Z1241 96),(R u110 Z2399 110),Z3829,Z7345⟩⟩,⟨⟨⟨(R u6 (R Z272 u5 5) 6),Z7512,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,(R Z1514 u85 85),Z2946,Z4442⟩,⟨⟨Z634,(R Z7629 u119 119),Z634,Z634⟩,(R u51 Z1784 51),(R u48 (R u32 Z3284 32) 48),(R Z6591 u99 99)⟩,⟨⟨(R u116 Z1025 116),(R Z7812 u119 119),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u74 Z2171 74),Z3615,(R Z7078 u119 119)⟩,⟨Z1309,(R u113 Z2517 113),Z3872,(R Z7373 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7415,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1374,(R u116 Z2674 116),Z4110⟩,⟨⟨(R u6 Z365 6),(R Z7542 u119 119),(R u6 Z365 6),(R u6 Z365 6)⟩,(R u96 Z1559 96),(R u123 (R Z3049 u115 115) 123),Z4598⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z7715,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R u6 Z1931 6),Z3384,Z6783⟩,⟨(R Z1143 u85 85),Z2295,Z3684,(R Z7148 u119 119)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7448,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1420 32),(R (R Z2757 u50 50) u53 53),Z4210⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z7583,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,(R u96 Z1607 96),Z3133,Z5209⟩,⟨⟨Z923,(R Z7744 u119 119),Z923,Z923⟩,Z1998,Z3456,(R Z6814 u119 119)⟩,⟨(R (R Z1200 u85 85) u119 119),Z2340,Z3761,Z7309⟩⟩,⟨⟨⟨(R u65 Z231 65),Z7480,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u21 Z1481 21),(R Z2866 u52 52),Z4342⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z7607,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R (R Z1735 u33 33) u50 50),Z3193,(R Z6313 u99 99)⟩,⟨⟨Z989,(R (R Z7778 u99 99) u119 119),Z989,Z989⟩,(R Z2131 u73 73),Z3524,(R Z6859 u119 119)⟩,⟨(R u96 Z1247 96),(R u48 Z2405 48),Z3847,(R Z7353 u99 99)⟩⟩,⟨⟨⟨Z308,Z7517,Z308,Z308⟩,(R u32 Z1520 32),(R (R Z2967 u50 50) u57 57),Z4494⟩,⟨⟨Z659,Z7690,Z659,Z659⟩,Z1820,Z3322,(R Z6691 u119 119)⟩,⟨⟨(R u116 Z1031 116),(R Z7827 u119 119),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u74 Z2182 74),Z3619,Z7097⟩,⟨Z1325,(R u116 (R u113 Z2549 113) 116),Z3878,Z7389⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z7422,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u123 Z1395 123),(R u116 (R Z2678 u115 115) 116),Z4134⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),(R Z7548 u119 119),(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,(R u32 Z1574 32),(R Z3075 u59 59),Z4614⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7726,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u110 Z1955 110),Z3397,Z6792⟩,⟨Z1148,Z2313,Z3703,(R Z7167 u119 119)⟩⟩,⟨⟨⟨Z141,(R Z7454 u99 99),Z141,Z141⟩,(R u32 Z1432 32),Z2782,Z4254⟩,⟨⟨Z529,Z7589,Z529,Z529⟩,(R u96 Z1644 96),Z3153,Z5434⟩,⟨⟨Z934,Z7753,Z934,Z934⟩,(R u48 Z2032 48),Z3488,(R Z6835 u119 119)⟩,⟨(R u32 Z1210 32),(R u112 (R u110 Z2377 110) 112),Z3787,Z7321⟩⟩,⟨⟨⟨(R u6 Z262 6),Z7487,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u21 Z1486 21),(R u113 Z2927 113),Z4362⟩,⟨⟨(R Z591 u10 10),Z7613,(R Z591 u10 10),(R Z591 u10 10)⟩,Z1762,Z3211,(R Z6499 u99 99)⟩,⟨⟨(R Z1014 u52 52),(R Z7788 u99 99),(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z2136,Z3555,(R Z6878 u119 119)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z2427,Z3859,(R Z7358 u119 119)⟩⟩,⟨⟨⟨Z329,Z7523,Z329,Z329⟩,(R u32 Z1530 32),Z2991,Z4526⟩,⟨⟨(R Z669 u73 73),Z7696,(R Z669 u73 73),(R Z669 u73 73)⟩,(R (R (R Z1866 u99 99) u104 104) u108 108),Z3327,Z6740⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z7847,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,Z2204,Z3637,(R Z7119 u99 99)⟩,⟨(R u74 Z1339 74),(R u113 Z2553 113),Z3885,Z7400⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19946 ok19946)
