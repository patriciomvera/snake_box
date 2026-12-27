import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s19012 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043618180232095678508) (lf 57349) (lf 57349)) (node (lf 11879686289) (lf 747674509460684812) (lf 11879686289) (lf 11879686289)) (lf 6376087639) (lf 3506557)) (node (node (lf 1171471) (lf 9372026965513663807564) (lf 1171471) (lf 1171471)) (node (lf 12685107381) (lf 909809593604456470) (lf 12685107381) (lf 12685107381)) (lf 138554573168812) (lf 9150341748868272947224)) (node (node (lf 10330573028833030774792) (lf 88520753365014) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1646665) (lf 1062940779444273190) (lf 1646665) (lf 1646665)) (lf 3252619) (lf 8043492070646436053020)) (node (node (lf 1315079681447600132) (lf 10805526646) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 1531274456747122756) (lf 3408193) (lf 6863008537417445982238))) (node (node (node (lf 11074117765) (lf 9150485876150976970798) (lf 11074117765) (lf 11074117765)) (node (lf 34638307680295) (lf 7453178238191565750286) (lf 34638307680295) (lf 34638307680295)) (lf 17114587295) (lf 7526983229984559317008)) (node (node (lf 82209907429036952849072136) (lf 725162012505718792) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819325103) (lf 909811792090644506) (lf 12819325103) (lf 12819325103)) (lf 2072757) (lf 8043564126041450856472)) (node (node (lf 120407060603027) (lf 909817295487451172) (lf 120407060603027) (lf 120407060603027)) (node (lf 13826097355) (lf 909834885056249924) (lf 13826097355) (lf 13826097355)) (lf 3162383) (lf 6863008536317934354460)) (node (node (lf 97318121824421) (lf 6051207670890045292552) (lf 97318121824421) (lf 97318121824421)) (lf 5973286937) (lf 3342667) (lf 9150485867354883948574))) (node (node (node (lf 40133315338245) (lf 9150485880549023481910) (lf 40133315338245) (lf 40133315338245)) (node (lf 3825655861) (lf 7453367389375915655182) (lf 3825655861) (lf 3825655861)) (lf 2105565) (lf 7526974227183351070744)) (node (node (lf 14295670931) (lf 1157515273583230988) (lf 14295670931) (lf 14295670931)) (node (lf 1564861) (lf 747687703600218148) (lf 1564861) (lf 1564861)) (lf 2040025) (lf 9371765728147973521432)) (node (node (lf 12684861595) (lf 91270270631974) (lf 12684861595) (lf 12684861595)) (lf 8707854109071898132676) (lf 3522841) (lf 9371846795140289593372)) (node (node (lf 1417261) (lf 7231871349203642138632) (lf 1417261) (lf 1417261)) (lf 50033349713947) (lf 3318163) (lf 7379481348182792060968))) (node (node (node (lf 42333143965709) (lf 8043699252721969889338) (lf 42333143965709) (lf 42333143965709)) (node (lf 1531963) (lf 738672810179985430) (lf 1531963) (lf 1531963)) (lf 16644636840) (lf 8855148807692109463576)) (node (node (lf 17044108140551) (lf 882794047180668942) (lf 17044108140551) (lf 17044108140551)) (node (lf 1459212463857270853) (lf 90168141725732) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 14093889002893308837950) (lf 8043708241229526974488)) (node (node (lf 8191210140627843104918) (lf 107762945048644) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5436416017) (lf 3375405) (lf 7379454321087469649950)) (node (node (lf 11142112670088899641358) (lf 7231799293808627335180) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 6241820749) (lf 3539313) (lf 7379535391378320605224)))) (node (node (node (node (lf 1089541) (lf 9371864818334892130348) (lf 1089541) (lf 1089541)) (node (lf 168228903354419) (lf 909804095509250060) (lf 168228903354419) (lf 168228903354419)) (lf 8523604055) (lf 3441023)) (node (node (lf 43433863667727) (lf 9372026971011221946454) (lf 43433863667727) (lf 43433863667727)) (node (lf 12684992669) (lf 738675004639838234) (lf 12684992669) (lf 12684992669)) (lf 16174932143) (lf 7379472332187444281368)) (node (node (lf 32437673631771) (lf 1157515274522755098) (lf 32437673631771) (lf 32437673631771)) (node (lf 1712329) (lf 1062957271447273522) (lf 1712329) (lf 1712329)) (lf 3318163) (lf 9371657643955939688476)) (node (node (lf 98967322140804) (lf 5682227753418909384712) (lf 98967322140804) (lf 98967322140804)) (lf 1761367) (lf 3522881) (lf 7527109338470707314718))) (node (node (node (lf 13221798021) (lf 8043618184630142189620) (lf 13221798021) (lf 13221798021)) (node (lf 65424633258007) (lf 738668407570071566) (lf 65424633258007) (lf 65424633258007)) (lf 761937) (lf 8043600150440423374864)) (node (node (lf 7674566190327676371080) (lf 882794046778015752) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819292319) (lf 882790194863439898) (lf 12819292319) (lf 12819292319)) (lf 16980287669) (lf 6715425574329711493144)) (node (node (lf 981871590655615122) (lf 90170759004196) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 59928551710789) (lf 111058593923146) (lf 59928551710789) (lf 59928551710789)) (lf 3440913) (lf 9371765730346996776988)) (node (node (lf 11879653543) (lf 675614718815289352) (lf 11879653543) (lf 11879653543)) (lf 16711885015) (lf 3490125) (lf 8043708244528061857822))) (node (node (node (lf 110512261111941) (lf 9371864823832450269238) (lf 110512261111941) (lf 110512261111941)) (node (lf 8120639541) (lf 78073245089806) (lf 8120639541) (lf 8120639541)) (lf 1777825) (lf 6198817661073102192664)) (node (node (lf 14295441541) (lf 882794047046451212) (lf 14295441541) (lf 14295441541)) (node (lf 2105535) (lf 909817289648783396) (lf 2105535) (lf 2105535)) (lf 69827243499579) (lf 8043618169236979400728)) (node (node (lf 14832345229) (lf 141300800766002) (lf 14832345229) (lf 14832345229)) (lf 8707854107422429315212) (lf 3293467) (lf 8043735265026314502172)) (node (node (lf 90673421238059478307602444) (lf 882780298319118344) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 104576584825608357357895706) (lf 3473761) (lf 7379508369780556333096))) (node (node (node (lf 9887797121270329483268) (lf 8043735281518988918842) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 104466222637210) (lf 7453232285785140805654) (lf 104466222637210) (lf 104466222637210)) (lf 68727060930605) (lf 6346436649659320827928)) (node (node (lf 47832447049751) (lf 738678859641421846) (lf 47832447049751) (lf 47832447049751)) (node (lf 1459212463857246212) (lf 91267384360998) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1056893) (lf 7896161310237346398232)) (node (node (lf 270367) (lf 111061479899210) (lf 270367) (lf 270367)) (lf 16174948559) (lf 3506477) (lf 7895963155152276619294)) (node (node (lf 11745419407) (lf 7231817308207136849932) (lf 11745419407) (lf 11745419407)) (lf 6241755165) (lf 3424633) (lf 8043618178033072422952)))) (node (node (node (node (lf 2483134469) (lf 8043618181331607306286) (lf 2483134469) (lf 2483134469)) (node (lf 11363464596172608782372) (lf 882782500966400012) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14967070935) (lf 7526956208386795044880)) (node (node (lf 95668115996815) (lf 9298276025712291807322) (lf 95668115996815) (lf 95668115996815)) (node (lf 4228341791) (lf 738675009203240986) (lf 4228341791) (lf 4228341791)) (lf 16107815086) (lf 6641611576436974796824)) (node (node (lf 1270046982769180699) (lf 1157532866709061658) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 13490495625) (lf 1062960569982206002) (lf 13490495625) (lf 13490495625)) (lf 3482023) (lf 7600815248872875294748)) (node (node (lf 10846928735012546469894) (lf 630578722809937928) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 65427317907479) (lf 3260741) (lf 9150422816960100646942))) (node (node (node (lf 1543626759) (lf 9371864822732938641460) (lf 1543626759) (lf 1543626759)) (node (lf 101717107859607) (lf 7231871352502177021966) (lf 101717107859607) (lf 101717107859607)) (lf 1056849) (lf 8043708236831480463376)) (node (node (lf 1237139) (lf 141296371974152) (lf 1237139) (lf 1237139)) (node (lf 17114325151) (lf 8707773014585280905242) (lf 17114325151) (lf 17114325151)) (lf 69827109511223) (lf 6863008534118911098904)) (node (node (lf 51129237069837) (lf 1157532867514368038) (lf 51129237069837) (lf 51129237069837)) (node (lf 100344237589254090412032012) (lf 8188248146) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3162391) (lf 8043618171436002656284)) (node (node (lf 12416524453) (lf 693629114908885000) (lf 12416524453) (lf 12416524453)) (lf 14564368537) (lf 3277139) (lf 9298140884738121613342))) (node (node (node (lf 900803498022609028) (lf 9298140897932261146678) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12416639157) (lf 693636809342795798) (lf 12416639157) (lf 12416639157)) (lf 974887) (lf 6715326495137909162008)) (node (node (lf 14295670941) (lf 1157554856002420748) (lf 14295670941) (lf 14295670941)) (node (lf 1515697) (lf 90168141168676) (lf 1515697) (lf 1515697)) (lf 14020102025499227553852) (lf 8043681219631762702360)) (node (node (lf 52228882915351) (lf 141303082745906) (lf 52228882915351) (lf 52228882915351)) (lf 1712335) (lf 3440925) (lf 9371927859933582409756)) (node (node (lf 11611185293) (lf 882780301943144456) (lf 11611185293) (lf 11611185293)) (lf 999920078253801626) (lf 3178861) (lf 8043591156435308150824))) (node (node (node (lf 112711552835717) (lf 9371927876426256826426) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094124061) (lf 747680009703178262) (lf 4094124061) (lf 4094124061)) (lf 1639378441600868396) (lf 6862945483724127797272)) (node (node (lf 87421443301523) (lf 882794047717539862) (lf 87421443301523) (lf 87421443301523)) (node (lf 112163609419908) (lf 882796794617561126) (lf 112163609419908) (lf 112163609419908)) (lf 2105597) (lf 9372080980121890029592)) (node (node (lf 1319071) (lf 141303082745938) (lf 1319071) (lf 1319071)) (lf 50033618231379) (lf 3277107) (lf 7379472335485979164702)) (node (node (lf 3288719377) (lf 738667308058443788) (lf 3288719377) (lf 3288719377)) (lf 16980353243) (lf 3187075) (lf 9298059825442386935848)))) (node (node (node (node (lf 1122437) (lf 7600959373956556062766) (lf 1122437) (lf 1122437)) (node (lf 1482917) (lf 6124994650483552600078) (lf 1482917) (lf 1482917)) (lf 17114587351) (lf 6862891436130552741904)) (node (node (lf 9346855575561) (lf 88520082333708) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228243487) (lf 747682206042079258) (lf 4228243487) (lf 4228243487)) (lf 13577380161132188794928) (lf 7527055291976643887128)) (node (node (lf 87421711769747) (lf 141297579933722) (lf 87421711769747) (lf 87421711769747)) (node (lf 181424653697099) (lf 7919517746) (lf 181424653697099) (lf 181424653697099)) (lf 3178761) (lf 8043555121041219354652)) (node (node (lf 12215189671) (lf 7453124191697502322696) (lf 12215189671) (lf 12215189671)) (lf 5973401685) (lf 3195211) (lf 7600959365160463040542))) (node (node (node (lf 13745036271623) (lf 9297996782744185028662) (lf 13745036271623) (lf 13745036271623)) (node (lf 101167352037526) (lf 747675611656667150) (lf 101167352037526) (lf 101167352037526)) (lf 2105567) (lf 6198808653873847435288)) (node (node (lf 12147957907) (lf 693631317086257164) (lf 12147957907) (lf 12147957907)) (node (lf 1056829) (lf 84670583586842) (lf 1056829) (lf 1056829)) (lf 69826975031351) (lf 7822239225953552613400)) (node (node (lf 10478164998020239958042) (lf 141298384912422) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 112713566560397) (lf 3375385) (lf 9371783744745506291740)) (node (node (lf 12483674284) (lf 7231862342004387381256) (lf 12483674284) (lf 12483674284)) (lf 1794139) (lf 3424597) (lf 7379472340983537303592))) (node (node (node (lf 1155085) (lf 7822320309438543102010) (lf 1155085) (lf 1155085)) (node (lf 12416622745) (lf 738672805616582678) (lf 12416622745) (lf 12416622745)) (lf 16711753897) (lf 7600770210677578252312)) (node (node (lf 954862087250788484) (lf 725162012908371982) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 2105521) (lf 909817290185850916) (lf 2105521) (lf 2105521)) (lf 16980484317) (lf 9371846792941266337816)) (node (node (lf 52228882882575) (lf 107762944720964) (lf 52228882882575) (lf 52228882882575)) (lf 1695887) (lf 3178789) (lf 6420223629252828135454)) (node (node (lf 103915460010125) (lf 74774978936840) (lf 103915460010125) (lf 103915460010125)) (lf 6241869909) (lf 3441009) (lf 7896026211044618059816))) (node (node (node (lf 918828891648401540) (lf 9372062992111659581512) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8389107765) (lf 82471291338774) (lf 8389107765) (lf 8389107765)) (lf 139104396091565) (lf 7822176175558769311768)) (node (node (lf 819742003801809042) (lf 88520753037334) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 14362984648) (lf 909818392381833254) (lf 14362984648) (lf 14362984648)) (lf 3187075) (lf 6862900449926877265948)) (node (node (lf 1351717) (lf 17247977554) (lf 1351717) (lf 1351717)) (lf 1744981) (lf 3424565) (lf 8043564129339985739806)) (node (node (lf 7583703057) (lf 738667312621846540) (lf 7583703057) (lf 7583703057)) (lf 16980353229) (lf 3391869) (lf 7896161319033439420456))))) (node (node (node (node (node (lf 17314136068) (lf 7822320301741961707564) (lf 17314136068) (lf 17314136068)) (node (lf 11879653521) (lf 8707610877302113878028) (lf 11879653521) (lf 11879653521)) (lf 6376087631) (lf 3539325)) (node (node (lf 25840603766799) (lf 9372062994310682837068) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107373) (lf 909809596020375574) (lf 12685107373) (lf 12685107373)) (lf 131957301805228) (lf 9297915701458217795608)) (node (node (lf 10268893321) (lf 141297311498262) (lf 10268893321) (lf 10268893321)) (node (lf 14564270277) (lf 91267653353510) (lf 14564270277) (lf 14564270277)) (lf 3260675) (lf 8855148809891132719132)) (node (node (lf 99517413531813) (lf 17247977590) (lf 99517413531813) (lf 99517413531813)) (lf 14564368581) (lf 3440961) (lf 7527091324072197799966))) (node (node (node (lf 13221601413) (lf 8043708253324154880046) (lf 13221601413) (lf 13221601413)) (node (lf 34638307680279) (lf 693632413443768334) (lf 34638307680279) (lf 34638307680279)) (lf 778333) (lf 8043492064049366286352)) (node (node (lf 82209907429036952849055752) (lf 738678858701897736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819325087) (lf 84670314594330) (lf 12819325087) (lf 12819325087)) (lf 16980582613) (lf 9150368770466037219352)) (node (node (lf 120409073885339) (lf 90170758676516) (lf 120409073885339) (lf 120409073885339)) (node (lf 14631403723) (lf 107760059039812) (lf 14631403723) (lf 14631403723)) (lf 3211535) (lf 7379517370382741323804)) (node (node (lf 101716168335525) (lf 6124994647185017716744) (lf 101716168335525) (lf 101716168335525)) (lf 8120901657) (lf 3375437) (lf 9298059819944828796958))) (node (node (node (lf 22541666230281) (lf 9371846809433940754486) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825655833) (lf 882783597793673230) (lf 3825655833) (lf 3825655833)) (lf 1810593) (lf 7600761203478323494936)) (node (node (lf 12147990681) (lf 747686058225090572) (lf 12147990681) (lf 12147990681)) (node (lf 1564857) (lf 747687706016137252) (lf 1564857) (lf 1564857)) (lf 69827377979483) (lf 7379535382582227583000)) (node (node (lf 14832345243) (lf 107762944606258) (lf 14832345243) (lf 14832345243)) (lf 8117504253868195217548) (lf 3195163) (lf 8043699236229295472668)) (node (node (lf 59926403915789) (lf 7453232278088559411208) (lf 59926403915789) (lf 59926403915789)) (lf 67626072694811) (lf 3375457) (lf 7600842277067709333544))) (node (node (node (lf 42334217707533) (lf 9298077849736501100602) (lf 42334217707533) (lf 42334217707533)) (node (lf 67624059232283) (lf 738672810448420886) (lf 67624059232283) (lf 67624059232283)) (lf 136355549610152) (lf 9150296712871999160344)) (node (node (lf 30238650343447) (lf 88520216166414) (lf 30238650343447) (lf 30238650343447)) (node (lf 11953868503918762827780) (lf 882796790993535014) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 140754602934462) (lf 9150512885654113337368)) (node (node (lf 8191210140627843104910) (lf 141300398506052) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 7583965201) (lf 3391789) (lf 7527028273677414498334)) (node (node (lf 1450159) (lf 6051225687487578062860) (lf 1450159) (lf 1450159)) (lf 8389369941) (lf 3252619) (lf 7600896320263237877800)))) (node (node (node (node (lf 872488965) (lf 9372026947921477763116) (lf 872488965) (lf 872488965)) (node (lf 168229171789875) (lf 1062926485121548300) (lf 168229171789875) (lf 168229171789875)) (lf 8523604047) (lf 3473791)) (node (node (lf 9961448981879765196806) (lf 9372081014206750490710) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16980091037) (lf 7231862351899992031258) (lf 16980091037) (lf 16980091037)) (lf 17114456239) (lf 7527046284777389129752)) (node (node (lf 50029859676187) (lf 747686059164614682) (lf 50029859676187) (lf 50029859676187)) (node (lf 1777865) (lf 107760058925106) (lf 1777865) (lf 1777865)) (lf 3326211) (lf 6420223628153316507676)) (node (node (lf 98967590576260) (lf 6124949611188743929864) (lf 98967590576260) (lf 98967590576260)) (lf 48934106587159) (lf 3547567) (lf 7822257243650597011486))) (node (node (node (lf 1006706695) (lf 7822320306140008218676) (lf 1006706695) (lf 1006706695)) (node (lf 34638307581975) (lf 738668409717555214) (lf 34638307581975) (lf 34638307581975)) (lf 1056861) (lf 9371765723749927010320)) (node (node (lf 7674638256168252850316) (lf 88519813513224) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325175) (lf 882790197279359002) (lf 17114325175) (lf 17114325175)) (lf 138555109834932) (lf 7379508360984463310872)) (node (node (lf 981886983952629915) (lf 141298251022372) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 42336231399437) (lf 1062960570653573194) (lf 42336231399437) (lf 42336231399437)) (lf 3457297) (lf 7379535384781250838556)) (node (node (lf 12416524455) (lf 6125012661583527231496) (lf 12416524455) (lf 12416524455)) (lf 14564384921) (lf 3359055) (lf 8043735266125826129950))) (node (node (node (lf 110512261177481) (lf 9371900852629469298742) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825541145) (lf 78073513820174) (lf 3825541145) (lf 3825541145)) (lf 2105553) (lf 6346391613663047041048)) (node (node (lf 14295670937) (lf 1157532865769537548) (lf 14295670937) (lf 14295670937)) (node (lf 1548473) (lf 90165456814116) (lf 1548473) (lf 1548473)) (lf 1702429936633724986) (lf 7600959361861928157208)) (node (node (lf 8117414157133615939724) (lf 10805198898) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8707854109071898083468) (lf 3326235) (lf 8855419025868775440412)) (node (node (lf 11879686309) (lf 7453367386077380771848) (lf 11879686309) (lf 11879686309)) (lf 122060556427466) (lf 3490145) (lf 7600869298665473605672))) (node (node (node (lf 9887797121271134789636) (lf 8855419042361449857082) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1548349) (lf 747680007018823702) (lf 1548349) (lf 1548349)) (lf 62129722466349) (lf 6420223625954293252120)) (node (node (lf 10256632915856673923078) (lf 1157515274254319638) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 117111747322053) (lf 91267652796454) (lf 117111747322053) (lf 117111747322053)) (lf 1056889) (lf 9150548914451132366872)) (node (node (lf 270365) (lf 141300801126474) (lf 270365) (lf 270365)) (lf 14027432137) (lf 3457327) (lf 8043537107742221467678)) (node (node (lf 1433767) (lf 7453178237092054122508) (lf 1433767) (lf 1433767)) (lf 8389369885) (lf 3449251) (lf 7822320299542938452008)))) (node (node (node (node (lf 4630618117) (lf 9297996778346138517550) (lf 4630618117) (lf 4630618117)) (node (lf 1387141674337476658) (lf 909804098462236684) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 14967070927) (lf 9371630615761105649680)) (node (node (lf 113260302041231) (lf 9372063014101892137072) (lf 113260302041231) (lf 113260302041231)) (node (lf 8523341883) (lf 747682203894595610) (lf 8523341883) (lf 8523341883)) (lf 17047339182) (lf 6715398552731947221016)) (node (node (lf 1270064574955225115) (lf 1157554856941944858) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1663051) (lf 111058593857586) (lf 1663051) (lf 1663051)) (lf 3514795) (lf 8043537106642709839900)) (node (node (lf 100617059377319) (lf 5534662808028219293704) (lf 100617059377319) (lf 100617059377319)) (lf 12618104422856315822162) (lf 3293509) (lf 9297996769550045495326))) (node (node (node (lf 2617368583) (lf 9372026952319524274228) (lf 2617368583) (lf 2617368583)) (node (lf 855785096552431766) (lf 7453232281387094294542) (lf 855785096552431766) (lf 855785096552431766)) (lf 106390194915959185433296928) (lf 9372026932528314974224)) (node (node (lf 1269907) (lf 725157614727577612) (lf 1269907) (lf 1269907)) (node (lf 9371806279240076607646) (lf 909811795043631130) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 8121147447) (lf 7379517368183718068248)) (node (node (lf 51131384569883) (lf 909818394999078950) (lf 51131384569883) (lf 51131384569883)) (node (lf 100344827939109294114897932) (lf 129750560325740) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3211543) (lf 8855274910680699322396)) (node (node (lf 11342749833) (lf 693629117324804104) (lf 11342749833) (lf 11342749833)) (lf 16711885001) (lf 3293523) (lf 9371927861033094037534))) (node (node (node (lf 900812294115631236) (lf 9372026953419035902006) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12416639145) (lf 7453178242589612261398) (lf 12416639145) (lf 12416639145)) (lf 16712081609) (lf 6862900447727854010392)) (node (node (lf 810733705035399300) (lf 88520082243596) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1515681) (lf 7453367401470543560740) (lf 1515681) (lf 1515681)) (lf 14020102025499227422780) (lf 8855337958876459368472)) (node (node (lf 52228882915343) (lf 10805493810) (lf 52228882915343) (lf 52228882915343)) (lf 1695947) (lf 3473693) (lf 9372026939125384740892)) (node (node (lf 15906218149) (lf 909801899438981128) (lf 15906218149) (lf 15906218149)) (lf 120960977551514) (lf 3285391) (lf 7379517376979811090472))) (node (node (node (lf 112711552966797) (lf 9372026955618059157562) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107771) (lf 882787994900512790) (lf 8389107771) (lf 8389107771)) (lf 1639371844329504812) (lf 7379454317788934766616)) (node (node (lf 100615582834835) (lf 1157532866440626198) (lf 100615582834835) (lf 100615582834835)) (node (lf 116561655931012) (lf 909818389697478694) (lf 116561655931012) (lf 116561655931012)) (lf 2105593) (lf 6198817663272125448220)) (node (node (lf 1319069) (lf 10805493842) (lf 1319069) (lf 1319069)) (lf 185823237144659) (lf 3309875) (lf 7527046288075924013086)) (node (node (lf 3288702993) (lf 7231862344203410636812) (lf 3288702993) (lf 3288702993)) (lf 14832853149) (lf 3219847) (lf 9371864816135868874792)))) (node (node (node (node (lf 11074084997) (lf 7822320302841473335342) (lf 11074084997) (lf 11074084997)) (node (lf 1499191) (lf 7231799294908138962958) (lf 1499191) (lf 1499191)) (lf 14967038111) (lf 8043483056850111528976)) (node (node (lf 26939175854089) (lf 10805583994) (lf 26939175854089) (lf 26939175854089)) (node (lf 8523341871) (lf 8707610884998695272474) (lf 8523341871) (lf 8523341871)) (lf 1974509) (lf 7600842268271616311320)) (node (node (lf 102815008792731) (lf 90168610930724) (lf 102815008792731) (lf 102815008792731)) (node (lf 181425459003467) (lf 8187953202) (lf 181425459003467) (lf 181425459003467)) (lf 3178765) (lf 9297933718055750565916)) (node (node (lf 12215238823) (lf 639585921796259848) (lf 12215238823) (lf 12215238823)) (lf 8120901719) (lf 3244363) (lf 7822320294045380313118))) (node (node (node (lf 40133315338247) (lf 7822320307239519846454) (lf 40133315338247) (lf 40133315338247)) (node (lf 855785096552431766) (lf 882783596854001678) (lf 855785096552431766) (lf 855785096552431766)) (lf 1826977) (lf 6420169582758764707864)) (node (node (lf 14295441555) (lf 1157509776025010188) (lf 14295441555) (lf 14295441555)) (node (lf 466993) (lf 747687701452734500) (lf 466993) (lf 466993)) (lf 1693423836756623448) (lf 7896026202248525037592)) (node (node (lf 85837127663781805736280076) (lf 1062940782329954342) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 121509793849485) (lf 3408153) (lf 7896107269240841109532)) (node (node (lf 1425580) (lf 738665111182671880) (lf 1425580) (lf 1425580)) (lf 51133398278171) (lf 3539285) (lf 7600833269868454576168))) (node (node (node (lf 15944059559941) (lf 7896107285733515526202) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416524441) (lf 7231862349700968775702) (lf 12416524441) (lf 12416524441)) (lf 16644964552) (lf 7822131139562495524888)) (node (node (lf 954862087519223940) (lf 738678859104550926) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 2105505) (lf 909817292601770020) (lf 2105505) (lf 2105505)) (lf 1153060608667254972) (lf 9371864807339775852568)) (node (node (lf 86441664369572614550765582) (lf 141300398178372) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 5436465169) (lf 3309861) (lf 6641584558137745408030)) (node (node (lf 130303739076749) (lf 6124958620587021942796) (lf 130303739076749) (lf 130303739076749)) (lf 6241869901) (lf 3457393) (lf 8043600163634562908200))) (node (node (node (lf 918828892453732493) (lf 9371909871923351961676) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094009373) (lf 7453367393773962166294) (lf 4094009373) (lf 4094009373)) (lf 132507057627309) (lf 7895963151853741735960)) (node (node (lf 963857191877664914) (lf 1062938032812687382) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1687752) (lf 1062940778772971558) (lf 1687752) (lf 1687752)) (lf 3195139) (lf 7379409283991684235292)) (node (node (lf 29140078370853) (lf 141303082827884) (lf 29140078370853) (lf 29140078370853)) (lf 51132995625029) (lf 3359035) (lf 6862999530218191224862)) (node (node (lf 11879702701) (lf 738667312890281996) (lf 11879702701) (lf 11879702701)) (lf 14832738461) (lf 3416479) (lf 8043744278822639026216))))) (node (node (node (node (node (lf 1204357) (lf 7896107278036934131756) (lf 1204357) (lf 1204357)) (node (lf 16174686377) (lf 747674512145039372) (lf 16174686377) (lf 16174686377)) (lf 8523604059) (lf 3359103)) (node (node (lf 43432789811215) (lf 9372081008709192351820) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107357) (lf 82471291600918) (lf 12685107357) (lf 12685107357)) (lf 17114734799) (lf 9371702677753190219800)) (node (node (lf 7969822190145161576584) (lf 738678859909857306) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1646789) (lf 909834881834975282) (lf 1646789) (lf 1646789)) (lf 3285391) (lf 9150296715071022415900)) (node (node (lf 810742502202318980) (lf 5239505895649074839560) (lf 810742502202318980) (lf 810742502202318980)) (lf 14832804037) (lf 3473729) (lf 9371765731446508404766))) (node (node (node (lf 1351813) (lf 7379517383576880857140) (lf 1351813) (lf 1351813)) (node (lf 30239992635415) (lf 693632415859687438) (lf 30239992635415) (lf 30239992635415)) (lf 778321) (lf 8043564121643404345360)) (node (node (lf 79724190736521) (lf 747686057956655112) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325179) (lf 84670583029786) (lf 17114325179) (lf 17114325179)) (lf 16980582581) (lf 9297942723055982067736)) (node (node (lf 102815008776339) (lf 1157554857613033508) (lf 102815008776339) (lf 102815008776339)) (node (lf 14631420107) (lf 107760327475268) (lf 14631420107) (lf 14631420107)) (lf 3244303) (lf 7527091322972686172188)) (node (node (lf 92919941079177) (lf 7231799291609604079624) (lf 92919941079177) (lf 92919941079177)) (lf 14564384981) (lf 3391821) (lf 8043699237328807100446))) (node (node (node (lf 40133852274697) (lf 8043699250522946633782) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639543) (lf 909805195557945358) (lf 8120639543) (lf 8120639543)) (lf 1777873) (lf 8043483061248158040088)) (node (node (lf 14295474329) (lf 88520081686540) (lf 14295474329) (lf 14295474329)) (node (lf 1564849) (lf 747687706284572708) (lf 1564849) (lf 1564849)) (lf 69827377979451) (lf 7600896311467144855576)) (node (node (lf 121506572230797) (lf 141300398063666) (lf 121506572230797) (lf 121506572230797)) (lf 8707800064226900869260) (lf 3244315) (lf 9371864809538799108124)) (node (node (lf 11068316686594672459788) (lf 747672310437429256) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 67626072629275) (lf 3408225) (lf 7895990182247599030312))) (node (node (node (lf 42333143932933) (lf 9371864826031473524794) (lf 42333143932933) (lf 42333143932933)) (node (lf 67623924949019) (lf 747680004871340054) (lf 67623924949019) (lf 67623924949019)) (lf 1941613) (lf 9297870665461944008728)) (node (node (lf 30238247673863) (lf 1157554856136638478) (lf 30238247673863) (lf 30238247673863)) (node (lf 1459208065542299652) (lf 909818389160411174) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 2105473) (lf 9298086838244058185752)) (node (node (lf 8191210140627843072142) (lf 111061479604298) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 14027448525) (lf 3440941) (lf 7600815249972386922526)) (node (node (lf 11879702695) (lf 6125012663782550487052) (lf 11879702695) (lf 11879702695)) (lf 6241820701) (lf 3375481) (lf 7822257249148155150376)))) (node (node (node (node (lf 2483101701) (lf 9372080991117006307372) (lf 2483101701) (lf 2483101701)) (node (lf 168229171806259) (lf 76973733199884) (lf 168229171806259) (lf 168229171806259)) (lf 6375989279) (lf 3506559)) (node (node (lf 9961593105864873598982) (lf 9150666044325327929434) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1564735) (lf 7453223280784909303834) (lf 1564735) (lf 1564735)) (lf 17047617742) (lf 7600833261072361553944)) (node (node (lf 50031738724379) (lf 88521021210650) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646729) (lf 107760327360562) (lf 1646729) (lf 1646729)) (lf 3416479) (lf 6862945485923151052828)) (node (node (lf 1368103) (lf 630578720125583368) (lf 1368103) (lf 1368103)) (lf 52232641470487) (lf 3178821) (lf 8043618172535514284062))) (node (node (node (lf 1543577607) (lf 7896107282434980642868) (lf 1543577607) (lf 1543577607)) (node (lf 65425170161687) (lf 738668412133474318) (lf 65425170161687) (lf 65425170161687)) (lf 729169) (lf 8043618164838932889616)) (node (node (lf 7674638256168252850312) (lf 1157554855733985288) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819226783) (lf 882790197547794458) (lf 12819226783) (lf 12819226783)) (lf 8523817079) (lf 7600869289869380583448)) (node (node (lf 981886983818403986) (lf 91270270042150) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 59928551710733) (lf 111058862653514) (lf 59928551710733) (lf 59928551710733)) (lf 3490065) (lf 7527109337371195686940)) (node (node (lf 11342766217) (lf 7231817306008113594376) (lf 11342766217) (lf 11342766217)) (lf 14564368585) (lf 3162451) (lf 8855419026968287068190))) (node (node (node (lf 110512261243017) (lf 9371909859828724056118) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639529) (lf 6051225692985136201750) (lf 8120639529) (lf 8120639529)) (lf 1712289) (lf 6420178589958019465240)) (node (node (lf 12147990661) (lf 88520081948684) (lf 12147990661) (lf 12147990661)) (node (lf 1548449) (lf 1062939679261081636) (lf 1548449) (lf 1548449)) (lf 2072701) (lf 7822320290746845429784)) (node (node (lf 17044242358287) (lf 17247649842) (lf 17044242358287) (lf 17044242358287)) (lf 1695823) (lf 3375389) (lf 9150566931048665137180)) (node (node (lf 11879686285) (lf 882780299258789896) (lf 11879686285) (lf 11879686285)) (lf 999920078253801626) (lf 3514795) (lf 7822230227550390878248))) (node (node (node (lf 95118293082253) (lf 9150566947541339553850) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094124085) (lf 8707610882799672016918) (lf 4094124085) (lf 4094124085)) (lf 68726792233005) (lf 6641584554839210524696)) (node (node (lf 10256777031044749778950) (lf 747686058896179222) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 112713432342661) (lf 7453367402570055188518) (lf 112713432342661) (lf 112713432342661)) (lf 1056881) (lf 9371909843336049639448)) (node (node (lf 270361) (lf 111061479931978) (lf 270361) (lf 270361)) (lf 14027432081) (lf 3162419) (lf 9150341752166807830558)) (node (node (lf 1433743) (lf 693631316348059660) (lf 1433743) (lf 1433743)) (lf 14832853205) (lf 3506553) (lf 7896107275837910876200)))) (node (node (node (node (lf 4630814725) (lf 9371783754641110941742) (lf 4630814725) (lf 4630814725)) (node (lf 1387141674337476644) (lf 76973733462028) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14967070879) (lf 5829873768000938803216)) (node (node (lf 113261375897743) (lf 9372081028500401651824) (lf 113261375897743) (lf 113261375897743)) (node (lf 4228309039) (lf 7231871359099246788634) (lf 4228309039) (lf 4228309039)) (lf 13577380161132188794928) (lf 6862972505321892069400)) (node (node (lf 1270064576834273307) (lf 88521021767706) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 50033081294923) (lf 111058862293042) (lf 50033081294923) (lf 50033081294923)) (lf 3547567) (lf 6862963500321660567580)) (node (node (lf 100067236446375) (lf 6124958618387998687240) (lf 100067236446375) (lf 100067236446375)) (lf 122060287959190) (lf 3342661) (lf 9371783745845017919518))) (node (node (node (lf 2617434119) (lf 7379535399074901999670) (lf 2617434119) (lf 2617434119)) (node (lf 104465954168998) (lf 747675608972312590) (lf 104465954168998) (lf 104465954168998)) (lf 1827037) (lf 9372080975723843518480)) (node (node (lf 10403111059) (lf 725162012774154252) (lf 10403111059) (lf 10403111059)) (node (lf 499769) (lf 84670314856474) (lf 499769) (lf 499769)) (lf 66528440148023) (lf 7527091320773662916632)) (node (node (lf 10478020867438799962124) (lf 1157536166049300518) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 114912724082829) (lf 3227927) (lf 9150422815860589019164)) (node (node (lf 6789194545579406164104) (lf 6125057697579801018376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14564270233) (lf 3342675) (lf 9372026940224896368670))) (node (node (node (lf 900812294652502148) (lf 9372062982216054931510) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12416639129) (lf 693636813906198550) (lf 12416639129) (lf 12416639129)) (lf 16712081577) (lf 7379409281792660979736)) (node (node (lf 954848893111255172) (lf 141296640376844) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 2105529) (lf 882795692421578788) (lf 2105529) (lf 2105529)) (lf 114852675792889672121417788) (lf 9150485864056349065240)) (node (node (lf 52231030431771) (lf 17247944754) (lf 52231030431771) (lf 52231030431771)) (lf 13893197967) (lf 3490077) (lf 9372062967922403770396)) (node (node (lf 12684992653) (lf 74774710206472) (lf 12684992653) (lf 12684992653)) (lf 122060489179290) (lf 3375473) (lf 7600878305864728363048))) (node (node (node (lf 774704907479523460) (lf 9150539933640156676168) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4094074925) (lf 909809593067388950) (lf 4094074925) (lf 4094074925)) (lf 1639378441399271468) (lf 7527028270378879615000)) (node (node (lf 118207768879251) (lf 909815645481811990) (lf 118207768879251) (lf 118207768879251)) (node (lf 116561924366468) (lf 8707773021182350671910) (lf 116561924366468) (lf 116561924366468)) (lf 2105585) (lf 6346391615862070296604)) (node (node (lf 1319065) (lf 17247944786) (lf 1319065) (lf 1319065)) (lf 185823505580115) (lf 3326259) (lf 8043555122140730982430)) (node (node (lf 3288670225) (lf 738667310205927436) (lf 3288670225) (lf 3288670225)) (lf 14832804045) (lf 3277179) (lf 7822347321140702724136)))) (node (node (node (node (lf 13221568645) (lf 7896107279136445759534) (lf 13221568645) (lf 13221568645)) (node (lf 31339772796951) (lf 6125012664882062114830) (lf 31339772796951) (lf 31339772796951)) (lf 17114587343) (lf 9371648630159615164432)) (node (node (lf 44531361898505) (lf 725156514947497992) (lf 44531361898505) (lf 44531361898505)) (node (lf 8523341855) (lf 747682208457998362) (lf 8523341855) (lf 8523341855)) (lf 2072825) (lf 7822203197156533583896)) (node (node (lf 120407194837147) (lf 882795697723179044) (lf 120407194837147) (lf 120407194837147)) (node (lf 181425459019851) (lf 909834882371895364) (lf 181425459019851) (lf 181425459019851)) (lf 3244301) (lf 8043564128240474112028)) (node (node (lf 1384489) (lf 639585922064695304) (lf 1384489) (lf 1384489)) (lf 8120901717) (lf 3260747) (lf 7896107270340352737310))) (node (node (node (lf 13745036271621) (lf 7896107283534492270646) (lf 13745036271621) (lf 13745036271621)) (node (lf 104465886920854) (lf 909805195020877838) (lf 104465886920854) (lf 104465886920854)) (lf 1810649) (lf 6862891440528599253016)) (node (node (lf 12147990675) (lf 738678858970333196) (lf 12147990675) (lf 12147990675)) (node (lf 1056825) (lf 7231871364596804927524) (lf 1056825) (lf 1056825)) (lf 13872528070710259286072) (lf 8043600154838469885976)) (node (node (lf 10478164998020239958028) (lf 1157554857747251238) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 130305886871693) (lf 3424537) (lf 8043681221830785957916)) (node (node (lf 1523884) (lf 738665113598590984) (lf 1523884) (lf 1523884)) (lf 67626206978075) (lf 3359063) (lf 6641611585233067819048))) (node (node (node (lf 42332338626565) (lf 8043681238323460374586) (lf 42332338626565) (lf 42332338626565)) (node (lf 16711622825) (lf 7453223278585886048278) (lf 16711622825) (lf 16711622825)) (lf 16644964520) (lf 7895918115857467949080)) (node (node (lf 954862087519273092) (lf 747686058359308302) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 9445588753034933305504) (lf 90167872995364) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 115457138711704186634616894) (lf 7822347312344609701912)) (node (node (lf 7010483411371519295630) (lf 1157554859760517188) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 5436448785) (lf 3211559) (lf 6715371534432717832222)) (node (node (lf 8707709976289488437388) (lf 7231763265011608305676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8389369947) (lf 3482023) (lf 9150404808059149271080))) (node (node (node (lf 918828892453707908) (lf 9150566957436944203852) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8389107757) (lf 882787995840184342) (lf 8389107757) (lf 8389107757)) (lf 139104127393965) (lf 8043537104443686584344)) (node (node (lf 10330573028833030774806) (lf 88520753332246) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1753288) (lf 91267384623142) (lf 1753288) (lf 1753288)) (lf 3219847) (lf 7526983236581629083676)) (node (node (lf 1315075283132653572) (lf 129753177604204) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 12544200349672429731908) (lf 3350935) (lf 7379508364282998194206)) (node (node (lf 11879702697) (lf 7231871351402665394188) (lf 11879702697) (lf 11879702697)) (lf 16980353181) (lf 3441021) (lf 9150548923247225389096))))) (node (node (node (node (node (lf 1196164) (lf 9150485875051465343020) (lf 1196164) (lf 1196164)) (node (lf 32439284441139) (lf 882782497342373900) (lf 32439284441139) (lf 32439284441139)) (lf 6376087583) (lf 3383707)) (node (node (lf 43433863553039) (lf 9372026969911710318676) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058221) (lf 6125057707475405668378) (lf 12685058221) (lf 12685058221)) (lf 17114734767) (lf 6420241640352802766872)) (node (node (lf 1269787) (lf 738675009941438490) (lf 1269787) (lf 1269787)) (node (lf 13490495625) (lf 107757643006002) (lf 13490495625) (lf 13490495625)) (lf 3293443) (lf 9297870667660967264284)) (node (node (lf 94569275629700) (lf 5534653800828964536328) (lf 94569275629700) (lf 94569275629700)) (lf 1745093) (lf 3506497) (lf 7379535385880762466334))) (node (node (node (lf 1613957) (lf 9371765743541136310324) (lf 1613957) (lf 1613957)) (node (lf 65424633258023) (lf 6125057700878335901710) (lf 65424633258023) (lf 65424633258023)) (lf 761945) (lf 7527091316375616405520)) (node (node (lf 6493974569610265067656) (lf 88519813251080) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12819292335) (lf 7453367395972985421850) (lf 12819292335) (lf 12819292335)) (lf 16711852213) (lf 9371729699350954491928)) (node (node (lf 837756402579759250) (lf 90170758971428) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1679437) (lf 107760327770180) (lf 1679437) (lf 1679437)) (lf 3408145) (lf 8043600157037493141532)) (node (node (lf 11342766245) (lf 675614716399370248) (lf 11342766245) (lf 11342766245)) (lf 14564384969) (lf 3457357) (lf 9371864810638310735902))) (node (node (node (lf 79791760605864921497911300) (lf 9298077847537477845046) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3825639449) (lf 909805197973864462) (lf 3825639449) (lf 3825639449)) (lf 2105561) (lf 9371648634557661675544)) (node (node (lf 12147957893) (lf 141296639819788) (lf 12147957893) (lf 12147957893)) (node (lf 1564833) (lf 882795691481907236) (lf 1564833) (lf 1564833)) (lf 68727731871803) (lf 7896044216647034552344)) (node (node (lf 12684861581) (lf 111061479538738) (lf 12684861581) (lf 12684861581)) (lf 8707854109071898132620) (lf 3277083) (lf 8043708243428550230044)) (node (node (lf 11068532865974057410572) (lf 747672313121783816) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 104576584825608357357961242) (lf 3440993) (lf 9150368779262130241576))) (node (node (node (lf 42334217805837) (lf 8043708259921224646714) (lf 42334217805837) (lf 42334217805837)) (node (lf 94905178124558541550665754) (lf 7231871356900223533078) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 68727060930637) (lf 9371657641756916432920)) (node (node (lf 30238650327047) (lf 725164212468531222) (lf 30238650327047) (lf 30238650327047)) (node (lf 1459212463588810756) (lf 91264968441894) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 1056895) (lf 9371873814539030609944)) (node (node (lf 1318945) (lf 1157554860163170378) (lf 1318945) (lf 1318945)) (lf 14027448521) (lf 3457325) (lf 7822176178857304195102)) (node (node (lf 12819226791) (lf 693631311784656908) (lf 12819226791) (lf 12819226791)) (lf 8389369933) (lf 3408249) (lf 7896044225443127574568)))) (node (node (node (node (lf 4630585349) (lf 7379508373079091216430) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 7453367388276404027404) (lf 1482805) (lf 1482805)) (lf 8523603999) (lf 3539327)) (node (node (lf 113811198828687) (lf 9372026973210245202010) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228341815) (lf 738675006787321882) (lf 4228341815) (lf 4228341815)) (lf 17047617710) (lf 7895981166252251250712)) (node (node (lf 50031738740763) (lf 882794047985975322) (lf 50031738740763) (lf 50031738740763)) (node (lf 14027399365) (lf 111056177938482) (lf 14027399365) (lf 14027399365)) (lf 3449251) (lf 7379454319987958022172)) (node (node (lf 3691372583) (lf 630578722541502472) (lf 3691372583) (lf 3691372583)) (lf 65426781003799) (lf 3227973) (lf 8855274911780210950174))) (node (node (node (lf 2617319431) (lf 8043681235024925491252) (lf 2617319431) (lf 2617319431)) (node (lf 65424633159703) (lf 747675606824828942) (lf 65424633159703) (lf 65424633159703)) (lf 1056857) (lf 9371864802941729341456)) (node (node (lf 7674638256168252833928) (lf 88519813840904) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17114325167) (lf 909811792627712026) (lf 17114325167) (lf 17114325167)) (lf 69827109511255) (lf 7896017195049270280216)) (node (node (lf 1286173) (lf 882796797234806822) (lf 1286173) (lf 1286173)) (node (lf 59928551661581) (lf 129750291808338) (lf 59928551661581) (lf 59928551661581)) (lf 3522833) (lf 7822257242551085383708)) (node (node (lf 11879653541) (lf 7453178234893030866952) (lf 11879653541) (lf 11879653541)) (lf 16711885013) (lf 3227987) (lf 9150566932148176764958))) (node (node (node (lf 756688309946753156) (lf 9150566945342316298294) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8120639513) (lf 6125012669280108625942) (lf 8120639513) (lf 8120639513)) (lf 9445732885817342951584) (lf 6641539518842936737816)) (node (node (lf 14295474309) (lf 141296640081932) (lf 14295474309) (lf 14295474309)) (node (lf 2105533) (lf 90167872733220) (lf 2105533) (lf 2105533)) (lf 14020102025499227553884) (lf 7896107267041817853976)) (node (node (lf 34636696870935) (lf 129753177489458) (lf 34636696870935) (lf 34636696870935)) (lf 1504253957957607498) (lf 3391773) (lf 9298140883638609985564)) (node (node (lf 12684992677) (lf 882780301674709000) (lf 12684992677) (lf 12684992677)) (lf 122060556427418) (lf 3539297) (lf 7896017203845363302440))) (node (node (node (lf 112711552868493) (lf 9298140900131284402234) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094124077) (lf 747680009434742806) (lf 4094124077) (lf 4094124077)) (lf 1639378441600868428) (lf 6715371531134182948888)) (node (node (lf 10256777044239291965446) (lf 88520752775190) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 954875284611965060) (lf 882796791933206566) (lf 954875284611965060) (lf 954875284611965060)) (lf 2105599) (lf 9372026936926361485336)) (node (node (lf 270353) (lf 141300801159242) (lf 270353) (lf 270353)) (lf 14027399313) (lf 3195187) (lf 6862963501421172195358)) (node (node (lf 11745419407) (lf 6125057699778824273932) (lf 11745419407) (lf 11745419407)) (lf 14832853197) (lf 3539321) (lf 9150485872852442087464)))) (node (node (node (node (lf 9463472261) (lf 7527172397661583638574) (lf 9463472261) (lf 9463472261)) (node (lf 12685058213) (lf 76974002192396) (lf 12685058213) (lf 12685058213)) (lf 14967038159) (lf 6715317483540607893520)) (node (node (lf 1187857) (lf 9372081032898448162936) (lf 1187857) (lf 1187857)) (node (lf 8523341879) (lf 7453232287984164061210) (lf 8523341879) (lf 8523341879)) (lf 1657395039200477232) (lf 7379481339386699038744)) (node (node (lf 1270064576834289691) (lf 141297579900954) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1486237360290627659) (lf 129749620506674) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 3383707) (lf 7379472334386467536924)) (node (node (lf 11678318759) (lf 7231763262812585050120) (lf 11678318759) (lf 11678318759)) (lf 1777753) (lf 3162443) (lf 7527172388865490616350))) (node (node (node (lf 1122313) (lf 8043618185729653817398) (lf 1122313) (lf 1122313)) (node (lf 104465954168982) (lf 747675611388231694) (lf 104465954168982) (lf 104465954168982)) (lf 1827033) (lf 5829873772398985314328)) (node (node (lf 10537345171) (lf 725164211797442572) (lf 10537345171) (lf 10537345171)) (node (lf 499761) (lf 1062934182374506522) (lf 499761) (lf 499761)) (lf 8523800631) (lf 7600878297068635340824)) (node (node (lf 10478164982626875817996) (lf 91270270304294) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 130305886871749) (lf 3277079) (lf 9297996768450533867548)) (node (node (lf 12550791341) (lf 738665109035188232) (lf 12550791341) (lf 12550791341)) (lf 16711884953) (lf 3391829) (lf 9372080983420424912926))) (node (node (node (lf 900812294652559497) (lf 9372080996614564446262) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416622761) (lf 6125057705276382412822) (lf 12416622761) (lf 12416622761)) (lf 16174882985) (lf 7526983234382605828120)) (node (node (lf 954862087519273106) (lf 141296640409612) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1450145) (lf 882795694837497892) (lf 1450145) (lf 1450145)) (lf 14020102025498287898684) (lf 9298059816646293913624)) (node (node (lf 34636696838159) (lf 10805526578) (lf 34636696838159) (lf 34636696838159)) (lf 1827023) (lf 3490079) (lf 6346436652957855711262)) (node (node (lf 15906218125) (lf 1062924286769856520) (lf 15906218125) (lf 15906218125)) (lf 1810525) (lf 3408241) (lf 7822239234749645635624))) (node (node (node (lf 918820095555379332) (lf 9150548940839411433544) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4094074909) (lf 82468875419670) (lf 4094074909) (lf 4094074909)) (lf 139104396091597) (lf 7600815246673852039192)) (node (node (lf 118208171532435) (lf 1157536164975558678) (lf 118208171532435) (lf 118208171532435)) (node (lf 14430101705) (lf 909818392113397798) (lf 14430101705) (lf 14430101705)) (lf 3162371) (lf 6420178592157042720796)) (node (node (lf 1319057) (lf 10805526610) (lf 1319057) (lf 1319057)) (lf 185823505596499) (lf 3391797) (lf 7379481342685233922078)) (node (node (lf 7583703081) (lf 8707601870102859120652) (lf 7583703081) (lf 7583703081)) (lf 14832803997) (lf 3375485) (lf 9150512894450206359592)))) (node (node (node (node (lf 1155205) (lf 8043681231726390607918) (lf 1155205) (lf 1155205)) (node (lf 31339772698647) (lf 693632411296284686) (lf 31339772698647) (lf 31339772698647)) (lf 14966972575) (lf 6862900443329807499280)) (node (node (lf 82209907429036952849072140) (lf 725157614459142152) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325111) (lf 747682208726433818) (lf 12819325111) (lf 12819325111)) (lf 2072789) (lf 7895990173451506008088)) (node (node (lf 102814874558611) (lf 1157532867380150308) (lf 102814874558611) (lf 102814874558611)) (node (lf 120410416455883) (lf 909834884787814468) (lf 120410416455883) (lf 120410416455883)) (lf 3293453) (lf 8043591149838238384156)) (node (node (lf 22542605918217) (lf 5682272789415183171592) (lf 22542605918217) (lf 22542605918217)) (lf 5973385241) (lf 3293515) (lf 8043681222930297585694))) (node (node (node (lf 22541129293829) (lf 8043681236124437119030) (lf 22541129293829) (lf 22541129293829)) (node (lf 1515577) (lf 78070828908558) (lf 1515577) (lf 1515577)) (lf 1810641) (lf 7379400274593406222360)) (node (node (lf 14295474323) (lf 738667313360044044) (lf 14295474323) (lf 14295474323)) (node (lf 96718788214909369626001440) (lf 7453232293481722200100) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1693423836756377656) (lf 9150404799263056248856)) (node (node (lf 10537361549) (lf 141298385207334) (lf 10537361549) (lf 10537361549)) (lf 121509793800333) (lf 3490073) (lf 9150485866255372320796)) (node (node (lf 1523886) (lf 738665113867026440) (lf 1523886) (lf 1523886)) (lf 67626072694859) (lf 3359067) (lf 6715398561528040243240))) (node (node (node (lf 24740957921293) (lf 9150485882748046737466) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622809) (lf 738672807764066326) (lf 16711622809) (lf 16711622809)) (lf 16107765928) (lf 8043492068447412797464)) (node (node (lf 1237015) (lf 88520215904270) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 90168141430820) (lf 1613893) (lf 1613893)) (lf 14093889002893577273406) (lf 7896134288639582126104)) (node (node (lf 8191075032088930599054) (lf 141300398473284) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 7583965257) (lf 3260711) (lf 6862945487022662680606)) (node (node (lf 1433647) (lf 6124994649384040972300) (lf 1433647) (lf 1433647)) (lf 6241869853) (lf 3506545) (lf 9371765736944066543656))) (node (node (node (lf 7527046286980976582788) (lf 9298140910026889052236) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8389107741) (lf 882787998524538902) (lf 8389107741) (lf 8389107741)) (lf 138554573168844) (lf 8855193843688383250456)) (node (node (lf 84628054252200188107210760) (lf 141297311465494) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1753294) (lf 91267653058598) (lf 1753294) (lf 1753294)) (lf 3227907) (lf 7600770212876601507868)) (node (node (lf 1315079681179164676) (lf 141303082860652) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 1531274456545771588) (lf 3375425) (lf 8043591150937750011934)) (node (node (lf 11879686313) (lf 7453232280287582666764) (lf 11879686313) (lf 11879686313)) (lf 1826911) (lf 3473789) (lf 9371765739143089799212))))))
set_option maxRecDepth 524288 in
private def p19012 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27dc097891f050e01d248fc12f123e07fc03a491f820e247c5c38b5b05ea0cfc1348b6e923f247c48e82dc970f04bc5c0c2eb00ed2dbe1e98653021a197a4fbc12f043d12ee01e80410caa00fc3248097001e0034004821f01ba01d403b81ff05d6247c48e8ac705ba099414186528857037c2d1839707620ed41db83ab0f3a1e6c3d083e509d60e042db850d0b8a179c21983910975079e0c18074834704cc097814d020e037c01e803f013605bc040800f0016003400481e708560b0c5b889f70c92095c5b781a3170227ca5b7c12f170227f24fbc25904b609545bb875f13ee06140cc89ee93ef06244f781b7032910ae0f38133025e053406f8041007a00fc0b7800f0016003401b800902ba10ac5b786490caa2e1c32589f7171709ec060865b07ca04f42a8850f0b7211643318b89873a0e025c3cb89029a037c5b78b7f825e03741c38b7e8857002401b800d0016003c0b7809d007e00f4020813303ce037c0ae814d0856192432a8b87025e03545c5838713e52e2e0d3864b13fa0bac22b86570cc211ac2418a02970f00f401b80df02ba053401f8009001a002c007816f013a01040f3842b0c922e1c5c4c18313f52e1e01b803d01be05740a68009001a002c007816f013a00fc02081e7085604bc069442b825e037c2d1839707620ed41db83ab01b61d843ce879b0f420f942758b870ee209ec2154b8783060bcc4f94b858aa614442b381c493ef192c0c589f301ba0bac22b89f68b5709ec32a81c50ace14442a9813d07ca0fa41f5865b0cae199417584f113e623242d589fc9707116433148cb96fa232c0ff82dd1186069c45e48cb91962e061c380dc96ff27cc0d389fc93ef195c330846b090627da5bec1ff050e060c495c8c1117a0b72215c13d0a9e1544286850f0b8a16e41c5837c83cf04bc0a6810701be010401e803f013605bc04b80810016003401b8009071a01d40f3823f05862dc4495864904ae094c327865104ee2dd458481b7085619325bac27716e924ae11f825904b609545bb875f0eba1d6c0db82770eb210ae14a842b0429079e04b812f00ea05bc0ae892b058a2dbc32481d1036a079c0cd829f037d2dbe2d18b6f01720ed413b877c925707340ea81d1125324a449582dc96f705d42d1844705b92dbe2d180b901760ed41db877d0f361e8412483e50dc304f410a85510bd615e20aec107010205c40ae810716de04343704b7984ae034a5bbc271047e096412d82550eb61d745bac207051e10ac1084b73850e07fc16e46e1858e02040af82ad086e105420f85a30d42021c3704b7182e205725b7c2c70102057c15182ad086e107c2d18b6d8d8a021c34a4b098ebe096c329491b8aaa0afc28985868ba31a0c08287f08b7b1ddc082864c8b57068416e410582ea0ed408245a382ea04122afc31b0a472d742d74133826600fc01e800b029a114450682250a46157c298c26103be06fa291c001044a03ac29984fd0ade0832290c5e30a490e36004800687170e341c584328a0b0d4c19244e1864e0c6a239c4e708161382238c4e709c10e4e27483eb057e04f42c083158bf6153a115c4ed092e063e15f85db0bba1612099c14d007a026c04e8001045604cc0ef8087031e0894075853309fa15bc1068261037d063e097803d02de025c0c7827f0012003400780970a420c5403b832706322db42cb434f822e151c282859d06390c5603a807703a22b1c19c8ac8831f0024006800f025e14841c9800b0002063c07585310a6613e427e85d10b320c541a78318862b0c541f5813d0a9e154c28685110bae169c24b833108e50c5623a847107d20cc424b85a503b717ec2eb4133829a08ac097803d007e025c00680090abe08941c981db04e209fc0998523022e0c54290c07503a2075c56643158012025c01f803d0abe089404e8001062a023429084f90ba211d41a7c32700ed0c56007800b001a0024000834d080616f41c480ed0a6213e42e88475062a0cc41a785ab0b4516f603a81d1158e0c1417c4523807a00042a184fd0a4614cc04680ed0b370d34237c38905fd0e4e48d821f83a201d20edc03f007a05342af822f044a08ac097809b013a05bc04b800f001600340048001043e15fc2c085850a2e143428885bd0a9e176c09e8423084e0f7c1f283e907d611bc58481db063616642cd84fd0a0214cc2d7839301d911be000846f08ea03b42e885f10a61076e0ed8074845704bc04b8009038201d210fc21f04560afa2d5c6070b552c462f885d0961301dc19c833d1611076e58881db15912db627c85d108e92dae10c818a87270dd41c9446f892e0e4c23783750ba217c42d6442b8aee15e4286850f0b02154415f842b0279157e000819101d6157c29bc5d30a6d2da62258441000e00745b3c01706952d965a2831c89ff13fc0014b6396861512283c0030a12141a5b0c5f30a452d7e012800696bb178c2cd4b5b80460ce417a4b59967616b25a8c20b16a20dd22d9c5c10b652d5e2e985b096ab02c40034b5386ee08345a8c5b30b8215ca5a7c02501b52d3611288fe9697089c1064b498be2156228dc5f10a3515c62e98570968f0c6c5a2c0030b362d0e2f184fe968300540be4b3d967a0b922cfc5c10b3d2cfe194831a967b165c59dc5f10b192ce600185590be213da59bc45112d515762f9855c966b13d427781eb091d) (ReplayFast.packedGroup 6 0x4ca06dc28d01b61f843f787d30e1e09c42758245038b246c09a40db81b60a3411687230e821cec39f872b096a139c122829b03061c5c13782bf038a1604152c5fb0ac50a6e1798ad6845b0b1411681350a9e15442a9850d0a1e14442e285b90ace10ac0c1829b07ca0df40e28805100e13ac1c5429b838a200a116c2b504e2216442d885f07ca0e42099c401073103ae0b7809d013600fc01e814d026603ac04080df020e0b0c5b8822d0c9209743318001001a095c32782530ca213ac14781110a8613f429980ed073608fc14d8204851f0a3c103429b82de027404d803f007a053409980eb0102037c08382c316e208b4324825d0cc6095c3278637059608fc0078009000209d4136864b0222044c2a1865709fa14cc076839b16fa196c1f08390845b0b2c11f8107001e0034000825904b6095412f86f30eba1d6c3b680c50ece0e74102827504da1d5c08881130a861d8c27e83e10a660e44076420589d608542bb850d0b02179c15f822d097903ae0a6803d006e0034005800f02de027404d803f0082041c09984bb0f46002431b85a901d5072622b848e822705cc1fd8073029503ae01b800d0016003c0b7809d013600fc01e8041020e053409984bb0f46195406f82050c9e0d3c2de80870cb20b24160863702e6192404b800901d6192c13a84570cc20a6c2b0814b07ee0fec32d81c90cad03ae10282c1029a00f401b800d0016003c0b7809d013600fc0208107026612ec3d1863702e62dfc32d80eb02960f5c1f983fb07fa197c32b8665057213a415284c709a617f42ff850f0a2216e42d3837f07820cc2075c14d007a1e8c01b800d0016003c0b7809d013600fc0208107026612ec5bf865b0caa037c102834f0b7a021c32c8367059218dc0b98001029201cc32b83e105720a9413084090cce0acc273821b01d614cc27e8543022610141cc865d074e105c227439987320dc4219837d0b9717142d2c5fb0b6d10261b382c9051a0aac20e8651089e081c1d984eb0cc50a9614680010ca6044414f82a50a86194433384fd0482139c29982bf01da161c1cc84090973144c2e58432869f0a845bb865285730f84102828d0f4600dc006800b001e05bc04e809b007e00f40208107029a04cc25d80df00020ae4136865302220a7c15282a10a86194433385bd09fa021c29980ed0732102425c84330b86171428b850d0c0a169426e8331078a0d3a5bfc14d007a00dc006800b001e05bc04e809b007e0104083813309761e8c31b800916fb02fc0034b77851a0a9c15786510cce2d6e2738206840b053401e8037001a002c007816f013a026c01f8041020e04cc25d87a30c6e081400485a9817a001a0e4c3e108d60722102c14d007a00dc006800b001e05bc04e809b007e0104083813309761e8c32a86490c6e0024102826b05120a2c0a3864b0cca0ccc32b85a905d6281e22c84aa8b53062c4f94569872e0e9c1d983ad0cba198c32d824907c60e42199c3e708da07260e483330ad217342d4420582de026c01e814d026600dc006800b001e027401f8041020e12ec3d1864f140e18dc0b986550c92037c04b800905ba07fc10281fd0c9619842de827509da021c32c829b0ac2052c1eb83fb07fa195c332846d0392135c2b385dd0bfd15860b9814916b50a6e27682750016003400083ff0826107420b865f0cce197414d8b7701d614cc27e8543022213240e284df0c0e15825bbc24109722dbe15f84710aff15fc303c6070c092d6e1b3864f089e0e5c1d383b3075a1974331865b04920e4403c83d90cbe0c7c1e64a07801a000427284ef09e213cc33386650cc609e412482150aee14342c082bf05260a5c08880eb0a8617ce2f985329197139427784f109e6199c3328663053622fe13c8249093d1e8e08380df010205c40af841b083e0bfa3cbc697010e1b2a215c19b0369081e1368241040e0afc21582108ee317ec2bb46438d4e021c373463b8d26021c35b45ab8d22021c35645658c76021c32144bb81be02040ba85a3072e10dc21e844707620ed41db83ab02be1d843ce879b0f421bec27580c30efa09240d1839107c20f8c3cb87a305160b740a5828d00e61dc413a849f842a0afc215c5770bf616021c8c4eb070216dc28685c50bce10cc1c884bc834707fc3b88275042a15e42878565038904ce0a6810701be00f401f809b02de0204005800d026608fc16182cb16e2068c324825704a6193c3288b7504d22c221c9c1b70c95068e16582c304b62ddc134875e82bb06dc3ab4133834604cc0a680df008200f401f809b013a05bc007803702ba10ac32483930caa003c005800d001212ec2d588bf13e60e1c22c865b093e198a2d5cb7f025e060c3258b8b01aa0e1c50389fd04ca194c14f82a1033512ee007800b001a16ac25d8281042e194c13289f089772df425d45ab825e003c005800d001203741bc85ab119627c44fa8265078627de1ba891f822e16bc2a2c5e30a89232e0e7818a8b5704bc46584bb8b56192a1c9c037007a037c0ae814d00820024005800f02de027401f81a308561954324809b09760a341c9845708b2198433184ed000e030432d849f873a0f941c085b70b72143428785e70aa212fc15a813c872704bc32780dd04ee116424f86630cca09241c944bb806e00f40ae80410caa00fc324812f012e003c00680090976)) (q (ReplayFast.packedGroup 6 0x1fdc0d88710826b1bcc3ad876d0eba09dc27581350a9e1544286850f0b0215e415f822304210a560b782950106055c3de870b03621f1a14ac6f30eb61db43ae875904ee13ac14a81c4848b055c0d8c27709d6071209bc087010a1932099c07f04b6095c0758097001e002c006800909fa03740998077060504ce17581b1151501fe06d80eb01be010401e803f013a05bc005803700fe04dc33987610e1e168c0ac839707620edc3f587ef07ca13ac099413780fe036c07580df007a00fc0b78097001e002c006803700120414324808302ae0564042866b026e19da0ecc2a105b904de06f81050c7219240ec8267116e22ec4f189e9117206240c38119042e07ec33e82dd13ce0f7c15782a1054e04dc34286710cde153426482290a2e181426e41d981be0414122826703b10916153866f01d20bdc33d41d981be041431c83af078e19c413881350a9a145c302807500ee07ec0ec8287067e0ce412283cd0cfa1224245867f0d0a13b426484de878f06dc03a43af81ba047403b81fb05d60762160c413089d04b6096838a8233104c08c81a080ff0b0403f4245887210ec16e41e788260d9c16482c707de0c2c227412d810e02142de411987da0fbc17a407f848a036c0758041007a026c0b78097001e002c006800900fe079c32a80830d2e0ebc060811902590ebe08e837f075e03721bfc2af05420a9c1bf43af83fa0e1c0ec41e783ce03ac04b800f0016003400483af060a27a21d7c07503060e661828a8a87171964041869a86d3160415f41e7848a03ac007800b001203740f38303870e27a20f3c009048a0374006800f012e03ac03b82eb06d107664888a8b13d2243c0ec407f848a036c0758041007a026c0b7800b001a01fc14681e70caa020c34b82af05420a9c2a1837e83cf0914004830301d6003c005800d03ce08644f141e781aa025c5c081e715150da610f8a8a8607091400480d2855303a435b407f848a03ac020803d013605bc005800d001201fc31f80d308121a240c18909055101fe12280db01d600f4007800b001a002403f80d283430d9c181844e80ff037c04b80d500fe22dc45d89e3042e0b744f381fd034227941198225055b1944041869280ff01fc1b4890880ff0aa4156807e86d324440c182eb00fd0ab61758a8b121e085c0d782dc8553060c4828b7283b3076416e424581d6037c007800b001a00dc00485a307620ed412282678166001a122c12d012e0bcc10f89e88233079c08c41c98392021c042877683931e640418818825b0bcc545411d80ea062c4f1411985e627a206dc0eb01be00f401f809d0102003c005800901b604741618b71023204b20afc4dd028715fc15f412d81be02040b882c302ca108420d841507fe05bc09686390d0a19f433d84e707be08b409b86790a9a153c28b850d0b7e1714219838b07360f1c34084c309461a0a096c0df01020b0c5b880b316f1047606d817101be00f401f808100120e64156812d023a19ac0438677083e099a08ec12d07320ac415682a905460b2414680db02e2037c020803d013602740b78081001e0fc420f815f023a072436c86c30d661b4427384c9080a050c1b4844f072e0ebc36a84b1048a137430285170bca12f21d7c3af07521b3411686ce86d3101427383690da6137c30285170baa125a1f8c12d07320ac415682a90546036c01e809b02de0034004863b0c862db4273828f0b5216aa133c11902bd04b61cc82b1055a0aa415182c9051a036c0b880eb008200f401f809b02de002c09686730c721a14338866f0cd6139c1388087026a19dc2a6854f083e0d9c28b850d0af6160415f8245043a1a0413383b309921314227867d07e21a0a096c39905620aa415182c9051a036c0b880eb01be010401e809b02de020400584010a8614cc20f812d02bd14ce15882ad05520a8c14685328a8718fc36c86c30d66139c13881350a9a153c28b850d0af6160415f8245043a1b5413384c5094a1b5a096c12d01660eb400480d4825b0d9c2278009016604b41f680d48a6705bc31d87970c862db42b284e704e204d42a7850d0b020afc12284590dc6021c351440187320ab415482a301b600f404d808100160034200841f0a650dfe1bf86d88a67037c0b8815f001213f605980d2880305bc31d8b6d0aca16ac1208b748733037c040800916e20e6408cc119000d0e6606f808102e20594210841b082a0ffc06d80eb007a00fc04e816f001e002c1cc84010c721a1433e867b09ce0f7c11681370cf2153c28685c508660e6c253868088030034005809b007a037c07580db073210040408b7102e2059420a80b302591006040817102ca107c21c816f05020b740ff81fd0aca1004204c27b170a04d2200c687010e1a321ccc0df01022dc4059839887f714542e743998012036c069437f89ce0cc21bec19304650cc635986ab051e1b0a06dc0eb01be010401f809b013a05bc040800f0016003401b800901b60b0c5b882c181660e3215cc7e70fd208b43f242b38fa21f3411687ce8537143c2f44133826e10cc2a785fb0b89036e0b880df0b460e5c21b83b1076a0edc1d5815f02ca02cc14682a305520ab415880db023a030c14d82b30266139c275887882670ae41ec8133105a081c41e42b9905e081c41f42b390ea20ac41d84eb040d0a6e42f84eb10b2216c42e822d87b2) (ReplayFast.packedGroup 6 0x52a08fc25d04a6095c16a823f16fa047c09082f7026a1aec35786eb073a081413a868f04da06dc363412184ba094c12b823f0d5a1adc37186dd09d60e7414782050d8a09d40db868c823f05cc1c480e9026a1adc35f839d07220d9c27583d707c204b435a8413063e06841a1848b00e61b04003818b095e0484548411984ba094c12b823f02de193c328866309d60a3c5848b7d0cb60e7410282750725041608f800680f306dc03c40d984a603b409b82ad0716036404180e90d2e0bdc34f40d981da04dc1c58253055a097412b82d5059608fc0b786550c9e198c275828f16122df432d839d040a09d432580d9074e197411683910cbe0f8409181c481b30d9c17b80d90cba08b432f40ed85aa08fc0b7825904b6095412f81050232056404280ed0f921f4c3f784eb051e1f8406287eb073a081413a81b70f7103b612f825504b6096416a823f076a03140a0836701b2057417b87fd0ff21fec275839d07b203b20aec0e90fb61f5c3ee83d9073a0e420a0c23f0fee1f2c3ea87f509d60e7414782050fc609d40db87ba8233097c12a825b04b208fc3ad875d0eda13ac14780c516121d9c1ce820504ea0572082c1050ec2020c3e04105820a05bc1da80c50232020c3df80e905ee1f1208cc36701b21db43b3876b05ee13ac1168768820b041404180850f8504163ac80870ec9000603f80db01d6010401e803f013602740b7800f0016003401b800900020414324808302ae021433586770b52037c336811909ca13c427985d1117e1a0208cc66d0ce605cc06f811d028219e40af8397074e0ecc33d868101d209243378391054e0f8c08c868282bf19e41b380d905ee19f4116867a828319cc1d6867306ce05cc06f83f7089e105c33d80e90cde0a9c0a082dd03f606141cc813f060a27ca0a0c67304d60a2414581850cd21744199867505d60504545410582e6037c0b785a3020a030c0628397088e0edc1d587610f921fac3f787ed0106092407487c107221f4c1f182a70fe2046614582dd03ca08ea000c07f01b6010401e803f013602740b7800f0016003401b80090232000432a808302ae1a5c2d481fd02e61aac1bf815f05ba139427884f30dae22fc36a415f850a0a240de4001801201fc2d48000826b1ae407486e8825b03a435c822d0d7903b621985cb070103660b981c88003002401b800d0016003c04e809b007e00f402080db00fe046407580df02de00040ab8159010a03b406c8397088e0e9c1d983ad025a04d40d881fd02e6057c35d86eb048213ac14782050d8e09ac0ec415f83fa05cc07486bf0d7213ac12481a3045a0b741c886bd07c2079c35a413581be1b7c0d882a8825b037c09640d983fa037c0af813506ce116417b81b102e6036435d86eb09d60a3c363828505420b7427786ed0962081a06cc0e90d7e068c06c84ef0d8212bc103c917027e235206cc17305ba0abc15086c10d6212bc06c86bd03930fcc16041a3849213ac135849e826b07f40b981b10d6e09040d184590dc613ac14786c5050a0b7427881350dc9068e15782a10dce2d6c362415f81be1ab417b812d8d5e03a40d886a881db020c0b980df02de04b4348836701da0e5c21b843d088e0e9c1d983ad0d3e1a8c34e84eb049208b41c886a107c21a6418f81a1068601cc003818b0267048454540ed86ce020c0ac815702de116435184eb04920bdc34f80e9055a04cc07684f10d4a04d613c849e81db05cc076844e82670fcc1fb86a1045a1a72076c24909d6104c20e86a10d4e12bc06c8695034607fc09a868681b30924275815e8003002401b800d0016003c04e809b007e00f402080db00fe046406f816f0c9e03640ef81fd069e0df43288b8300fe05cc06d803d013605bc006800109d6092414781330ca60234142852505ba140427885350cca03b413c839b040904ce12484eb02e60a3c329828505ba13bc27886670cca0a5c2588279028611ca06cc0df02de025c09685bd0c9e232c0b984590cc609240998397086e10f41d383ad0ad2197406c865b0cca02cc145814b072215841f081c58226195a099c2f70265057e13684c902bd068e0b98285053e0b7209ac27516dd04ce32781731196116433184eb04920d9c32e839b16fa196c1c8822d07ae0b0432f411981be05bc2d18105018603141cb8437087a11141db83ab0266020c0ab813503fa07140d881a302320904124884083630a9c1be4119834606c408c84eb10ee03a442041c5850a0a845bd41b1906a03a442d41a3904a03a4416413582de072440d881d101e208412484eb072208b41f0881f102e0c7c1e6813f05e60d0a099c0df0b460eac1db80c501860414097879d0f3612ec3be87a10282092427581a3045a2dec3cf828d02461e1c08cc26d093d01fe06d80eb008200f401f809b02de002c03f823f023204cc33987610e1e096412f81570f9206c43f74133847e095c12d825d0d56195431f82450da9046603f823f01b603ac01e803f013602740b7800f0016003400481330232192431c808302ae02143358677023a0714138827b0ce206dc334411d89ce122c3424119847e05bc04b83b504b2095412f8295026a055c042821104ce04640c489e282330b54169811d00ee04640c48a8a82330d9c175833f031204642278907082e2a3c15c82b31522081c1c787d8823b06dc08e42118f96))) (q (q (ReplayFast.packedGroup 6 0x2d3449f40bd88ce11b440540818102001c08f806d00b213cc277888309e22214272844708720b6c16480b3016205843d38169017a1d141f5827f027a153c28685e7097e0e6c1ca887a817b13cc27880bf017a12aa0abc3870205050616a82cf059208dc0c980b504d206fa08fc4ef010213cc441824f04921b6c41880b9000d046e18882f081db13d427981ad08b901b6036807f09ea13bc44084f1110a0b3c16c81dd101211a4040843905b60b2400380ed0e8a02cc058891302c21e9c08480db10c90206036807f09de13c444284f511020b641678081003e07744048469003222b2082c5150a5d020600f803705aa0b6403684ef01021fcc0da807f09e2221427a88810896110416d82cf03ba02bc404862f08d2234402f80990e8a23940a581e90372046c0484081806e01b403f84ef09e2221427a888108960b6c16c82cf003e077405788090c5e11a449288d102f6017c41880cd0e8901b608f8141004201640bc84f309de220c2788885010218bc036874500fa0fac13f818310620924062c16b0dc101b60a0802100da2daa040c21909de05bc0a0805902f213cc44184f1110a20c413c824901021b6c10a85790a1e154406281050e89031627984f1018a12aa040c4f309de220c1d1824909e2221413c84f511020d8c0fc816f028201640bc84e508720b6c16482150aee1434293853b0b02027c07e82bf0102037c0ab81650f4d05062778141043220c20acc4f509e6069c22e413b827624f20a0c4f309de220c12484f1110a09e427a888108960b6c16c82d5059211740d981a7015e08d4317804b02de07e41b184b312aa24fc110822a827708d409bc22700950476172811d02f904ce2a785fb0a75048628885da8187005c0ee4073802e001a025c04b009b13d4279845a8097030c27784f309ea214c278885700960134424846700e6040c4ae845d001e12ac0ce820f12a208242b6821909f224942ac817e8207009c17a407389de13d442984f110ae01344248467009600dc061844b05b60b6403980af11a218ac0308103019e1ca2039c4ef09ea214c2788857009a212423380728183007c003407180e2001a026c04d01860c9c225844102420bac060834a8243012c18080c309e613c4255820f12a208242b684f90b1a0484182895c8243003c17240c1809a01ce27784f310aa13c442b84e5003e050400380c1017e209c3948249025901360258037018613bc27a885309e2215c225844108d201343ff81210c5604cc1a5805900e201cc394813b109604dc0a0c4ef09e621541d186c10176001a09bc4f109de215c13f83eb09ea214c1b181f902de13cc42a84e505b604da09dc4f109de215c13f83eb09ea214c1b181f902de13cc42a84e505b60e7409bc4bf0bce17a4286850f0a9e14a42e3813b013e10cc0838153010200fc3c2413389de13c442b804d09e6215427282df05d6212c1ce83e3097e179c28685b70701040e27784f510a613c442b846701862344030872900df03b4003404b818613bc27a885309e2215c2258441026e11a423387ff1092013402581330696016403780730c561ca40b781f907d609fc08185270a1a153c09e404d89de13cc42a844705aa093c124804d0d82209c2d180c716a9012e27784f310aa212c1ce84f110ae13d4429813708ce212423487ff0186139416c82cf097e17a428785290096048431581f90956040c0ee818308b9012e27784f310aa212c1ce84f110ae139425f85e90a1e14a427a8853026e119c42484690ffe030c22584410096040c188834a82070164037862b02de040a09bc0c3061a22b2026c24d049e1f7c02686c0809707dc0fc87df009618aa099c0c309de13d442984f110ae0bac4248467062222b2081c3630145030e23284ef09e6215427a885309e2215c27284470872120423f80c3084e10b41cd839d0746213442586c1018a1ca413f84d7072a17e4081850d0242175c31581f90931030e23284ef09e6215427a885309e2215c272844b05b60b64061872902d60fac13f812d09ae0aec126824f0bf218043ef86c10a1a144c2eb8555093204f41af836300b2210c315804d015d030e27a84f108fe120423284ef09e6215442984e5026612fc2f385e90bda143428785130bf2176429f80c30d8205b40808037024218ac09ac1f906c61262061c4f109de215c27280c50186212c41383e304f2135a099c24f04921b040618826825b09fc1f584bf09ae179c091c5fb0bf1048622582db05b201bc057411f89e613d422e411d8ab604662e08592822714542a0410587d604f2076c44105b60b3c059814a81d702c40b040db859e0b2413440d989ea13cc43e8467111902761bb80030b62174c281409b8be2146203fc4f509e211fa03cc1ff030606d2020c04104e609bc38d40418e2a09f439b403f859210e40b14001808200f401f809b013a05bc007800d001203ac06d807f02e6000411f82d501da01e43248673010602143358677023a0d9c5be867902be0e5c21b843d074e0ecc33d868101d208b4337867d04a20e441f08675063e06841a18073030a04cc003407981da0b2c11f816f012e095c129825d01b20464042811f0d661b2c35586d501d213ac3678331020a0484366839d040a09d413c86890dae044c1fe80788243105c16a817307ee0e9403c8365089d01e6165817300f2) (ReplayFast.packedGroup 6 0x32406384aa80cf019c27984f109de13940b680f501d6225c066863481eb019c27984ef09ca1d5430e80cd849e033409a40eb87d609fc26b813901b71804067c5cd0aa903360b684f309e213bc2eb85d90a1a143c29e80fd084e0e8c44b80eb0ea902f603384f109de139430986470de205bc1b181f907d609fc24c81db03b101b6223843900da0e5417f406d88720b6c1648355063e0594094403f859e0b241348441059e0b6c0a584ef00da06f40df81c1017e0c9c01f808f01b6074c067408f817a1d4439c810f0e1100fe225844108720b6c1648161007e023c06682ff05f60d0c07b82ed000d036e27a84f311762424008845d08b606741808305023a2442067c06d017e112c2208505068d02f605e8795021621c2066c3550649032e175834a817b043408487b2816f09945a9406f860e0142033c4ef09ea019c3a980b700de01fe27984f1019a033c2554067817e112c05b807f08820d1c23284ef09e613d444982d905920b3c16a806701be02f45bd86ef049e0e8c278889509ca04b205ec4ef09ea00dc05e888701961bbc278889507d609fc07a84f311260e8c06d40cb81ea01fc27884ef09ea225413f83eb02d602dc279889309ca112c22082d9059e032c41981390aa2155428785130af218040b184d702f211940ee811e81eb01fc03380df09ea13bc220843905b60b2407a40bd80fe019c06f84ef09ea110421c82db059202f407ac10702c21ed408583d1111d02f627784f309ea224c1ce84f1112a01fc13f83eb02d602dc22584410272154428785b907020b7c1a180be80ff01fc05980bc81b705ac1278101026604e205ec15f09ea13bc03f810709e6224c16c82c9059e0b5403380df16f61bbc12783a309e2225413f83eb02d6139409c80f50a9d02ee013800680ff0c4c27a84ef00da223c27784f5059210e403380df05b605843da8407021613c444a827f07d605ac16781390a9a145c2df83c9098e09a4439406d888210e41e7406789e213bc27a889507d602ec28684e50bf2019c232827f09ad019e05d850d0a9e04dc03f84ef09ea02dc16782d900da0774405844b00ce0b6c02f81c30c6623ac0578b69037a02d406d407f89de13d405d850d0bf213c444a827f07d6139426b406780da02dc27a84ef05b20b3c040807f03ba202c05e806711a101b627a84ef09e2225413f80bb0a1a17e41f584e500da119426b406d80da02ec28685b709e213bc27a889507d602dc27988930896110405f834b05be0bac5c48886823f0d1c05e808080db01b40d9811e82c7092410a406d89ea13bc05d850d02c6221c2fc854f09e2225413f83eb09ca135c23284ef09ea112c16c82db016e02bc31984f1112a0fac0b58441038a018403683870695058e27784f508960b6416d80b7015e18cc2fc85b70a9e13c444a827f07d605ac279889309ca11041ce84d708ca07141c0806105be0d2c036413789de13d4278889504fe0fac0b5813c817713bc27a816b09e6224c29d80bb0dde0e8c12780fc817713bc27a80bb026e20ca05dc53b09de13d4279889302c61bbc108839d110e02ec0d0421189de13d427988930492179c27284be82c709240b583a301f903b60b680ec816f03cc05b40eb84fe076205bc4ef09ea03ac3da80b70dde0b5416482370096038c27784f309ea224c223843911fe0e540b14207857e03fc2c182058bd614f20fbc01f04cd03ae00f8007016603aa0f3c583057d03ae21c82db059203aa07ac50d0bce12fa079c01f16a903c629e85eb0a5102de0f380c109ea13bc279889301e202dc07a80f3016a1ed43a98889009612d448b810901b621ca0f3c2d905aa0b3c1648b7b002e001c27884f3017602e425541d989ca112c220854f0bf2071426b805908ca0d2a0e4c5cd0a7d071613f813c837313d42788480836310cc0c2c53d0bd6171a0a0c5110a5504de05c818481db0404099813c80c7055c031801901020b541648136817f055c03180ed02ae018c00c808109ea13c40ae804b08fe04ec5aa844708720e540a080be82ff02c40afc019000d057616a82c90469050627a84f309de057a09bc007016208dc0258137065225140ae895e826f110421c815700c6006400380b3079e0c8c0e2894880c7020427a84f305aa0b2422e845b060201fc0d8817f12be018c0ac8235026e24c2031c95f12ba0b5416c81b500c6007c00381410162012c0aec22911e502f627a84f109de02f40ae889482ff067404081b9041e08640bf83290392018e16c82cf03ba02f4031417f85b20b3c456897f124a003c0bf855909f215b4105826104ca244c0598007037a007c0ee41b9833a13cc27884ab06f206e4456897112fe003c173858d09f216b41ba83b9077e0c8c4b341b9810213d427884ef065e0ca40ec801505ce164c284855b037205f20ecc1c9118200940e241c9803e0716220843905aa0b2400380b301620f3c11b8323009625ac11488f6836302040d88944837311ac23688948363110421c8951065e0ca44638949003e0c8c0d1c00701660f3a09dc95112f60b54164813a834303240034185818e001a0bdc95f065225aa0afc15f08ce224c0b1c4b51111057e27984f109de225c25a888a82bb11ac406406389e213bc27a889508960b6c16c82cf015e077431a880d00c611ac46840bd89ea13bc05e411f89ea13cc23140bf92aa)) (q (ReplayFast.packedGroup 6 0x5dc0ba8019009d07ee0f5819a838f0a940e341b5883206861558220830b06ec15081bc82f7126c24841458936120a046c03116c217cc046859b01dd008e01181fa827b008c0a2412d804604b206cc023089d031e01182dc80ff0ee41924063888e1ec2026c10b0e6d00fe409881509862042011c3ff007e008c0268b551205008e01f8023018e258a011c03f05b20b5416782c9004600944944023807e007c46b802300fe070c06c80630239036627a84f30602116a031c4f509e6118a011c03f08d6104c20a802302790136026832700c601fc01f846b082613cc2788441087204f40fb891907a225e41e080d882c70a74154404d818e0134180803f12c60c34458802d076904ee30382a880c7018c01f813a82bb1d0c3d2810910c1056637a8775021a1dba09dc4ad1305020600c826680c7112c220841300fe018c063834080ff104c4bf803f89ea13cc22d845d061a0b6416a807f027605640ae844b0882104c063834108d613c421c83cb007e0efc2368975010206d42618846807f05640ae844b0882104c063834108d606140b1803f065205ec49882271289061616782c900da09a209dc46b082613cc2208439079625c41df847302b225440ae897b034204ec427803f095e0612239c4f509e6116c186845d05b20b5403f446d882625c4194895a88d72cd459b893488c7067422e444790de04243a74415882610544bf416389e2020443f84c502c510de00a82e4816f0f0c05b443389861e52216c1d10042061a215c02705e110564b7832912c5104e0638412823b005408e441387fe13d4278844b0882120423f840983ae0d0a124c249050910060ce8b4087ff13d4277835309190dfe1bf859087fb075c0dd43fb824609121fbc3bf06ed0fc61a68316849b0efc16842498242182a0b7c16f049a09240a0820501420aec08043ed80260b6a143c03105b507ee14381fb05b90f8601582da87af233c46682dc8733110c226817302ee0d0403b42e185c2163c5ae8319069a0e6417f43c985360aca117c38f045d050e0a182a8878f0ee41ba43b781662a62170c2e106020bf41ccc38907310ed600782c487670c041c482fc8763069c0cb43af801e26d2165c30505950656215819487230c441c843ad801e00b427f439d805a0b6e27f82c516ba0b6a1cbc20d0ae20712184c35106120bea161c229041908f617d839705f908e611e82c304710e6e1308b4a86d70dac17442db85b60c620d5c1ab032d0e661b985af0b5a2d7459d831905b60b82168c55f06ed0b161b582e483cb0c74291837483530b1416881e5035208dc0ca439786ae0e520a2c12902e60514227422f845e00d40774393860a0bea177c02705dd0ce60cf833887230074179438b8be603ba1bfcb5706ed09f613e823a86fb0c1417e436d802a00344e0436b9676000a1b3c02b0a0d0d7e090811e815b0db40564217842e062a1a7c5e702460a3a1a3c09900d10cfe4d0800f14b50ce6006817c8667068c198c59b06390c1e1e082fb05fa0d341c4831d0a46068a181c2fb0b5e0bde1a68b5d06390b9e016850685b70c04165c34d05f509660158099001613fc12c8068858300440be42bf897218320d1c3c106ed05b61428121049905ae1f781a281b705b406d406782d6019a062c277018904de1cf813681bb13a406e42b984a60df2159c4eb097d0ab627384dc8553139c26f429789d612f214ac4e909a1028e0b780a2813f05bc04f410182da040207ec16d01f903fe0b680fe851f13a4269428d89d2135a145c4e9099d0a2627484d4850b13b424a427d8b9a155a115c57d045509e62be857484eb15f42a5426b8b82152212fc5c10a3d09762ee856a84b7174c2a342598bc6147212ac5cf086509362e484328493171c21942458b8a10ca11fc5c3086508ee2c382be845b161415f400389ee000a115c50b000505a627d8002814305bc050415b82d2056a099c177026502fe01180be844700945b540bb82de02ea09ac4ed026901e612b8078843f008410f40a982ee02a2053c177014d02b60bb80ac815705dc055414b82e6052a0b2c17102c905860b88160844313bc271421589e2136a108c2bf08660fec2c44201857e162c2c441db86b20bfa0ecc1d7037907162818002837307a40cd418584c22d4a025c5d30be900fe0c2803f09e2012c0c284c510a106d649c82271299068649e897b044e25420c2c4f1009620dc2618838807f1324263803e81b30364448416389e2020443184c310c104f646b832d12fd0226043862301121892043c085010e1de209cc14d006202340018b430a4904de0b5824b020104ce10080aa825b0dac1f7844e823f13b424b40dd84fe135206bc0dd000a035a08dc025031104460b7806107d204f207ac16b04f6017c09e40eb80062d8c08840db849e0e8c219818501f9033611b819a819307a40df40c7860a013205fc33900ed02f62e6852c817707e41b1809e80ff2cd40da403f807e13c427782db08720b2400f81f7000e02c40b087b709e213bc2798897088e10e416a82c9072a08dc445804b096a03a447f406787d6071406d84d6807f00fc03380bf016602ec03f40af803a046a03fc44b088206e41a5406d81662d7a033c03f020e112c22082db05b20b3c05f80b3000e009403f8019004e0774057834308ca01b406f80c700ce02f2063c4f309e2) (ReplayFast.packedGroup 6 0xaa4304829b026e11ac22a845308e61c3209bc24f07460aca08fc5df023d036e0b981710931030e0b8817301861e3406d886b026e0a7414c808f090e204209bc17301861cc40b8878d01b621ac1e4844704fe0fac0ba86c9026e21b41d1824f051e05dc316803f02ce0554047840f0552183430784b904020d6c0f88867091220420aac1770c5a05c43c68167090e1214408886703e210341ad821082a3103c0b1414f869e0aca06dc17501861b2409b886d051e05cc39881770c5a05c43c68167059a110c06d8215088d02ee0a7836303f2084411d8131017a072405d814d01f9053e0fc814e81b707e41d1824f04fe036c0a7c15502a208ec0e480fc81b709fc1f5836303f20e8c1278211029e036a09bc28f018605d4364817302ee18b40b8878d007e125c09b824b048e1fa4414845508e221ac0478363081e05d436481730e6205c43c68167094e1294434844707ca0e7c12b428f807e226a09bc0c30952125c15f81750d9205cc39881770c5a05c43c6803f02ce08ec1b481c9024610bc3f48043026e0a3c434442f818612a424b82bf085d12a60b8878d02e6126614e82e2892f05cc061873102e21e3413b827f10521294223442f82ea1b240bb862d02ce08ec217845910b910be0e483a109290a3e251844707d60a3a15fc1770c5a07d40fc87e908aa21aa061c03f02ee05c40b3816f018604241388623057e10bc213839f07420e8c3d5879f0f5e0e9c2058469040207d40fc876b08ae1eb2234c171049611643b5440b82e2180c2518496874f05c40b9840a857f05c4061810902e60afc3b582e302de092c0bb81710212188c138816709ce0a4c1d342bf82e2030c084816f007e0afc12782470f5e1dfc22a87ad052f05c408481770c4609c425282430f620a3c14b85fe857f05c40b982bf08170a4c171c471011d0a5e0908296857f030c084846902ee05c4311803f02ce05cc166844305c607c40fc87790f5a115c24484870f3e1ea40478361081608541548243057d0b8e061810902e20b8c3bf816f02ee188c0b3846904e2079c102823b092a033c10085bb0c06126425487ab07ca127a171c16701860424234827103ce08140b782e30201127e0808111070200e401e82c48933030c1388109007e05c41218497851e1ec224ac045020111a60b884ed09d61eb422a87ae85c705c40618109059a110c17184e9042a1ec2171c0c302e204240b781770c4600e401e822b0b2a01143cf820f04e200fc0b381730476033c088815d08d21eac17182eb85d62582234c17302ea0de406b43a7808607d41d38100818705cc06183c90e9d0ab625682ac8793110c1668214818705c40b98701052205bc061874d049e0e8c0b98171007e10ec16382210792023a233c2010bde0aca1e4c17102e61c0420782a907921822061c0c302dd0c462538748818700fc4be817302ee186c0b884950e96119c234815d0e32030c457804500861cf422c8712818705dc226844302ea030c22c831116ce013a061c177059a0b5c0ba805700a206cc061449582e605dc30d817508aa114c389847380ae010c457447188760b1c110403f88760b1c110803e88db05dc0b8861f03f21e3a235c17102e61e440858734809b05c40b9804c88c705c40b981750c7a042c329427d8e9a04243d7424382120fac3d8416f82e205cc0ba865f0212191201fc443059a08540bb817102e605d404784e7089e106c3c6862d10de1cc4364840f07d6090c0fc81f503e221ac3f4803f08aa115c244886d10ba219c1d1804506c202140b7424382e61cc422182cd042a21bc1f5827f02e21e34207829d02ea1b240bb862d09ce059c12182010c1e11c413e886b095a21b4229885d06c20e84108427d82ce08042f08177052e18b2121c1710f1a103c0ba86c902ee18b427381670496093c3f4886d08aa21ac1b18459023e21742ef83a10971056e071824304fa056a227c17102e613242628062883705c40b984c3009b01343c943f3861a0c1a0a5c3f30295058620d8160889707b40df444185d20f0c48f443f86ca0c92210c421044110e613081bc8583070c160441f85a605c41638175046a03e220ec45111d910561c78b52812705dc0b88092882705dc0b8835501250ffe228893687af0b4c16682d7058e0f5a1dac01f00ed0e9e10281e686df09fc147434986f20d1610780d685d30f0c1bb42dd861a0bea153c055009e0e9c1b780d8852f07e41b1811e81e3093c1d180ff01e20282128c24f052d008e0cc82a704a2008a150c1d1037907f60e881bb037a06140fe428183a2074c1a541a1883a0682096c321064a0bec17f8411025907f601081d1085a0b740fe818a83cb0efc0f2425787f60a3a099c1df0375014e0de81bb030e062c12b82810541006e00d81b3030e014c1848359026507f614081fc85430a840fec1fd018d095e0c58257030d0b760e88021085a095c0c540478132011a118c349087e0d120f4c1e904620322141c1bf050606ea16cc1eb037504b61d3812c85ab0c742918376859f0d0c2414253837e08c60cb81bb053e094c167416583d60b5416c82a302ca06ec0cd819704620b3a16cc1eb037d0b5620f842109250b3e0ff8283018d0b2647488a1034b05dc0ba801b034a013a155c17702e20242152c2a505d102460f48090854b2d641ba426783da05dc0b88090844f)))) (q (q (q (ReplayFast.packedGroup 6 0xa440b380bd83ce0a6c0ba817300c21914389873d08b204dc12b4067813e019c0b980610e6205c4380829102ee186c0b380a1017a033c12b80bb094a1c7c44d826d0475033e0b9817700c2186c03381710e0205d432282d3058e03c406f80e3046e1c9a05dc17502e601843228247094a1c7a04fc06702e60184095817102ee186c031809f07ce0f8c0ae8749014602ec06e80cf014103760ba81730c8a05dc30d8045007a00e439e82c505d5033e051817300c21cc40318273007e11942938123052902ee030817302e21c040bb861b010a1d1c041871d025611c404780a300ce1cc401f846509120544124827c813f05cc030873100c605c4095809f098a0b8a051c43b058e05c40b9812b00c6018439884c50442023a04fc17300c21cc413984e900ce05c4380829102ea1914095803f08ca059c14486010c060804127824704ae1c7c238808f081e12e41cf831080cf05cc030873102e21c0414881750c8a05dc30d812b007e11940b3843108520d741b1835b02ba09f43a3847b08ee018c02080670512180c100824b049e1c4c043c45504ad019e095817102e61314242808e80c304ac033809f00c20e9c043406182ee05c409580670212188c01f817309da13a413e87b108ee11e43d2807b00c2226204fc17702e204ac03381090c4607c40fc877904fa121c0bb81710256019c084862303f209f401f817303e6056423d87a508f2090c031827108ca028c06e8601019e0442043c1710256019c084827102de059c0b98087084e0e7c1d183a10f56095c3cf847108d2023c100840b0946113a043c1710256019c084816f02e6021c127824704ae1dfc238808f094a113c0aa829704f9021e0bb81710256019c084862304e200fc232816702e608b410083690242180c18a80bb013e021c108824307d2057423b816304f9021e0958067021205c40bb862304e200fc2328423050a09f407a80630512028c2428487010e1ea207ac17702e204ac03381090c4600fc0b9847901ea056204fc16700ce09c41b480bb045a04840a0817702e204ac0848623007e11940b9809f00be01840ac815d08f6053c13e40bb82ee05c409580670212188c138803f08ca05cc1ae836302ba09f423d815900be071a033c12b05a605dc0b8816702e60b1c0ba878d0d9218b413b806704fe095c27583a308e2023c14e840f017621ac0988867091220440f88083045a056c12e824503c2063411a413182ce04ac0b8878d02ee18b40ba86c904fe095c27583a300ce09dc0b9803f08e2023c14e80bb10d6103c232835b010a04c40f9880108f2018c1f584b90c020a32098c22d04220504098809e84ff04ac254806704ee05dc31681750d9205c43c6803f08ca059c0b98471011e139c0aa886b03f202ec1008427073e180c434828d094621ba033c27702ee18b40ba86c902e21e34095803f08ca059c0b982bd049e091c12b882908e2023c20784a5094e018c43483eb073e0a34033860100be018425c880102ba0d8c23d886a84ef09dc13f886f094220a2159c28d06ba0fea154c17302ee186c398812b007e07cc0fc871908f209f2147c47708350a2e09582b3007e11940b8817302ea11c4047828f02e205cc37c829d080e013420d83dd05520a2a159c03f025611940b88173021a043c238808f0992101414982990e0e09cc14a82a9827617da14cc17502e60a3e25184a501ad084e0b88173025611c40478701052205bc0b38263089e0994252871f048e0da43b8821284fb05c40b9874b02121eb212bc12b04ae21b2031c12b02e205cc031425782e205cc13e4245825605c40b988370f02042c39042158936116a095c17102e604ac12282151215091601f843b058e08840f5816c842b05c40b9812b08a224520c7c17702e21ea43188083104505b624d848e82c707e41b1818f029d055624d803e829f07e4142411383f20d8c0b640db8366061a061c1eb032d00fe01f817102e604ac48a817102e604ac01f81bf03d6114448540a38146131c26287b2814710cc3c6403f82ee05c40b9803f0186028c087810d0c2a036c38181f906c6044c238808f0526058a089c0c302e205cc08f40db8186028c086810f02e205cc06d84050806023c24286fe81b7030c051810f021a044c06d817102e60f24383827307ba13a401f816704ad044e0b8817502e618dc1d083a30df6114c38240db814605c4061810f021a05cc1e4870704e613a40bb861502ea18dc01f8167084a0d6c1b086ff0df612142448453011e1bdc382829303e2093c0a140cb82260402051c0db02e2030c23180a308d60e8c12781730df20f7c01f83c9009a09fc0a740a3819605c406d80c302e608540518155023f101417140cb82e205cc27382e2814705c406d80c308c60e7c1d0878b0f0e032c229846d02e21e3c10a81770c3e11643af8043014602f408f40cb82e205dc30f81730df21134221805900c2032c3c4421582e205dc30f81c986c60d843c784530f0d0556061817102e6036c37c83df02ce12e412282550c020c542d28113018605c40b980db0df20f7c231803f02e205dc30f81730df20dbc3c984a3094a1e2c3bd824704ee125424f40db82ee05cc061810b0c320554399836303f205c4238808f01b6101c01f816385520d7c305415582e205cc238808f01b605dc061810b0c32101c231803f02ea) (ReplayFast.packedGroup 6 0xb7c0954075825e01d20dcc031058903a608b80e9041906c612d81168357077c0464125889607b41ac8125012904b61aa8413025904ae1a980790642110c226817302ee087c1a54063825a04ac0314183806204c207ac0b3120a01e2063c0c7073203d20b0c3590896076c0f6809505460582091c225006a053428381690ae6048c046417d871202720b7c0310455059e1978165838609620b1c3c1167d05760598a8882b702cc0588a5082b302c453a415581662a8205ac0b514f9054e0588a6a82a302c40598a4e829f02cc54d40c7818e03d2062c241018905260588a80828f02cc5574143816602c452941418162297a09dc0b114b904de12f855a826b09842254133816229da098c36b04560c9c2da83c7064503d60f580f50376065c0ff81dc812f045c135857280eb025c03a412b83be0d3409c41238a620832063c0c703d606aa090c0b114b1047e0588a64809b0aac026411d816229b2089c0b11341013e028804f0602067408e4111864a0c841dc83270549043617b82fe821700d45a2410986520b6a056c325064210441f783ce80fb01d4056807c80ab00141868054820b05cc0bb80748203052403e40ff803e051c0ea8074818f03d40f58087033606fc14f80c681430cd405040fd835a0662069c17502e6034a07ac1eb050503c60f5806281db0f0418d40dd845616d40d140cf87820c72065c1c10265032618682fc817b0ca400a803505b502ee01a822a81470d4c190407f869a01fa050c33b01b1027e1e78036811f0c9c18082c4810f07340f181ba810b237403cc353025901061cf80408037006c16e406780160d1a031c253033501861c382f2809b07a40dc404582e20592021c1eb092500fe1588420807b126c22e403987aa10d41e9403782e205cc09582e300c204ac01b8039021a05c40ba8173021e18dc12783a302ee1854275803f08ca059c2648405052600f438383dd04e60a243008603097208041ae836303e61bf4381847b02b100f601c8293006e10142648061025604340b8817502e6043c31b824f02ee1854275803f02ce00f41ed86fd08ee11f4381815903f209bc0a1403d807e04ac01b8039021a043c01e8293080a1324030817102ea05cc31b83a309d6059c11f8607055900f60b9817702e218541ae83630dfa11dc381403980c213ac01b812b02ee05c40b3817308c60e8c127803902160f7c30f8471011e1014042803702e205cc0958039021611c4047840502ee187c1ef806108c60e8c2758167007a0d7425c85ed010d00f601b812b0072042c0b88173007e11c4047840502ee187c1ef806108c6093c1d184eb08ca1e2401e804308f6056413d805f01d9010e0b881770c3e059c3c7836300cd010608083810b4a14ea01ec1710f0e05dc30f83a309d6010c031875e807304ac01b846302ee05cc30c804d008a00f401c872b00820f6c1ec83bd0e5a0b14175872e808300dc095817102e61be40bb861908c600fc238808f053a101c030824f074613ac0b38079013e17b42f784b904020d741b1872d0e6611ec23b8040813f0e8c043c4ad04a101e60b981770c3204ac01b8463009a011439580430e1a07e422b8732809b05c40b9812b007e11c404780370df2101c0bb861900c2118c12783a309d611940b3809f01421ccc03c82b703e61c5423d84790e5a0acc026407982e6059c23181770c3205c437c840701421ccc14e807906ba021c147872c814307e41b18078813f04ac01b83bd077625da03cc07904aa0414050408782ee05cc30c846502ce10a41ae872d08f611dc020804d0402180c144406382e205dc30f816708ae018a042c04506c2019e065825480c7044c3c74061806e04ac01f846502ee05c40b3817302ea018408583df021a187c329879100c6116422a878703921e3c1d084ed026a177c08f84b880c700dc0958061021605c4086879102ea194c0bb861f02e61d7c02184710532023c20d8227115d018601b812b00c205c40b9846b021e1c12030c28b006f04ac0bb817300c21cc430d803703ea07e4389827d010e018401b812b02e61cc40bb861b03f209f403381f50e2607c438e82bb02e21c040ba8645058e0e8c03180ff01be038c15c872680c7018401b82a900c605cc0bb861b03e61c6401f812b0e6207e413e847b0e860f9c15b84650a76048c051828880f305340a981b101fd019e0b981770c3607d438981750c8a011422b873c806f05c40b980610e0205d432287310256027c01b814d00f20ad4136871f094a095c1d180fd02e6018401b81710e0205dc30d80830e3a02143a3848b0e6204ac047806702a60a4409d853880f305c40b9812b00c2027c01b870102ee186c041871d010a1d1c245808f09ce0534398829102ea19140b38079017a095c05d81e7040a03fc1cf84a30e9102f61d1824f040d01e60b9806102e21c040bb861b0e620a440ba864502ce010c02287130e7a116412b84eb049e02f2033c17300c205c4380812b0e620a440ba864502ce019a01bc17300c21cc409581710e020a440ba864502ce00dc033c26308e2023c273821304ae0e8c1278466806f05cc030873102ea19140bb861b00ce00dc021803d00721c4c283855b019e09bc136871902fa1c7c03c81830192236a067c17502e6018432281770c36019c0218713008a1cf422c8257049e13ac39881710e02)) (q (ReplayFast.packedGroup 6 0x1fe112822915f901d6063808f020e01d403f813315ce022c0568b0e811702f405c407f80fe07c4047407f8246031c03a808f04922b9401a80b9002a03dc51e814d02d217cc1178b1280eb023c06380b9009a01d40998a3f048e01fc5874075811e041c0638249024602b403a407f802a00c40a684ff02d2000c0d58545169206745a081c1037606f40ef826100fd01d602680b9002a001451e8031029a13fc0b48003035614845a4819d168207040e181bb037a077c130808b01d601d45044123818e023c12481f102b1023e06381390282031c0ad80350172005404780c702b6055412380f7024504e6063815b0172005402681230062091c0478154824702cc50f40c7828e04e4063810701be02e400a80ad01ee08140e68a4502462bca0e6c0b9002a08441238a34828f04e406380b9002a094c0a3812d04a20732129c139018e091c07b81cc848f0ca405c8015050d076e0598ab48273031c09c815308a2050a09cc0c70271050e0588a84827302c447c80f0818f04e4228814303b604e4114838f049202dc0f880c6827700c40a6813b0389031e0638af883b704e422881430492041c05681b98372076a0a1c13908a2091c0a180b9002a094c11a812d00f2023c01888dc84a7050c06f8204848f050c06f824704860816078820503f5050e0a88253028601e41a982c7087608840214253848e03c40588900827302e400a8253049204e408380ad040e095611f8b2c8273094c124825503e2094a03fc13900fe045a12acaf712d203c2129c1ef01720054129803504aa023c109425584a602e400a8329045a03dc0b0425384a6095410942578616130422d4255817200540f7812d04a20582129c0f503de02e400a8329009a0a1c0b0423f806a089411f42518062023a123c3bf048d093e0598ab884970f0c13281b1806205340d881c484930f04123c32901720054122834d062e165c2ce8b3b16ae0b941d98376848b0bec17f830107120dfc21b424381662a7a11ac0b3152d089e0588a56842f02c453c420781622a0a0f9c0b114dd07be05980b114a9078e0598aa282c302cc51240f581662a7205cc0f503e202e209dc53701dd04ae0588a6081eb02e407a812b0171044e0e78216818b02c411b40b9822602e4062813b03c6058405880b311ce03c20f1c0b90226031409d815102c302e408980c503e607e40b041b9816223d407841618276076a0a0c0b3152504ee09d81f9065207cc02a80b303c626aa09dc1f9000a02cc0f780f7152e27fc5198013065e00c411581b90b6a0c0417e838905d22be208ac269006d031e4b680f0818b02e40638121027604541948163060e0b842cb859d06020dec59d825b0ae20b9400980c504ca0502062c3c1018a0582063c11308ca001416f8207018e0722103c0b9040e044c0b1859d16ae068c1c78ac3124e03c2103c113124203c455f41e3801e0e72089c11303c604ae232812a83e3041c05641e38162078c0f8811302860ca402a82070166267a0f8c1e3022602e40f980b108a22a0a0f1c2430172044c0f182270652001411a83bf05a20c6c17083890b2e0de417e8b1103e1090e08980b901be078c1138451044a02cc194818d08ca001416f803904722ae40f783bf0462211211dc1d1044508d60598aa4844f1144109c0b31565078e08980b903c607ce1948163060e0b842cb8b1106f200140f8c219044606240e08475099a281a0f1c0df031a08e411181d103c6119416f8231020e00e41128451165a284c1e1832f1089078e2288b12832f07440c541418162298a089c11301ea041c08980ad86a602b417f41138172050409d8329022a0c1c103830d022505060a08451029105861068b530ae60e242cf83f105fd05260598a90828302e40a08ac9078205840b1859d16ae0ddc1c480c9136d050605c822502360f040b081630b3a15c45ab820d06ee09941c480c9137d046e2288ada822b02c408a40b98172050408d80050291046e0a0811b0172001402a8227001e00b4047414183e2046e05c8005042602e4002811b028205260a98023016223e20a0c00502c20154113411b8172050456081611376042616e830d035a065c244845e817302e41a98079046a0b7400788aa817302e40a383290212015410381f2821302cc54740b983c602e40a48329040e015411d40b98212004c007824280ab06cc08d80b900a9090e00d898d115607f200dc1b3061a10b400d4109806a0424120c451165108fe132839683c705045658ad9006a0894194820713760b74064834d06b20e240f1423b8162269a109c21315b108d61a98079011e0b7401788aa845b00cc16d408f86a60bec0478320844f22ac01189c4842725940118af2842300d40844207801e00bc16d4205858e0b4c11b420188a22b920ffc35905b907e60d380c280470ec40d381890046061a0fac11701ce08320f9c0b3136107c6491807883df07f40e88104824b0d640f7849081ef03dc09240bb81762ba208ac0b31499031608a80c5041507a60028b5503d1076e0588a6881ef0d640f681db01ee02520f4c8e900f1079e00989f483c70c645158599029a0e2a0f0c225072d0586007802d02110496092816083ab248c03c8ad8839b02cc51141ab8332065c10d81aa839302cc5434097812e08320dfc3c1037d071e1e0822b037f16d42d083328257) (ReplayFast.packedGroup 6 0xd4c021411182e605d401380b1070e0352047c43b011d043e1ff8972820302cc094408982ee05c4044818e81ff10ec0b8817308860f2c09440fd85a60b5c0ca403b8076027c029894a81eb027c002804f124500ee0af803a80e300cc01888ec80af00540bb8175058a000c1808b490802015a034c02f024100ee0e082df089a110c14080fd01ea0ee418f8071059a0b5c0ee847b0076228c19382fb060210dc17f859107122d5c1bb88aa80770c9c00780ff012601a401d855b1682067422f8301058a00ac47140ff85a60b3416b82c71256096420988da80d3003c0b9817502220de401d855b068a060201dc00f04be04642838437005600ec03488b281fb0b7c07bc44d088610241a040f582e205cc077c129006e0b34163826881db009410c80d2809f05dc0ba804e81d70e0c1c280d881bb00cc28340a1820a036405081008197032c06e83c107862c8206ecb25078a2c72065caad15520efc55340c783a60744140843f0461022e0458aff15320f14579408b81160f0c1df8a968117022c54f40c586560c6a04cc10f013102de04f8b5e816b04fc03e4099806a0262020c3e50081029e05a8aa880df0074037409986a60c9419083b9064e0274162838906020be2031c35305f501160e982228073027c1c68039071e08a405b813b018a037c026804501d62672022c2dd01920c340d6841708c20ea41ca403981be03140d48107013e013406580630072031c0a6824b165a27641e080c1014e285c02280990c45031e52380ed1495018e063824b1302018a063ca4b018e266a065c0c901fa0e2410d811c818b031400780150026002404f80cb071e08a405b80ee819703dc10c80fe818b032c1c78229016e04ec2288a39025a2be41e081350189032e0658b03078609940d88a37025a03b457b40cb806a032c06e80e904ca2b84596822b0b42058c11181d31665037606e8225006a067c11f8b2d078208ac0b485a10aba058c0c8831d1666077c1a6817a81bb00d411f89d9165a03241c480dc8197089401a80df0472041c04f812d023a0e24064811f019603d41bc837101d2098413281bd1302292c57081cf039608640fe8b4f014e285c0a580990c51032e065820d04c206f40e0812196720ce2065c19f0ade15b42ae8b490322032c19c411f847e276208ec0b70276292a087c009013e001a07fc18b031207440d9898e81ef03044fc40f5830604b451b8035026103be077801b13b211444e340ef818227ea076c3c104ca06fc13a827903ea08aa075c02d01dd03161148414817708a41c7813a80ab015410640ad893611fa052c451150d027e02980ad0026005400780c5013e27c456789b702ba04840eb81d9030a0e3c083826115a209a422080ff029a029451440ad80a603ac08380bb01da02b45898b15071e0ba42da816f01ee28f2076c0bb00a6023403c8158817703ac02980ed01be03dc10280bb071e068c2da816f045600d451740bb817606fa076c217011a1144078811e81d7014c0f1815b01be08142288140818b0054009807514162b344a781fc811b02c4477407f8936117a02ac4b70995014e02a80c5011a041c029801500fe03ac22880f7015a2924594822d01d20cac13081d91429031603f807500aa1144597408d81da01fa029c07f00ea0154228805280ff043c00a80f501d6031403a805515f601fc08380f7015a28d45798031029a0b6c0b4808d0656077c1fe8a00821f03ac06f805500ea081457d809f1581014e56e897300a62cba07ac055018a0eda076c05508a2076a075c05502860314228815280ab03d4228811d01ea015408780ed006a00540e3811d00aa03d408780ed002a03ac12a411d821e093c02a80f501da005407b80eb02c2047410940ed83de06340768207078204cc183410f81ea114407a8055021e00d40a48107024a02b456d4125860e071c1868123801e26f2087c451025503d608780c500aa048c00a80f504520e3c07b8125016e04ec51c4125818a043c02a8123002a03dc12180eb046a04740598a1c81eb005407a8b0304ca0f0c07b81b1146d048e0e48ac304520e3c05b8ac4821f031402a80f7021e089c00a80ed037202c40a88307038e00ac18689a2821f02c450c40ef871e08a40e2809d0a6e15c4077810f0585047601880bc822b126c09240ed86a607a4192832107720c9c122405580aa03ae05980ac818b02c41024055818a0154075845112d2014a075c07508a22caa02ac0c5022a015404fc053016603aa02ac4510166015404f40c5818a03b4499807500a62bd2076c115018a01d408e810701da014c075c43b01d503b61e08b0104520e3c0d18b530b5e09845ae82a101da0cac501411d829e014c059890a822b031403a811d022a081a08ec07502460f041838133022b114408e849b022904ce0f98133005e003c05c4133861a02c44d4412383de11440a8409f80ea275c04f8ab6822b0b7c002805303a6045204fc00f013d045e0d38186822b110c2268105059d03160028023034e0b1c16980c5033103ae02980eb08860f3a089c00f05cd04360a6811681d7014c163800500a6044c08a40e9806a0782063c265078600b41d681c5013a15142b880e8813f0f0404f40bd877e02e6115809d0b420cc204fc02d013a0eb41c4810c80a700140e98052811f0b1c22182cd04d2027a045c3c115f1))) (q (q (ReplayFast.packedGroup 6 0x113422180370695010602780010076002400a8013001e22f406d889c806f007c0504017888611340278343020e0002008c0570091000600880010772016a008c001121e25641e1896080032564027844d0886000402c8343082605c40b98011006e049c13080410012005a020c01100ba238201bc0b30023110c008843b079d00460208001009e110c01b8011018e247201bc03704c2016c046404188861134027800100b20d0c20980410002017c008800b00de247202fc8e100be01760008443089a013c02c834300ba016e0b8817302010106221844d009e000402c8343009205c40b98009000a0194094831f0082016c47040658012010402fc43901190106221844d009e000402c84130685000600088c9009e007c07b8104802f05cc0ba80d301aa083c1bc8b511285000646480011152005c00388c90002017c01b8261009205c40b9817500ca197c38081f7121e250c04b89f7043a0102032c41311c201240a680b3121d0006209805f089210ec0b8844d000202cc09e400191c200dc130804902ee05c4487808d029a0004311405f80be0024027843b02d5017e027831f00be024c470405f809e017618f804900b700c4237809c80af00b4018889e809f05c40b9807100b6013c130812700a6015a027c06500e2016c02e805f077201dc03d8049009e2314009808f006a020a047c049013a0e3c4a9407b81fe012404c804f01da020c03d8013002a22f2041c04902ee05c40168031000e00644528091113d01ee0b981750456141c2da857306ea0d24105407780b6013c024894b02ee05c41eb801301d224dc04888e30062141c2b982c312e50196059807080bf05c40b983230252027c4b2405d80e2016c02e805f0012003c07d80811139017e038805d0626016c024817702e2017c1948065009e2314074820d118615cc0488507006222ca032c0cd00b601240bb81730436019403d81d70106253c112893a80cb0124462822911a5017e18980cd009205dc0b88065012201dc02f821b0452234c041c17702e601ec04780cf036e03f202fc17702e20194048804901be05dc0b88065012205cc459807b0382028a02ec0710626033402d817702e205cc0ba80130656019402e821b017e190432b861100be1a2c0db80a301061a6205fc17702e2004c19580650122012407180e1017d038e0bb817100260cac0328091009205cc31086fd00be028c06fc031017f0e5c03b40a382ee05c4048804902e6237c10685730b3e044c18d889f0772069407a812880bb05dc0b8805b00260cac0328313019a01240b9805d017e038c31086fd00be028c3b940bf82ee05cc0ba86410c22017c34580a3836e066a03bc04900ee237c0b785a080cb010c16982c704660194024892d021601da02ec04902e205d43c186b501c213fc5ae805d00ef255c18d83bf12950196024817102ea03a44a0805d00ca0c6c2d0822b01ca039c32b4065877e24da02ec04902e205d410687830d6a15cc070850680b7012402182d302ee05cc1638943014602fc119892f044a033413080e9001201dc464805d0c4e016c392405d82ee05cc032805d0c2d033621d8443079600da05fc1eb00860b4c16380cc81130d345b24071858e0b34134843b088600dc1e88321058e0b34134843b088600dc1a983d080df036c454405781de250a024c057000a0124193804311f2027c478838705e9015e024832700de040c08b804304ce236402b88f50876110c1bc88f901fe239c1e683c1006e06dc044834d03ca2402037c04300ae23d4024832702ee05cc08788f080af015c031c043087611241ca837c80af0124193804300ae22d447883530221015e0248327009f05dc0b983b48093010c05f88b5023223d416982c7023a236403788f101be096445080f900ae01c40278063009208dc0cc40f9808602fc45a811d11b2037c12c82c901f1045e0dd81eb01f1037e021811f01bd01be02180bf116a046447a811700de07040e188fb066e06ec19084890905047e0e082d8822f010c474802900de070408b80f98086037e20e88fc80df010c08e88d902ee05d40378043017e096445a404f808600ac07c80df1142013c478411d8086046420988f4817f010c08c88f502ee05cc05f88f1020f007c07dc17702e6041a067c01701f6033a08cc043023a0464480411d863616742b88313008610ec1698443058e23f44778237079607ec01b839b11d9046602183bf11f1037e021802b01bd0446021832b064223d2087c32b065222d447d81d700f5041e03b80fb8076041207cc04302ee05d4015806e81bf0b24038406f80de2282047c17702e6087a046c043121e23840d888f08087023c1a9804301be023402180f91286023c190800705da0bea07cc0431296023c19283b902fe229c20988df005605c40ba800f01f205f407d40f9808603be04f894a819f05dc0b9801700ed023e02180df011a010c04780ff1219023e047843b0886041c1e6408f8086251c0bb817102ea023c48680ef125a024407d88df0712252c1e081a30b5e2d740f58089069a033a077c18d083d035e19382c4811f05c40b981288087010c0b8817302ea02c407c80fb04360e2406b837906e616d413c820d04c2049c04740d782e205cc0ba80d7041e08242b985b306ee0ee40774043821e04444ac805308760b1c110808f01fe) (ReplayFast.packedGroup 6 0x24403980a5017101ce0c68031000202e403980a300fe025a048c9cb1642283c520803d019a29ea03ac075000d01f600d807c811f0cac1f6408b80822c72044c02516a901f6019802f13310086216802103a206bc068807c80e701cc0574079815601e2039c2df0115017e0bc805e80e30c4c00d40578086015c51384511459015e02b81d500ae0c4c04c4057808601c4044804300e22b1418983bf011e2af404f8073003626d4015809d0b36015a039c08300e60242047c31302ae007419389b5063600ac2ce85a104b608ac00589ef03ee03cc0268a57011e2aea044c041157d01c60388041023501c6020801b00e20004228808880e300cc05c83bf00e100ee24d803a819b002c125408d86120232064c32702ad031e1938258818728fc04f8a3a817f010400d404b963a012c58340a9802a00344e540999596012c56c4095805e02e2048c0c31579023e132810c810308ac2da85a1060a0df41c98389069a0dcc18c8379064e0bba02fc00100be012c2288081002a023c01780bd08a200bc00a806905b607041938329028a2cca047c0530626006c4ec80670182263a040c05f08a2012c189801b0152273c593802f0179017e04783130036010c041804b0132020402f803f0121017e02f809500a1026602983130036271c03380c11315025619583bf1409023e021831300362704041804b007e28c40478050812328e403389da8103014c060405f802a0f82025c00100920c4c00d89bb15aa0244025802f00a60b6c19580c113e9012e02a80498002012c01f8099031a0c4c00d803300be156c040800d033e11445918b4103820b6c1938329028a0122040c313003611444ea405f81ba017c00a89cc80970204021803f146a0b2c025802b01020c14006822b0b420c64193842a8103012c01f804315de28d4015804f0101023624d80950289020600682da809f0c9c19583291402013c57d404b8626006c02189c4806f0efc58640198032032418682dd02fe105c11e8445006d006e040804b00360132033c3bf065602fc1d9824c80ab010c5604037875610f401b404b803a012c02a8b130212080202ac05500a6057a02ac04b00ce031c02a804b0072042404640c780960424576408d82fe29a202ac04b02120904579404b803a07fc00d80c70096023408483f315962b9c51f801500a9012e0638109009501c62288ae080970fcc0258ac114562b7c03f817f14bd015601980708097033402580991469012e13283c5002a0b741a6831d16ca167401985710096015457e40cd95fe114459840b5860e004c18080b4818f04241f98b2514862c1c577807f02fe29f203fc22500fd030e00a801313dd022e007808a817f004c05a40218042065a05ac32b167a031204ac095090102a600680a880f301e419f40af8116002c4f4405980b2270400589fc815b02b400a800f136d02b6563800d1391020e1b680828147028c4ee800b132d029605689e100162692050c9a30016277a04bc09713a2004c4c840978016003c508408b935a004c4c44059801e004c02c898a8113048c56b4083875e2af203fc14d04ca0f1404b407b814201cc04840178656005c5a0407181120b72033c451163d01760e1801700b9018e0178033132d00d601a80331435015e1df8b6480a300ac05c404d80860132027c1d702890136000804f007a013402b8a91002a2ae41df8a9d013e019c4d9802f00c62adc02880c113d9019e06482dd07120d3416a4063802a0efc0178069045607042d084e10289015e026803d014a11440458a9f002a015c50e803f83da00fa02bc0b9005626ac064830d07120c0c1fb403b80c605ec17f803b00cd013655a8451153100f601e81f900ad00f60008aa7151a00f40388057009a04244d7404d955e027c02b804d018201ea038c19d0186015a01ecab1007a26bc02b81ad00e100f65588057151a005408a8a21005600f403f8193010605b203fc1fb00ad01c6186807e807b01fc180803d0936035c038409587f20d0a03dc9eb00f62882014c02900c101d604f807500a62c5a01fc359092600fc04a4069801a01a2056c013001e261a055c015001e2682054c451139d028e009800f1309028600a81e681331144524409388a22c62048c015001e26ea047caf1077e2bba041c1b503420bfa00fc01f016901ee19781c3002e0b02018c031006a01ea018c031143200bc4c94031806600c4041408d811a2c6c1e28b0e811b0f041e18b14810700ac4d1407b806200b44ca4079801a269203bc041160901c624e847e80bb070c19c4051865a0efc5a34037806e014201dc41700b900de01b83ab015602a4101803a80df0de45a74061860a018202fc00d06cd016e1ab805a80b3003c00a805900120b7c02f800680b30024011401d803a03241c880af05ba0e941fa841700b200da000c37d07260c1420b802705e20bcc1b2800080cf0abc110406589b202b2031c49b0919017e4dd809f1371017620c848c80b70d4401b405986ca0c3c1784057952e1144559404f952a11445554049965e114457d4001800203aa011c0010045010e00080f08083000403c403b80020a9a01bc00101b1005e09b80668003018c000401189361202000c0010086112421d839505f9000600b804f006e0cf4020841300020c9c180830d00220b1201bc017009e000401d84490876)) (q (ReplayFast.packedGroup 5 0x1e002845100022c7c0028451000202e41df8b268007008c00284510006285401f804100060014010845100022ca452480190656275402e819f165e005c0e0808c80070014020803f0036001c03e8041000a11445098021002a000c04d800508a2010401f8a470042274c0cf806902ce002c0e08b2b0602004424e8214800f00fc002802108a2001c0048067149500260028033011d001e02f8a0c800b010c00380250012009c0118041003a003c00283bf00ce010400d8005001e262c028801e800b000401f8041001e0074027801300520104007801d000a0a1c53580130082003c014801d000a0b6c015817f13890016002807a800f0014003402982f20082012c02915e22bfc012802d158900960208025001d00b6016806d153d00b6575803914e200c40798a05078202d2014c041001e00a4562802580be2baa011c0050181008601f800516be015a00ec00515c6003c02f8b5f15790016002806101660084011809f00862a5400e8041017e2bb44e081bf005a08ac041823b00b1008600080730046027c22880b3005e09e40108a8b008206fc5694021808201cc0118025013e007400d804d037e008411f8b20805f01cc0178041009900be0118025003a0894106809f04ca2c9a012c0250046027c0008077017e00fc03880ad018600dc02840258086001403980610049008e011804300a600bc01d805500522bba01dc07300022b52017c02300a60124000808a8047010c0498ae6803b02c40028001003a01cc01e802314cd007601d8001008200740298a7a803b0004020802f007a012c00d8043078201e44d28095003900f6029803a805f00ec02980010082029c00d804300f2269400e802f017a29fa01dc00114e6027c53b401d803a2992018c041001d0096573809f15c5002e015800b008d003e579803115ca009455f801b13860b7c022803f0936004c007825713fe00ec046805b0382031c032401f807e004a007c00f04762afa007c9c3001e004c02280f3010e075c5348af7003e02ec01e4045807e004c4e1800d15ea01144ff80f314d207dc57c824b007901160b3816501922bb2012c025008a01d4018c00115d9004e517801300ae021402f8a32802700045188085146628e451a809f077e08ec4ed8013065603142cb859d0a362d5c10c8223038201ac097806f06e9008600080a8803b007401080450042299c01280748043295c020805f14d1007601f8305003a29ac018804114d202044d18009001a0284179802114ad01c603889c880e700fc039845100022c8c03984511632014c5af4073817e11440008089016e2c2c11d800100da0104065818d0062) (ReplayFast.packedGroup 1 0x20014228800316460104002802108a2000401f8009000e003405f89ce80130014031817f0069)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19012 : (runProg 6 (evenMask 217) (s19012,get4 s19012 0) p19012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h69 h74 h85 h99 h116 h119 h122
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u122 (R u116 (R u113 Z2550 113) 116) 122)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have u123 := (R u122 (R u121 (R u113 Z2921 113) 121) 122)
  have u125 := (R u122 (R u121 (R u113 Z2924 113) 121) 122)
  have u105 := (R u122 (R u121 (R u113 Z2927 113) 121) 122)
  have u89 := (R u122 (R u121 (R u113 Z2928 113) 121) 122)
  have good : Claims4 f s19012 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5459,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z1241 96),(R Z6964 u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2402 48),Z3878⟩,⟨⟨Z300,Z5813,Z300,Z300⟩,⟨(R u96 Z1546 96),(R Z7370 u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z2782 u114 114) u117 117),Z4949⟩,⟨⟨(R Z591 u10 10),(R Z6290 u125 125),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1818,(R Z7625 u123 123),Z1818,Z1818⟩,Z3322,Z5068⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R Z6710 u123 123) u125 125),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R (R Z2162 u10 10) u58 58),Z3615,Z5247⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5548,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1371,Z7074,Z1371,Z1371⟩,(R u112 Z2437 112),Z4775⟩,⟨⟨Z378,Z5966,Z378,Z378⟩,⟨(R u96 Z1600 96),(R Z7436 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u122 (R u121 Z2979 121) 122),Z4974⟩,⟨⟨Z651,Z6370,Z651,Z651⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7747 u125 125),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z3382,Z5127⟩,⟨⟨Z1016,Z6765,Z1016,Z1016⟩,(R u48 Z2260 48),Z3670,Z5274⟩⟩,⟨⟨⟨Z154,Z5669,Z154,Z154⟩,⟨(R u32 Z1414 32),Z7129,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2479 112),Z4912⟩,⟨⟨(R u74 Z495 74),Z6048,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1643 96),(R Z7494 u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u122 (R u116 Z3092 116) 122),Z5001⟩,⟨⟨(R u74 Z703 74),(R Z6446 u125 125),(R u74 Z703 74),(R u74 Z703 74)⟩,Z1971,Z3439,Z5156⟩,⟨⟨Z1095,Z6808,Z1095,Z1095⟩,Z2313,Z3756,Z5330⟩⟩,⟨⟨⟨Z262,Z5720,Z262,Z262⟩,⟨Z1466,(R Z7318 u123 123),Z1466,Z1466⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4933⟩,⟨⟨Z517,Z6130,Z517,Z517⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7566 u123 123) u125 125),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R Z3236 u55 55),Z5031⟩,⟨⟨Z773,(R Z6566 u125 125),Z773,Z773⟩,(R u48 Z2048 48),Z3527,Z5198⟩,⟨⟨(R Z1173 u55 55),Z6922,(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u48 Z2359 48),Z3832,Z5363⟩⟩⟩,⟨⟨⟨⟨Z35,Z5480,Z35,Z35⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6984 u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2407 48),Z3883⟩,⟨⟨Z320,Z5859,Z320,Z320⟩,⟨(R u96 Z1559 96),(R Z7400 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u119 Z2823 119),Z4956⟩,⟨⟨Z621,Z6296,Z621,Z621⟩,⟨(R u116 (R u99 Z1850 99) 116),(R Z7692 u89 89),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,Z3326,Z5072⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6716,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z2189,Z3619,Z5259⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5603,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1376,(R Z7084 u89 89),Z1376,Z1376⟩,(R u48 Z2462 48),Z4844⟩,⟨⟨Z401,Z5990,Z401,Z401⟩,⟨(R u96 Z1604 96),(R Z7446 u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u122 Z2991 122),Z4979⟩,⟨⟨(R Z666 u69 69),(R Z6398 u125 125),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1930,(R (R Z7801 u105 105) u123 123),Z1930,Z1930⟩,Z3394,Z5137⟩,⟨⟨(R u116 Z1022 116),(R Z6777 u123 123),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u112 Z2274 112),Z3677,Z5287⟩⟩,⟨⟨⟨Z183,Z5679,Z183,Z183⟩,⟨(R u32 Z1426 32),(R (R Z7156 u105 105) u123 123),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2483 112),Z4921⟩,⟨⟨(R u74 Z500 74),Z6062,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1647 96),(R Z7514 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z3121,Z5007⟩,⟨⟨(R u74 Z715 74),(R Z6504 u89 89),(R u74 Z715 74),(R u74 Z715 74)⟩,Z1975,Z3447,Z5173⟩,⟨⟨Z1121,(R Z6829 u89 89),Z1121,Z1121⟩,Z2319,Z3761,Z5342⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5733,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1515 u89 89) u125 125),Z7324,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,Z2749,Z4937⟩,⟨⟨Z531,Z6238,Z531,Z531⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z7586 u89 89) u123 123),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R u48 (R u32 Z3280 32) 48),Z5036⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6622 u123 123),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u112 Z2064 112),Z3533,Z5202⟩,⟨⟨(R u85 Z1186 85),Z6936,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u48 Z2363 48),Z3860,Z5368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5537,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1328 u10 10),(R Z7000 u125 125),(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R u112 Z2428 112),Z4742⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5866,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1575 32),(R Z7409 u123 123),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z4966⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z6312,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u116 Z1860 116),(R Z7707 u89 89),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3335,Z5080⟩,⟨⟨(R Z957 u17 17),(R Z6730 u125 125),(R Z957 u17 17),(R Z957 u17 17)⟩,Z2208,Z3637,Z5265⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5624,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1394,Z7097,Z1394,Z1394⟩,(R u48 Z2468 48),Z4878⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z6028 u125 125),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1608 96),Z7463,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z3006,Z4991⟩,⟨⟨Z680,Z6412,Z680,Z680⟩,⟨Z1946,(R (R (R Z7832 u105 105) u123 123) u125 125),Z1946,Z1946⟩,Z3422,Z5143⟩,⟨⟨(R u116 Z1030 116),(R Z6786 u105 105),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u112 Z2281 112),Z3703,Z5305⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5700,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1440 96),(R Z7296 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u51 (R u49 Z2590 49) 51),Z4925⟩,⟨⟨(R u74 Z504 74),Z6084,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1652 96),(R (R Z7521 u89 89) u125 125),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z3180 u58 58),Z5016⟩,⟨⟨Z737,(R Z6516 u89 89),Z737,Z737⟩,(R u119 (R u99 Z2009 99) 119),Z3454,Z5186⟩,⟨⟨(R u85 Z1127 85),(R Z6847 u125 125),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R Z2345 u125 125),Z3810,Z5347⟩⟩,⟨⟨⟨Z292,Z5746,Z292,Z292⟩,⟨(R u32 Z1522 32),(R Z7331 u125 125),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R Z2756 u50 50) u53 53),Z4941⟩,⟨⟨Z539,Z6254,Z539,Z539⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z7596 u125 125),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,(R u112 (R u96 Z3306 96) 112),Z5056⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6636 u105 105),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2084,Z3559,Z5212⟩,⟨⟨(R u32 Z1209 32),(R Z6948 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2377 112),Z3866,Z5380⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5543,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u122 (R u74 Z1353 74) 122),Z7055,(R u122 (R u74 Z1353 74) 122),(R u122 (R u74 Z1353 74) 122)⟩,(R u112 Z2433 112),Z4757⟩,⟨⟨Z354,Z5879,Z354,Z354⟩,⟨(R u32 Z1580 32),(R Z7416 u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z2866 u52 52),Z4970⟩,⟨⟨Z645,(R Z6348 u125 125),Z645,Z645⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z7716 u89 89) u105 105) u123 123),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3351,Z5097⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6740,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u48 Z2243 48),Z3663,Z5269⟩⟩,⟨⟨⟨Z146,Z5661,Z146,Z146⟩,⟨(R (R Z1410 u89 89) u123 123),(R Z7106 u125 125),(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,(R u112 Z2475 112),Z4905⟩,⟨⟨(R u74 Z488 74),Z6043,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 Z1635 32),(R (R Z7488 u123 123) u125 125),(R u32 Z1635 32),(R u32 Z1635 32)⟩,Z3018,Z4995⟩,⟨⟨(R Z694 u10 10),(R Z6424 u105 105),(R Z694 u10 10),(R Z694 u10 10)⟩,Z1957,Z3432,Z5147⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6796,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,Z2295,Z3710,Z5317⟩⟩,⟨⟨⟨Z247,Z5710,Z247,Z247⟩,⟨(R u96 Z1451 96),(R Z7309 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u116 Z2674 116),Z4929⟩,⟨⟨(R u74 Z509 74),Z6106,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u96 Z1656 96),(R Z7539 u105 105),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u122 Z3201 122),Z5020⟩,⟨⟨Z742,(R Z6542 u105 105),Z742,Z742⟩,(R u119 (R u99 Z2022 99) 119),Z3488,Z5194⟩,⟨⟨Z1138,(R (R Z6883 u123 123) u125 125),Z1138,Z1138⟩,(R u48 Z2349 48),Z3828,Z5357⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5787,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1532 32),(R (R Z7351 u89 89) u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2775,Z4945⟩,⟨⟨(R Z559 u67 67),(R Z6266 u105 105),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R Z7611 u125 125),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,Z3318,Z5062⟩,⟨⟨Z883,(R (R Z6652 u105 105) u125 125),Z883,Z883⟩,Z2136,Z3566,Z5230⟩,⟨⟨(R u32 Z1221 32),(R Z6957 u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2388 112),Z3874,Z5397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z5466,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1244 96),Z6966,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2403 48),Z3879⟩,⟨⟨Z308,Z5815,Z308,Z308⟩,⟨(R u96 Z1547 96),(R Z7375 u123 123),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2783 u114 114) u117 117),Z4950⟩,⟨⟨(R u74 Z593 74),(R Z6292 u125 125),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u99 Z1846 99),(R (R Z7632 u123 123) u125 125),(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z3323,Z5069⟩,⟨⟨Z920,(R (R Z6712 u123 123) u125 125),Z920,Z920⟩,(R u74 Z2177 74),Z3616,Z5249⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5561,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1372,(R Z7075 u105 105),Z1372,Z1372⟩,(R u48 Z2456 48),Z4779⟩,⟨⟨Z379,Z5974,Z379,Z379⟩,⟨(R u96 Z1601 96),(R (R Z7442 u89 89) u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u122 Z2984 122),Z4976⟩,⟨⟨Z654,(R Z6374 u105 105),Z654,Z654⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z7752 u105 105) u123 123),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z3384,Z5128⟩,⟨⟨Z1017,Z6766,Z1017,Z1017⟩,(R u48 Z2261 48),Z3671,Z5275⟩⟩,⟨⟨⟨Z158,Z5671,Z158,Z158⟩,⟨(R u32 Z1419 32),(R Z7130 u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2480 112),Z4913⟩,⟨⟨(R u74 Z497 74),Z6050,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1644 96),(R Z7499 u123 123),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3108,Z5002⟩,⟨⟨(R u74 Z704 74),(R Z6494 u89 89),(R u74 Z704 74),(R u74 Z704 74)⟩,Z1972,Z3443,Z5160⟩,⟨⟨Z1114,Z6810,Z1114,Z1114⟩,Z2314,Z3758,Z5332⟩⟩,⟨⟨⟨Z263,Z5723,Z263,Z263⟩,⟨Z1476,(R Z7319 u125 125),Z1476,Z1476⟩,(R u116 (R Z2679 u115 115) 116),Z4934⟩,⟨⟨Z518,(R Z6142 u105 105),Z518,Z518⟩,⟨(R Z1734 u33 33),(R Z7578 u89 89),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R (R Z3260 u123 123) u125 125),Z5033⟩,⟨⟨Z774,(R Z6568 u125 125),Z774,Z774⟩,(R u48 Z2050 48),Z3528,Z5199⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z6932,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,(R u48 Z2360 48),Z3854,Z5365⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5505,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6987 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2409 48),Z3884⟩,⟨⟨(R Z321 u5 5),Z5862,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u96 Z1561 96),Z7401,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u119 Z2833 119),Z4957⟩,⟨⟨Z622,Z6298,Z622,Z622⟩,⟨(R u116 (R u99 Z1852 99) 116),(R (R Z7695 u89 89) u123 123),(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,Z3327,Z5074⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6718,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z2193,Z3620,Z5261⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5610,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1377,(R Z7088 u105 105),Z1377,Z1377⟩,(R u48 Z2463 48),Z4848⟩,⟨⟨Z403,(R Z6002 u105 105),Z403,Z403⟩,⟨(R u96 Z1605 96),(R Z7451 u123 123),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u122 (R Z2998 u114 114) 122),Z4981⟩,⟨⟨(R Z668 u69 69),(R Z6400 u125 125),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1931,(R Z7810 u123 123),Z1931,Z1931⟩,Z3395,Z5138⟩,⟨⟨(R u116 Z1024 116),Z6780,(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u112 Z2275 112),Z3680,Z5293⟩⟩,⟨⟨⟨Z186,Z5692,Z186,Z186⟩,⟨(R u32 Z1430 32),(R (R Z7172 u123 123) u125 125),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2484 112),Z4922⟩,⟨⟨(R u74 Z501 74),Z6064,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1648 96),(R (R Z7515 u89 89) u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z3131 u53 53) u57 57),Z5013⟩,⟨⟨Z721,(R (R Z6506 u89 89) u105 105),Z721,Z721⟩,Z1976,Z3449,Z5183⟩,⟨⟨(R u85 Z1122 85),Z6840,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R (R Z2342 u105 105) u125 125),Z3762,Z5344⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5743,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1519,(R Z7325 u105 105),Z1519,Z1519⟩,Z2750,Z4938⟩,⟨⟨(R Z533 u9 9),Z6240,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1749,(R (R Z7587 u89 89) u125 125),Z1749,Z1749⟩,(R u48 (R u32 Z3283 32) 48),Z5044⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6624 u123 123),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u112 Z2067 112),Z3540,Z5203⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),Z6938,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,(R u48 Z2364 48),Z3861,Z5375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5540,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1330 u10 10) u58 58),(R Z7014 u123 123),(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,(R u112 Z2429 112),Z4750⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5870,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1576 32),(R Z7412 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z4967⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6332,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1871,(R (R Z7710 u89 89) u123 123),Z1871,Z1871⟩,Z3337,Z5083⟩,⟨⟨Z967,Z6732,Z967,Z967⟩,(R Z2210 u35 35),Z3639,Z5266⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5649,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1407 u89 89),Z7099,(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u48 Z2471 48),Z4900⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z6030,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1624,(R Z7466 u123 123),Z1624,Z1624⟩,(R u51 Z3008 51),Z4992⟩,⟨⟨Z681,Z6418,Z681,Z681⟩,⟨Z1950,(R (R Z7848 u123 123) u125 125),Z1950,Z1950⟩,Z3424,Z5144⟩,⟨⟨(R u116 Z1031 116),(R Z6791 u123 123),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u112 Z2285 112),Z3704,Z5306⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5704,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1444 96),Z7299,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u116 Z2671 116),Z4926⟩,⟨⟨(R u74 Z506 74),(R Z6094 u123 123),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u96 Z1653 96),Z7523,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R Z3181 u58 58),Z5017⟩,⟨⟨Z739,(R (R Z6526 u89 89) u123 123),Z739,Z739⟩,(R u119 (R u99 Z2015 99) 119),Z3455,Z5189⟩,⟨⟨(R u85 Z1128 85),(R Z6861 u123 123),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R (R Z2346 u105 105) u125 125),Z3823,Z5353⟩⟩,⟨⟨⟨Z293,Z5749,Z293,Z293⟩,⟨(R u32 Z1523 32),(R Z7343 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R Z2757 u50 50) u53 53),Z4942⟩,⟨⟨Z541,Z6256,Z541,Z541⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z7605 u105 105),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,(R u112 (R u96 Z3309 96) 112),Z5057⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6646 u105 105) u123 123),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3560,Z5213⟩,⟨⟨(R u32 Z1215 32),Z6949,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2378 112),Z3868,Z5389⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5544,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1360,Z7058,Z1360,Z1360⟩,(R u112 Z2434 112),Z4763⟩,⟨⟨Z359,(R Z5951 u125 125),Z359,Z359⟩,⟨(R u32 Z1581 32),Z7418,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u119 (R u116 Z2867 116) 119),Z4971⟩,⟨⟨Z647,(R Z6359 u89 89),Z647,Z647⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z7717 u89 89) u105 105) u125 125),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3372,Z5100⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6746 u123 123),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u48 Z2248 48),Z3665,Z5270⟩⟩,⟨⟨⟨Z148,Z5665,Z148,Z148⟩,⟨(R Z1411 u123 123),(R Z7118 u89 89),(R Z1411 u123 123),(R Z1411 u123 123)⟩,(R u112 Z2476 112),Z4907⟩,⟨⟨(R u74 Z489 74),Z6044,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1636 32),(R Z7490 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R (R Z3073 u52 52) u58 58),Z4996⟩,⟨⟨Z695,Z6430,Z695,Z695⟩,Z1959,Z3433,Z5151⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z6799 u105 105),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,Z2302,Z3715,Z5319⟩⟩,⟨⟨⟨Z258,Z5711,Z258,Z258⟩,⟨(R u96 Z1456 96),Z7310,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4930⟩,⟨⟨(R u74 Z510 74),Z6114,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u96 Z1657 96),(R Z7544 u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R Z3208 u125 125),Z5028⟩,⟨⟨Z749,(R Z6544 u105 105),Z749,Z749⟩,(R u48 Z2039 48),Z3495,Z5195⟩,⟨⟨Z1140,Z6888,Z1140,Z1140⟩,(R u48 Z2350 48),Z3829,Z5358⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5806,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1533 32),Z7354,(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2776,Z4946⟩,⟨⟨(R Z560 u67 67),Z6274,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R Z7613 u105 105),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,Z3319,Z5063⟩,⟨⟨Z894,(R Z6684 u123 123),Z894,Z894⟩,Z2141,Z3589,Z5236⟩,⟨⟨(R u96 Z1229 96),(R Z6958 u125 125),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2389 112),Z3875,Z5403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1245 96),(R Z6970 u125 125),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2404 48),Z3880⟩,⟨⟨Z309,Z5816,Z309,Z309⟩,⟨(R u96 Z1548 96),(R (R Z7381 u105 105) u123 123),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u119 Z2821 119),Z4951⟩,⟨⟨Z616,Z6294,Z616,Z616⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z7689 u89 89),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,Z3324,Z5070⟩,⟨⟨(R Z930 u81 81),Z6713,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u74 Z2180 74),Z3617,Z5257⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5588,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1374,(R Z7080 u123 123),Z1374,Z1374⟩,(R u48 Z2458 48),Z4821⟩,⟨⟨Z380,Z5978,Z380,Z380⟩,⟨(R u96 Z1602 96),(R (R Z7443 u89 89) u125 125),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u122 Z2985 122),Z4977⟩,⟨⟨Z656,Z6384,Z656,Z656⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z7753 u105 105) u125 125),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z3385,Z5129⟩,⟨⟨Z1018,Z6769,Z1018,Z1018⟩,(R u112 Z2269 112),Z3672,Z5280⟩⟩,⟨⟨⟨Z159,Z5675,Z159,Z159⟩,⟨(R u32 Z1420 32),(R Z7145 u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2481 112),Z4916⟩,⟨⟨(R u74 Z498 74),(R Z6058 u89 89),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1645 96),(R Z7500 u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3109,Z5004⟩,⟨⟨Z706,(R Z6496 u89 89),Z706,Z706⟩,Z1973,Z3445,Z5164⟩,⟨⟨(R Z1116 u21 21),(R Z6811 u105 105),(R Z1116 u21 21),(R Z1116 u21 21)⟩,Z2315,Z3759,Z5334⟩⟩,⟨⟨⟨Z265,Z5724,Z265,Z265⟩,⟨Z1485,(R Z7321 u89 89),Z1485,Z1485⟩,Z2734,Z4935⟩,⟨⟨Z520,Z6152,Z520,Z520⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7580 u89 89),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z3264,Z5034⟩,⟨⟨Z775,(R Z6602 u105 105),Z775,Z775⟩,(R u112 Z2058 112),Z3530,Z5200⟩,⟨⟨(R u119 Z1181 119),Z6933,(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R u48 Z2361 48),Z3858,Z5366⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5508,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6990 u89 89) u123 123),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2410 48),Z3885⟩,⟨⟨(R Z326 u5 5),Z5863,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1572,Z7403,Z1572,Z1572⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z4958⟩,⟨⟨Z628,(R Z6306 u89 89),Z628,Z628⟩,⟨(R u116 (R u99 Z1854 99) 116),(R (R Z7696 u89 89) u125 125),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,Z3331,Z5077⟩,⟨⟨Z936,(R Z6724 u105 105),Z936,Z936⟩,Z2202,Z3632,Z5263⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5611,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1379,(R Z7093 u123 123),Z1379,Z1379⟩,(R u48 Z2465 48),Z4854⟩,⟨⟨Z404,Z6012,Z404,Z404⟩,⟨(R u96 Z1606 96),(R Z7452 u125 125),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u51 Z3004 51),Z4983⟩,⟨⟨(R Z669 u69 69),(R Z6406 u89 89),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1934,(R (R Z7817 u123 123) u125 125),Z1934,Z1934⟩,Z3397,Z5139⟩,⟨⟨(R u116 Z1025 116),Z6783,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u112 Z2279 112),Z3697,Z5303⟩⟩,⟨⟨⟨Z187,Z5697,Z187,Z187⟩,⟨(R u32 Z1431 32),Z7293,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2485 112),Z4923⟩,⟨⟨(R u74 Z502 74),(R Z6074 u105 105),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1650 96),(R Z7517 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z3158,Z5014⟩,⟨⟨Z735,(R (R Z6508 u89 89) u105 105),Z735,Z735⟩,Z1977,Z3451,Z5184⟩,⟨⟨(R u85 Z1124 85),(R Z6841 u105 105),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R Z2343 u105 105),Z3763,Z5345⟩⟩,⟨⟨⟨Z287,Z5744,Z287,Z287⟩,⟨(R u32 Z1520 32),Z7327,(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2754,Z4939⟩,⟨⟨(R Z534 u9 9),Z6242,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1751,Z7589,Z1751,Z1751⟩,(R u48 (R u32 Z3284 32) 48),Z5046⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6626 u125 125),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2071 112),Z3553,Z5205⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),(R Z6944 u123 123),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,(R u112 Z2375 112),Z3863,Z5376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5541,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1333 u10 10) u58 58),(R (R Z7020 u105 105) u123 123),(R (R Z1333 u10 10) u58 58),(R (R Z1333 u10 10) u58 58)⟩,(R u112 Z2431 112),Z4751⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5871,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1577 32),Z7413,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R Z2864 u55 55),Z4968⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6342 u123 123),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1873,(R (R Z7711 u89 89) u125 125),Z1873,Z1873⟩,Z3339,Z5091⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6735,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R (R Z2238 u105 105) u123 123),Z3641,Z5267⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5653,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1408 u89 89) u123 123),(R Z7100 u105 105),(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,(R u112 Z2472 112),Z4903⟩,⟨⟨(R u65 Z443 65),Z6038,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1632 32),(R (R Z7472 u105 105) u123 123),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z3009,Z4993⟩,⟨⟨(R Z692 u10 10),Z6420,(R Z692 u10 10),(R Z692 u10 10)⟩,Z1954,Z3425,Z5145⟩,⟨⟨Z1036,Z6793,Z1036,Z1036⟩,(R u112 Z2286 112),Z3706,Z5309⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5706,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1445 96),(R Z7305 u123 123),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u116 Z2672 116),Z4927⟩,⟨⟨(R u74 Z507 74),(R Z6096 u123 123),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u96 Z1654 96),(R Z7524 u105 105),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3182,Z5018⟩,⟨⟨Z740,(R (R Z6528 u89 89) u123 123),Z740,Z740⟩,(R u99 Z2016 99),Z3456,Z5191⟩,⟨⟨(R u85 Z1129 85),(R (R Z6867 u105 105) u123 123),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R (R Z2347 u105 105) u125 125),Z3826,Z5355⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5771,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1530 32),(R Z7345 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R (R Z2759 u50 50) u53 53),Z4943⟩,⟨⟨Z542,Z6262,Z542,Z542⟩,⟨(R (R Z1763 u97 97) u114 114),Z7607,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R u112 (R u96 Z3310 96) 112),Z5058⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6648 u105 105) u123 123),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3561,Z5217⟩,⟨⟨(R u32 Z1218 32),(R Z6952 u105 105),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2385 112),Z3870,Z5390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5545,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1363,Z7069,Z1363,Z1363⟩,(R u112 Z2435 112),Z4767⟩,⟨⟨Z360,Z5954,Z360,Z360⟩,⟨(R u32 Z1582 32),(R Z7421 u123 123),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u122 (R u121 Z2973 121) 122),Z4972⟩,⟨⟨Z648,Z6362,Z648,Z648⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7741 u105 105),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3375,Z5110⟩,⟨⟨Z989,(R Z6747 u125 125),Z989,Z989⟩,(R u48 Z2254 48),Z3666,Z5271⟩⟩,⟨⟨⟨Z152,Z5666,Z152,Z152⟩,⟨(R (R Z1412 u89 89) u123 123),(R Z7120 u89 89),(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,(R u112 Z2477 112),Z4910⟩,⟨⟨(R u74 Z491 74),Z6046,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 Z1638 32),Z7491,(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R Z3075 u58 58),Z4997⟩,⟨⟨(R Z697 u10 10),Z6432,(R Z697 u10 10),(R Z697 u10 10)⟩,Z1960,Z3434,Z5152⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z6804 u123 123),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,Z2305,Z3716,Z5327⟩⟩,⟨⟨⟨Z260,Z5712,Z260,Z260⟩,⟨(R u96 Z1457 96),Z7312,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4931⟩,⟨⟨(R u74 Z511 74),Z6118,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u96 Z1658 96),(R (R Z7550 u105 105) u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3234,Z5029⟩,⟨⟨Z771,Z6552,Z771,Z771⟩,(R u48 Z2045 48),Z3500,Z5196⟩,⟨⟨Z1147,Z6891,Z1147,Z1147⟩,(R u48 Z2351 48),Z3830,Z5360⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5808,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1534 32),(R Z7355 u105 105),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2780,Z4947⟩,⟨⟨(R Z588 u10 10),(R Z6286 u123 123),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R Z7616 u105 105) u123 123),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,Z3320,Z5064⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6686 u125 125),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R Z2158 u10 10),Z3613,Z5237⟩,⟨⟨(R u96 Z1232 96),Z6961,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2390 112),Z3876,Z5405⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z5470,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1255,(R Z6982 u89 89),Z1255,Z1255⟩,(R u48 Z2405 48),Z3881⟩,⟨⟨Z310,Z5849,Z310,Z310⟩,⟨(R u96 Z1556 96),Z7398,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u119 Z2822 119),Z4952⟩,⟨⟨Z618,Z6295,Z618,Z618⟩,⟨(R u99 Z1848 99),(R (R Z7690 u89 89) u105 105),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z3325,Z5071⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6715,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R u122 (R u74 Z2182 74) 122),Z3618,Z5258⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5597,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1375,Z7082,Z1375,Z1375⟩,(R u48 Z2461 48),Z4840⟩,⟨⟨Z400,(R Z5986 u89 89),Z400,Z400⟩,⟨(R u96 Z1603 96),Z7445,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u122 Z2988 122),Z4978⟩,⟨⟨(R Z665 u69 69),(R Z6394 u123 123),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1924,(R (R Z7768 u123 123) u125 125),Z1924,Z1924⟩,Z3393,Z5133⟩,⟨⟨(R u116 Z1019 116),(R Z6772 u105 105),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u112 Z2273 112),Z3675,Z5284⟩⟩,⟨⟨⟨Z164,Z5678,Z164,Z164⟩,⟨(R u32 Z1425 32),(R Z7150 u123 123),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2482 112),Z4920⟩,⟨⟨(R u74 Z499 74),(R Z6060 u89 89),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1646 96),(R Z7512 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z3115,Z5006⟩,⟨⟨(R u74 Z714 74),(R Z6502 u89 89),(R u74 Z714 74),(R u74 Z714 74)⟩,Z1974,Z3446,Z5167⟩,⟨⟨(R Z1119 u21 21),(R Z6817 u125 125),(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z2318,Z3760,Z5337⟩⟩,⟨⟨⟨Z267,Z5727,Z267,Z267⟩,⟨Z1489,Z7322,Z1489,Z1489⟩,Z2748,Z4936⟩,⟨⟨Z529,Z6234,Z529,Z529⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z7581 u89 89) u105 105),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u48 (R u32 Z3274 32) 48),Z5035⟩,⟨⟨Z777,Z6612,Z777,Z777⟩,(R u112 Z2061 112),Z3531,Z5201⟩,⟨⟨(R u85 Z1185 85),(R Z6935 u89 89),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R u48 Z2362 48),Z3859,Z5367⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5511,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1307,Z6993,Z1307,Z1307⟩,(R u48 Z2411 48),Z3886⟩,⟨⟨Z346,Z5865,Z346,Z346⟩,⟨(R u32 Z1573 32),(R Z7404 u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z4960⟩,⟨⟨Z634,Z6310,Z634,Z634⟩,⟨(R u116 Z1856 116),(R (R Z7705 u89 89) u105 105),(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z3333,Z5078⟩,⟨⟨(R u51 Z954 51),(R Z6729 u123 123),(R u51 Z954 51),(R u51 Z954 51)⟩,Z2205,Z3635,Z5264⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5612,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1380,(R Z7096 u89 89),Z1380,Z1380⟩,(R u48 Z2466 48),Z4875⟩,⟨⟨Z405,(R Z6026 u125 125),Z405,Z405⟩,⟨(R u96 Z1607 96),(R Z7461 u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z3005,Z4985⟩,⟨⟨Z671,Z6410,Z671,Z671⟩,⟨Z1943,(R (R Z7825 u105 105) u123 123),Z1943,Z1943⟩,Z3399,Z5141⟩,⟨⟨(R u116 Z1028 116),Z6785,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u112 Z2280 112),Z3701,Z5304⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5699,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1432 32),Z7294,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2487 112),Z4924⟩,⟨⟨(R u74 Z503 74),(R Z6076 u105 105),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1651 96),(R (R Z7520 u89 89) u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z3179 u58 58),Z5015⟩,⟨⟨Z736,(R Z6514 u89 89),Z736,Z736⟩,(R (R Z1998 u35 35) u55 55),Z3452,Z5185⟩,⟨⟨(R u85 Z1126 85),(R Z6846 u123 123),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R (R Z2344 u105 105) u125 125),Z3764,Z5346⟩⟩,⟨⟨⟨Z289,Z5745,Z289,Z289⟩,⟨(R u32 Z1521 32),(R Z7330 u123 123),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R (R Z2755 u50 50) u53 53),Z4940⟩,⟨⟨(R Z538 u9 9),(R Z6250 u89 89),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R Z1760 u97 97),(R Z7590 u105 105),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u112 (R u96 Z3300 96) 112),Z5053⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6628 u125 125),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2074 112),Z3555,Z5211⟩,⟨⟨(R u119 Z1193 119),Z6946,(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u112 Z2376 112),Z3864,Z5379⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5542,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u74 Z1350 74),(R (R Z7036 u123 123) u125 125),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2432 112),Z4756⟩,⟨⟨Z353,Z5872,Z353,Z353⟩,⟨(R u32 Z1579 32),Z7415,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2865 u52 52) u55 55),Z4969⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6344 u123 123),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z7713 u89 89) u105 105),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z3341,Z5092⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6738,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z2242,Z3661,Z5268⟩⟩,⟨⟨⟨Z141,Z5658,Z141,Z141⟩,⟨(R (R Z1409 u89 89) u123 123),(R Z7105 u123 123),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,(R u112 Z2473 112),Z4904⟩,⟨⟨(R u74 Z486 74),Z6042,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u32 Z1633 32),(R Z7481 u123 123),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u51 Z3017 51),Z4994⟩,⟨⟨(R Z693 u10 10),(R Z6422 u105 105),(R Z693 u10 10),(R Z693 u10 10)⟩,Z1956,Z3427,Z5146⟩,⟨⟨(R u85 Z1070 85),(R Z6795 u89 89),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u112 Z2287 112),Z3708,Z5312⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5707,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1450 96),Z7307,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u116 Z2673 116),Z4928⟩,⟨⟨(R u74 Z508 74),(R Z6100 u125 125),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u96 Z1655 96),(R Z7529 u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z3184 u58 58),Z5019⟩,⟨⟨Z741,(R (R Z6530 u89 89) u125 125),Z741,Z741⟩,(R u119 (R u99 Z2020 99) 119),Z3465,Z5193⟩,⟨⟨(R u85 Z1131 85),(R Z6876 u123 123),(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2348,Z3827,Z5356⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5776,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1531 32),(R (R Z7346 u89 89) u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2774,Z4944⟩,⟨⟨Z551,Z6264,Z551,Z551⟩,⟨(R u99 Z1796 99),(R Z7610 u123 123),(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z3317,Z5059⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6650 u105 105) u125 125),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3564,Z5225⟩,⟨⟨(R u32 Z1219 32),Z6954,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2387 112),Z3873,Z5394⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5546,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1368,(R Z7071 u89 89),Z1368,Z1368⟩,(R u112 Z2436 112),Z4773⟩,⟨⟨Z377,Z5958,Z377,Z377⟩,⟨(R u96 Z1599 96),(R Z7422 u125 125),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u122 (R u121 Z2978 121) 122),Z4973⟩,⟨⟨Z650,Z6364,Z650,Z650⟩,⟨Z1899,(R Z7746 u123 123),Z1899,Z1899⟩,Z3378,Z5122⟩,⟨⟨Z992,Z6764,Z992,Z992⟩,(R u48 Z2255 48),Z3668,Z5272⟩⟩,⟨⟨⟨Z153,Z5667,Z153,Z153⟩,⟨Z1413,(R (R Z7121 u89 89) u105 105),Z1413,Z1413⟩,(R u112 Z2478 112),Z4911⟩,⟨⟨(R u74 Z492 74),Z6047,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u32 Z1642 32),Z7493,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z3078 u52 52) u58 58),Z4999⟩,⟨⟨(R u74 Z702 74),(R Z6444 u123 123),(R u74 Z702 74),(R u74 Z702 74)⟩,Z1968,Z3437,Z5154⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z6805 u125 125),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,Z2312,Z3733,Z5328⟩⟩,⟨⟨⟨Z261,Z5714,Z261,Z261⟩,⟨(R u96 Z1458 96),(R Z7313 u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4932⟩,⟨⟨Z512,(R Z6126 u89 89),Z512,Z512⟩,⟨Z1712,(R (R Z7551 u105 105) u125 125),Z1712,Z1712⟩,(R Z3235 u55 55),Z5030⟩,⟨⟨Z772,(R Z6564 u123 123),Z772,Z772⟩,(R u48 Z2047 48),Z3503,Z5197⟩,⟨⟨Z1148,Z6919,Z1148,Z1148⟩,(R u48 Z2352 48),Z3831,Z5362⟩⟩,⟨⟨⟨Z299,Z5809,Z299,Z299⟩,⟨(R u32 Z1535 32),(R Z7361 u125 125),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2781 u114 114) u117 117),Z4948⟩,⟨⟨Z590,(R Z6288 u123 123),Z590,Z590⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R Z7617 u105 105) u125 125),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,Z3321,Z5065⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6688 u125 125),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R (R Z2161 u10 10) u58 58),Z3614,Z5242⟩,⟨⟨(R u96 Z1238 96),Z6963,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2401,Z3877,Z5453⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19012 ok19012)
