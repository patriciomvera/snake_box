import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s32216 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 9076680887656518287410) (lf 90117)) (node (lf 7315267629) (lf 7896107275837910876200) (lf 7315267629) (lf 7315267629)) (node (lf 1044953874766045380) (lf 90170759266340) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1908903) (lf 8707610878401625505806) (lf 1908903) (lf 1908903))) (node (node (lf 113811198828687) (lf 6715371526736136437776) (lf 9224471026222716846154) (lf 113811198828687)) (node (lf 31339638579237) (lf 9150548926545760272430) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978771065200842) (lf 1157555957258895398) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 111225898279995991730552880) (lf 8560027923010472411158) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1253401) (lf 9371702677753190219800) (lf 1253401) (lf 1253401)) (node (lf 12416639145) (lf 9372062984415078187066) (lf 12416639145) (lf 12416639145)) (node (lf 7986683991) (lf 1157559260491448428) (lf 7986683991) (lf 7986683991)) (node (lf 69827243499579) (lf 1071947981114949670) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 29140078338053) (lf 9371927859933582409756) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114325167) (lf 909815644542287880) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675162) (lf 9224173752363426136072) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490053) (lf 9224173767756588924964) (lf 3490053) (lf 3490053)))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 8781713126461723738162) (lf 40134926016521)) (node (lf 7449485359) (lf 9371909852132142661672) (lf 7449485359) (lf 7449485359)) (node (lf 120410282221707) (lf 141301338292306) (lf 120410282221707) (lf 120410282221707)) (node (lf 16712016041) (lf 8707745986390446866446) (lf 16712016041) (lf 16712016041))) (node (node (lf 11879456905) (lf 9371765723749927010320) (lf 9224444021117626990696) (lf 11879456905)) (node (lf 134702591025317) (lf 7600896327959819272246) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448521) (lf 1071954578654478386) (lf 14027448521) (lf 14027448521)) (node (lf 68177774944308) (lf 9002812831175090257942) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 102815008776331) (lf 8855364980474223640600) (lf 102815008776331) (lf 102815008776331)) (node (lf 138001394393267) (lf 9372062994310682837068) (lf 138001394393267) (lf 138001394393267)) (node (lf 999917878962176150) (lf 7748272096877392019464) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 68727732084797) (lf 1071964473789366340) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3624255527) (lf 8855220868584682405918) (lf 3624255527) (lf 3624255527)) (node (lf 2105535) (lf 738668412871671822) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 9076743914961557405704) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 8781596025174830497828) (lf 3375389) (lf 3375389)))) (node (node (node (lf 614411) (lf 3441023) (lf 9002956971651933814852) (lf 614411)) (node (lf 1071961176731410574) (lf 6863008546213539004462) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121509793849541) (lf 747687700647411745) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127393965) (lf 9076743918260092289038) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12147990675) (lf 9371864802941729341456) (lf 12147990675) (lf 12147990675)) (node (lf 65425170161703) (lf 9371900852629469298742) (lf 65425170161703) (lf 65425170161703)) (node (lf 119861130461395) (lf 1157559257807093828) (lf 119861130461395) (lf 119861130461395)) (node (lf 69277286588470) (lf 8560235088593331830806) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 12684861595) (lf 8043492070646436053020) (lf 12684861595) (lf 12684861595)) (node (lf 8389107765) (lf 9298239993616737894484) (lf 8389107765) (lf 8389107765)) (node (lf 14564384981) (lf 9076473698983914684424) (lf 14564384981) (lf 14564384981)) (node (lf 69827243729007) (lf 1126015365899305042) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 57727649128457) (lf 8043708244528061857822) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734412128261) (lf 945833995731091470) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587355) (lf 8559964868217642598414) (lf 17114587355) (lf 17114587355)) (node (lf 3391789) (lf 9002812839971183280166) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13758734493) (lf 6715317483540607893520) (lf 9224480030123436720196) (lf 13758734493)) (node (lf 16174686381) (lf 7896107279136445759534) (lf 16174686381) (lf 16174686381)) (node (lf 5436465167) (lf 1157522971909570598) (lf 5436465167) (lf 5436465167)) (node (lf 16175194319) (lf 738675011350724630) (lf 16175194319) (lf 16175194319))) (node (node (lf 47832447049751) (lf 6420169582758764707864) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 9371864826031473524794) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330785989) (lf 1157552661676752978) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440393785) (lf 801730903960600612) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8191210140627843104918) (lf 8855256896282189807644) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341791) (lf 9298276037806919712880) (lf 4228341791) (lf 4228341791)) (node (lf 12765696389844770185298) (lf 7748371176069194350600) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9445881521099733975230) (lf 7453232293481722200100) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128105521160329) (lf 7600842277067709333544) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 1157515274254319638) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 1125984578768420878) (lf 1827033) (lf 1827033)) (node (lf 3506497) (lf 8707908129171172032550) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 2483101701) (lf 3408225) (lf 8707773027779420438578) (lf 2483101701)) (node (lf 11068532865974057410596) (lf 9371864816135868874792) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1044953874766045320) (lf 91269800927270) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 135255904026790) (lf 7231925395697705566222) (lf 135255904026790) (lf 135255904026790))) (node (node (lf 927837191354318991) (lf 6862963493724590800912) (lf 9076843034835289964626) (lf 927837191354318991)) (node (lf 64325255864357) (lf 9150566940944269787182) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 1157562554328760358) (lf 1712209) (lf 1712209)) (node (lf 132507192107185) (lf 9224110709665224228886) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10268893321) (lf 8855220865286147522584) (lf 10268893321) (lf 10268893321)) (node (lf 16711622837) (lf 9298086864632337252424) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003799) (lf 1157559260625666158) (lf 65426781003799) (lf 65426781003799)) (node (lf 69277487677498) (lf 882803393834811442) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 28590255415300) (lf 6420223629252828135454) (lf 28590255415300) (lf 28590255415300)) (node (lf 516129) (lf 1157554855733985288) (lf 516129) (lf 516129)) (node (lf 8389369947) (lf 8781532959386884407304) (lf 8389369947) (lf 8389369947)) (node (lf 3375377) (lf 8781532974780047196196) (lf 3375377) (lf 3375377)))) (node (node (node (lf 92919001391241) (lf 3449251) (lf 9003083062545895768114) (lf 92919001391241)) (node (lf 7449468967) (lf 8043591158634331406380) (lf 7449468967) (lf 7449468967)) (node (lf 119860593516682) (lf 141303083122796) (lf 119860593516682) (lf 119860593516682)) (node (lf 1117024664621220008) (lf 9224254820455253835790) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1269907) (lf 7822257235954015617040) (lf 9076870070726705397868) (lf 1269907)) (node (lf 16443154597) (lf 9150422830154240180278) (lf 16443154597) (lf 16443154597)) (node (lf 14027432081) (lf 1157562555134066738) (lf 14027432081) (lf 14027432081)) (node (lf 139104664330421) (lf 7748515298953851863062) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6862900449933387776138) (lf 9371900836136794882072) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001528610971) (lf 8855401038958056620110) (lf 138001528610971) (lf 138001528610971)) (node (lf 1108007568553951382) (lf 9002650693891923230728) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658419804) (lf 945866982757646410) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282355879) (lf 7896026205547059920926) (lf 12282355879) (lf 12282355879)) (node (lf 2105533) (lf 747675612126429198) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 9224416946743304585224) (lf 6376087639) (lf 6376087639)) (node (lf 3490077) (lf 9003056033251550101540) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10403045515) (lf 5756068777307456864272) (lf 8781695121958818873412) (lf 10403045515)) (node (lf 3288719401) (lf 8855256906177794457646) (lf 3288719401) (lf 3288719401)) (node (lf 14832738507) (lf 801730902282879012) (lf 14832738507) (lf 14832738507)) (node (lf 138554371571884) (lf 9003056021156922195982) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 14295474329) (lf 7896161305839299887120) (lf 14295474329) (lf 14295474329)) (node (lf 93696104730989123407855654) (lf 9371909859828724056118) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119861130453138) (lf 1044946175029739594) (lf 119861130453138) (lf 119861130453138)) (node (lf 17114800375) (lf 9076743922658138800150) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302559) (lf 6715371533333206204444) (lf 1302559) (lf 1302559)) (node (lf 12685107381) (lf 9298140915524447191126) (lf 12685107381) (lf 12685107381)) (node (lf 14564368585) (lf 801725405194502152) (lf 14564368585) (lf 14564368585)) (node (lf 69827243663423) (lf 1108013062017695848) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 97318121824421) (lf 8855392005370522796062) (lf 97318121824421) (lf 97318121824421)) (node (lf 46184589205508) (lf 1157554856136638478) (lf 46184589205508) (lf 46184589205508)) (node (lf 14967038111) (lf 9224047654872394416142) (lf 14967038111) (lf 14967038111)) (node (lf 3424565) (lf 8560172046994641551398) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112161730035850) (lf 7822122127965194256400) (lf 9076743951245441122378) (lf 112161730035850)) (node (lf 32439284441139) (lf 9371864819434403758126) (lf 32439284441139) (lf 32439284441139)) (node (lf 61029271330891) (lf 909818394999078950) (lf 61029271330891) (lf 61029271330891)) (node (lf 17114718415) (lf 909811797191114774) (lf 17114718415) (lf 17114718415))) (node (node (lf 100615582834835) (lf 6198817661073102192664) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 9371873833230728282170) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443416787) (lf 1157555960211685458) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955258445145505848) (lf 1044925283839049764) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270367) (lf 9297996768450533867548) (lf 270367) (lf 270367)) (node (lf 8523341879) (lf 10805788801) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139083) (lf 6567788562548890320904) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056895) (lf 8781397866791225835556) (lf 1056895) (lf 1056895))) (node (node (lf 8560118005452542083208) (lf 9371729708147047514152) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 4899512329) (lf 1157522970835828758) (lf 4899512329) (lf 4899512329)) (node (lf 1810649) (lf 7453223274187839537166) (lf 1810649) (lf 1810649)) (node (lf 3391821) (lf 9224416963235979001894) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1122313) (lf 3514795) (lf 9224281861844227407922) (lf 1122313)) (node (lf 12684992677) (lf 9298086847040151207976) (lf 12684992677) (lf 12684992677)) (node (lf 43435877294091) (lf 107762945310788) (lf 43435877294091) (lf 43435877294091)) (node (lf 62129453998121) (lf 8707664921597154050062) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10035244966473436872712) (lf 7379481334988652527632) (lf 9224435001823744327762) (lf 10035244966473436872712)) (node (lf 101716973740197) (lf 9372026949020989390894) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465169) (lf 1157536166854606898) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464106941382832) (lf 8707610882799672016918) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14563877001) (lf 9371765728147973521432) (lf 14563877001) (lf 14563877001)) (node (lf 1531963) (lf 9372026963314640552008) (lf 1531963) (lf 1531963)) (node (lf 135804250415315) (lf 1157562559697469558) (lf 135804250415315) (lf 135804250415315)) (node (lf 139654890217690) (lf 1062947378929958962) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 11544101029) (lf 7822176178857304195102) (lf 11544101029) (lf 11544101029)) (node (lf 1056825) (lf 725162012908371982) (lf 1056825) (lf 1056825)) (node (lf 6241820701) (lf 8560199052099731406856) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 7748542328248197529636) (lf 3490065) (lf 3490065)))) (node (node (node (lf 92369178460297) (lf 3416479) (lf 8707773037675025088580) (lf 92369178460297)) (node (lf 91277957943850287122137102) (lf 7527109346167288709164) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132458688581) (lf 141303217340526) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722466349) (lf 8781559984283183562766) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 9371783738148436525072) (lf 9224480056511715786868) (lf 12013723795)) (node (lf 65424767508531) (lf 9371864823832450269238) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728595) (lf 1157536168062566468) (lf 1728595) (lf 1728595)) (node (lf 138554908508340) (lf 9002893895968383074326) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 8043618171440365453450) (lf 9298239960631389061144) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004373065261210) (lf 9298239990318203011150) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901719) (lf 6567716504954852261896) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792886373586534460) (lf 1098989370088521802) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31338833174565) (lf 8043618172535514284062) (lf 31338833174565) (lf 31338833174565)) (node (lf 1450145) (lf 882783596853862414) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 9224470989938833129480) (lf 6376054863) (lf 6376054863)) (node (lf 3473695) (lf 9076897052742051069988) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11611021451) (lf 6715299469142098378768) (lf 8781713136357328388164) (lf 11611021451)) (node (lf 3288702993) (lf 7600896323561772761134) (lf 3288702993) (lf 3288702993)) (node (lf 15906513101) (lf 1044925280483049505) (lf 15906513101) (lf 15906513101)) (node (lf 69826572574767) (lf 9076861011850404134926) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 116558702772370) (lf 9298122862643030704144) (lf 116558702772370) (lf 116558702772370)) (node (lf 105015642841255) (lf 9372062982216054931510) (lf 105015642841255) (lf 105015642841255)) (node (lf 51132995625029) (lf 1157555959674814538) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114783959) (lf 9076843001849941131286) (lf 17114783959) (lf 17114783959))) (node (node (lf 10551960982613844549654) (lf 9371702679952213475356) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12685058221) (lf 9372062999808240975958) (lf 12685058221) (lf 12685058221)) (node (lf 14564270233) (lf 1044919785072951304) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186097745982) (lf 1099009161297821806) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 97318121824393) (lf 9298140884738121613342) (lf 97318121824393) (lf 97318121824393)) (node (lf 13691846853) (lf 1157559254183215118) (lf 13691846853) (lf 13691846853)) (node (lf 778333) (lf 882790198889971726) (lf 778333) (lf 778333)) (node (lf 3391803) (lf 7748542329347709157414) (lf 3391803) (lf 3391803)))) (node (node (node (lf 43432789811215) (lf 9371648630159615164432) (lf 9003056054142271029322) (lf 43432789811215)) (node (lf 102816619602099) (lf 9150512897748741242926) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929465358) (lf 1157540564095877158) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 1071941383776747542) (lf 1974385) (lf 1974385))) (node (node (lf 118209782161559) (lf 7895918115857467949080) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639543) (lf 9371909862027747311674) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206597) (lf 1157562557281550418) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641238745) (lf 1107975678622351396) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1319071) (lf 9371864809538799108124) (lf 1319071) (lf 1319071)) (node (lf 12819325111) (lf 725157614459142152) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356811) (lf 8781397851398063046664) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105599) (lf 7231925407792333471780) (lf 2105599) (lf 2105599))) (node (node (lf 3154485259) (lf 7896026211044618059816) (lf 3154485259) (lf 3154485259)) (node (lf 57729259970569) (lf 1044923634303172630) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777873) (lf 8781388847497343172622) (lf 1777873) (lf 1777873)) (node (lf 3391829) (lf 9076897053841562697766) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 40133852209157) (lf 3441009) (lf 9076743938051301589042) (lf 40133852209157)) (node (lf 1062952877965025444) (lf 9298113868637915480104) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 42886054371338) (lf 111061010227274) (lf 42886054371338) (lf 42886054371338)) (node (lf 61579698176040) (lf 9224173755661961019406) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 9731956873) (lf 6862999522521609830416) (lf 9003074085033454960744) (lf 9731956873)) (node (lf 12148170917) (lf 9371864822732938641460) (lf 12148170917) (lf 12148170917)) (node (lf 7583965257) (lf 1044932980890206258) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 7748434234160559046678) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120407060603027) (lf 7822320290746845429784) (lf 120407060603027) (lf 120407060603027)) (node (lf 8254906427) (lf 9371900864724097204300) (lf 8254906427) (lf 8254906427)) (node (lf 122609976631447) (lf 6124958618387998687240) (lf 122609976631447) (lf 122609976631447)) (node (lf 139654822838458) (lf 909834887203733572) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 30239724216359) (lf 6862972508620426952734) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564861) (lf 84671925854222) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 9076707886164538376200) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 9076707901557701165092) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900812294652559497) (lf 3539325) (lf 9224281871739832057924) (lf 900812294652559497)) (node (lf 131403384938639) (lf 9371864818334892130348) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285802504260) (lf 135250736005238) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 61579966644268) (lf 8560235084195285319694) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 14161436819) (lf 8855337954478412857360) (lf 14161436819) (lf 14161436819)) (node (lf 65425170161715) (lf 9371873831031705026614) (lf 65425170161715) (lf 65425170161715)) (node (lf 6040485971) (lf 1044942876494856260) (lf 6040485971) (lf 6040485971)) (node (lf 69827109511223) (lf 8707773012386257649686) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 156136825421853) (lf 6862900449926877265948) (lf 156136825421853) (lf 156136825421853)) (node (lf 4094124077) (lf 8043744303011894837332) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 8559964864919107715080) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345000124) (lf 1062964971116003410) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57728185999399) (lf 7600959365160463040542) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 909815644944941070) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 6567716508253387145230) (lf 6375989279) (lf 6375989279)) (node (lf 3424553) (lf 7748434242956652068902) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13758734475) (lf 7822104113566684741648) (lf 9003083072441500418116) (lf 13758734475)) (node (lf 7583703057) (lf 9150422825756193669166) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 1071946878649925665) (lf 1695823) (lf 1695823)) (node (lf 69276749652014) (lf 9224443971639603740686) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 1237015) (lf 9298239956233342550032) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 9298059835337991585850) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308438262711230546) (lf 1157560357721391178) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1144050661371592886) (lf 9003083047152732979222) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 105014032031887) (lf 9297942725255005323292) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980091053) (lf 9372026973210245202010) (lf 16980091053) (lf 16980091053)) (node (lf 67626206978131) (lf 6125057697579801018376) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204578889919) (lf 1126034057596977268) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 101716168319113) (lf 9298275992726942973982) (lf 101716168319113) (lf 101716168319113)) (node (lf 5772001352) (lf 1157562552718147598) (lf 5772001352) (lf 5772001352)) (node (lf 729169) (lf 1062934183985119246) (lf 729169) (lf 729169)) (node (lf 3375425) (lf 8707809049979369701414) (lf 3375425) (lf 3375425)))) (node (node (node (lf 351306060776202250) (lf 7822131135164449013776) (lf 9076861044835752968266) (lf 351306060776202250)) (node (lf 100067639189650) (lf 8855392014166615818286) (lf 100067639189650) (lf 100067639189650)) (node (lf 131406606491851) (lf 1062940778772611105) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129722695761) (lf 6567779563046216957974) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963857191877664914) (lf 7379454317788934766616) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 3825541145) (lf 9371927876426256826426) (lf 3825541145) (lf 3825541145)) (node (lf 9003002018649834406084) (lf 1157559260223012968) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056315) (lf 909818394529316902) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 7896161312436369653788) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 882780298318979080) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855771) (lf 8560090965708674318344) (lf 138003407855771) (lf 138003407855771)) (node (lf 3391749) (lf 8707664933691781955620) (lf 3391749) (lf 3391749))) (node (node (lf 3087368202) (lf 7896044225443127574568) (lf 3087368202) (lf 3087368202)) (node (lf 119310502109321) (lf 1157559254720086038) (lf 119310502109321) (lf 119310502109321)) (node (lf 1712289) (lf 7231871352502177021966) (lf 1712289) (lf 1712289)) (node (lf 3539285) (lf 8560172053591711318066) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 81924) (lf 3490139) (lf 9224254840246463135794) (lf 81924)) (node (lf 7315234853) (lf 8855337967672552390696) (lf 7315234853) (lf 7315234853)) (node (lf 972891882211803272) (lf 141298251284516) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2023663) (lf 8781397854696597929998) (lf 2023663) (lf 2023663))) (node (node (lf 783713206245908618) (lf 7379454313390888255504) (lf 8707908153360427843666) (lf 783713206245908618)) (node (lf 64325255864371) (lf 9298122879135705120814) (lf 64325255864371) (lf 64325255864371)) (node (lf 999913480378728590) (lf 1098969576328445985) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 111225898279994892218925104) (lf 8707601875600417259542) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10330573028833030774806) (lf 7600842268271616311320) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16711622839) (lf 9372080998813587701818) (lf 16711622839) (lf 16711622839)) (node (lf 6376054867) (lf 1157560360003092588) (lf 6376054867) (lf 6376054867)) (node (lf 69277555056730) (lf 1098969578879221798) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 28590255439909) (lf 9298239962830412316700) (lf 28590255439909) (lf 28590255439909)) (node (lf 17114325151) (lf 945844441561317384) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029609626) (lf 7453367386077380771848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 7453367401470543560740) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 9003074055346641010738) (lf 40134926082057)) (node (lf 61026184060967) (lf 9298239969427482083368) (lf 61026184060967) (lf 61026184060967)) (node (lf 119860593524939) (lf 127554154610792) (lf 119860593524939) (lf 119860593524939)) (node (lf 15638012073) (lf 8781532962685419290638) (lf 15638012073) (lf 15638012073))) (node (node (lf 14026940553) (lf 7379535378184181071888) (lf 9076897090125446414440) (lf 14026940553)) (node (lf 12685058213) (lf 7896044233139708969014) (lf 12685058213) (lf 12685058213)) (node (lf 16174948559) (lf 1157555958064201778) (lf 16174948559) (lf 16174948559)) (node (lf 65978550091828) (lf 9076599807470062682134) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 120407194820747) (lf 9298086838244058185752) (lf 120407194820747) (lf 120407194820747)) (node (lf 138001394393243) (lf 9372081008709192351820) (lf 138001394393243) (lf 138001394393243)) (node (lf 9076798002144061571222) (lf 8559928836122088685576) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366109) (lf 1098986071553638468) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 100617059377319) (lf 9371729702649489375262) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548473) (lf 1157515273717448718) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 9224317867551502254088) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 9002956954059747770404) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1171595) (lf 3473791) (lf 9076743947946906239044) (lf 1171595)) (node (lf 8781505959783715618958) (lf 7600878309163263246382) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871749) (lf 747687706754334756) (lf 130305886871749) (lf 130305886871749)) (node (lf 138554573168844) (lf 9224317870850037137422) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 14295474323) (lf 7822347307946563190800) (lf 14295474323) (lf 14295474323)) (node (lf 65425170161687) (lf 8855401025763917086774) (lf 65425170161687) (lf 65425170161687)) (node (lf 981902380739747986) (lf 1157560357318737988) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 567519531733008438) (lf 8707809041183276679190) (lf 567519531733008438) (lf 567519531733008438))) (node (node (lf 14832345243) (lf 8855148809891132719132) (lf 14832345243) (lf 14832345243)) (node (lf 4094009373) (lf 9372026969911710318676) (lf 4094009373) (lf 4094009373)) (node (lf 14564384969) (lf 9224047651573859532808) (lf 14564384969) (lf 14564384969)) (node (lf 69827243728991) (lf 1062977065743908968) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 89462576903014139050622984) (lf 8855364983772758523934) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 46184589230149) (lf 1044913185855119374) (lf 46184589230149) (lf 46184589230149)) (node (lf 14967070879) (lf 8707538820807587446798) (lf 14967070879) (lf 14967070879)) (node (lf 3359023) (lf 9076599816266155704358) (lf 3359023) (lf 3359023)))) (node (node (node (lf 94568470151306) (lf 6862891436130552741904) (lf 8560235117180634153034) (lf 94568470151306)) (node (lf 11879653521) (lf 8855337970971087274030) (lf 11879653521) (lf 11879653521)) (node (lf 6375989323) (lf 882796790993436705) (lf 6375989323) (lf 6375989323)) (node (lf 16175194287) (lf 747682210605482006) (lf 16175194287) (lf 16175194287))) (node (node (lf 47281013456919) (lf 7600761203478323494936) (lf 47281013456919) (lf 47281013456919)) (node (lf 9076653869361651925142) (lf 8043708259921224646714) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804051) (lf 1157554860700041298) (lf 14832804051) (lf 14832804051)) (node (lf 66528440295513) (lf 882795697253416996) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8191210140627843104910) (lf 9297978754052024352796) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341883) (lf 9372063014101892137072) (lf 8523341883) (lf 8523341883)) (node (lf 12765696389844770185290) (lf 8560027915313891016712) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 9445881521099197104318) (lf 7748380198661611896868) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6789194545579406164104) (lf 7822203205952626606120) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436416069) (lf 747680004065992726) (lf 5436416069) (lf 5436416069)) (node (lf 1827025) (lf 6125057700878335901710) (lf 1827025) (lf 1827025)) (node (lf 3522881) (lf 8781695105466144456742) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 4630585349) (lf 3440993) (lf 8781560004074392862770) (lf 4630585349)) (node (lf 11879686309) (lf 7822347321140702724136) (lf 11879686309) (lf 11879686309)) (node (lf 8560262142083443753096) (lf 141298385502246) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 7453286324582622838798) (lf 1908841) (lf 1908841))) (node (node (lf 927837191354310794) (lf 7895981161854204739600) (lf 9224416987425234813010) (lf 927837191354310794)) (node (lf 64325524299813) (lf 9298140893534214635566) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465229) (lf 882803388063301665) (lf 5436465229) (lf 5436465229)) (node (lf 132507057856721) (lf 7231871356900223533078) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416393367) (lf 7379517368183718068248) (lf 12416393367) (lf 12416393367)) (node (lf 12416524441) (lf 9371873840927309676616) (lf 12416524441) (lf 12416524441)) (node (lf 7986733143) (lf 1157560360137310318) (lf 7986733143) (lf 7986733143)) (node (lf 140204713140443) (lf 909824991599083570) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 99517413531813) (lf 6715371534432717832222) (lf 99517413531813) (lf 99517413531813)) (node (lf 1056831) (lf 1071945231127920648) (lf 1056831) (lf 1056831)) (node (lf 6241869853) (lf 9076680864566774104072) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 9002893903664964468772) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110511187435657) (lf 3506553) (lf 9224471013028577312818) (lf 110511187435657)) (node (lf 7449600047) (lf 8043600165833586163756) (lf 7449600047) (lf 7449600047)) (node (lf 1679437) (lf 130852219371553) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 7748542316153569624078) (lf 1941613) (lf 1941613))) (node (node (lf 1466515) (lf 8043618164838932889616) (lf 9076897092324469669996) (lf 1466515)) (node (lf 9002857885867424759972) (lf 9297996782744185028662) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 909834881834975265) (lf 16174948553) (lf 16174948553)) (node (lf 138555110105300) (lf 8560172038198548529174) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 8043492070650799079562) (lf 9371909843336049639448) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 138001260109979) (lf 9150548944137946316878) (lf 138001260109979) (lf 138001260109979)) (node (lf 1777753) (lf 9076437670186895654920) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419772) (lf 1044946174559977546) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 100067236446375) (lf 9297978755151535980574) (lf 100067236446375) (lf 100067236446375)) (node (lf 1515697) (lf 1157516373229092878) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 8781713103371979554824) (lf 6376087631) (lf 6376087631)) (node (lf 3359007) (lf 9076843009546522525732) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13624270987) (lf 5829855753602429288464) (lf 9003056050843736145988) (lf 13624270987)) (node (lf 3288719377) (lf 9150404811357684154414) (lf 3288719377) (lf 3288719377)) (node (lf 15906480331) (lf 909817289648668705) (lf 15906480331) (lf 15906480331)) (node (lf 1135039063399170220) (lf 9076842997451894620174) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 14295670937) (lf 8855391997673941401616) (lf 14295670937) (lf 14295670937)) (node (lf 93696104730989123407757334) (lf 9298140897932261146678) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 1157552661139882058) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 9224317875248083648534) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 34636696838159) (lf 7600815248872875294748) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685107373) (lf 9371927891819419615318) (lf 12685107373) (lf 12685107373)) (node (lf 16711885013) (lf 882790198487318536) (lf 16711885013) (lf 16711885013)) (node (lf 69826975227967) (lf 1126027460527210600) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 101716168335525) (lf 9298113863140357341214) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111747322053) (lf 1071945231530573838) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 738675010813853710) (lf 17114587343) (lf 17114587343)) (node (lf 3359031) (lf 8707745999584586399782) (lf 3359031) (lf 3359031)))) (node (node (node (lf 112161730035856) (lf 7895909104260166680592) (lf 9224317903835385970762) (lf 112161730035856)) (node (lf 3624304691) (lf 7896134300734210031662) (lf 3624304691) (lf 3624304691)) (node (lf 61028197556239) (lf 909818392851595302) (lf 61028197556239) (lf 61028197556239)) (node (lf 17114718383) (lf 945840594210144278) (lf 17114718383) (lf 17114718383))) (node (node (lf 118207768879251) (lf 6420178589958019465240) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655861) (lf 7896161328929044070458) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771141) (lf 1108000964973576225) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955257345633878072) (lf 1062939682348564516) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270365) (lf 7896107269240841109532) (lf 270365) (lf 270365)) (node (lf 4228243487) (lf 141300398063649) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139035) (lf 7231871349203642138632) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056893) (lf 9002758795676143108132) (lf 1056893) (lf 1056893))) (node (node (lf 8560118009301034123400) (lf 6863008542915004121128) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7047094345) (lf 1157532866440626198) (lf 7047094345) (lf 7047094345)) (node (lf 1810641) (lf 7748371179367729233934) (lf 1810641) (lf 1810641)) (node (lf 3457357) (lf 8781713119864653971494) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 13745036271621) (lf 3539297) (lf 8560235103986494619698) (lf 13745036271621)) (node (lf 130304812884133) (lf 9371873823335123632168) (lf 130304812884133) (lf 130304812884133)) (node (lf 50032947060747) (lf 141300398768196) (lf 50032947060747) (lf 50032947060747)) (node (lf 66527500509225) (lf 8781451897892126474254) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10035389090458612408334) (lf 7600842263873569800208) (lf 9076870056433054236754) (lf 10035389090458612408334)) (node (lf 12416622771) (lf 9372062977818008420398) (lf 12416622771) (lf 12416622771)) (node (lf 5436448841) (lf 945853783786012705) (lf 5436448841) (lf 5436448841)) (node (lf 9445818463007429755056) (lf 9076545764274534137878) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7969822190145161576584) (lf 8043618169236979400728) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094124083) (lf 9372062992111659581512) (lf 4094124083) (lf 4094124083)) (node (lf 119311441748119) (lf 5534662808028219293704) (lf 119311441748119) (lf 119311441748119)) (node (lf 139654890217658) (lf 1071954578184716338) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 12080971941) (lf 7895963155152276619294) (lf 12080971941) (lf 12080971941)) (node (lf 401441) (lf 1157507577135939598) (lf 401441) (lf 401441)) (node (lf 8389369933) (lf 8707773004689676255240) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 8560199067492894195748) (lf 3522833) (lf 3522833)))) (node (node (node (lf 109961364504713) (lf 3441021) (lf 8781560013969997512772) (lf 109961364504713)) (node (lf 97318524477583) (lf 8043618180232095678508) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551710789) (lf 134151224377460) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 9002920913168100835342) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 7600959357463881646096) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 7822347328837284118582) (lf 65424767508519) (lf 65424767508519)) (node (lf 50033618231379) (lf 945863679390810145) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982617780) (lf 9076680872263355498518) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 8043618172539877081226) (lf 9372026936926361485336) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126003273486450842) (lf 9372026966613175435342) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 5973401625) (lf 7231799291609604079624) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245805) (lf 1107996569343279178) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 22542605918217) (lf 8855274911780210950174) (lf 22542605918217) (lf 22542605918217)) (node (lf 2105521) (lf 882794047180668942) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 693636815516778510) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 9224471005331995918372) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13758505099) (lf 6862873421732043227152) (lf 9003074065242245660740) (lf 13758505099)) (node (lf 7583703085) (lf 7896044228741662457902) (lf 7583703085) (lf 7583703085)) (node (lf 15906480325) (lf 1044925282161328164) (lf 15906480325) (lf 15906480325)) (node (lf 62129856700463) (lf 9224434964440348983310) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 116560313385106) (lf 8855419019271705673744) (lf 116560313385106) (lf 116560313385106)) (node (lf 100617327796375) (lf 9372080996614564446262) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135158341) (lf 1107996566926999585) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114783927) (lf 8781713111068560949270) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960982613844549646) (lf 9371720694350722990108) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12685058205) (lf 9372081014206750490710) (lf 12685058205) (lf 12685058205)) (node (lf 16711884953) (lf 1071941382837223432) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711701987074490430) (lf 1108016360552579182) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 128104447402121) (lf 9371927861033094037534) (lf 128104447402121) (lf 128104447402121)) (node (lf 14228717765) (lf 1107963581577830414) (lf 14228717765) (lf 14228717765)) (node (lf 778329) (lf 909811796654243854) (lf 778329) (lf 778329)) (node (lf 3440955) (lf 8560199068592405823526) (lf 3440955) (lf 3440955)))) (node (node (node (lf 43433863553039) (lf 6198817656675055681552) (lf 9076843030437243453514) (lf 43433863553039)) (node (lf 102816485367955) (lf 9298086850338686091310) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405666967755) (lf 1044926379994693665) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946281) (lf 1107970180795777046) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118208171532435) (lf 8855148807692109463576) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639465) (lf 8855419042361449857082) (lf 3825639465) (lf 3825639465)) (node (lf 14832804037) (lf 1157554862176436328) (lf 14832804037) (lf 14832804037)) (node (lf 9445854497302812229816) (lf 1125990077131866148) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319069) (lf 7822347314543632957468) (lf 1319069) (lf 1319069)) (node (lf 12819325103) (lf 725162012505718792) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356763) (lf 7231925392399170682888) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105597) (lf 7453286336677250744356) (lf 2105597) (lf 2105597))) (node (node (lf 3959791627) (lf 8855256902879259574312) (lf 3959791627) (lf 3959791627)) (node (lf 99135754527527676485861384) (lf 1157552657650221078) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105561) (lf 9002749776382260445198) (lf 2105561) (lf 2105561)) (node (lf 3424597) (lf 9224480013630762303526) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 40134925950981) (lf 3457393) (lf 9224317890641246437426) (lf 40134925950981)) (node (lf 1433647) (lf 9371900844932887904296) (lf 1433647) (lf 1433647)) (node (lf 49483124137994) (lf 141300801421386) (lf 49483124137994) (lf 49483124137994)) (node (lf 65977744687144) (lf 7453367389375915655182) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 11879456911) (lf 7379517363785671557136) (lf 9076861061328427384936) (lf 11879456911)) (node (lf 134702322573477) (lf 9372026952319524274228) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436416017) (lf 1157552659529269298) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 8560090973405255712790) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120407060603019) (lf 8855337958876459368472) (lf 120407060603019) (lf 120407060603019)) (node (lf 8254873651) (lf 9371909871923351961676) (lf 8254873651) (lf 8254873651)) (node (lf 135804116164759) (lf 6567680476157833232392) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072701) (lf 945863684222763076) (lf 2072701) (lf 2072701))) (node (node (lf 29689901285415) (lf 7379481342685233922078) (lf 29689901285415) (lf 29689901285415)) (node (lf 1564857) (lf 141297580097550) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 8560235080896750436360) (lf 14832853197) (lf 14832853197)) (node (lf 3473689) (lf 9224281854147646013476) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1138699) (lf 3359103) (lf 8560235113882099269700) (lf 1138699)) (node (lf 131404458745999) (lf 8855364991469339918380) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724082885) (lf 141303754211446) (lf 114912724082885) (lf 114912724082885)) (node (lf 68177036410924) (lf 8707809036785230168078) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 10537345171) (lf 9298059812248247402512) (lf 10537345171) (lf 10537345171)) (node (lf 30239992635415) (lf 7896161326730020814902) (lf 30239992635415) (lf 30239992635415)) (node (lf 6040502355) (lf 1157552660737228868) (lf 6040502355) (lf 6040502355)) (node (lf 66528440148023) (lf 8781559988681230073878) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1279072875734892573) (lf 7600770212876601507868) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 4094124061) (lf 8855401042256591503444) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 8707538817509052563464) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513899808129212) (lf 1071972170370760786) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 57727112241161) (lf 7896107270340352737310) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412161093) (lf 909805198712061966) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 7231799294908138962958) (lf 8523603999) (lf 8523603999)) (node (lf 3457321) (lf 8560090982201348735014) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11611119761) (lf 5829873768000938803216) (lf 9076870048736472842308) (lf 11611119761)) (node (lf 11879702701) (lf 9297996778346138517550) (lf 11879702701) (lf 11879702701)) (node (lf 5436465227) (lf 1157559255659610148) (lf 5436465227) (lf 5436465227)) (node (lf 61580100878382) (lf 9076897040647423164430) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 30238650343447) (lf 9372026932528314974224) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322647) (lf 9371846811632964010042) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544308438262711230532) (lf 1157562556744679498) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2039929) (lf 9076870023447705403414) (lf 2039929) (lf 2039929))) (node (node (lf 105014031999119) (lf 9371729701549977747484) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 9298276025712291807322) (lf 1564735) (lf 1564735)) (node (lf 52232909905995) (lf 6567779555349635563528) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578824415) (lf 1126035157108605046) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 128105521160357) (lf 9372080983420424912926) (lf 128105521160357) (lf 128105521160357)) (node (lf 639048) (lf 88521022029846) (lf 639048) (lf 639048)) (node (lf 663585) (lf 1071941383239876622) (lf 663585) (lf 663585)) (node (lf 3408193) (lf 8781596026274342125606) (lf 3408193) (lf 3408193)))) (node (node (node (lf 351306061715726346) (lf 8043492064049366286352) (lf 9224434997425697816650) (lf 351306061715726346)) (node (lf 102266662445202) (lf 9298113871936450363438) (lf 102266662445202) (lf 102266662445202)) (node (lf 122609439694991) (lf 1157554857747251238) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129722695729) (lf 7231862349700968775702) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 963870386017198226) (lf 7895963151853741735960) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8120639529) (lf 9298239979323086733370) (lf 8120639529) (lf 8120639529)) (node (lf 1761367) (lf 1157560359734657128) (lf 1761367) (lf 1761367)) (node (lf 69827377979483) (lf 945847191548346406) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 29140078370853) (lf 8855392004271011168284) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292319) (lf 882794046778015752) (lf 12819292319) (lf 12819292319)) (node (lf 138003407790235) (lf 8707664918298619166728) (lf 138003407790235) (lf 138003407790235)) (node (lf 3416479) (lf 8781451909986754379812) (lf 3416479) (lf 3416479))) (node (node (lf 3892674570) (lf 8043618178033072422952) (lf 3892674570) (lf 3892674570)) (node (lf 128106595131529) (lf 1107967979624341526) (lf 128106595131529) (lf 128106595131529)) (node (lf 9445732885817342951584) (lf 7453232281387094294542) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359063) (lf 8707746006181656166450) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1204363) (lf 3539291) (lf 7748542335944778924082) (lf 1204363)) (node (lf 7315365933) (lf 9298059825442386935848) (lf 7315365933) (lf 7315365933)) (node (lf 1044949476249731208) (lf 91269800181793) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1958055) (lf 9002758783581515202574) (lf 1958055) (lf 1958055))) (node (node (lf 927828394321764490) (lf 7600815242275805528080) (lf 8781695129655400267858) (lf 927828394321764490)) (node (lf 64325524299827) (lf 9371909855430677545006) (lf 64325524299827) (lf 64325524299827)) (node (lf 8781650092566125297806) (lf 1157559255793827878) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107241) (lf 8781388851895389683734) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84628054252200188107210760) (lf 7822203197156533583896) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416622761) (lf 9371864833728054919240) (lf 12416622761) (lf 12416622761)) (node (lf 7986667603) (lf 1157562559026380908) (lf 7986667603) (lf 7986667603)) (node (lf 69277555056698) (lf 1107976778133979174) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 24191940468740) (lf 9372026939125384740892) (lf 24191940468740) (lf 24191940468740)) (node (lf 9371806279240076607646) (lf 1044923633363648520) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869909) (lf 7748515291257270468616) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 7748515306650433257508) (lf 3547567) (lf 3547567)))) (node (node (node (lf 324281164477046788) (lf 3408249) (lf 9076861031641613434930) (lf 324281164477046788)) (node (lf 4228243495) (lf 9372026945722454507560) (lf 4228243495) (lf 4228243495)) (node (lf 113263389532298) (lf 141302814687336) (lf 113263389532298) (lf 113263389532298)) (node (lf 132506789159081) (lf 9002893891570336563214) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7674638256168252850312) (lf 7527109330774125920272) (lf 9224471042715391262824) (lf 7674638256168252850312)) (node (lf 134702859460773) (lf 8043618185729653817398) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027432137) (lf 1107983375673507890) (lf 14027432137) (lf 14027432137)) (node (lf 68177573347380) (lf 9224173760060007530518) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 120409073901723) (lf 9371873814539030609944) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 7896161339924160348238) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108004270019068054) (lf 8707502788712033533960) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68727329366077) (lf 1107993270808395844) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745435815) (lf 7379517371482252951582) (lf 11745435815) (lf 11745435815)) (node (lf 1548465) (lf 747675606019481614) (lf 1548465) (lf 1548465)) (node (lf 16980353229) (lf 8781695088973470040072) (lf 16980353229) (lf 16980353229)) (node (lf 3440925) (lf 9076743930354720194596) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1269899) (lf 3506559) (lf 9224317900536851087428) (lf 1269899)) (node (lf 1450033) (lf 7822239238048180518958) (lf 1450033) (lf 1450033)) (node (lf 13758980293) (lf 1157516374705487908) (lf 13758980293) (lf 13758980293)) (node (lf 138554573168812) (lf 8707908115977032499214) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 14295670931) (lf 8043708236831480463376) (lf 14295670931) (lf 14295670931)) (node (lf 65424633159703) (lf 9150548930943806783542) (lf 65424633159703) (lf 65424633159703)) (node (lf 117661972979858) (lf 1157562556342026308) (lf 117661972979858) (lf 117661972979858)) (node (lf 65978684325942) (lf 8781596017478249103382) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 1548445) (lf 9297870667660967264284) (lf 1548445) (lf 1548445)) (node (lf 8389107757) (lf 9372081013107238862932) (lf 8389107757) (lf 8389107757)) (node (lf 16711885015) (lf 738675010411200520) (lf 16711885015) (lf 16711885015)) (node (lf 69827243728959) (lf 1071984264998666344) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 89464347826477860678582280) (lf 9371873817837565493278) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 41786274258948) (lf 1044923633766301710) (lf 41786274258948) (lf 41786274258948)) (node (lf 14967038159) (lf 8781325797102559870990) (lf 14967038159) (lf 14967038159)) (node (lf 3375413) (lf 7453367402570055188518) (lf 3375413) (lf 3375413)))) (node (node (node (lf 112160656195722) (lf 7526974222785304559632) (lf 8707809069770579001418) (lf 112160656195722)) (node (lf 16174686377) (lf 9298059828740921819182) (lf 16174686377) (lf 16174686377)) (node (lf 7449731147) (lf 882796795087323174) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735759) (lf 801725406134026262) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 47282624069655) (lf 8855139800492854706200) (lf 47282624069655) (lf 47282624069655)) (node (lf 9076626847213796245654) (lf 8855364999165921312826) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319301) (lf 1071972167417741345) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440295481) (lf 909817295017689124) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8191210140627843072142) (lf 9371765730346996776988) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228309039) (lf 9372081028500401651824) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439179) (lf 8781388844198808289288) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881518900173848766) (lf 8560036937906308562980) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8560118009301034123428) (lf 7895990182247599030312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973286981) (lf 747680010172940310) (lf 5973286981) (lf 5973286981)) (node (lf 2105567) (lf 6567779558648170446862) (lf 2105567) (lf 2105567)) (node (lf 3547567) (lf 9003056034351061729318) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 4630814725) (lf 3473761) (lf 9002920932959310135346) (lf 4630814725)) (node (lf 130304007577765) (lf 7896134297435675148328) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 97867340660786) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 7748434229762512535566) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187857) (lf 8043555114444149587984) (lf 8781713144053909782610) (lf 1187857)) (node (lf 11363716799950966136882) (lf 9371927869829187059758) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436465225) (lf 882803392157089842) (lf 5436465225) (lf 5436465225)) (node (lf 132507057856689) (lf 7748380190965030502422) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563877015) (lf 7600878297068635340824) (lf 14563877015) (lf 14563877015)) (node (lf 16711622825) (lf 9298113886230101524552) (lf 16711622825) (lf 16711622825)) (node (lf 7986667543) (lf 1157562559160598638) (lf 7986667543) (lf 7986667543)) (node (lf 139105067032763) (lf 945853788618113074) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 98967590600869) (lf 7379454321087469649950) (lf 98967590600869) (lf 98967590600869)) (node (lf 499761) (lf 1157559253780561928) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 9224254817156718952456) (lf 6241820749) (lf 6241820749)) (node (lf 3440913) (lf 9076680879959936892964) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110512261177481) (lf 3375485) (lf 7748542345840383574084) (lf 110512261177481)) (node (lf 7449468943) (lf 9371765739143089799212) (lf 7449468943) (lf 7449468943)) (node (lf 44535388921925) (lf 130852689494126) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930637) (lf 8560199055398266290190) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1728659) (lf 8855274904083629555728) (lf 9224471044914414518380) (lf 1728659)) (node (lf 1499191) (lf 7896107283534492270646) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 909834887673495620) (lf 14027399313) (lf 14027399313)) (node (lf 138555110105268) (lf 8707745990788493377558) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 8043618172539944263826) (lf 9298140881439586730008) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 855787295844221082) (lf 9371909873022863589454) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 5973401685) (lf 9224011622776840503304) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 1062960573069492298) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1384489) (lf 9371765731446508404766) (lf 1384489) (lf 1384489)) (node (lf 1515681) (lf 801729253887852558) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 9076861008551869251592) (lf 8523604059) (lf 8523604059)) (node (lf 3408159) (lf 9224416962136467374116) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13624369291) (lf 6346364587667236257808) (lf 9076843027138708570180) (lf 13624369291)) (node (lf 7583703087) (lf 9371765740242601426990) (lf 7583703087) (lf 7583703087)) (node (lf 130306155323589) (lf 909817295487451172) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 9224416950041839468558) (lf 1957999) (lf 1957999))) (node (node (lf 14295670941) (lf 9298113855443775946768) (lf 14295670941) (lf 14295670941)) (node (lf 101717107859607) (lf 9371927874227233570870) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369477) (lf 1157554860163170378) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130775) (lf 8781695096670051434518) (lf 16712130775) (lf 16712130775))) (node (node (lf 52228882882575) (lf 7822176177757792567324) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685107357) (lf 9298239994716249522262) (lf 12685107357) (lf 12685107357)) (node (lf 14564368537) (lf 909811796251590664) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634747998) (lf 1071986464021921900) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 92919941079177) (lf 8043744273325080887326) (lf 92919941079177) (lf 92919941079177)) (node (lf 116561924391109) (lf 1157555955648282638) (lf 116561924391109) (lf 116561924391109)) (node (lf 14966972575) (lf 747682210068611086) (lf 14966972575) (lf 14966972575)) (node (lf 3424567) (lf 8781532975879558823974) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1171471) (lf 8855139796094808195088) (lf 8707908148962381332554) (lf 1171471)) (node (lf 3892740147) (lf 8043708253324154880046) (lf 3892740147) (lf 3892740147)) (node (lf 6375989263) (lf 1157536166049300518) (lf 6375989263) (lf 6375989263)) (node (lf 16040714415) (lf 1044919786012475414) (lf 16040714415) (lf 16040714415))) (node (node (lf 100615985504407) (lf 7600770210677578252312) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655849) (lf 8855401027962940342330) (lf 3825655849) (lf 3825655849)) (node (lf 14564368581) (lf 1108000965712068690) (lf 14564368581) (lf 14564368581)) (node (lf 136905775554793) (lf 1071946881603321892) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270361) (lf 8855337961075482624028) (lf 270361) (lf 270361)) (node (lf 8523341871) (lf 141303082745889) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066955) (lf 7748380183268449107976) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056889) (lf 9076545771971115532324) (lf 1056889) (lf 1056889))) (node (node (lf 8560118009301034107016) (lf 7379517376979811090472) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7047159881) (lf 1157536164975558678) (lf 7047159881) (lf 7047159881)) (node (lf 2105565) (lf 8560027918612425900046) (lf 2105565) (lf 2105565)) (node (lf 3359055) (lf 9003074048749571244070) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 22541129293829) (lf 3375473) (lf 8707809056576439468082) (lf 22541129293829)) (node (lf 15906218149) (lf 7896161319033439420456) (lf 15906218149) (lf 15906218149)) (node (lf 50033081278475) (lf 111061009776673) (lf 50033081278475) (lf 50033081278475)) (node (lf 65978214719560) (lf 9002812826777043746830) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 82209907429036952849072136) (lf 7822203192758487072784) (lf 9224444009022999085138) (lf 82209907429036952849072136)) (node (lf 103915996995749) (lf 9372080992216517935150) (lf 103915996995749) (lf 103915996995749)) (node (lf 7583965261) (lf 945853789087875122) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 7231925400095752077334) (lf 2007157) (lf 2007157))) (node (node (lf 87421711769747) (lf 9297996766251510611992) (lf 87421711769747) (lf 87421711769747)) (node (lf 8254890043) (lf 9372081006510169096264) (lf 8254890043) (lf 8254890043)) (node (lf 135804250415255) (lf 693632417067548680) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144052860663316666) (lf 1107983375203745842) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12081004709) (lf 8855193846986918133790) (lf 12081004709) (lf 12081004709)) (node (lf 1056817) (lf 84671925067790) (lf 1056817) (lf 1056817)) (node (lf 6241755165) (lf 8781559980984648679432) (lf 6241755165) (lf 6241755165)) (node (lf 3375385) (lf 8781559996377811468324) (lf 3375385) (lf 3375385)))) (node (node (node (lf 109962438246537) (lf 3473789) (lf 9002920942854914785348) (lf 109962438246537)) (node (lf 131403519221903) (lf 7527172396562072010796) (lf 131403519221903) (lf 131403519221903)) (node (lf 59929625469003) (lf 141303619993716) (lf 59929625469003) (lf 59929625469003)) (node (lf 68177238007884) (lf 9076707889463073259534) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 12013756563) (lf 7822320286348798918672) (lf 12013756563) (lf 12013756563)) (node (lf 65424767508503) (lf 7896134305132256542774) (lf 65424767508503) (lf 65424767508503)) (node (lf 49483795300435) (lf 945863684692525124) (lf 49483795300435) (lf 49483795300435)) (node (lf 2023543) (lf 9224254824853300346902) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 9372080980121890029592) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078618) (lf 9372062995410194464846) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973385289) (lf 7453160220494521352200) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245757) (lf 1126010967852793930) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 57727112241189) (lf 9297996769550045495326) (lf 57727112241189) (lf 57727112241189)) (node (lf 2105505) (lf 882783600947789838) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 6051207674188580175886) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 9224480012531250675748) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11611119755) (lf 7526956208386795044880) (lf 9076861041537218084932) (lf 11611119755)) (node (lf 3288670225) (lf 8043618181331607306286) (lf 3288670225) (lf 3288670225)) (node (lf 15906611405) (lf 1157552658589745188) (lf 15906611405) (lf 15906611405)) (node (lf 69826438094895) (lf 9003083042754686468110) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 116560313417874) (lf 9298140877041540218896) (lf 116560313417874) (lf 116560313417874)) (node (lf 135801968418983) (lf 7527172404258653405242) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327403610181) (lf 1107996569813041226) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310192311) (lf 9076861016248450646038) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572614550765582) (lf 7822203199355556839452) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16980091061) (lf 9150666044325327929434) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 1107970179856252936) (lf 1794139) (lf 1794139)) (node (lf 140204578889967) (lf 1126030759062093934) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 97318121808009) (lf 9298239963929923944478) (lf 97318121808009) (lf 97318121808009)) (node (lf 14228750533) (lf 1107974028549603342) (lf 14228750533) (lf 14228750533)) (node (lf 778273) (lf 945840593673273358) (lf 778273) (lf 778273)) (node (lf 3506491) (lf 9076707902657212792870) (lf 3506491) (lf 3506491)))) (node (node (node (lf 43432789794827) (lf 6862900443329807499280) (lf 9224416983027188301898) (lf 43432789794827)) (node (lf 837769598330101906) (lf 9371873826633658515502) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 114912858300559) (lf 1044926381672955942) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946257) (lf 1125984579305291798) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782210711) (lf 9297870665461944008728) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639449) (lf 9150566947541339553850) (lf 3825639449) (lf 3825639449)) (node (lf 16443482325) (lf 1071984265468428392) (lf 16443482325) (lf 16443482325)) (node (lf 9445854497302006923448) (lf 801732003472228390) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319065) (lf 7896134290838605381660) (lf 1319065) (lf 1319065)) (node (lf 12819325087) (lf 88521021915144) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 7453286321284087955464) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105593) (lf 7748434241857140441124) (lf 2105593) (lf 2105593))) (node (node (lf 3959808011) (lf 9297978760649094119464) (lf 3959808011) (lf 3959808011)) (node (lf 114912455598217) (lf 1157554856673509398) (lf 114912455598217) (lf 114912455598217)) (node (lf 1777825) (lf 9076536752677232869390) (lf 1777825) (lf 1777825)) (node (lf 3473749) (lf 7453367409167124955186) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 22541666230281) (lf 3482023) (lf 8707908135768241799218) (lf 22541666230281)) (node (lf 3288719399) (lf 8855401018067335692328) (lf 3288719399) (lf 3288719399)) (node (lf 49483258355722) (lf 115459056353313) (lf 49483258355722) (lf 49483258355722)) (node (lf 16712081641) (lf 7748515294555805351950) (lf 16712081641) (lf 16712081641))) (node (node (lf 97316511015049) (lf 7822239221555506102288) (lf 9224435013918372233320) (lf 97316511015049)) (node (lf 16443154611) (lf 9372080995515052818484) (lf 16443154611) (lf 16443154611)) (node (lf 7583965201) (lf 1157554858552557618) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 8707664925995200561174) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120409073885339) (lf 9298059816646293913624) (lf 120409073885339) (lf 120409073885339)) (node (lf 11585104751533025091634) (lf 9371927886321861476428) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 135804653068439) (lf 7231763262812585050120) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727732084845) (lf 1044942876025094212) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3087335463) (lf 7895990176750040891422) (lf 3087335463) (lf 3087335463)) (node (lf 1564849) (lf 738668406630522894) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 8707809033486695284744) (lf 16980353243) (lf 16980353243)) (node (lf 3490073) (lf 8560235096289913225252) (lf 3490073) (lf 3490073)))) (node (node (node (lf 122891) (lf 3383707) (lf 8707809066472044118084) (lf 122891)) (node (lf 855780697969049742) (lf 9372026947921477763116) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306155323595) (lf 137449759260794) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091597) (lf 8781596013080202592270) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12147957907) (lf 8043699229632225706000) (lf 12147957907) (lf 12147957907)) (node (lf 65424633258023) (lf 8855392018564662329398) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410819158163) (lf 1157554859760517188) (lf 120410819158163) (lf 120410819158163)) (node (lf 69826975031351) (lf 9002920917566147346454) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1279072875734892573) (lf 7822131141761518780444) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 8389107771) (lf 9150548947436481200212) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 8781325793804024987656) (lf 5973286937) (lf 5973286937)) (node (lf 9445872510601273245884) (lf 1098993768135032914) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 57727649128485) (lf 8855337962174994251806) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336097181701) (lf 1157536164438687758) (lf 42336097181701) (lf 42336097181701)) (node (lf 14967070935) (lf 7453160223793056235534) (lf 14967070935) (lf 14967070935)) (node (lf 3506473) (lf 8707664934791293583398) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13758603409) (lf 6346382602065745772560) (lf 9076897070334237114436) (lf 13758603409)) (node (lf 11879686313) (lf 9371783754641110941742) (lf 11879686313) (lf 11879686313)) (node (lf 61028331806795) (lf 801731996492808225) (lf 61028331806795) (lf 61028331806795)) (node (lf 69276682272814) (lf 9224470993237368012814) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 47830836387863) (lf 9372080975723843518480) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 8043699252721969889338) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307530437) (lf 1044950569250865185) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440393833) (lf 9224470997635414523926) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7010483411371519295630) (lf 7379517370382741323804) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341815) (lf 9372063002007264231514) (lf 4228341815) (lf 4228341815)) (node (lf 67626341195859) (lf 7231862342004387381256) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204578824383) (lf 6567788577942053109796) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 128104447385737) (lf 6715398561528040243240) (lf 128104447385737) (lf 128104447385737)) (node (lf 704584) (lf 141297580163094) (lf 704584) (lf 704584)) (node (lf 106390194915959185433296928) (lf 1098962981004148750) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440961) (lf 9002956955159259398182) (lf 3440961) (lf 3440961)))) (node (node (node (lf 87420906365067) (lf 8855148803294062952464) (lf 9003083075740035301450) (lf 87420906365067)) (node (lf 102266796662930) (lf 9371900848231422787630) (lf 102266796662930) (lf 102266796662930)) (node (lf 131405532717199) (lf 1071947978161569825) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991999184944) (lf 7453223278585886048278) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 963870386419859607) (lf 8855193843688383250456) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8120639513) (lf 9372026955618059157562) (lf 8120639513) (lf 8120639513)) (node (lf 5973401683) (lf 1157562558757945448) (lf 5973401683) (lf 5973401683)) (node (lf 69827377979451) (lf 1044926383350677542) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 24741763391493) (lf 9371900838335818137628) (lf 24741763391493) (lf 24741763391493)) (node (lf 17114325175) (lf 882780302412906504) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675210) (lf 8781451894593591590920) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3449251) (lf 9002812838871671652388) (lf 3449251) (lf 3449251))) (node (node (lf 3892690954) (lf 9371783751342576058408) (lf 3892690954) (lf 3892690954)) (node (lf 128107132035209) (lf 1157560354231730198) (lf 128107132035209) (lf 128107132035209)) (node (lf 1958121) (lf 7748380186566983991310) (lf 1958121) (lf 1958121)) (node (lf 3424599) (lf 8781532982476628590642) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 1196170) (lf 3375457) (lf 8560199075189475590194) (lf 1196170)) (node (lf 59927477723173) (lf 9371846801737359360040) (lf 59927477723173) (lf 59927477723173)) (node (lf 1044953874296242312) (lf 91270270894118) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2023591) (lf 9076545759876487626766) (lf 2023591) (lf 2023591))) (node (node (lf 927837190414786698) (lf 8855193839290336739344) (lf 9003056058540317540434) (lf 927837190414786698)) (node (lf 64324987412517) (lf 8855419035764380090414) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071978771065200782) (lf 1157560355305472038) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 132507192107217) (lf 9076536757075279380502) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028833030774792) (lf 7895990173451506008088) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416622745) (lf 7896134315027861192776) (lf 12416622745) (lf 12416622745)) (node (lf 5839151127) (lf 1099009158747635745) (lf 5839151127) (lf 5839151127)) (node (lf 68177976049722) (lf 1125991176643493926) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 28589986979844) (lf 9372080982320913285148) (lf 28589986979844) (lf 28589986979844)) (node (lf 516157) (lf 1157552656710696968) (lf 516157) (lf 516157)) (node (lf 6241869901) (lf 8707745983091911983112) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 8560172045895129923620) (lf 3383707) (lf 3383707)))) (node (node (node (lf 324281165013917700) (lf 3424633) (lf 9224434984231558283314) (lf 324281165013917700)) (node (lf 3154436111) (lf 9372080988917983051816) (lf 3154436111) (lf 3154436111)) (node (lf 119860459298954) (lf 129753177866348) (lf 119860459298954) (lf 119860459298954)) (node (lf 136904835670185) (lf 9076680867865308987406) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1237139) (lf 7600896307069098344464) (lf 9224480049914646020200) (lf 1237139)) (node (lf 16443220149) (lf 8855274924974350483510) (lf 16443220149) (lf 16443220149)) (node (lf 16174948557) (lf 1157560356110778418) (lf 16174948557) (lf 16174948557)) (node (lf 136905641074869) (lf 7453367393773962166294) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073868947) (lf 7896161310237346398232) (lf 120409073868947) (lf 120409073868947)) (node (lf 138001528610995) (lf 8855392031758801862734) (lf 138001528610995) (lf 138001528610995)) (node (lf 1108007568621101206) (lf 8781289765007005958152) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 68727329235005) (lf 1126007669317910596) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282306727) (lf 7822239229252087496734) (lf 12282306727) (lf 12282306727)) (node (lf 1548449) (lf 747686058359308302) (lf 1548449) (lf 1548449)) (node (lf 1826911) (lf 9003056017858387312648) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 9224317882944665042980) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1663115) (lf 3539327) (lf 8707908145663846449220) (lf 1663115)) (node (lf 3288719405) (lf 7896026214343152943150) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629963) (lf 801730896981164065) (lf 130306960629963) (lf 130306960629963)) (node (lf 131957301805228) (lf 8781695092272004923406) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 12147990681) (lf 9298086833846011674640) (lf 12147990681) (lf 12147990681)) (node (lf 93694038668630720082395158) (lf 9298122883533751631926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119860996235410) (lf 1157540566511796298) (lf 119860996235410) (lf 119860996235410)) (node (lf 69277219209270) (lf 9002956946363166375958) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 1810589) (lf 9371657643955939688476) (lf 1810589) (lf 1810589)) (node (lf 8389107741) (lf 8855419057754612645974) (lf 8389107741) (lf 8389107741)) (node (lf 14564384921) (lf 747682209665957896) (lf 14564384921) (lf 14564384921)) (node (lf 69827243663455) (lf 1099005862762938472) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 89464347826477860678565896) (lf 7896161313535881281566) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 46184320770052) (lf 1157552657113350158) (lf 46184320770052) (lf 46184320770052)) (node (lf 17114587351) (lf 9002686725987477143566) (lf 17114587351) (lf 17114587351)) (node (lf 3391797) (lf 7748515307749944885286) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112161729937546) (lf 7600761199080276983824) (lf 8781596046065551425610) (lf 112161729937546)) (node (lf 1466419) (lf 9371846805035894243374) (lf 1466419) (lf 1466419)) (node (lf 5302214671) (lf 909818389160312865) (lf 5302214671) (lf 5302214671)) (node (lf 132507191861423) (lf 882790199426842646) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 47282624118807) (lf 9371648634557661675544) (lf 47282624118807) (lf 47282624118807)) (node (lf 9076653869361651826838) (lf 9298086856935755857978) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916741) (lf 1071972168693039186) (lf 14295916741) (lf 14295916741)) (node (lf 113643749955258445950812216) (lf 945846092036718628) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1318945) (lf 8043618171436002656284) (lf 1318945) (lf 1318945)) (node (lf 4228309023) (lf 9372081032898448162936) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139091) (lf 9224110701968642834440) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105473) (lf 8707610890496253411364) (lf 2105473) (lf 2105473))) (node (node (lf 8560081976655523119240) (lf 9297942731852075089960) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7047028805) (lf 1157516373765963798) (lf 7047028805) (lf 7047028805)) (node (lf 1826977) (lf 7231862345302922264590) (lf 1826977) (lf 1826977)) (node (lf 3539273) (lf 9076843010646034153510) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1170973288927657989) (lf 3490145) (lf 9076707909254282559538) (lf 1170973288927657989)) (node (lf 15906250925) (lf 8855364989270316662824) (lf 15906250925) (lf 15906250925)) (node (lf 50033081294923) (lf 141299190808626) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 8560090969007209201678) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44533509398537) (lf 9297933711458680799248) (lf 9076861049233799479378) (lf 44533509398537)) (node (lf 11363716799950966136868) (lf 9298239972726016966702) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965263) (lf 909824992068845618) (lf 7583965263) (lf 7583965263)) (node (lf 9445818464107209818288) (lf 8560036930209727168534) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12416393353) (lf 7896026202248525037592) (lf 12416393353) (lf 12416393353)) (node (lf 16711622809) (lf 9298239987019668127816) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038939215151126) (lf 1157560360539963508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204578660539) (lf 1044932980420444210) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 98967590600869) (lf 7600815249972386922526) (lf 98967590600869) (lf 98967590600869)) (node (lf 466993) (lf 1107974028146950152) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 7748542312855034740744) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 9224254832549881741348) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110512261243017) (lf 3391869) (lf 8560199085085080240196) (lf 110512261243017)) (node (lf 61026049777679) (lf 7379535393577343860780) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162635) (lf 130852219527278) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930605) (lf 8707773007988211138574) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403111059) (lf 9297996761853464100880) (lf 9076897093423981297774) (lf 10403111059)) (node (lf 31339772796967) (lf 9371846809433940754486) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948497) (lf 909834885526011972) (lf 16174948497) (lf 16174948497)) (node (lf 136355885252788) (lf 8781532967083465801750) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 8043618172539944263818) (lf 9371927857734559154200) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126004373065261234) (lf 9298140911126400680014) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973401673) (lf 693636815114125320) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672121417788) (lf 1071967772324249674) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 26940786663461) (lf 7600896314765679738910) (lf 26940786663461) (lf 26940786663461)) (node (lf 2105529) (lf 1157522970298957838) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 9224434961141814099976) (lf 6376087583) (lf 6376087583)) (node (lf 3440927) (lf 9076861023945032040484) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10537279627) (lf 6420151563962208682000) (lf 9224416979728653418564) (lf 10537279627)) (node (lf 3288703017) (lf 7527109347266800336942) (lf 3288703017) (lf 3288703017)) (node (lf 14027432133) (lf 909817293339967524) (lf 14027432133) (lf 14027432133)) (node (lf 69826572574799) (lf 8781713106670514438158) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 98966516727954) (lf 9371900831738748370960) (lf 98966516727954) (lf 98966516727954)) (node (lf 135802102669463) (lf 9372026953419035902006) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610195) (lf 1071967772794011722) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130743) (lf 9003056025554968707094) (lf 16712130743) (lf 16712130743))) (node (node (lf 52231030431759) (lf 9297915703657241051164) (lf 52231030431759) (lf 52231030431759)) (node (lf 16980091067) (lf 9372026971011221946454) (lf 16980091067) (lf 16980091067)) (node (lf 16711885001) (lf 945840593270620168) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186634616894) (lf 1126029659550466156) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 128104447402149) (lf 8855419026968287068190) (lf 128104447402149) (lf 128104447402149)) (node (lf 116561924391109) (lf 1098966829294845966) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587295) (lf 801725405597155342) (lf 17114587295) (lf 17114587295)) (node (lf 3359035) (lf 9076680881059448520742) (lf 3359035) (lf 3359035)))) (node (node (node (lf 25840603766799) (lf 9297861653864642740240) (lf 8781695125257353756746) (lf 25840603766799)) (node (lf 3892756531) (lf 8855364992568851546158) (lf 3892756531) (lf 3892756531)) (node (lf 7449731087) (lf 945847192018108454) (lf 7449731087) (lf 7449731087)) (node (lf 1144046262788145326) (lf 1062934184521990166) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 118208171548823) (lf 7822131139562495524888) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655833) (lf 9150548933142830039098) (lf 3825655833) (lf 3825655833)) (node (lf 16443449557) (lf 1157560358258262098) (lf 16443449557) (lf 16443449557)) (node (lf 136905775554777) (lf 1098968479367594020) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 270353) (lf 9371846795140289593372) (lf 270353) (lf 270353)) (node (lf 8523341855) (lf 639585916092006408) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356819) (lf 8560036922513145774088) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056881) (lf 9224119724561060380708) (lf 1056881) (lf 1056881))) (node (node (lf 3959808045) (lf 7822239234749645635624) (lf 3959808045) (lf 3959808045)) (node (lf 7047028745) (lf 1157540563022135318) (lf 7047028745) (lf 7047028745)) (node (lf 1810593) (lf 8707601871202370748430) (lf 1810593) (lf 1810593)) (node (lf 3457359) (lf 9003083055948826001446) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 22541666164741) (lf 3408241) (lf 8781596032871411892274) (lf 22541666164741)) (node (lf 15906349229) (lf 8855392010868080934952) (lf 15906349229) (lf 15906349229)) (node (lf 49483258363979) (lf 111061480194122) (lf 49483258363979) (lf 49483258363979)) (node (lf 65978214719528) (lf 9076599803072016171022) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 10035389090458612408328) (lf 7895990169053459496976) (lf 9224471030620763357266) (lf 10035389090458612408328)) (node (lf 12685058227) (lf 9371765743541136310324) (lf 12685058227) (lf 12685058227)) (node (lf 5436448785) (lf 1157540564901183538) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867093) (lf 7453286328980669349910) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87421711769739) (lf 9371783742546483036184) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228341811) (lf 7896161338824648720460) (lf 4228341811) (lf 4228341811)) (node (lf 135804653068499) (lf 6051171642093026263048) (lf 135804653068499) (lf 135804653068499)) (node (lf 138555311210682) (lf 1125997773713260594) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1368103) (lf 9297915704756752678942) (lf 1368103) (lf 1368103)) (node (lf 96718788214909369626001440) (lf 88521021964302) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 9002920909869565952008) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 9002920925262728740900) (lf 3408153) (lf 3408153)))) (node (node (node (lf 109962438312073) (lf 3506557) (lf 9076707919149887209540) (lf 109962438312073)) (node (lf 105015105872015) (lf 8043699245025388494892) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124504285802504266) (lf 135250265948193) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68177238007852) (lf 9224281842053018107918) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 14161240211) (lf 7896107262643771342864) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 9298086854736732602422) (lf 34638307680295) (lf 34638307680295)) (node (lf 5772050515) (lf 945863682545041476) (lf 5772050515) (lf 5772050515)) (node (lf 69827109511255) (lf 7748542320551616135190) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 156134677938205) (lf 6420178592157042720796) (lf 156134677938205) (lf 156134677938205)) (node (lf 4094124085) (lf 9372081009808703979598) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 7748308125674411048968) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513900345131228) (lf 1044950572606488658) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 57727649128487) (lf 9371783745845017919518) (lf 57727649128487) (lf 57727649128487)) (node (lf 9445588753034933305504) (lf 909805195020738574) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 6124994650483552600078) (lf 8523604047) (lf 8523604047)) (node (lf 3408169) (lf 7231925408891845099558) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13758603403) (lf 7600743184681767469072) (lf 9224434994127162933316) (lf 13758603403)) (node (lf 7583703081) (lf 8855274920576303972398) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898132676) (lf 1157554857613033508) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69276749652046) (lf 9076870019049658892302) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 116560313417880) (lf 9371927853336512643088) (lf 116560313417880) (lf 116560313417880)) (node (lf 135801968418967) (lf 7600959380553625829434) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327672045637) (lf 1107996567665557578) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 9224434968838395494422) (lf 16577650871) (lf 16577650871))) (node (node (lf 87421577519247) (lf 7895990175650529263644) (lf 87421577519247) (lf 87421577519247)) (node (lf 12684992669) (lf 9298239996915272777818) (lf 12684992669) (lf 12684992669)) (node (lf 51133398278219) (lf 1125984578365767688) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204578889951) (lf 1108019659087462516) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 128104984289445) (lf 9372026940224896368670) (lf 128104984289445) (lf 128104984289445)) (node (lf 5839118409) (lf 1157560353694859278) (lf 5839118409) (lf 5839118409)) (node (lf 761937) (lf 1044919785475604494) (lf 761937) (lf 761937)) (node (lf 3522875) (lf 8560235097389424853030) (lf 3522875) (lf 3522875)))) (node (node (node (lf 43433863667727) (lf 7379409277394614468624) (lf 9003074068540780544074) (lf 43433863667727)) (node (lf 102266796671155) (lf 7896161322331974303790) (lf 102266796671155) (lf 102266796671155)) (node (lf 131405666967695) (lf 1157552658723962918) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946225) (lf 6125057705276382412822) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 819742003801809042) (lf 6715371531134182948888) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8120639541) (lf 9298140900131284402234) (lf 8120639541) (lf 8120639541)) (node (lf 16443416773) (lf 1157555961688080488) (lf 16443416773) (lf 16443416773)) (node (lf 9445854496202495295672) (lf 882796796765044774) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319057) (lf 8855364982673246896156) (lf 1319057) (lf 1319057)) (node (lf 17114325179) (lf 801729253485199368) (lf 17114325179) (lf 17114325179)) (node (lf 120410684874907) (lf 7748434226463977652232) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105585) (lf 8560090981101837107236) (lf 2105585) (lf 2105585))) (node (node (lf 3892690988) (lf 9371765736944066543656) (lf 3892690988) (lf 3892690988)) (node (lf 128107668906181) (lf 1157555956185153558) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105553) (lf 6567788565847425204238) (lf 2105553) (lf 2105553)) (node (lf 3490133) (lf 7748515314347014651954) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 40133852274697) (lf 3506545) (lf 9003056040948131495986) (lf 40133852274697)) (node (lf 3288719375) (lf 9298122875837170237480) (lf 3288719375) (lf 3288719375)) (node (lf 120410416455883) (lf 115459526705234) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016073) (lf 8560172033800502018062) (lf 16712016073) (lf 16712016073))) (node (node (lf 114908697059465) (lf 7896026197850478526480) (lf 9003083092232709718120) (lf 114908697059465)) (node (lf 12416622757) (lf 7379535399074901999670) (lf 12416622757) (lf 12416622757)) (node (lf 14027448525) (lf 1071954575231434785) (lf 14027448525) (lf 14027448525)) (node (lf 68177774944340) (lf 8781451902290172985366) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 120407194820755) (lf 9371864807339775852568) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916399648923) (lf 9372026965513663807564) (lf 103916399648923) (lf 103916399648923)) (node (lf 1108007568621101266) (lf 7453124191697502322696) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727732084829) (lf 1062957274534608964) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3624206375) (lf 8043564129339985739806) (lf 3624206375) (lf 3624206375)) (node (lf 1564833) (lf 738678859104550926) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 8781596009781667708936) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 8707809048879858073636) (lf 3522841) (lf 3522841)))) (node (node (node (lf 5033287691) (lf 3408255) (lf 8781596042767016542276) (lf 5033287691)) (node (lf 1071961176731410598) (lf 9372080991117006307372) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432139) (lf 141304022646906) (lf 14027432139) (lf 14027432139)) (node (lf 139104396091565) (lf 9002956941965119864846) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295441555) (lf 9298077826646756917264) (lf 14295441555) (lf 14295441555)) (node (lf 65424633258007) (lf 9298113876334496874550) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410953375891) (lf 1071964470836232225) (lf 120410953375891) (lf 120410953375891)) (node (lf 69277286588502) (lf 9224281846451064619030) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 1286299) (lf 7895918118056491204636) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 9298122900026426048596) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 9002686722688942260232) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 1108000967389790290) (lf 2089087) (lf 2089087))) (node (node (lf 57727112224777) (lf 9371864810638310735902) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734143692805) (lf 945833992576573454) (lf 46734143692805) (lf 46734143692805)) (node (lf 14967070927) (lf 7748308128972945932302) (lf 14967070927) (lf 14967070927)) (node (lf 3522857) (lf 8781451911086266007590) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13758734481) (lf 6641530507245635469328) (lf 9224471022924181962820) (lf 13758734481)) (node (lf 11879686289) (lf 7600959373956556062766) (lf 11879686289) (lf 11879686289)) (node (lf 44535523139599) (lf 801732001794506790) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114734831) (lf 9224480000436622770190) (lf 17114734831) (lf 17114734831))) (node (node (lf 47832447000599) (lf 5829873772398985314328) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 9298077849736501100602) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368595) (lf 1044950570928767058) (lf 14564368595) (lf 14564368595)) (node (lf 66528440393817) (lf 747687708432056356) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8191075032088930599054) (lf 7822239228152575868956) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341807) (lf 9372081016405773746266) (lf 4228341807) (lf 4228341807)) (node (lf 67626072694859) (lf 7453223270889304653832) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578693311) (lf 7231871364596804927524) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 128104984289417) (lf 7379481348182792060968) (lf 128104984289417) (lf 128104984289417)) (node (lf 704590) (lf 738678859641421846) (lf 704590) (lf 704590)) (node (lf 1827037) (lf 1107970180258906126) (lf 1827037) (lf 1827037)) (node (lf 3473729) (lf 9076743931454231822374) (lf 3473729) (lf 3473729)))) (node (node (node (lf 96217938911371) (lf 9297870661063897497616) (lf 9076897073632771997770) (lf 96217938911371)) (node (lf 1482805) (lf 8855401021365870575662) (lf 1482805) (lf 1482805)) (node (lf 131406606491791) (lf 1071947981584711718) (lf 131406606491791) (lf 131406606491791)) (node (lf 111225898279995991998988336) (lf 7748371183765775745046) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 963870386419851410) (lf 9297915701458217795608) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416639157) (lf 9298276008120105762874) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254355) (lf 1157555961956515948) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727731871803) (lf 1062940781860192294) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 29139809902597) (lf 8855419025868775440412) (lf 29139809902597) (lf 29139809902597)) (node (lf 12819226783) (lf 1157532865501102088) (lf 12819226783) (lf 12819226783)) (node (lf 8191345281055680184474) (lf 9002812823478508863496) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3482023) (lf 9076599815166644076580) (lf 3482023) (lf 3482023))) (node (node (lf 1417261) (lf 7600959370658021179432) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 1157562553255018518) (lf 128107668906121) (lf 128107668906121)) (node (lf 2023657) (lf 8560036925811680657422) (lf 2023657) (lf 2023657)) (node (lf 3359067) (lf 9002893911361545863218) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p32216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee40e380110805453e3b88777159e095c3b986430c8a45343158767104e1df440c8683093a330e02f88a099831a5c29b858f0dd613648a7882496d7088c3bb87730c8610ac8a6877115822dac2738cbb18b700341e44b6b8ee22b040bc877515a227dc17d842b0ee62b4c3bb85f30bfe18a41f083cb22e600445b5827f0d321ab462d4b6b8ee22b043ba8ad10ee62b4c54b83c319862dac86980cb019a330448889650dbe041c2cb83472379088e86987710eea2b448da8aaf0a761ddc0d687730c8a07fc8a68ad304462a5c0c591b90d2e2b0406580cd122225948e0818318a947063b9877115a60d1c2cb877515a20bf40b687770c8a0ebc3009185002246fe08391bd8f2e46ee3bd87a3027946e667c8601033e32128dbc555149b13ec26442238ee21dd45688aaf0a761ddc56784990ee645343158ad30ece0ecc1d0869905ee33e437586010bfa209c6428d090efa20643418223047e29328dac6230ee21ddc3b986450c8646dc8a6877515a22b4c1d78cf90d322a5c8da913aa36f1dd43b985f70be61aac1e58623080145363b8877515a21ddc56787730bee17cc305860d155e453432186ab23570f2c200514d8ee21ddc567877515a21834557860b0bee17cc20491b70ee21dd456887730eee2b3c30789f7075e191489d91ab0c1a2abc01780ad229a033a8dbd1ab236b02e43bb87730c8a190c8d8c059000d46ae3bb8773235646c4322864308a61dc43bb8acf0eea2b443068aaf0c1e27dc30585f70be617b427c840b005e02ac03080d0a3671e143cf51b1a3561dc43bb8acf0eea2b443068aaf0c1e27dc315877315a61d9c1d786450c8644ec54b8699068246c41dc83cb158214dc2c7873110661df43f984daa3631dc43ba8ad10eee2b3c3068aaf0c1e27dc30585f70be617b427c840b005e46be03080d6a3571dc43bb8acf0eea2b443068aaf0c1617dc2f991ab080146b60c581e4a3571ddc3b986430ee22b3c3ba8ad10c1a2abc1e586aaa3530aa435651a78dfe30fa8d2c5970279316e6608c5b234700341e251a1814e05828cfc0b7000d4676195919b816a09f28ccc03f083133fe67f822918f5465e2328d0ca32b012409951938eee1dcc3215191827e463e0ab812aa31b1dcc3b887110af209ca8c5c0b723130124003518783fe07e22e5c7710b9617ea090c3750242058a8c2c25d0316078a8b9c4a522e5454e8a9813ca3070e842f28162a30316148a8517f808a019a8a8c5dd22a2136a8bec047000d45e62ee91790e9d45ee2ee875322f3451c4035177834a07aa8bac77b0f8e0a3a1a6c173069a0dc41db48eb80e601c447551738796100a8b6c045000d04be0229170825b04bc002812ca2cb12842df916d22ca17ec20f854907a91a4e3bb84ab0d2545c60548006a2df1ddc349516d8b32166c1ea516b91da01bc48151698fb60e5a8b3c6730cb545962508482937308441db499b937201cc038899a937326e40378a5ea29345241cb51638a120afc48751618152033a8afc04500c54576171860705bd456e3c28812a2b308f43028240a2af1df441351558272454e2ee87a3106220224eec9f706da277289ad135026d4546404914f90621fc2407c783101e17728a6c055000d452e1cb875322931f648a3c83d107545162a786f4a28713dc1554135826a033a168c32705a209f28a0c175022617cc1db513f827a0a3c3d2913d90521f2289dc18b06a20aaa89cc60103c544de14f8194a26b1ea41cb87830fc144ce2d2873ca2630dc4196512f853e44b60e58192a24f033c89380d4a2570c2c8935129853209ea893c54d0225449614c80cea24700040fd51218c0a3e82089c175022505760b8837502b9447e1a39116a23b0a6413c511b815a001a88cc83d0f9d1d4e3b48752a22f1dac2cb9115872e04f43ed911390621e8a888c76f0d02443e1cb881b103a1f7a886c76b0ede18da885c4e7098d44264188816a1ff17743ff883d100d1fee41e87faa1cb20543f6c83d0fd943161548194823f17b42f283b50742047c2c080b302c1300e2f685e5017202d42c04273a1ca43143b987710e260c442fe8c2521fe06b40da8c030322064c0ff827303f6441e01d8006a1ff43143b9877121fe306c38983110eee44145cd847d0cde086c0ce5105807a089c0fe50ffa18a1dcc3b8871306221c442aa8777008243fc0fe510388b219ba880c0b9217143fe10d866f08b2107287ec04b21f702ac00350f988ce107287bc50507bd43163b98771218a1c4287ac00d031143168628c210ee643942f685e5218a15fc3ba90bb186a155487884b90996304c879c44507a943c626984b8a1cb1dcc3b890e49a1f1dd43b984bb097213ec26586ab04de1dd43b882ad057a1b6468750ef8a0a12ea876c69904d943ae2258642a1d308a40fc50e7814e001a872c3a907420cb438950e3814e03fa870c22f034143163b987710aea431438950df836a067a86ec4651a15436e3bb87750bee17cc2018628a1b30aec5fe50d7857a09ba86ac28704d9434e3ba877309d21aaa862d0c5186143460218086a19f139c1ea50c586224312866c6bd1525432e020841aa1931dd43b9829b0d59431e219841aa18b08a40fe80411835430e04c8408a183010c85fc099010d42f60588006a1770a7435650b98086001a85bc22917ed42d61148cf6a167126412b86110d01) (ReplayFast.packedGroup 6 0x94c34188170ef61e8c3f882231a021a6454b87bb122205b433e80cd237a25923f4c7710eee2b3c3ba8ad1071a2abc30682230ee62b4c1d983a913ee1a6454b87e9156218b467982190eee1dd40c586288fd31dc43dd891102da1ddc56787e900c2017c4b288a104b22b243c5877b0f4646f23dfc7850f7d27de3b887bb12221fc43bb8acf04461dcc5698d010c5a2ac44fb87e98ee21eec488838d155e007c66147bb8cfa1dc43ba8ad116d61fa406580c9152e259417b87ba8fd319f43b8877515a21dcc3f48ad296d71fc433e87710eee2b3c3ba8ad104461dcc5698a2d0c5e34043f4c6990fd11fc633e87710eee2b3c3ba8ad1071a2abc30684990ee62b4c3b386950d5a1fc451682530c5e0d1434188170ef620bc3988597019a25923f8c7f10eea1dcc3bb838d0d5a180431486950cfa1dc41d79185002246d44fbc7710eee2b3c3ba8ad1071a2abc306853b09321d9c17e86eb104e1df43dd816d0f1a259402d88a104b2025a3ddc7710eee2b3c3ba8ad1071a2abc306853b0ee62b4c3b387bb229a18b4450805f15611fc634a867d0ee21ddc567877515a20e34557860d0a76088c3b98ad319e618bc3168a2d1562017c03088a112ca453417e82f712221fa60658a968cfb0e341e987730ee22b4c3ba8ad115821a5c3bb8acf071a2abc30682230bee17b41d7867d1562115c02391c91a0218bc516805f00c222844b2914f05f60bdc4fb8a9721f644ea33ec62d077632f21c6c5f70be619f400887f1071a0f54201438d8bee19f400885f30812182c5b583b90ee21ddc56787f1156212543b98ad30c5a164c3ba8ad10ece0ed41d984390fd21fac3bd877f102e20d4341838d04b21cc44508699014a2a5c06290b896d72dac3b88777159e1dcc56987f1156218b4111804518512dae33e80110be617dc205860b0ee21ddc567877315a61fc4558862d0eea2b4400391bb018a1a6454b47f18cfa00442fb85f316d61fc41e590db08151fc63b88777159e1dd45688b6b13ee183c17d867d0022088c3b98ad30ece17dc2f985ed075e2b0434b85370b1e1bac412877b0fe22e343178a2d00be228400e89110226029c26d83b922fa115a5c6c7730ee22b4c3ba8ad115821a5c11191c91a012dae33e801104461dd43b985f70be60ecc1d78b6b171a34048e3860b081607b41e582a90d65471e5b58223171a34048e391c98eea1dcc35551c784462dac5c685f70bda0f2c22b804723771dc43ba8ad10ee62b4c3b391bb000e03140618a9712ca0bdc3dd4b8d84461dc43ba8ad10ee62b4c2fb85ed0d2e1a645608a970796115c062917c96d719f400882230ee21dd45688777159e1dcc56985f70be617b43178b6b145a017c4508b8d08ae102c02380610c1625948a78ac12376453434c8a972387031400351bb8ee21dd4568853f122202fc003514d8ee61dc456983470b2e05bc3ba8ad10ece45328a7c7730ee22b4c1a3859702de1dd456887670d2e14dc8a6c6eb237620925c6c7710ee62b4c5b5877515a21d9c1dc83cb15821a5c29b858f171a182c37588250ef61fc426d4b8d8cfa00442fb85f3081119f611187710eea2b443bb8acf0ee62b4c2fb85f307660ebc33e860b0c1e27dc8a68b89081607b4317862d145a2ac40c583cb152e1acc34c8b8ca29b1dc43bb8acf0eea2b4433e860f13ee00b4450802f1222453c8a691c2a38b013400351c38ee21ddc567849d0eea2b4429f91c182da025c3c6877d0f32041a8dec7730ee22b4c8dcc59722e70d1c09d467d8ee21ddc567877315a619f4317862d145a2ac402f8061114225940b782590b2e0d1c56491bb0f152dae3b88777159e1dcc569862d156218bc516877515a217cc1d782fd229e244408980a723612b2602f88a102de2daa33ec2230ee21dd45688777159e1dcc56987671712453433e88190efa209c8a78ac915821a5c29b86ea95931dc43ba8ad104462e248a783e1159214c41ee514f85f60bf44fb802f12212b261118b890ee21ddc567914d0cfa20643be88270f322db43ba8ad10ee62b4c3b386eb0dd21a645648a97020a46d233ec7710eee2b3c3b385f70bca1a0c33e848f093a193455c88a10132121a8a6c25704b227dc01688a09593036435a87710be61794293850d15912dae24e809684471dc43ba8ad10eee1dcc2f985ed0c86088c5b585370a7614fc5608aaf12220f2c27c80cb0d592dae1118773229a1dc43ba8ad115a62dac34b869915822a5c06580cd122225940b68597068e46ec3b8877515a20bf40b687670be617943cb882502061ba406c850d0d6a148c5644b6b8c561dc43b98ad30ece2dac4b2816b0b2e0d1c39888370f061ea409e4b6b8eee1dcc3218645229a18ac3b8877515a22b3c3b38b6b0dd6209c3be881900be2284660c259093a1a0a5b5c2fd05ee24440638a968f770d1c2cb86eb0e6220943cdc831105d088e3b8877515a2088c4fb82fb09621ddc3b986430c8a4534569876719822b045b5914f22e61bac34c8a970f361eec02f88a1003a46d606589108f772e1c27390da8f371dc43bb8acf04ae1dd456882fb229a18ac3b38011038e1ee43dd877d0efe20643cd86830bb6126424e8107155e22840158910a2e71d9c3b9877115a61dd4568914d0962088c4fb82fb19822dac5608777159e095c321862b0bee17cc2ec853b0d062abc40c83cb0efa)) (q (ReplayFast.packedGroup 6 0x1dc43bb8b650eea2d8c3b383b307520e842cb834722e61e8c3bd87b70fb62dfc51e8b87144a0bec127839706d60d9c1b08a9104462bf411e9131032e09c40e1817b15352e1e3b887750eee2d8c01780291622236c128814e96ff1dcc3b8877716ca165c0b491730f461dec3c5804300220ecc1d483a100a2016446d814b092e025c12582551522289411e81cd232608620a7c7770ee21dcc5b2859709361d9c29d816b101217742da8b4f0fb61e2c1a385f3075e025c0498011003e053c499839702260bc4078822296db07b43c58011012d2dae0b585af22a52cce3d191729643041c41588110f392c7e1268682963b42d463b4b1b8096001a58cd1c303252c163bb8771092a122c5994a2d815a13121c6ca2d071a0fbc65d4ae18eee1dcc3224ad38bba054c568ca99100d2b263cc882910151dfe3bf878e95631e144024aaf902a2a6641e87aa94d317cc2f280ad014e148251cc7730ee22d146808cbd0776134c67180ad098a13ec1ee47278e4e47224fbc1cd032525c65fa8c9d075e0e841718d03123f0afc111481b8eea1dcc8d447bb808a460a393c2530bee17cc3dd84010bfe26fc12987270c0213a40a587770ee617cc2f283af0742147c170822312221f0440d864312e1244608480a701f5206e3bb87750ee2206a3ddc14b04a61c9c8c989f70552032c0628037035a09fc3dd8793197a315c3efc00d030d1c9e0a587770ee61c9c48f8a2d0c8617cc2fb84030fbe1c9c3ba877307660ebc48891a903d928b61f4838c940f338c2828d02923f1c9c2f985f708061ddc3ba877107660ebc5bf8cbb07de2c44589860f140e247c4fb47278be617dc20187770eea1dcc31491a90e4d1f7e3bb87730ee22c543168b108f271ddc3b987710f261f7c5b24a09863609b24dfc7750ee642ea4b8cc9d1a060ebc1d08ab0922317dc2f9840b0eee1dd43b8891119e62d8c5888613144924462fb85f308161dd43b88cf3197a2e241f889111625247e15481ec9223183c503482f8eea1dcc06480c70d65206e40d862d16c61aec5a7481b8eea1dcc3b88b670d762d4a3f4c7750ee61ab406686aa8fbf18c451f47938eee1dc43c947c78eee1dd4314877116c624cc5128b110c26008c5c347c1994e436464347938c5a18cc51e472b8eea1dcc06180c10d651c9e1d983af2271094e27b83d484131aec5fe414b8ee21dcc591820923261ddc58f814b0c5e19f451c414b8412464c3ba877116421dcc59183af0752052c12982ab155e3402129c25323261dc42f985e50bfe434c28f8d0319c6141458d4725875e0ea48a1414ba3261dd43b98725029505361fd83d0829708248c983b5029a052c05882d3000e19f402280430f92460c07b80c704f1052e0a582f7808643ea0a6d1931712082462b877107660ebc17b414b84a6182c3bb8771163e17dc1d983b5014a230412c8767093a1a0c40d877f101a1f7c40c877d104e464c5e48b6d0eea2c843b98b230bca0ebc1d483a117ea45040b2891f137e14fc17e814d02961bac2ee8727072d1c9600889112176340217bc1e318f606cc504428f8f0a1e4a129c20904a6464c33e42538412464c3b8877516421dcc5918777163e0ecc1d78a390c5e33cc306860f160a28240f68011005a1ddc3b88b1f118212748c98773164628e43178b6d068a094c3b380671222025c02380450f161fa43bd882f0e55082610482a9051d08263ba877116421ddc58f82091412183c8c9877316460bdc3928cf30e3a33f43b987710e2215548658ccb0af63092392c7710eea2c843b98b2305ee1a5c58c828f0eee2c7c1048a0904ae0bec8c983b3075e0e8430085fd0bfe08fc5348cff0e4a0a6406682e112e2088c0b58365222d0bde3ba877116421ddc58f82091412183c67c86010bfa28b2147c193041305e43b8877516421dcc5918777163e1d9c1478b050a76126430682091472062c54c869906820bdc375917510490826129862f068a082434191090f810a3e0bc87710ee62c8c3bb8b1f051e004401688c102de096424e80970f161dec3e087c71532062c51c862f068a08223e3c771051e00bc48f802d11821dd4590877316461a643e3428f8ee21dd4590877316460a3c34c869715322c640c580cd0f9317dc1da83b300d601a402180a4851f05e43ba877116421dcc59185f7076a0ecc14788c1014a010c3e4897100d2165c1a3818b15320bdc0b5913e8f93464c3b8877316461ddc58f805b147218bc8628d00851f464c3b8877316461ddc58f828f031628e431782a91a010a3e3b8816f02f21dd4590877316462a641a082f70f8e247c14787c90efa1e9456491a512e12b263ba8773027e03243598c348f8f1dd43b88b210a7e0bdc3b98b2306821ddc58f849d04b205bc0bc87670bca0ed41d0828f0f8e1dec3c587970fb6024c081839700da03640a58165137d2ac663d82e1057a088a557c69915312a5e0249170945b34243b883b3074208fc642822914d127de3ba87730d5924463ba877116421dcc59186990d2e2a6458c80cd019625c448f816b0b2e0d1c09e853f05fa041c450c7a310621e5a3f8c77f10351fa637c87710ee62c8c2f685e507520e84198858315c21bfc58e47bb800e19f40c58051006919f61d983a904310e365bf83e7170d088e3b88777159e0e3455784990eea2b44306877315a61fa4516862f0ece) (ReplayFast.packedGroup 6 0x2b42bf8b5f0b1604e461287a30c1e20c45b68a268d331dcc3b8877516ce17cc2f283af0742148c1718b5304461aec0708bfc8d2f20dc40887a8892f30c43398c2487970a7413d42518f0a1ed2123cc3f0636303a104c0910eea1dc4580860f13f907b63b98771152a2a348d38a5c838731dc67d82bd1935053e27b91c8827b03c40d5413580e22f22078c3af07424572064c0b9000d02fe0b5813c81231dcc3b8877716ca1dd45b180bf126605b429f82fd012204d43dd40918ee61dc43bb8b650eea2d8c0648a9b0d3203c44eb80bf12660bf429f8767075e0e8406c80db0446024417186b50dce20943bd87a3029e261409ac13f0269053e0b691b8826b1dc43ba877716c61dcc5b280c915361a6409a80070e5630d209ac7730ee21ddc5b2877516c6032454d869900aa015c51e864b02961c9c0e140918eee1dc405f893301e2275c06e8b4f01b21dcc5b2877516c6032454d8699012217cc2f286070a4602e40038135130a015402b8a3d0c96434c0e1814a81fb309436e8c3a819303f406487710eea1ddc5b180bf12660bf429f816d0ee62d940558299048e001c021814f020e1e5c3cc877b0efa1e8c3c69173130a01540278057147a236c0a58251092e025a0a7c7770ee217dc1da83b3075e00440f680a5144a007446d40fd8c020242064c0910c0203242fb83cb0be6102434b80c9017e00c40a780990e4a082406487710eee03c44eb80910eea2d8c05f89330a7e1dcc5b287670bee17b42f283af07420644028805b00be001c4c2814b0b2e0d1c303860501fa0b8c24380af084a2c142bf8b6b16b11a5e06483cb0bee17cc200434582da46fa0a7c7710eee032451280f113ae1dd45b180bf1266053c1a28b7e879702fc01b87c6868b181c04842478ee61dc43bb8b650b2e163c4c280cd1685053e3b8877701e2275c3ba8b63017e24cc17e853f02da1dcc5b2876707520e8406c80a70206001c3cc80450efa0cb43ee8afd067a0d841cb8255049e236c0288a3c81931dc43bb80f113ae02443ba8b63017e24cc17e853f02da1dcc5b28767075e2ccc89d8a3d068a032406c80a7020603dc3cc81a30efa2a443ee836b048e0e5a064c7710eee0ebc599913b147a02441d482ab039a180407889d7017e24cc3b98b650eea2d8c3fb814f1686163c34b80c911421eda0a7c7730ee21ddc5b28a3d068a03c44eb80bf126605b43ba8b63018a033400389850f92014c2cb813d0796236c3d18b1104a220c40a74b7f875e0e84171822301b62fe45f986dd17f92cce0d6827f0ee21ddc07889d70eea2d8c05f893305fa14fc0b6877316ca1d9c1d783a10d2a0aa45bf8725170e036c11182e30d6a1b9c412877b0fd22cca5c3cbe10fbe2faa392c7750ee61c943554b7f8e4e1dc43ba877716c602fc49982fd0a7e05b43b98b6501b2029c08180070f2e015c3bd8b33930a165c59942098eea1dcc27286aa81fb1dc43bb80f113ae02fc499822301b602443ba8b630ee617cc2f286070d56139428f8b4f01fa0822450c7730ee21ddc5b2834501e2275c048877516c602fc49982fd0a7e05b43b383af07520e840d18a9106d6091c1cb87dd0efa209c37381ef0d6a2bf4171832d105f02bc8b647f78ee21ddc2fb85f308160e3458847db90521e623e5c5e5076a0e8405880b502c103c609d8007015203c23ddc9850b2e45cc45081028f071f741cb413b876a010c3dd40f18bca0ed41d091a08123024487387770ee61dc41da83b30742010c0228783047a460c54889d700de236c02980510296192c3c980f118f502463b88777017e24cc048813b0f06001c3bb87710bca0ed41d783a1015202ac0b082df13ae1ede06d82228f4b0ebc1d480ab05551e0e3b987710eee2d942f685e507520e840218045008e2eac13983310b062f6457e86ff16b104ee04887710eee02fc49985e5076a0ebc1d0806d02ca275c06d822305be02ac0038045181603c63bb877107660e8403680f081232f9c3bb877107660e840488b9301e308f409d409197ce02fc048821b01e202fc04c803109b706b40ce40f187420ecc11f85fd01e102465f387710eee02fc548809101e217f485b409180da1dc43ba877716c602fc49982fd0a7e05b40088099020a236c3cc824b0efa1e34048413b844e2a42078c5f70be60ecc1d781eb08121f1a075c7830fed03263b887750eee2d8c05f893305fa14fc0b6877316ca2fe408186970d321e5c5a18a9b0ef603343d19173130902fe05f80eb01b21ddc3b8877316ca1dd45b187670bee17b41da80070086011402380c9230626144eb816b0b2e0d1c8b987a50f521df43c187f3106e1edc09d8c350e62088c393862b01e2115c5a783b909ee14c426d8b428f6f1dcc3b8877716ca1dd45b186970d322d0c0658a9a81d71ddc3b8877516c603ac07480af169e088c36c86bb18751e1e1168c8082771dcc3b8877716ca0d1c2cb816b0ece17b42f2836702761e843d487870f061eac41b81510e5a16bc37c858316b105ee41e87ca817f0ecc1d783a9074202fc8a040c98ee61dc43bb8b650eea03245b140bf82f6001c3b987710eee2d943ba8b63015202fc05e8b430d661a5c61a417b876a1dcc3b8877716ca1dd45b185e50742010c0b289d702f62614064c0c9105e015c02a8b430296192c51e8697038718cc680417b82d2011402180110ee6))) (q (q (ReplayFast.packedGroup 6 0x11c60d80450f1201b4206872b0f3200ec3b987710f3e1c442aa90f88f3f0ecc03683a104820ea4198879f0f4629441168c308f4711ac618479f8ee61dc4618822d08d629d453986fd187d1e762fb85e50c0a12023ccc40d00861e423c9c42b08311e462fb85e50e5612123c7c1cd03211e2e5188701146d1e260218045173507b620685ed0bca160c8658419186207b43c2c6550ca602420f6c77703da193c52b8701187d1df60388073133d1cbe3bb877308a6190a395c5f70bca120c34c4727933622ca34cc7770ee20ecc1d0866f0c0a08f233ec7690f2a1e7c41e87e510761ffc40987510ac611742ee464b8ede095c30886828bb317043b24595949643345404407821e034a202c4050be2101a29bc4a50b3617ea285c76f0d0111b6126867e87e71aa42d18738871b02e426441d3868e1cba0e3c5cf070617fc3b2413b8a86171425085fa827317745688154826f1db429b85dc826b05442b08ab10f6903ce05684e9098d02762ee8ac90205025e04e81d5006900a601480430ee61dc41d483a122e2001c055832d16061c4c123405d844a4442029cbd1178e1b745eb40298ee61dc41da85e5074200a402e89da8053014c2fb83b3076a00a405287730ee217cc04b804700b6001c20180a70d322c54300838c812f1dcc3b88053130e02442fb83b3076a00a405288dd093a09642f28483026e2cda02dc445008e0192029c7730ee2014c04b89db00b6001a04bc3b50bca0e8402ec163027645c2029c7730ee2014c1da85e5074204fc02e816313b5017604887730ee21dd45b38b150c1a02ec53480ad01561e142ff872a80a71dcc3b883b50bca0e8409f816313b6016c00380bb00a624d202dc7710ee617dc1d983b50052029446e80910eee1794023805500ae120c51f864b16462cdc318813480a71dc43b985f707660ed401480a511ba024412c849d0eea2d9c29f85f308060bf48e0801d144e04041d085e5027e058c4ed80c3014e29a405680ab0d3243cc39586d90346120c39340298ee61dc43ba8b6701220044014860d0c1e2c5451380f3005e00b449a88dd05fa14fc24e91c0805702dc8b64029805203cc28587710ee600ac46e816f0022014c4088791012d014e3b887730056237401487850a1603cc008877516ce02443b387bd103e1a0432683f3032e074c51382fb038900ae014878507f603cc00881390ee61dc43ba8b67005a00ac513893505f605b429f805300ba2d142368a3f00b601444c380070bb2041c19f879d153a20443d287bd02f2071a236c7710ee62c8c09c80910eee07fc318864b147101763b8877300a62c8c3ba8b670a7e04e42f985ed09f202b4003804f00a2261c51f859508d9014e3b987710eea2d9c29f81390be617b4029805f00ba001c51f8987068617645a280ad09f117662c883448a1700443b987710eea2d9c04885d90bae127424a88dd164600b4015805f00ba289c49a8a3f130e0bec236c343068903ce04887730ee2095c12c8a27005a2372014c7730ee200a4079877c87e717dc2f283b307421e22079c0290eea1ddc08080f30c52074c019867d21cd03ce3b987710eea2d9c3b382fd162a14ec008802901b205b4082879d102220ac37486b5012212643cf87e510260ed42fb85e507422f1c1f985dd0f1611b428589db166e2d4c0798163238a120a3c5c7730ee217dc2f985e50b7216d42d78b3716a62d7c6128483086315dc28f43f381221dcc3b88b15093200443ba8b670a7603640b682fd020a1e7c3f287e707e604040538033000e014c0238b230862332a014c7730ee22c5400883b50bca0e840b289db005224d43c7878b17e51e3e01487770eea18a40e9878f006619f4003478f8ee61dc42f283a1076a059434c89da8cfb17dc1d987770ee61dc42f283a100a601440238b2315c2120c11e8793152a19bc67f40298ee61dc42f283a1076a05944ed816901222c5424c80110eee1dd43b387850c52074c0ee802911ba09643c780950f22204440f867d0c56330233ecba30ee61dc433e8a3f04062f223c7c7730ee20ecc1d0806f047a2a5234cc7750ee20ebc1d080ad015629a416f86d90d311e163b987710bca17dc5e38c250152001c02687848f1705a43b987710eea2d9c29d80910c1a1d9c2f985e505fa03745a985270d6a2c843744789890e090c39347859996120c2338b368e4f1dcc3b88b3701222a5432987730ee22cdc3bb8a950cde01cc5e64725903e0e1e4088790829f096424e80928273434c0a7860b0ee61dc4393812f0eea17b42f287250fd2011c02989870afe237409c8b5e829f1dcc3b883870e4e053c862842b0eea2d9c04885f70be6100458a860d18aa32ec00691c909960f223bec10912691dee27b83d2884315f42c0842122e11cae0a48699014e03e21c3c72707660ea41c3844b10360862392c6ad23861aaa1c3c7710ee61c9c02f88dd00c2261c02c877b22e21c9209bc16f00e216e404987890f1e20f440e87ab0f4e054c1c381368e4b1cac392477b8eea1dcc2fb85ed042a0aa422b84f70d651cae39580068273024424e825902de1dcc3b887670bee17942c5813918361ea43d188111062207c3c5868101261934235806d090a2cda395c9bf0ee61dc41da85e5074202b4053816113b617fc34c47258122127412c816f0ee61dc43ba8b670bda17941d983af000e) (ReplayFast.packedGroup 6 0x1dd41d983af154e2aa4307860d13d62a7c00381eb023e00b40424a398c0618143c48825146302cc00348258f820af41628be88f8f344486b8ca88f3b31dc0e1c1c303411e4630286030bfa0ebc1d08bc70f8e1e443018605175617f45e3811517ae1ddc3ba85f30bca2e4c29382c50a1a2b143ce8ac28f8f2eac5eb8bd90eee1dd41d783a907420cbc5d782e1057a0c6c5538aa90f3b183c0cf479185ce04563c490bc81fb0ab40d0405381fa1e243bb8773022a014c5de8cdb19a21e4430086070f3a332c66c8741012219cc666864503fe1f1c41281a903ee0c4418d919b1921209666c87710be617943f38bed0a4e143454247c799b21dc42f985e504361e143f38bed0a4e20923c8c11519a21e242fb85e507660e8411f8c6d045212043f387c917da336c1d483a1065e3244078831b05762902029c0fd022a17dc2f280530bfe181c24087910f921e241d983a1022a181c11f85f70bca12043f387750ee217cc07886d90f8e14824fecc8117ee328c415c31b0f7b0aec13747a59a1a08a4644479187660e8411f8777179a2f1c5d5822908ca29bc33987a51791014e02080fd022a014c3c886010f3a20ac3de89fd0352069451880b5103609f251bc7410cb928c63b885f30bca0ea41d0832f146a149c518891f137e1d04104831b17d211944124a31a32e28c46544a35815e07b2518c5f30bca149c5ff8a2f8a1a0afc55a49fd8f3a1e242f985e5075e0e843f385270b2a1f2417145958eea1dc42ca47bd8f7a344246dc7770eea29c4537860d14bd20ae3c485f30bca086c3f385271056236c3e487750ee20ea41d0832f01e226fc3c2874104462cd435d8b2c937f2fdc651850d06360afc551491f99ee2fcc64d8741123d236e3c4821b0fce20ac3ded0dd0f920ea41d0832f194e0c6c3d287bd1a0520ae2f285f30a4e1ddc3b88d0d1a22465c5ff850d0fd32cb43288b288f2303f408a80530f121dd43b885f70be617941d983af074208fc3c884810fce149c17387e9105616562ca88db0d721adc52348db8ee21dd42ca82230d762a12415c3af07421e243f382e721ba290c3e487c08fd30ebc1d08789076608fc3f382e70bca17cc29387b70f921fa2412c50d16591fa63b883a907420cbc3f482290f0a1d04630831b15d11fa66408ca317ee0af418d850d15451f9e0ab808a8f972a9c554860f13d51ede6858229190d1e466868c8904520104412478b8fee32a2029c7770eea1dcc3b885f70be60ecc1d08bd90f222f345eb82410e8202443c582290f0a2eac59a8601178e014c339860d0d562f2458591ab0c851e2e3b8846514e904562f685e507520e8430286030e56045466d87c70afa1fa43e587b6822b045410d872b0c061814020882b0fce1e2c0fe48a18f1217cc2f280b7099204cc0ab85268f171dcc3b885f30bca0c4418d87a30f8e1e2c6538c970a3e14145a486fd169520ae02086030c0a20966448d110fce1fdc654878b10370c440fe47f7857a068208ac72b0c0618143bb877107520e843378459022a336c66c87e70fd21edc19780b507be13ec28284c9198d1ede66c8c6d075e0e843c58c9105c20af43db47e986220c6c3c58c908fcf17b42f2857d0f8f02dc0f647b58d7a1c2208ac7770ee219bc22c872b0c0618142fe83a90742010408a84970f6a1f1c3e5c32f0f9302d40f647c78f4a0ebc1d0878b05c21edc3de87ba8f4b1ddc3b987a50c851ef602087770ee610640fd86330c622bea3ddcc7b1a060af464e47b78ee6088c55286fb15551ed602087a308391eae2828c968f471c0437f80288f171e241d783a1016a09f4099815705cd125e0208555083904563c487770ee617dc2f984190856190c6828433198a0f442048099000e019408a808281fb03f460d87770ee6010424b91870c89125e61f878b0bda17942c183a907420cc41d98c311852119432d84970c0217fc11f8c3b0e821e623c5cc1b0082180c30281fd0f12091c6058c3b03420b1485e8bdc83db1e2400340fd84360ea41d083310eee1dcc3c58c1b008203f4321842b03d903f63c585ed0bca160c1d483a1066203f43d187ab186208a43c287b50f3a302a3dac7730ee22b8c57486fb15cd1eae3bb8c3103de08a46148c0b0c021e7424b8465147503f6020878b07520ecc0ff82190f4607ec3bb87750ee630c41238229219230a46058c350c02181c38e80fd092e2d823d1c78b04360ea41d083310f121ddc5ec8d0d1a0a08a464486010f3a001c67e9197011619cc3e5824715c91e2e10d87770ee61dc433784590f161eac321478b983617f410d87770ee219bc22c83a907420cc439587a30f161e9602087928f1717b42f285830ee617dc2f987b508021e2c3db87bb0f4a332c6668cb107ce28bc3198ad88f771dcc0a58adf0df62b723d2c7a518511ede2f985f70802336c67e8d05198a10cc1f38ad48f1717b42f2858303de1edc60d8c29182610cc3c5814a8f6f17cc2fb840119b633f46828cc508660f9c51a47b58f1217dc2f983d12186019a3d1c21b0eee1dc433784590f461eae215879f18351e8e0ff87a318361ea602081fa8f4b10cc60947a387520ecc10c821b0eee1dc4337845903ea091c86487a3183630a461a841d0e3a1c0401447a399b6341420c83db08660f841e88cc48f3f010420c4789808a1e223ccc77100522a3437f8a5c8f13)) (q (ReplayFast.packedGroup 6 0x2940168a608f5711bc3d54115805201b43b987710bee17941d983a10f92321c11e8115090e342c237814b0e260cac139414b8ee600a41138a730ee229d468886fd22090456014806d0d3211641ef811502951f262f985e50a3e00a403683b3074208f43e487870b2a0ab448f87b721c2228248fc595055a17942fb802900da121c3bb877114d629fc542864f034232023c3c2270f0d1f2608a87c8914314146384825844e31da3e4c02900da1a6422c85f30bca147c1d783a105ce1f248ce827321ee31c23e4c7c707420ea41888331016a09e414c83b3074200a4036823d0b2a1cac3bb87730f9219140148227188a31ec01e87e9840607ea3e4c7770ee60ecc1d490eb04311f062828cf08f6f141467447ab88ce33423d2c7750ee227aa3d1c55509751e7638e87068a431dd43b885f30bca148220fcca905762ffa0a5c41f02951e663bb87710fd229aa290c0f10a421b62014c7910051107e282850d17dd00a63b88773083e00a2340c50707bd10c63b88773083f1c44389878907520e841968127000d08264128be70f820afc630414b99de141c5fe411f97ce141c63840fd8eee1dd451d4091822a1482014c0fd0f9200a2029c577099100a61d080fd075e00a4303879900a6047c07e83a907420cbc014814b0c0e18042f985e50f3a024421888a10a3e1e2c3d2841f034a1e8c3a082090d020c6c3d547a38be6179428f87770eea329c6778bfd0636141c57789f90c1e2bb220fc5f30bca147c2ca841f19de2ff42838a5288630ecc1d0824108622f5a048c053023e03f41d483a1065e00a40a5879d0c0e18043bb85f30bca1e8c450851f0f161e9404887410ca2329c6778bfd0636141c57640918c0e1ddc3b980910ce643ac4b847a5923e33ea3d1c5f70bca121c5d7831b0f091e7630385f30bca2f344df88a10a3e1e2a0a5c607075e0e845ec8d0d1952052c3ccca3505c5052e30388a10be6179428f860119fa1e2c523814a8f1702bc0ab80fe8d031dd43b8809116a2183c510414b9a221ddc2f985e50a4e2ffc28682bf158500a607e8029146a03c2014c053023e03f41d483a1065e0ecc11f814b0f4a00a42ff86810f121dd43b987710be6179436c8799083e297452d86fb14aa15dc4fe8520883f1ddc3b987a306361e2c37e8a8f1516193c3398a73193a107c321478b8eee1dd43b987710bee17cc0488a930ce618343c58c9c8f331dc43ba80290db2014c08f80fd07520e8419783b3047e052c3d285ff0d021ddc3b985f30bca08a4630831b0f3a194457d86fb15e615dc51a85208d031dd43b98771193631dc58e831b14ba296c52c86fb14aa15dc67090ed1a1d00a6029811f01fa0ea41d0832f076608fc3d2814b075e1824170860b005210c4653831b0f761d0a218c5f30bca1d042ca84310f3100a61d083af05c20ecc08f823f07520cbc07e8053081a1e243db82290e822eac630802904460c6c15f868117ce107c057815702651e960a5878917b232243d28ca9148228fc2ff8cfd0eee291c52482bb146a2ffa523c7770ee619cc8758d048f171e2c5334a418be617941d783a105c234442ca851f114315dc450414b8296343251fc0f113fb02bc003414b946a27f207ec11f00a603f40a58607187e30c43bb877318761d04048867321d630a251ec0a703d926fe68585f30bca149c4df4a3b950227943078a7e8f8f02ac13e47918f1243ea3c5c7910c85052e08f814b0f8e0ea41d083310f160ab46188c0b147308a40d047c7823e052c61f83b3074208fc1d483310f121dd43b987710bda179412387c714b6297437d8a550b02001c4f5c4bf016603c436c47c7848e047c3e382ad13d608a41378c6093d709bc65147c78296047c12380fd187e0ea41d0833100a61ddc3ba87730ee217b42f286d918621e743288afb0df62bcc2c084bf03d91e7630587750ee217dc2f98091160200a4339860d19fe2b6c3c8c44308011e163c287770ee22b943288ae88f171dd43b885f30bca1b643c8827c8297047c07e860b0c1103f607e8601184903f607e85ff184903f61d983a1023e08fc1d4833100a6052c07e878b0f3a116461d8a3718611e766058229186103f66448d110f4a03f42f985e504fa16543c8c0b1017214823c5c7890f1610a20a5c3b30742047c11f83a90662014c20687890eea1dc42f985e5075e0b8412387910d021eec3db879d190231843a08b0104461aec15f8af117ce28c428f4029812200a43bb87730c86052c3168cfe8f770e841d782e10eee1dcc3b88a5d14b6295c52086fb14aa107c3218a4f0c5a1eea3cec7b70452435c651468187420ebc17087710e861edc3408c810e821e1457447438eee1dd43b88a5114ba296452b8a410d72193c685468187420ebc17087770ece1edc114821d19460af41118aa715421d0c247868121ca11c23c8c7c71911047e02987910f1211f4214811f0f17300c003411f8f1211f421485550c0a180c2fe83a907420cbc3ce857713d628d43c58be71912321c63082bf023d1e2e3028603104a17f4301855513d61ddc3b8866f04361e2c08fc6030be6179428f860507420ebc17087730446047c18d86fd194e325c2828ac68f171e2c68849eb99f643bc670479d8c0a0e8430183af05c20ea419787770ee219bc10d85fd0bda17942c082470f3a047c51c8c0a823f18142fe87890eee) (ReplayFast.packedGroup 6 0xecc15f8e77015e08c609f8130826f3104621804103860ae41588699040208141cb87d90fc620f43f2883b0f86204c1188505096e12ec2c2855b0ea21afc09b845f085e106234cc2bf1cee0ac415c8c41188601040fd831106263b7c34c8de3043e0e5c3ec87e3107a1f9441d88131072141425b84bb0b0a156c3a886bf0dba04dc396842f0c751a6628287a30445070e2f9826e834b070c0d29005200e3dcc80481b50406437c0c28183055a0b14004827f1d2e35d4053810901f6034c27d85f7899612da0d2c7f70bee0af486b81f5034917de15e8f9121ae17ce18885ed8a0a165636384bb0e7e140e2aa87188387070c281901d1ef206d40ce8041044e38440cf82ad058a3a7400180091af6029c08480f702ae3c42281c0410a06404c64a8c971eea06d410181f921be06140c1821b044e0ab4162800904fe383474c85f31aed140e02085030b2a179610181f88b2b01046238c4903f207f4100820503420b0415983970bca1f62281c041043608941138503040607ec2ca82ad05660b140cc81850306002413f85ed1932326c7078e9b1af217ce05381090086026448880cf010e00cc0a3813a8bdb0cdc28284bb0ab60c743eb87cf0fca20f442387c5051a1b7430b86bf0ede1d422f2c83d0f9e0c722cac2270436437c0cf8e0f035a06cc6bc80430132021c01a84590a430f841ed4503844e089410e821b1eee379428284bb1dc2140c15682c51cf202bc0ab878b023e03dc2a385c50a3d140e6248c470d8e1b1437282478e7e01042aa855b0e321d44188883b03f620f410282098fb20e5a0e1c209048e0af40e14431872e1f943f1441f857a437a123c2bd1f3e06841138def04360af402090d706223bac123855504463a0c28483b38d8e0ea639f8718848f12ec20e850908b2047c7414209857a070c104824721ae3b9c1d481a0875f055c04243a98622089c6f583a90aaa088c38c8e7f0e7e143436343a9844e37ac024821b0082107422c819f037642fc6b04247857a435c12383a183de068215bc0430132019a123d0d706220af487785550e321cfc360819f0c1e18dc11ec71b0e2d088e05781572329082615e81c31f3a0af40e190d706223ba413581a1044e37b4024827f027e02a406a813103db132c2aa84b8838701040d2c19f04d605fc001414b84de1ed425d411f80921f9a07ec03f21f103c63a08708812306d4143818280a714341ef402981221e248cf83a907421e44218832f0bca17dc014806d00a6181424380fd034e069430380910f12091c3a187851a1a28c44df40538f220244014806d0f1217dc2f283b307520e8411e8431065e28f402980f1090e1e1c08f87ab0486140a08fc7730ee2294453a8a7314861bf420f8c8880a71e442188a3d07520e841978091005201b42f985e50c06047c39585270296091c05b805282970e841d782e10eea17cc2f282090a4e088c55186b7155104f64d48071113d03f60f6879107660e84014806d01fa1814120813d012103f607e8791086200a40e187870bca17dc036848707660e8411e80910f121dcc3b883af07520cbc29082430f5629d45398a51056e1bf42ff8d1105c2052a290c3a907420cbc01481c30f0e17942fb806d090e0ecc11e82470a4229420e1c0290bfa180c63b882503850ade15b8c768a4300a4281c46f18611086156831104f903f61d983a1005201b411e84210f22047c3c3860b01221e242fb85e5090e182407e87ab08521e940f6411f87660e84014806d047a1ddc3b886030cde1cac6438ca70f92047c1138d1106361eea210c1ed0d6a0e841d7879105c202443bb87750ee61dc41d480b3016e08241968713048e1f2a09ec0b302790ed636e86c4856f00a43d58091231a33f466586fb007e1072121c5770851052e52187750ee229d435c8a70823f02443b987710aea1c4207ec7770eea2784538860f14dd024601480910c0a181c0a5811f08de00a404886050c0e052c08f822d0c0203f41d983a100da09042f285f7090e1ddc2f98a6f11b619cc200872f140d052e2f285ed0bee00a403680910c0a121c3c485f30c0e147c1d983a10482052c3d584290ee21dcc121871308421092121c029012218142f285f700da121c2f986070a3e0ecc1d0824102961eac3c887c88297181c30286010eee1dd43b88b29165a2cac3cc8d0b19ee1ae43078ab5034e283208fc7b71a1502463b9877107520e84048811f0e261c44196812703d9047e08f80910a4228d41d483a101220cbc014811f0c061e1c03683b3048617942fb84870f1217b4123858114a210a43d5411f812200a403687750ee21d9c2fb85f30bca0ecc1d783a10a3e0b8408f8609090e090c30587870b2a321c6538cef1a1611bc5358a4314ea29c427e8503055e0adc0a586e90df2209c3a788291081047e04883a1075e0b842f985e50a3e00a403687730ee20ecc11e872b0d321f24389811f0f820ed411385950f760c6c653411f805201b41d983a1047a047a3e4c7730ee20ea41d0832f065a15ec38847c18f8234421dac8a1190d047e3bb87710cde045622c83de81fb33ec2828ce0812317cc2f2809100520454301878700da0e841d982430bca17dc24385ff0eea1dc41da86d9055a0b5c0b280fd0342047a07ec06d0eee1dd43b883b50bee0ecc5358a7f150a2a044ce864f00e233dc44b80fd0c1a)))) (q (q (q (ReplayFast.packedGroup 6 0x186430d85f50a56150c2a8876f0cf21b941db832306b61c6422f838302d205b4478423d83f618ec188823c923f0f842fbc5f707a523ae21584cb07a9236e21588a18bee0f5244bc1ff107620f60d68190907710ac31883d107c2186241cc42b07aa0f4426583e10bd920c636e86a2904b0c8c39a481d837a18147a28505104a427c25b84cb09a6207482448258a0a1ad4412482988ce1062413c7fd07a1209625b84cb01520aa489780d30d5e154c37a481d8ffa0f4a40dc00b0005202e190827a86470c8c40547358e321c5c3ae8735076d204e150912c902307fc862480d89520292405c329076d20262a980d2900f12748884803862207ea400c43300160f120dec60503790cae101867c837b1f840de85051dda12dc25d84cb0aaa02a4118813f06220cac06a8f7b0fff09fc13647fd87c20f723f9c27f0d5d06f602086f9040644340fd81f90622086c2828595055a06ac0d6818304fe09a40de8277193d1f860978f448f070fa41ee467d837e0ece0048184857307ec0c4831107650a361268782838702c4169827c826f070c14681371ece141477f82b91f7a46741d482ad05360ed47f642b980820ae486585570aaa106422c8c790df2119c70087eb1d220afc13786c70d8a039400183dd062e1b8c3728019099f19f408342b9885612dc25d84cb081e0f641f083e7079a3f2a09bc28d026e1f8415c80410a0a3bd426784b709961fcc78186dd0d8a0ab4055911c8fe70a6c358871b0fa618ea3f7c4d3096d133e21584331dee0f5426584b5081e1f3215cc7e100821be428284b709763014604855b0aae1fbc78186dd099e134c36286bf1dee0ae43a887f30f991fbe3f08505096e12ec2ad85570996302460280410fde106422d867b0ffa1b6c37186e50d561abc2ee871b04fe18ec1358205057210c23fec6f90d8a1afc15c82b1048d19ee33d82010c711fbe219840f0f9a3bda3f1c10901a11f863f185050fc21fbc8658041096e132c3fe82ad233a000c1ee83bf07c20f4c7db47fd80821be436386c50b2a1da43728311065607ec0fe8c5d04020db412347ef897612dc26587ee8fe7211422d880e8fc3010425d84b709961fbc20c85570ab6116c3eb84bb0aaa0c4418983170b2a1c5c38c82bf05621c6c39f8be517c61f823f7c42b0866103c1ea80531d151f9e38d86710c691f8e28280410fc61f6486584190aaa116423387eb1bee1f9c8ce86dd055a1b123f5c11f0446086c40d47e79bee381414d83a88fc7141402087d90fae010420c84bb0aaa0c44189831704461f8a3f2c71b0e291f8e25d85570ab61554233845b17522e9438b87190b2a1c6c39f82b10fc318d435f867b0dc6117a3eec13f00d11f6625d840f07bd1f5e13681fb04fe1f4e0ff81948c5b155411845ed8dba1a7c3168614826f070c25886f9026e3b7c195919d055a17b23e8c45908310a360e18f65051a3eec14c8efd07530cac05a827a851b3bf47f083a90082141425b84bb0ab631d463986f904de0ae415881fb04da0804102828d08621afc42387508f9f01244fe47cd87b21b0e20c83e10be710ac1e843a98a0a12ec2aa84b706220ea415f8e8f04461f2c6ff4231808a02a411843a9862209ac14683a90d850a3613f84cb0db61a6c3578fe48387070c1468fbd0a0a3bfc175c32b233a0ab42ca428d8386010437c82030be60ab40fc81fb221a14143e687cf037a060c25d83df07ba103c3088638837b0d941758337051a0c7436e9119041206f412686168f9f31748ce8c04851b0cdc18e87d3227a0a323e6cfbb233a3bf23e4c0b104f917ce10180410be607ea1d9c27f04f5070e1d981c3057e3a4428284b70976132c2aa8eff015e1f2418882231c021f2e23383de8f9309b413f813f01a91ba633f860f8fe21de21d9c041040607e40e182b10572080c02081fb062209a418981830312092400486e90a0a12ec2aa855b07521afc886860f0dba1b8c1d986388cfb16dc33e413582d204d23e2c16b22a51f0e0b591348ee3162c5b541c78ee2071a3e0c8eb22d51eee0b5911e84870134121446d8ede11b20e9c76b03a51ee63b78b1e8dd71db4375474f8ed21d3a3a8c7690ea11d363b4874c8dcf1db4373409382de024a341c76f0d05041e0b68106820705b4081410582da0412396c76b0e591cc63b587308e531dac394467f8ede19fa3dbc7e50fad1d9e40887668f6b204440147b390221eca3d5c81d0fdd1e9640e87ea8f3320a43fe479190521fca3c4c8290f99003e418800e8f0f20c4400478590621f423c0c83d0ffd177640985dc8ef320342ee4777901617723bac8090bb91dce40385dc872f1f841cb400f8ef2003a3b3c781001d05460b4815082a705a40a9409582de02520aac16902a9192e24c864a8bb31dc42ec43f38ee60fca3b2c7752289053e0b7814e8ec71dbc660412182e204823b0c773226502960bb80a482cb05c40b2416182e20582348c7770d211a3e3bb868e8e871dbc859473d8ee61cf237bc7750ded1cee3b887648deb1dd437a46f38eea1bca0afc17102bd058e0b881628e731dc43b147378ee21d82397c7730e751cae3b987388e131dcc39b46e998e631d434cc1c5072e1f7441487b8876710d4215842f08660ecc22fc3970bba456c3f143b398c6094c641413780823d947b18f5d1ece04dc0fe83111dbe011428284bb0aaa) (ReplayFast.packedGroup 6 0x140c2fe903e8a07080c02081f9043617f47ed83b3044e367c71e83fb0be61f44860421f8d6a290410f85030c112a9e2738a7f898e130405985c707a6150c2934503840601040fc822704362a0421590cf0a0615542bc841d08b229fc8608dd094ff080c1d98d4a8f932bb43894503840601040fc8227043607ec18883b30e321cfc3ad875d14fe140c3e484c9000a02dc0598161011636ec5738e1e8f931ad427d85410d8e149c15682bd0f9235cc8608e0894ff131c26080b3017213ec3638a2b858a0af474a421f9482080c02081f90436087c5688fe3065635c451484e7098e155420e80fd08b243047014a29816e3c023fec5670ade17ea10fc203008207e410d81fb06222904540821f1f920cac6b587fd0aaa103c38c871700a61cfc38d8e8b0c6e02cc26484fb0d7e18341ec47fd883a03f422c90c11bf1087e540842b040601040fd83110052140c1e8821f097b13ec3fe421f950210ac101804103f207ec35a8add154e103c10f85670ade0f542a484bd217218ac51485fb07ea03f453f4a2987620e9c0b98177043201aa10fc21b0622080c31586f90e321c5c26484c10eb61d7400280b7016602e4270816105d21cf4045835506b228a45158269043d2a9e020841d0aaa2b52281c4590cd2140c20e4a41837a18ac020840d0df21ad4520903b154e3f1a520c203008206f40fc821b159218ac20686f90d6a2b940d283b3044e29046cd8e390132010c86890bd08b2014c7604ae5840601040fc821b03f60c447eb8c6f18e22b94540842b07a20f541f083f507f2132c2f68fdd09e217ec3ad87190e2616fc576c71b0cde19c431b4ae9815a131a573c2c521bd2b967eb832b1ad92b867e683b31b112b7e7e382271c392b460208fcd209229045684add89ca0f5256ac0ad09912b467fe8fcd083e4122564c1bd0c56010420686f90d6a3f6c5539084958f0104562c46514a12b0e04d8062956b04bc7714141828204a254ec041000527e613f826a8fd70f841e641bd91b606f23f0c0a72171133e3398618828704ac0b981430bf508263798628837b082430081bc856b0afc52742098fd61f8415a82090df227e455884ce8fd70ad437c89f90fc2082426785050fd5133e0208f890866133c20d4715862208c224cc2c501cd082615a87e113f2010437c820303f207ec8868229044a08741888499083618ec2aa871b067a1c5439f85050d8e0af41598199063a061488c800d197e082224cc20300820ad40fd831103f208a4113821b07661f844fc84331c4636240218099010e116420e855504623c8215ac7e113f2010437c84991ed231046218f5f08662944234845d153a106c73b85570a1212dc26684d30eee203c8ab8837156a19cc32786c70d7e0ad43754ab58c7218d4102872c89331f844fc849911b7119487b4499840618ac020813718fa3f34305843311b612640fc48db84061ea224cc35f001a06240c283c50c720cdc1798249093244423f0c9f911b61f8428287eb15630104555c46508311f9602086730cb2106c0fe86350e7e155418887e494a70bf422f47eb845201040fc863114a6196a3f0c7e10df2141425d84cf8a0a0f7c2338df11dda11641ee8c59008215542ab87eb1d0a0b1407281a10d8e1b140cf84b70a72008c11282fb099d2aa64178eec8fc312c402086f9040607e40fd8229044a087428287e10c160f741ef83e1091a118c2f986390c76142c19e8815228e44643a8831d057a1b1a1d9c1b307652a9e52081a48fc3080c02081f9045218ac20686f90d6a069452087e0954702c485c4aa1845a07e246dc9f90082236c7b4850508ca1b0c5494a9f8ab611a420e4a9d8082106420d845908d615546f187eb1dbd1d2e115874b0cb1236e28288db15012a6e23283de952711941ec4a858832194c31c4a818406010451a4a7f9bfe0cac68c4a71844e29be16281a087430af41d04a6b808207e2534c7b3072d165602080030b2a0c4489143a1874209ba533c6eb22ae2102530c2270341297e16082b308bd1eae3d5877894b312dc00183bf07b9295e86583110a05294e20784ba94a310cc20c47858a8a1bca10fc33706be317c62e8df71f820c7410f82890f0a45a23a1c7430e5a1e6c40b49f98bfa27e2527c28704d527e6326862b13f204da525c3e109960f4a524c1b3033927e6326862b081a12c435a86f9034a01044fc8a411476141417587611dc528ee2828a3a948f1b14521c613033d29060da820321be060c0fd82ad147f09fc1888276947b02d48b649f98c9a18ac20684b10d6a1be40d28505008227e251dc91f07b928d611e8a078aaa106a4fcc2eb1dd2080c0fc8227015627ae85c8dd6937f089c0fc499d933a26a436e86bf0e7e1c4411e871b03fe1a8413f8194935341643b0c3e707b919ee04c80348a57042401b4247837a207430280410df214ac6158c2f0a0a1f344b8841b0cf615544ce8f510dba1b1435f823d06d2091c0ff82ed0ec206524cec811047925c6215840f07aa132c25a452b837a207430280410a0a236c20d84190cf615542ad85570a5608f40ff8205032a064413f81ad034e46743b0876d0dba1b8c3728d072052116c22f831704d91d8635f861b0e7e0f8438883d106aa1d8233cc3ef07b914ae33d8813005208f40ff8205032a064415281ad0392073425b84cb07aa0f4c25283e10812)) (q (ReplayFast.packedGroup 6 0x86c0d280410522126428083e516c60e841138273012e11646ea8b6b08b20f7458a8f1b086620041e184cb21821f646bb804301560a64069808b01da09e204bca510832014c5b683db196a3874754842b01320f840218083006a019c04b815b03b226e25b6ca511b0a0fbc1ed4b63a0762d8c52884671c711406842903f14a20f9c22c8467163e38f21f2c21b00821be41d0822707ca2d8c2808459023e2c541ee8b6b87ce0fbc8608d84962b116428683d71d5220048608d368a03294420c841d07be32dc6598435085e16a42808b1496c740ec5b182eb14a10f960208e391c3a2f045df843314a20f9c1e183e52196118c22d8585162b43fc2b043a1962a18141d04b63a0760bec6cd43a19f8e3f5c6fe8a5107ce116440083a0962b119c5288b1489330a4409784991e752d86020829910052d4e0d68b35855a067a24cc12f0522086c02082e90c0a2cd43e6845909320f746ea8f3707de010c5a990b921821f6469b80b11aed2d4e162808b16970524073449989320f7259ac04105d214346ea87e11cd526760558e988fb30af40cf81bb1a9d12667eb8dfd07de0e868608d6c85230a4451d83a10a0a3d143b08f20874328ec148821b0c5614141d08137044e0f741ef84590fb2012408f808b0292126475783e71d991f6672383e71c450e860d28041103a1f64865855513390bae22c90c0852328ec3158605026e086c17582910a0a0f741ef845907420f9c1f790c11a950e8678e90c107d23542148c1a50d6a012428283dd07be0e8422c808b023e05240ac8499166a0ea48ce829105cd2cd674d83e71d2916562aa871485d728ec3158605026e089c175850507ba375c1f38dd085d728ec3158605026e089c28283dd07be118c59a83e707420bac70443a1857a0e842ca4b358df2387c59a87ef05812d2616282bd1d352cd615682bd233a383a2fbcb350bed12662848498966f132c5914b3587c22ca2599c2c50d8d2ca628283dc9647141425b4b21808211643348419083a10ac2aa83d50e321c44188834f0b4607ec39e81ff0d52065258fc8012182367a58ed1490ea12c563028fc696230fc44004803832a09ec0ff880296170a6c13c46938d260994130819083b7076c14f8192960b076c57ec2a103252bbe2328aa3883218c432d41a595de06920dec0b904f9069655181a5037a01042328a51043e3e12578c4fb07bd2a8e5518aef834a2bb60568adc95cb119420e4ae189ce131256ec04115ab119420e855515a3132427d8a9a954701040d2820303f22a1421981bd15462b4423280531d5202bc78d4ad180820694232821e959311940298e8d015e3bea551c041034a080c0fc822d045207ec18881bd05ca119420e85550c021c5c38d86370ce60d0685c8e3885cb42e46fe41a5834a0d041728aa30682069456882e495030fec1e94a67869e0d7e2d1873c8683069410182e500821be41a0835f015a001c28180431c45290e2e3873a8fa31c5c389837d0bb1069630281a48d870d5439e45ed86061bca29dc0b904f50b960d281bd05ca448217dc3e910010b9602086f9040618141728341207d0b9630282e50c024212172c203008207e4195821b05ca367a174c467043d0b9610f845908ce430471e42c18342067c11286c70d8a14ec3a882fb14cd0ace174839b05c9087e36183da834b2b2410f80410bda10cc528841b08b215540d2846705661f446f883e107d2359404c90c1006a086c26d42b380822b242f68a5108ce116c0d28433083615542d5821f047a080410282b30342067c11285fd015a1be42648a4309f6314462986c70d8a1d4417d914885670af415980b701723b82159c2b305820f942aa8433099213ec1ee83e721722e845ce845f2222162431a4a438992131c27d84cb0d8a290c1e141a5843e06f45648fa1008217b452884671bd6010c315840d0df21ad42fe8f9d034a0f9c1ee850d217a39fa1f2c3e50a020f722f6c21f150217b456a85032172379a56ac0b71dc517b610f85ed15462b4628190b91be12a8e05b8eec8bdb2b2410f85fd0bda001405b80b31cc20b14286805301ce06840cf83dd0d8a116423381490436184c0458dec8bdb17f48c685030bda17f485c83d107a62e7c6f6844f0b42132c26e84e50bf61ff46f9875b0dba1c4438d869e8bdb0f841ee90b909f637b426284c9099613942aa8df30bda432a540c21f037a3e1410f8ac9037a3e8455183e10c56010420686f90d6a2b442fe83d11f3a069421583ef016210646b08a811cfe116416290c104360682568d16d1dcd2a8e0de83dd07b6143422c84671cfe37ac5688aa31ee92b4615e81a10436047c7734ac9843e06f47b18ac92172140c6f14ac9816e3b7a540cdeb14e239fa520c5af026928a60dd819e8fa30f0c3a1c4cb15d117ce05684e3098d087e02086f90406087c1a0c00d0866106c31d8639078a0f240c481850b0a0d0434e87428a07119c07e91b707bd0bc627383d2843f06f410f85030406010417881f90436089c1af85fd15c2388c860845907be107402984fb0aaa3abc05984c886bf433c2158a8085e306f410f85030c16080c02085f318c607ec0fc8a8106220d7c21787d11452132438c871709f61cfc38d86bf0d8e18dc17882ad049a09f488883131f6d28a62bc8ef68fa302dc77b45f38bfa139c51484c70aaa432c21583d48a07) (ReplayFast.packedGroup 6 0x694020821f03f207f4405831103fe04dc0d28041005218140c881950c5e0c142198b110836155438c87170e461cfc335871b0c6a183400280b70166351c3e98f0303aa1a4c5d387348e471b74391460d8992131c27d84cb0d7e18341e147238e321c5c39f871b0d7e1a7c351c4fb0996130210fc2471052087a257c579016e132210fc247012e04dc02086051f9210cc0fe841b0622155410f866b0e31091e04b82470f92089c10d81a50c560104257843314a2106c22c85550d4608f40ff81ef032a0a643ae873f00561c8c152832d16c2131c2608005016613ec86b87d30d8e0b146dc44af826e069402084af01720a54148800700860694015862b0082389436e87e706be15542b3841d0e7a1164389866f062219c40fd86170d5307fc41e435f8e220d7c26344af834a04dc015862b0082374402186a9000e3c8c05986dd14561f4c36284fb095e1c4438c8a6709811aa60208043000e02cc3e986a9095f155420e845921a212bc33746a98e221c64354834f09f60cb41ba811501151f4e3ad875d0cd226a2354c7110e32130418886a90fa607ea3f3c73f0eb61d7435f86c11076058c27d82ad01fe36ea3e4c21b026e069431580410f921814317843314a2106c22c85550d4608f43ae81ff032a00ac39180b9098e132c3ecc3e707851f2610d80410c0a0a44349862f0866294420d84590aaa08f435181ff03de1d6c3ae819504fe0a94015832d16c2131c00280b304da05840458df6852302e4148469380822074317c02b1ded091e10d8097048e04dc0d2862b008218bc015843314a2106c22c8555047a07fc0ca86a30eba1a4c14c87238d861c5c1a4832c8d8717cc3614693854a0a6c34946a38cde1f9c38846938e7e1d741968b61098e130405984fb16921b1a317c02b1e39091e10d8097026e091a257c4af013645ba150c2bf04dd091e0208605043f3f24528846708b237fc86082fb1add04de10f81371051087e09b81a50082087c123866b03f207f444b8a56843f04dc0d286050c56010435a821f048e19ac0fc81fd03fe0c443e68194843f010431782a1043e07f2317c4e507a6064c357830d0ec9087e1888efd0af21c6209bc21b034a18ac02086b51642091c113821d026e07fc1028191032a06b4349827f0cde1d6c3ae82a1043e225c8658555154d087e35a8a350c5e1c3c10f819f14fe116c23189b9099602e435186a50eda1b7c3918a5f21722f0a09bc21b048e089c31581a5164200a402086b503f60c443e4873f0eb61d7441381ad146a1f6441d819f055a0af409b82a1037a3a844b88e14826f14ec0ca825d042204dc5d68b331c292dae04d81ea966713941db830d0d5d28d60cf82ad037a26e615e8e0f169225c605990b8904f1cfc0d28227043600a435a819103260a8441387d906a2082c41d813712e126a60b0808a92e32f3c6e383b7016620bc18382ff02c603da413c83b104e370485c8043011602dc0b0483b8a1a2cca413c0b3105e27aa317c1371c91091e31581a51642181402086b5107607fc0c88195035a1a4c13f866f0eb61d741508247104e1b74350862f0c2d20ee31581a51642181402086b503f60c443e4875b0eba091c3ec882709ca0a84358870b14fd209e17481371c091f66020883914690a8627282a107a629fc3b2870b0d55091e1748dff026f42e4021808b016e02cc0b04097834a010404b8137048e209c84287d9162a3f6a12dc35104b60eda3ecc041039e1f62413c247026e025c0d2804103f207fc41389b91fb5209e0d28247026e025c02081f903fe06440e68d9f07de0f742868ec5105e3cea123c1a5048e025c40542478bfa091c09b8097034a010441381ad03f218140ff8fd71f8e0f9c30d86dd218a3f72413c097104d20762338a508f9b1c64389859d0d85091e2fe81a5026e025c3158041048e07fc0c88195035a0c140fe831105d200a43028b211fae31bc6fe883b0086432c2aa87170e320d54335875d010e026c1db42739842307c1db4247812e29aa09bc09704e620a40d281370082091c0fc81ff0322073c0ee8fcd05f635c2123c0410a0a07e40fe87cd03fe0c444b881912196073c2aa82311e0104de3158041026e07e40ff862b103a091c0d28505032206540d681cd16d626a482c8d890dba2db61f7861a96d70aa40d249a987ce26a45b1c6dd0c352d86354871684e709cc04b882883370af40cd4b4b89a61a9258fc2bd04d51a8636e86a0962b07e40ff89b989b60642405c4db10151a4e349826507a2129c8b7482989b6209e0d2880b80821f668c3819084e717f413944998a3e03e214ac295101509ce3158605026d025e0d280410436025c30082730bfa3f6c1138e3d093240fc5288459163e0f841f48d9f03ba19ea24cc1a504e6025c2fe821b0c023f6c1138e3d0c56126480b87d91d8a143416283dd0d8a067c1f086db035a0f443148191094e098434747d981622d8224cc041043e116415e8f3b105e0124762808b0a1a2d2a1f2c27f03250e8615e82c1833e06b41d04273834a025c300860b04e614141f2849914760b0409783dd1e423c4c1f48d53053214060ee819285831be415e850507ba0f7c25b86c504d6118c34d82c0893318047018601152e3c021f2c041044e119c4148a510856209c7e643a193f2064a148c29b100509ce2fe809681db38241f48d1a812f))) (q (q (ReplayFast.packedGroup 6 0x58a5fcc4cb01a52fde2ce872e97eb0a7c0c64bf39c2611947054bf189a60f225f7c5c10e1e1cda5f6c3d5084e0f442a485bf0b3212841db45378b7a14da5f5c6730c712fa62af84b897cf0a7c5f2c1d903252f8e1f883c497c312ac3484bdf87d23fe25eec19106a2064a5ecc3e907892f5e2ba84c88a6f150c29b4bd188d610725e6c301179103d61bd80f50b9205925e4c25d06960cd25e3cbdf16e62f060bb81751781297e0b8817514bd2f060e68030977b05cc0ba80ab22492ebe01e800297570cbc0944ba986aa18f41f983d4974b191432383550b4a1caa5d1c6490c8a129c34843f9815a139c1ea83d3098a131c1fc85bd0a6d2e862a08b9d8b8a0eda5cdc575084d2e66219879e972b0dd42e1812502c11aee1ee86bb033d09de14d82769727151437a4b8d8166146c2624b89888610925c3c3590c821cba5bfc1bb0c3504862e4812096c3154c37b4b4988a60f42599c59b0b42131a590c5e9028e138c58cc0d501a20c1c089425b8d0a191a014c02904b520960148824828700a40a147fd80521ff2191c029064514de0148536827700a409d45fb805245921a6c02906990ede01485fa866b00a41db433386660e6419a43d98a0a0f6257ac42b14bb11642124a5b94b6297437d8a5495df00341e34ae188b20f6a56dc6190d5218e256bc44502992b262dd836f22f12b1e327879e954f02dc2bc812a954701c43cf4a9f813200ca4a9c95300be21c2542c0bf029e1dfc3d34a7f83760672319c1fb0c661c1a533c2bb04d50ebe02483ae94bf0b4c07b4a5789a60f1a3eec0450fb901e601e8078949b04fc05480d4948704fc0954a358df626da515cad70c9e2b6a4dcc047088a10924d4c4e9098925c623383da912f119c8cc484381722b8241ec31b04dd20ee15f86c49073073401b4837836a0672418c04103f920a6156882784fe09e21f2c1ad07c920765ad86fd15e9203e026917090171b7435f480387ce0f6a400c1ad03fe1c2a3f3c79b0ee91f96055827a8f1b157c25d474b8226034a39aca550dfa2a2a385c00d03091b8e3f888428c6b1e343ed81068c5f010420e44cf808e112c212446987ce0f121c7c16f0ef21ddc3bf87db012a0e3c083445d8b32160a172c0ab22510a4605984c4845715e405b84c6826f010409b42218452202a062c09700822b1411080c5040a3c6a110c097158e025c0628205047a387423280530f9e3aa2102c8db012d07be0d6818c83372fcc5f883b6818b069404b80c503de08140ff8191035a073c11588db03360a540558fb8840b01040fc8229150a180421583d509962c8c56441ef818a025c11e81a5000e01140f781ff032206b40e7820483373bec114819a840b0a54100c0431b9907be11e804103f208a4542860108560f441f082e50a0a2a4a062c097034a010406281ef044207fc1008205032206b411582910c5e19cc44b86170e9618d420c841b0eda1b94371858908d2117460e845e852b08a40ce429180820a54555422b800a45c2110c1ef000a031404b81a500821be40fd81f904560884542842b07aa0f441f08291052a18bc26781ad163118be0559012852b10ac1e883e107aa132c25b84b90a12103c14a8f0f016239b2148c42b07a20f841ea84cb086a443405a80af0522404c64986731072185431b86e5067a18ba148c4b70972142420782951d3507be0628097047a069400381ef03fe06540c881ad008a010c6e78dd7053619cc30b86dd1bb907be00380c5012e0114021804103f22a1411e81a503de38e4706883910060a6c71f41ef88560f441f083d5099608f425b84b91bae103c14a40c5812e069402080c503fe065413f826d03de2bba062c1a50522001c04b812f008207e4542842b018918be396860d8f3645a2062c3d107c20f5426580a7018a064c0d684cf1e6e39b427fc509096d0a5633986150d6e195a148c0970082069411e86f9008a010c6ea8b951732375c54f8673052207ec31c8637062610ac21a842f10720f5439684cb106e12dc27f880e852307fc44b81950fca09fc0f7826c847b0104235822d026f2a8c0fc4097852a18040d28137012e18ac02086b50c5e1b0c1d0860d0e16106c2aa823d03fe06440ee82911ffa35f41f48ffd100235f2385c4331ffa440471146c3844e202a306c60d012d1a8603980948c1b0104867842b0fcd0d7e15e819e852b1ad40d28097026e207431580410c1a07ec0fe81ff032a064413f88270d42106420d85550d860a4605c829505221c2c264835f064e290a361c45904361b0c7fe8b111afa07348608fbf044e384a361c1ad0e6a07346be83ef08ce0f74709850d217202cc74f46a1808210cc36188970c660a443509058904f069402087d70c1b069404b81370c560104188860d0e1600ac78946c388661b0a385c6b501720a4429d827d0f9a0ab43e8873f0e16293436346c388563ff441c83d509ca40a2306c311034a025c09b881d0c560104306841b0aaa1c5c11e81ff032a09fc3618b61098e02dc059826b057e39c2306c4330c1a00ac790481d80563d123f3c41b0fab15543e9c0ad22151cd639a80b301723a7c7df87c9858a067a39ac4c7099613944188fef044e42e472a472389f6132c2624693863a15843da87d48c5f00ac780460d885620e41ea84e500563d42123c2990a75087e1ea84cb0d4904de2fe8247012e) (ReplayFast.packedGroup 6 0x1ab209ac84d00b204d438c815110fa05dc0b88173025a309c2f3839f0852199446986691281054609a817102e604b48658c16826b21341d383b1043221f40b88173025a04d40fd85f502ee05cc2fc8c3b007a016c5cb8c111382310420188a2826b216c2d786f910fa05c40b9812d0bea179c1d68177073e05d41b081351092162c19d80bf0f422a6488c878102a6054418e85630ac2266406c8267096230b438c87551872148c1719162826b216c2d786f9109a0e9c1d8821910fa05c40b9812d026a1c6419b858b067602fc2b187810f410cde1b085af0df20eb40bb8173073e0cdc19e8563100a1edc128831d02a2099c06c80dd01b621ac43086d505c50cf661385890c7504d61d383b1109a086443e817102e604b41d681770bf217bc1cf840d08ae217419b81350b1216142ab886f10d209cc272873c866f05dc0b983a70bde0c4c19e8337181a21bc42f829b0e7904d642e885b06c216bc37c887d02e60eb40bb839f0cea04d42b0869301b2037406d88050f6a099c435886104a2211417181530d6a1b544cc874d12a519d642d836110fa05c40b9812d184e2da42f3817702ce17e41d8839f0962222c54c888f0d1e30b44368999158e19d433b8c7710e21dcc430873b0a661b54435488f82e205cc0968c27111b193404bc0970e31222e43e817102e604b442d85f50bce05dc0a981511332036406e8c2d135621aa42ec85b06c216bc37c887d02e205cc09685f50bce0eb40bb839f0b160cec05f87a1153244643c0815302a20c742b0899901b2037406d8267096230b438c87550a460b8c44f484d90fa05c40b9812d10b617d42f3817702ea01ac4268889111a217421583610b5e223c2c5833b017e1be43d08a990f02054c0a885630ac2266406c80dd096230b444589ab8e321d54291488f82ee0e9c2f7872f187a1bfc447487d82e205cc096885b10fa26ac60b80470856109a4d5c42b02ee05cc020806b03fe01940218b9700de07e243ec17102e604b442d8177135607fc43e8062935705c40b9812d10b626bc60b8aa313562e5a4d7c17102e604b44d78b7502ee016c5ec8c10935f05c40b9812d07620e9c4d782191782301c4e089bf172d27060b9817700b617d42fc8175153e26ce01881dd080126be0bb81731365251601e81f8926f012c0bb8171126d24e60ee8190917f054c49c87ac90fb010c0238b971546305a43dc177074e17bc37c86ff0e5e22fa42dc17102e604b443e887b10b626bc4a249b3808e018a4d7c669008e10a242dc87b10b621f40b88173025a309c60b89450c9a025e3aa8097187126ae0218c43134311643cf499988d61e7a4a2cc270bce0e7c4a0cc2d0e7619cc2ff8c2290f71c6442dc17102e604b42f3839f187a216c43d873910ff21fc37f86fd13a521fe51a89b090f705c40b9812d187a216c43d887f1362266437d866b136d21fe0b886ff0dfa267c33589d290f705c40b9812d187a216c0bb887f0dfe1bf443d89d3127619a44e0487f82e205cc0968c3d10b605dc4d888750df624ec4db8669135d216e0b88173025a30f42f783a70e5e21f442d8b6913a226d42c587010676276c4a0831902e205dc43f825902ce44524a0c17502e223d417782fd13561b2c4ec493b843605dc0b88459128121f60b88173025a0e9c2fc85ef076221f43978c3d12762514347493b9366273c37f89d490fb1c6443e81711276251433489c2928b17e41d88c7092771c6443e817102e604b4616873f0cad21f60b88173025a1c642fc83b118f611640bb817110fa24ec4d089418112320a49dc73f043619643358c2c9273444c05f485b82e205cc2fc83b110b631ec4a1485b82e205cc4a08939025a216c63e8944926f086c041485b82e205cc0968c2710b630b43398c791845216e0b9817702e2216c09683a70bde32044a2872f0e3219ac3348937011224ec641c073172d32060b88173128224e4096871b18fb1bfc38b8c3c8ccb17e41d886650d1d31ee3478c718bfa45ba365c5f50bce0eb41cf86cb18e21bd206bc17302ea035a63cc5ef074e1cbc38c87998bce0e7c2ff8c708eef1ddc3cc850e98ef036c1778a6902a90c7e05a831f04f526fe01e89be98eb05b40b4850701c531ce116865a98e317f439d46a786121a9c37b4c6f89d613c41db4c6d8886109a630c427093e10a262fc7330e2d19863308c5d89461a425d4c2151852114c3238ba90c912f660058bd8979b173c39b4ba186e206545e681929667127c59984c91742131a62cc4dd07a5315e5c485bf084d315629083d098a705dc0b9806498a30c441364bf180022fc2623c17102ea02bc16e80f6988b141c25d4c4382ee05c40424c4187d22dd261fc041007a2ee261dc041182d30d638e863a986305c40ba804501f22f6a617c5bb06de054a485c5f50bce181c29340d78996035a47cc17102ea263406d88f8913705dc0ba89ed1216007444d4c2b87e20f1a614c2150329309614c8192984300dc0188543095a0eda60fc46f100514a612c849d0a15149629485e10a493076037836b02a905962e78164983702e460e827d02bb05741ba81630a32306a60ec0b906f603d40b18c1b8b861322609c44507a1084e109820d0669303e1058211066903060608068981711f42124c098a0e12da602c5bf090d300e09f812897e72fcc5ffc46f08ce402a5fec3830b9e)) (q (ReplayFast.packedGroup 6 0x68e0b88173025a30b43a3874916d2059c0ba81a314b626c44898af7049608a43908c77180e0b5455241a382e205cc0968c2d0dfa2a2c11482c9180d053e0b88173025a30f41d385ef07620e7c1a18135017e1cac2ac833703461c0411f8c2d04821d04036814e847f0e9c2f78343017e1cac19b817102e604b461e81350ab2068c38086fd0bea0eb411f8b5b04ab17f437b423f8c9a0e9c2f78343017e1cac19b817102e604b461e81350ab2068c38081750dfa24b418a831916d2025c315816705fa08fc5ab8259093a443c291423f82e20e9c2f78343017e1cac19b8173025a30f409a855903461c0437e89d11866025c3338685165e308c03886dd029f053c61c41a3862a0c640b88173025a30cc04b85f5075a059c0ba856118721bcc0d186ff0e3e21fc4978b5d0dba14fc17e8c23047e19343428b5904b2201a11fc21b16d2059c1d8839f185a090451b806d0b72124456941a382e205cc0968c3902ea2d7c49a8b670dba0bf461183b1073e068c2fe823e834705d449a8b6902ce065c1f981bd0346289c00e82550d31162e0ba892f02e205cc096827d159a02c406d8bda866f05c40b9812d066d162623e8428886f05c40b9812d185a2da404b862b02ce05d457b8969122a2bfc2c586dd0a7e308c21b868515f515861d8839f0c060b2411f455982e205cc0968c3d181a0c6c19bc21b012e07dc0fe8337089630ea1a1c5e7073e19ac39c42c985aa1f1a0a7c6b502e205cc0968c3d074e17bc1d8839f02ea1cfc05f872b029e0c6418d86fd181a24b44e885bb02a61ebc3d98789108a1d4c326823f032e0b5456582ef0591053e0b88173025a30cc4d8896715ee0dbc2dd85970e4222fa05fc31d026a05c40b9812d187a02fc0b88173025a179c2fc814f00da1df41a18c2d045a121c53643438bea0eb430286030bfa301c61c86f5044e2a3454486b90341053e0b88173025a1a541a18177172e022422c814f08fa305c61d841c829f05dc0b88173025a2e5c0448319090a267c546814f0efe16ec3d88152890b179c2fc8151926e12020a7c17102e604b461685f907621d0461c86070bfe301c3488229029e2a1a05fc17102e604b461e81350d2a0c741a1831b181a0c5418c855902a206a403680bf0ba216ec4c08a8516b106a61d8839f22b105460b88173025a30f42fa85e7075a0e9c1d8839f10fe27444e98151090a09cc61686031872147c28289cc817f15641a1817302a61eb488981a90bae127405f897e8ab317e41d8839f0cc61a44300823e8353054c3d887f102e205cc0968b69012e18ac0b383b1073e05d42ac892f16b209642918c770c9a2b340d4823e8ab31ecc42287b10fe205c40b9812d187a025c31585f50bce0eb41d386fd090a30b43a986030bfa1bd42918b5716aa054435b851f168d148e12c867e890b0ec41cf864d0e8208fc3038c388687025c31583ad02e20ec40ba89b112262be42dd836f06862bcc12c849d090a054c3d8877f0fe2025433f868300220074328860b13f645dc52a448582e226c41d8839f00da01c40378ae314aa19b4120434382e6259c04b862b068628cc31f8af708af165c1a38456868705cc4b380970c560cdc1a1863d15ee165c22bc7310d2e02fa21bc259093a1ba21f9cb690bea179c1d68167074e17e41d8839f02ea09cc2ac855d0c0e18143008c390dea1a4428f8505169e2d444958259093a14fc529433f8e821b1a18ec17102e604b461e809702e205cc096831d067b011c2258426863b0eb41d383b1073e0c7219bc1ff02ee05cc0354135874e17bc0b88173025a30f40bb8457067a1cac19b83f3026a1f94606413582ee0cf404b862b02e205cc09683ad074e0ec41cf831b1112218c44c86410c7e162c19f8135115a02fc24a80f30f4e09cc3d2855f086d0fce1d3817102e604b461e817708ae0cf419b8b69012e059c0ba83f3090a303418d88751112214c43188a90b5e190431f858b0a7204d4456849522a912161d385ef02e205cc0968c3d02ee115c19e829d0e55115e0b88173025a30f40bb83a70bde22ac46b831b0dfa303446a872b085f0a743f2433783fe05c40b9812d187a025c1d68177074e17bc1d8839f067a1cac035844b063b305c2af80f304e5054605c853b07e6131a09ac8a50e02230204bc17102e604b40bb83a70bde309c43e81350406300419b809702e604d40ff817702e204b4031803b008e305c3c9806a812f05c40b9812d026a07fc0bb8c2700c6010c5cb8047182e11ac04b8c2c826b21f40b88173025a05dc1d383b1109a086409a842b18a6011c0218c17172e0c740a8848508ce231218ec3a710fa179c0bb85ef073e10bc37c872f063a0cf2217c17102e604b409a842b18a6011c60b840f184e10cc60883d5099610d4217887d10b62da40bb8175187a1214433885708ae229a242c17102e604b409a8c270856314c0238c170086179c2fc888d0909115e2d7833b017e1dc43d085330f0212dc2b0413590fa05c40b9812d02ee05d409a88a510aa22f443d8c5310ca30f4023885d182d04d61d383b1109a086443e817102e604b40bb85ef026a0cde3978c3d02a20cdc19ec33d0dfe1bec458433d915e1c0446e43378bce0e7c18ec73904ef180c39b415182e205cc0968c3d0bde0e9c397887d184e05dc45588d506361bf438e8c0d11ae30cc14d82770d96) (q (ReplayFast.packedGroup 6 0xcf2209c0030002104c1e448af8af6109a456c09900c9142636e8509107522ae15f833e915302a4770480d8152029c7324771901a02c43b84853815a214a453c0a71d2d105628380030d02105425d48a5815a1f92451c0ab1149228645188a0914b02a478548a3816e02e478548a1a00a02d47944899814e02b4754488f814e02a4731488d81523c72445c0a91ded222605680a91df521fe05480ad1e35156e020843308362964259855a90fb0c6c0fe48658152219242dc85b016e02cc736484d815a2132430c0a910c121ee05380a91cd921d60f9826c90c702a44314855815a2152438c0ad01523ce2433cae1218121960568f3690c7029c7344861815a3ca242fc43305912176006800290b7029c7604855814e39fa429c99d015e02c4786484d8152029c735484988b22bc240ec0ad202520360538e948f7f134c60441c5838a1efc410480781523b9a3f2c0ab01523c320f7c1ef033d0586002816108511f161ed87c395ea11a23dbc0a91e791ed615d8a60831b07ac0c647b18ce631ca3d6c57b08511e9e0068bae8f4710ac52e83da8f4311bc1ef477d8db6186a224c0050892053c2cf80688ee302d473346fd89961bf23b3c0ab1cf10e5e3b383968ccf199c340474d813200c23a4c1d917e91d1e00087368e87029c73c4739814e04bc73047378a0e296239ac2bb033d1cc607180e705de041a390c0a9014e39ba38fc3e71ac51c361f483da8dfb14841e7437f80660f848d14161800a02640b085c3010905860028099218202141bf81608c630f9c38582c90c62186237dc50707b9115622a83b68dd309cc30c46e1827e0342031c063101a01a236fc35104311b56155835301a11b4e2a3854301a2013c01946d187e22bba365c17302ee018a349c3e70d251aee3388628814711440518066828f11540a380688a470dc419a443f887e148a35cc6dd10750d3e386834f0e551ade15f826a8d4f10a46308b9c8d33374c2328dda8d2f05d40b980ce842f085c10783348d270fa4691427785a609da347c22914dd19fe11488368cef02e413c46758b321684213466b850e2c7a289c0b30a26137c2624473808e11cc21f84248cd30f7c333c4590f4610a2332c0ad17ad198e1f38b288c8315d45cd8b33085118f659a82788c6b06d400688370006183e0f881848827104c25c45d7850e299a2d7c00d1539162e27d87608ac3141c3b0455b88660f241e1800114a20f5c52c455987ce0f1a2abc5550e8514fe1f48aee8a4711241db449188b2133a242c3c915ea0f7a174c03f05d1025e3b78096887705a45644143808a050a21bcbed084909ce12c8272847f093411f41e98886315a0f3c1e90756079a1fbc3f718b110b60588a5e83a7165c0e9413586ee04d21f9c54b0d4d0d861c18bcc82cb0e0c0b24345861e2d821a1c0b909890cee1bb8bee866f16945c3431d87ce0bf635d861a85ab002c61542c987ce468a13bc0b104f109ce24e80930e4a148a090c0050212244409080f684ab14341ee424b8b3a1caa120c215032108fe329850a8347391c2328e2c82cf066408282cb02f61e520a8c43b07a2128421241358e1e170439c40d78c6a025205fc5970e61025e24e860f0ec5023e301869080df025c0b88173025a01bc0478717017e1c6c38c8755185a0cf460b8c5f15a20e7c1d383ad076209cc61986d102a2059c6008135181a0aac14380d70d49059e0bb8173042a018c2838c3082a31d5454d8c2c826b1b4c13e408f811e01bc04b817102e604b438b80bf098e132c38d8c5f186605d4067827f0d4902fe0bb8173000a018c3208064811f0eb42fa809700de317c379817102e604b461c83a707620e7c139813502a22f6c284808f017e228460840bf82e205cc096809700de0cf460b8c5f18662da42fa85ef02ea0ee405f84f9162e249c59e89c715d62ce44bc842d0a7e0cec3b8408f873e0e9c0b88173025a0eb41d88273026a05445ed8c390a1217d404b806f18be1bcc19e8c1718662da40bb85ef02ea114c25d8c1109f2155c2ad80bf167a23244e38aeb12f2249c37086df06c20cec1a287c5011e1f0a0a8c173012e01bc0bb80d902a2018c03286410e2d05460028c30829f011c21341358bea179c28f40bf875a0e9c1d8839f0996134c574827280df179c1cf815100de09dc05f406f82e205cc096806f02a230f42fa85e7075a0e9c2f7839f0e5630cc09a8c390e6e1bcc2fe8c230dba20745ae41358c060542037c3a70bde0c7439581510bce0e7c0378277026901be0a8814f02e205cc0968c3d0bce0e7c13b864d034605c40b9812d18662da42fa83ad047e0954125817102ce05d41648319062a1bfc49a89db16ce16bc037824102a50b26125817102ce05d44db891716062c042d7806f06d6054c390824185fa29a20d1c17102e604b461985f5075a1cfc38085ad0df6296c4da836d00de054c3d988450ea61ad4379843682a3053c0b88173025a30f42f383a70bde0e7c39c8135017e1cac0d1815114b61c0411f4151985a179c0bb81710bf208b45cb8151011108fe52d86ff1529068e0b88173025a30b40d18c390e822a3457c893b03ea08b420e8b97126e305a0d1c17102e604b46198c2d0346303418d8a5b127608b45718485172d068e0b88173025a30b40d18a8d13a608a42c582d5180d068e0b88173025a30b40d1822d0e69) (ReplayFast.packedGroup 6 0x50e1d883a7043217f42f383ad028617fc300879911ae078c388863f04112b6e02c8c53008a30424edc5e70bde160c0a1405986fe0ec41d3821908a601642158cad0082225c20c8bb308b2310a196c32d13b52b4e300840895a309a40d042098bea0eb42fc82089367008c42c472782ee05c439342098bfe100c104499b83161a5a1bfc37f13360ee42fa81770bf205d44d9803293432ef4196414380de17d42f38171074e17e41cf8142933710ac02c837f22360ee44d08075133526862fa81730bde05d434b80d1055213e24cdcbd9170522461f383e91709050e1978331016a050a43bc5f90bce121c1dc85f5080605dc0b88b8b17960fa4393c99b0e4e224403b88768e4f05dc0b8872686ff268421583a707620864225837e8473179c0bb81710bf2020c0428239090126860ff842b1342103461f81fb0622281c03749a180b2310c21589a095632dc41d98ba68933225c5588bca86ff3134568817702ea0dfa216c5f50bce05c40b983a7073e05d4216832d024e2a9c623849895a32e0462683e923452b3608684ef01a113ce27684f3076d2b2e1868ac984ba07aa3c3c1a704f11b8e27b86ae8bb70ab42ed46b183262f240ca45db853219da2a5c6f51726152c26245d989d21aba2a6c73b0bb2171c1c645478a8e153426245d59bf61194701456383161ac2285c31b1dc1057e1bd80fb02bd0e4e1aa872a8713103c2c387750f0e158a08dc5db07260e242ea864f0a161b8c3a84117822e058a08cc11b0232001a0eac1d503212a1614d8a8484bf0d5c19a825d04be00c2098c04721cd04b608480ce81eb09c405c838d151a03340968131009203d2291c2ff0a452b1e3448ba4948f1ccc62f87130b8216642bf49818a0a0af45238b28804f009c4c083c6954b3c9c78d855f1e312a8e7798ee70abe3b92546c0b9098d1a9e33a86a6860f0c1c07b4a8b816a04a41bd827c951302ac13a4a87821203e2542cba104f529be00685588b47191c32183590b461caa353c5410d4d27e64fc83d29013202435744ab8956190a529c375065d14de2af870288830cbc1ba812a827714dc220813b085127e61ea8537098d26ae154819280c704fc03146d38a821b4a04bc16f012d10ee3b4843a933f02b4590423f891e08fa457c04d115d1eb602687ac826701ec2aa8311029204ca4cec13f019d200640082b6930304045fc493b8076000a423c9f903291ce60238738900b0d2c19647c58e661c4239cc075000d1c8615d8a5283131164211407580ea1c840c4887b0cc6259a0c4c721031201d443189670a0a2a6c2fe89368e4317fc0c480750c06218c49b887b071711944014189831201d43b341f3857a29820c4c07503e601d40c4873901821c841c583a112cd1e061f387c4831301d40c481f3911e01d430389670c021e0443d4189801a01d431a887b0bfe259c00185fd21ae24dc0f981888717001430185ff126e21ec1f3838a8183001406047c3839a09023c0c3e7000a25fc3e183d88e6314143f7438b8f46211a08ac39d065901d63a38507022a1be420a84b7000613442668c7509761a0437d85ab091a0fa42b188050f0246cc12887730e620e2c03a8152922b0aec001826f114707d40d046eb93f21ac2324c7330c910a06114819d0c22196a08ac1151276045449681150a0e0a044c08761022a18044ce4281822a0a0446a8914850304544518981001a141c60484d3099a181c3b0899f057e141c001826b10760a04375868101ce1b1c4118075153230ba451c00d022a0aec86f899d0bfe26ac4cf4115822a228c3a387669147045400688a30e72000452ec31b0fad25fe282892787ba0efc25b48a38e8e04523ffc22902971ffc26d8192822b228c3b3831b000a249c4b38505022a052a493c0050bfe21ec1f38469153a0f6c2158a5d10c5228e2838005124e2a7433388a2924f141c002883d153a0afc15d8681097611642aa842912fe181c49341158aaa157c4318115085129b61f086fa8ddb1bb435548c1918209b2534c1ad03552306460870694cf141c54d49fb897227ec20d4a5f8856192252dc2152189029613180a48d3f1c6c36e869e94b31ccc62f871317460e742ec4a338d5a2f9451940c1842a30a422580c094ab089c71e4a5393f230a21c1c3830e7524ee053893a91af1ccc46b8c5e946b1ccc3584a338a961bd24fdc3c10005276e2bf806e93b3073c0c849d3845a07f23bec27f0efa1aba4e8c1b3033d273e15d8a38939b06b412049c381523d3a4e0c31b220926de2af90f0918b0afc46249b585760afc7ef49b1815a26be0548f3e9357435c00181f514dd267e0548f5a831308a40fb81a104d206224cec0a91e9526060548f0692ff02a477c496981563d724b3c0a9014e39ca4a9c0a901563c523f9c6db0fe5211e3398ada8ea71d4c0aa8251108d24be49780af01623c5a49bc0a7126d25068c390c4927702a473a4937815239c2497ce75016a3a92453c0ab114d24b605580a91e2d249e0548f32922f08a458a491581523bca489c0a91dd922a605588a891bb02ac7b948d78e220ddc39d42a5854a065246ac2bb0581234e1848b9291932e4c35748c59ce60aec78248c18e3609fc358480d857606823b3c0ab10191d0e3b380b10e8522fe45f80af01663cea45fce71016e3b1240ec0ab103911562288454917b080c38548b18af6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7e00f82ef0a7a04121c7c5290e4a1272009c0131615035e1c78391072a035a3f3c4e9145902fe1a380be8c4b05ac2cb87e703a50996132862517c120c629a83bb22a11dde378820c8edf12cc2d48776827316e409c46f7861e154c08940e981d2001a0b2c16513fa2ff2291c553061e1bca06ec52301ba23ec07088f681bb036c06e89f08a47264c47480df13150a363b7828c893b127429145178a2e13220f3c6f703ce07ac12e90c4904b0d241b9819a8f0f1e1c0c947fd8abe106a34ec26d09721a743834143971231b41bf81428f33137410646ff8dfe07ea1d8c44507611c9e11488308e3f2abc0aa46d787ce35ca365c1b507ce35aa358c71f1ab91a9e1f78bde8d2f172428f467d9d26141474645258b9203dc292466d800610441ed4641844e08a4139415f82be058a2b4c569084d188e2d585798916103c23843898b56122c1c4452384b202521d4c0ad09ce148a07ac579233a03d41d445fb821201440184055800a042402a80ce81f3055c07c45f9814e2a1a272c4e50a4517d60218de08bcf157c20e45cb9e820c6c78645238a461312239c4730ad208322c4c3490335004e0098a848a47004c4fc44f3802613ca24cc0130d4d120e00985228277004c09d448180261ac212fc01304bd11560098454887f004c3204437802610fa10bc013042d10b60098c6e8817004c60742138026084a201c01318410fe60098ba08793004c59943b780260fe21d8c013086d00a60098028874f004c412439f80261ff2191c01306450dfe00985fa866b004c2e5420d80260eda0cdc0130669062e5f8841a82ef09845f0417585ae09f20b9c04b0b11016e10682650321004e0ba817302ee016c1d3817502e605dc02d801282e32f5c2ba80050851004e0b8842b0026305c44b8b968027010c0094175831605dc0b9839f06fe457c1d8817500162dd20bac18b073e066c0ba8173000a0344265842b07910ec62fc85f502ee05d4019840308010eb6056917c8027004c36543a78026457a1cfc12f18210cb60258c0a831705dc0b9806b0316004a0b8c17702e605c218ec1b506390b8e1f083d285bf02d48c4423989ce28b2104c1b50305078e4f38a1100ee265a0d4c0b122f9066e0bb81730d960dfc032418b808e314a0b8c01300d5050e22183d080df134c29f4015844e0672009c0130c0e0054021806e827b04f455680dd134904f606f80db137501be0098239002901662358017845a28da00ac1e3002a005c5188013041205c40b98143065a04a4216812a802f06a42fa85e70a4e17e4241805900262f0430084090c0a01bc393840b09320f4409e842b002e33d44cc8cc8827b0e7c1d682e316ee2dcc5178b8e80df17d42f385270bf2120c1cf83ad05c62ee45c88bad17aa2f2c2328a2e802b01640098bc102f20eb41d383b1073e00540d4860100de2f1c5c88017033501be0ba8171000a03e42fa85e70a3e004c02c81a90bce17e424185f5178217e4300840902ea05c400280f909f60bc42fa85f9081212643938bc50ec22eca00bc5f50bce17e41f7848308121c9a00ac05900262f042fa85e7075a17e41cf80d905c600546478b77175a32943008c990906149c20483ef08ce1434583401580b2004c5e080d90bea179c0bb81710bf2120c2938015002e119c66a82bf0a1a04f200bc5f501b2179c2938a2f008a30e200ac5f501b2179c293800502ee05d45b88bd5057e1434487889f003a266c4f84013802a004c0378045180d00560f1806f000a0eb40b8839f02ea03dc07c86d705c1004e03781ff002626fc0218b908027078c1d6839f05be005402c806f03c600140ff85f502ee17e40ba8697031600c4009840916ee32641f781bb11f2226a00ac06f000a1a5c0f183ad073e0b7c03781ff002a17f46508229090100560378059031607fc009c2bb02ea05dc018803b0006004c4df8b7500922dc2009c17702ea0054440801311ed00560bb8175002e005442845ef87de1b745bf4499912232e41f78b7a890300ec0fc440b88ce11bc667420993b60824205406f80de12040bb8171010619b4042406f80de45c460b406f893230fc50385ef00de01641d3839f134117be0b88173015204aa24cc42b18a512060bb817300ca10ac2f385f90902310c0ff8499199e225c5e54499893231a45dc822f1289102e2f383a70bde0e7c197857d00dd0cb62f383a70bde0e7c196420982e205cc1d3839f016e2a9c5d541e3977a01620a1c5e7074e17bc1cf80b1015e0cb202cc1ff02ee05cc1d383b1043201640a18b4900ca00ec022804308160ec41d6862303c606a42fa85e70bf2102424185fd041219f46678b8b18fe119c113817702ea240c449801d13c119f68748c068c4717d42fc8ad2881705dc0b98065008601144ed840b16920f842fa83ad02e217e41d8817507f600c40f286070c0a069c37a869101ee190c3998c230c0a30b448586070c4618fe23783da8c47179c2fc848317722f545c88bcf08ca1b742868b2a881705dc0b9800500c9050e56d805903fe17d40bb81730bf205d403280430286102c2008032881706a42fa85e70bf2102c44884830e4e2e7c5b8867d178908265588b9e828701640bb817300ca010c0d4803b15b6100c2fe81430aaa08245728876880705dc0ba80330c4600c2104cbb90bce17e424185f508062e041f481a90e4d) (ReplayFast.packedGroup 6 0x46c206fc2590389024e2b58457106a25d44ab886b127e25ac3bf80770492126c04940dd86a20c240cd835b0d2a037c06e89c7167e2cec55d897902d21dac05f825705da0d1c30640df81be0bb4082874f12fa29f45a28b43068e0b2c3c4816b0519041641f88410f361e24165895503a629ea06fcac1134e29141c88ab281bb0d44184819b06b61a5402f80dd12be115c55f40dd81c20bb443c893d1396272412c87ba803b037450a89ef1322038400e40dd81b61d3c41f88450f361ecc2b58a1f13ea265c0f18a1101c20d9a06dca21144e284c51289510a5a1dac01cc48f0c49004651a87330d56023c1a883090c861bbc2a9819b0eb21f1438985bd0b4e178c30391ad00c2166c2df8375104a120c1ad86b50c561a5437c80390022007406d874f144224045138a13144a14cc0b680dc81b720fc420879b0fb615ac50f88ff01be27d200eca1b1322278c1c88a0a80231ad437c811d02da04140088023003a251402f88b7116622ec45c811501b5041617c813d054e04143ca91470e9e26b40b389a2854f14cc29c89c6827b0be409e82a706de21043ed81050a6614e459242a785f22cb453a8ab90a66059a09ec2f9027a0a9c03b81550f5e1f6c3c48105059614cc29c8aba854f256c54a8a7d15221dac29c848f013904f61b7839110821f6c08285330a7229da08ec11d11be2384471839111cd047608e813d120a24a41c888ee827b05ac2c8813d08760a9c296892b0722241a08ec16b12462494481890d12420d1c3288249023910ee247893307222422153c545087624d209ec13d11e100e651a87330d56023c1a883090c861bbc2ef855303361d643e2856f0b7a181c02f8038827b23d447988ed022b123c2c440dd891e151201cc08f146a0d4439986ab0612066c389832906ea120c3e2859b0b7e209432481150072158c120403983ca114c06e82a7007204f435880230d963542324ca350e661aac1848713104a023c1a8819b06ea0224030831103fe114c06887a91c3601d471545df887a111c10685710eae1f122c4c52d0a8915ce29a86248ad7163c39445458ed6163c2a24553841e023a1cec39d0aa512ae38b87130b8215fc2f485eb0b361bd4321875504c21a42153c2a7094a12aa2a9c29d100915163ba879b0e51129e0b7852f1349037e29680de8943177c2cd88d686cb038411f42c785da06641b282c687030e0401441c585da06640e243ab8e660984191819b0e2e1c4c3ae875f0eb215ac1d585f10d161bd21d5c7770d21049639987130f8a166c2e181250afd0cee2cd85bd04190a9e2a78400824f1f1462f875f0b11036e46180db112904563e08857109601dc427408f946a0a74153808f0229047617688ce822b19243998645094e1aac08a859b041a1bc42a985450dde28b419d8713023a112c2bf411d824e0474068433b8e66191419d865f14b1045651a82a70e66191435583090f8a317c1bb819b0d121b2439d408f8c921ccc32284a70d5628d418485e1011e1f143af83ab0d1a066a047c5e10c921ccc32284a70d5628d418485730b821c4c30e86f5022a023a00bc46f002d0fce1fd8a810a0207744f841358cee0e341a181350bfe0fca0f4c443171207a425044f3807a08b443e44a187aa0f4425084f293e3032c01c49e983fe24e2060c047018127861f486108183030400349dd9cc6223c8b649db855203524ddc13f22bd26ce01e85e482ef1ccc1e8864902ee190a07ec55f01f926a60848032934b126c3ba475b92be25e435e897c87571d5c3ad86f507561a4248cc76922f50e461b583908d6324641f486b08d43092400e86a0923335747c381bb1ebd233e3b48b1c916b16c42d98a12861f154c18786f4913b27741b4836513d120c6249858d106121667af83e71ec90db61b689b311690db6010801d1231036e467887910b222741b680db07210dbe1b7874e934310ac62a4135837a1b643018134933708bc8b34999855243144d58acb0d5d262e025843e8a3b138410645158a2a147410649458bfe1022487c4750849242e08480f691f7011c1d841cf839e26aa369c109122203dc2e48607000e1b4c28f48f9853a09e247bc29d04f60c44882489b9136180400580451aa223dc44d80450086002c44f8d1491ef002c44d8047008a3532464c4e9119226a2474c29904f60fe413c489f87ce25c2009c0ab0025226e88d8007001601d40548d4e91270c6c0fd489188de459a440c043158521de05c80129093047c424878a8f2738847138e1b040a38720a0c467007e040e3c983d4813700fc5e840838086055c057808303360c8c0a04083808608d404d808281bf0bbc06f810289070d2424145bf8b7e127c1064765808e10fa367c2330355144601e89d28733131c26285650a220832181c3030d9e187c3b242ab85fe0b841cc82aa84e309c43e84851861607aa3a9c0d305fe1b520afc109099217e403e85c302bd100e0848037006212b420043538212131c26280d301a214641a9859f05560c1420146d58daa034a091c1230bf11c960df87de8e3f10cc23446338866225a308c46507b516ee0da87de8a530f6c57a83c4893b11643d64499863618ca1cac38d09322a32165c2ed03320b2a04ec16d0b2202720e2c64b004218440e243918b7601dc32a8752847f08fc03b836b0e3d058e022804302c50d9e1b385b902a9)) (q (ReplayFast.packedGroup 6 0x89c1168fcc824f1594106412587de06ec17e411d800a03ea08dc0ab11d104561f387d90e460f72082c1bf0012061a044c52d011103e6523801081b313bc404401f81b2007a07bc30d03cd03be1f786d681b3036446240eb8082179206fc03d154103762b8847281b7029c56640d7864a2a2a068c0a9133902fe05780f8817b0a7437140a58b3a0d3a04ec0b102e9025e2e78382812b2d24229821504820994323402d895a00b405240939e260aec780408f8452388a042c0c701ed0076042847f003901c62d58070811316143b7407388fa1eb2038c5790b0e1eaa01cc00d122900a633e850d0a0e3f7a010cec9057a3a6200fce63057a39ca00ec4770419004639986ab011e0044130801d0c3a198200ec08f002228d41a887330d560c24130819b0756007c342875d0f8a180c37a88d30bd2178400e401f811e004451a83510e661aac184826103360eac30e86910bd6178c2f886f50eb21b343e2801d945a133c2bf40118e661aac00886430de2007405f8454803b00442fe87330dda00e400e87c50b8e235a00ec0390e661aac51a8309011e0d4432180110de21bb404b801f0052017c30085fd017a187c310801d0c1618ac34a86f9067616f438780610912147c29384b1045612fc06c80210126036c039859100e203bc04484d90ff21fd414787f101ba236454786a11261022629c8535123901c6044807080e72c345a08abf119a037c53d407182d61a542c8807104ae027440f80eb09b214d45328073117501c64ea8b0f11b22a3c5b2836b00e214d43b4813881270364315859703a620b44198835153205ec3c887f1012a037404984d90ba614d445c8a63183a26f2049cb2713922af404988ca812b036431580ef06ea066c1228683100a099c04a8a79058e2af204ac4d90a7214d448d402181b21a5406880ef06ea05740cd806d048a02544bb8983130a25b4436897b11ca16dc29a80210b1e035a04ac683102a207c40b9147070e1e6c04a856b020a036a04ac86906da0252082c98712c60da42db864f0ea1034634a808901a2041406d886f130601cc4ac41058e5215ac2e8897b12e6255411f893c81a320b441a8a990fe2034406ec2570d0503464bb8961128621b4049c07106cd00e6399864308a21ccc3558a350612023c32180110de21bb404b801f0052017c06886010bfa02f430f8621003a18ac34a86f9041a169c082811b0b82018410b820f06b6045406e80390125045622b876b0eb615ac2c78093106a1e6c08a87f10c96129c436411b8e66190c35580110de21bb404b8a350612023c106820f024d04162fe81c70b861f12068ca350e661aac184808f0052004437686010bfa02f430f86430de2025c00f8621003a18ac06880da80e7194c039838f1c060aa40d98df081b72c2455b8a73118e037c59840d180221ccc355861f01a22c3c1eb8b4c81a31ccc35580110c3e18ac06888bb07ae2342068c0d115060f5c53240d18ca601cc13940bf8e2e1704389409d891e1a0a04bc5fd0941007e24f85bf066a1f1200ec7330d56004437886ed0c16190c51a808f06a20c2431586950df200742fe86010c3e02f425080d10e261f140148061067616f424484a90a4e036404b80ef06ea066c122801f017e28645138a0513ea253c47f87690a6a0bbc50885b7013902fe2b580bf1299007e41988350fb61fc43418a0311fa221c00f89f281a3182c31586f9038e0e042e3820d0a4e122425480d900c2025e04b85d101a2205c3cd8729142216e44cb40d181a216e44428763141d03464ca87b91311025e068894b13fe22145078a0b1422165c29a809681a3036c0688a2313ce08fc4cb40db9322278c11f8a1681a3036c2b58545105a14d454c898d13be3074441401d80221ccc355861f0e661aac00886f10dda190c0478a35061217f4250801d087a1eb41068571024e0e7462f401d8e6628d4355830900221bb430085fd017a182c321808f0c561a5437c80d1020a1224254801d0702036c08d8a0d1326280450a8a1f0b72047208dc11b0b6216d44c7411b8236162450883d71409046e4f7899113c6282c1b28a1681b705a40b78872803b041424480110bfa03443998a350d560c243768601017a182c321808f0c561a5437c87130052018444e811b116a0074092876b01b61af44a489ed0ae627ba06dc0db1435046e5068a211402285450f8a1d023616dc08ec5350a89041600885fd01a2047439986430dda128451a86ab0612180405e86f10c16023c31586950df208342d385c10e260184014889d003a085c02f8327011204f4506899313ca28745f98105047d04f6092845712a21af44a44125944e1af44fa411d8e6628d43558309011e1f1408e8c5e81a300443998643038e1c4c3e2812505222e5205ec2710fa20dc4170402986e600a2008c7330c8628d43558011061e234c05e844b146a1ccc3558309011e034408ec377042d034651a808f0e661aac1848061145a034405484aa822b257435e896e820b0afc37540bd8e661aac51a830900221bd44698643011e083c39987130f8a17842f48a350d560c24191844b145a15fa008c7330c861aac3778455146a1ccc0478643017a004201cc52d0ad620b48a38a9902f61d3c082803902d203840aa85450596118453a40398ed6251c4eb8039138904163b58ab912ca00e456740bd817a) (ReplayFast.packedGroup 6 0x3c646a685ff1e5603c416a406f8066353478c8ee502c601bc79841639dca013c6a68f190bfe3cac29f84cb059504b6019807511f1013e78c8d4d0066013c79940f189962662027c5050f0500ce0f0847f009e03c473488d5006503c60968f2903c203c405984c9000e24442fc82db0b86058a096c1e10c0e353479483a91df204b4734803311aa013a096c12d1e31078679483a9009e0aac7348f331e32078401983051e56140413f86b6855700cc0f08f2905560d0e0e6860105190aae794803303c202cc003804f04ce03c448885f906f60b8414f80550e91078679483a91e3207843008d4d1e560aac26582d4855703c45168f2883c3013c7998ef90066078473486b707ca1f220f0cf191a9a04b61f4800b025a057e26583c6825b3ca405980f10989013e7948f0b07f200ce43080331e5603c479484c509963b942738a6f1e3100ce79480f1099204b41d48f19006639a4244804f00723b92019c4c509be166487385f90212057c2e184a7006504b64308f2901e21314265812d1e5635347728f2909ce1b4478c404f809e3b940788f291e16181c77c8135055a04b486f8f2a825b17fc027cee51e6604b42558f31009e0ad4734404f825a013c78c84ab03c2099c1a98f2883c33b940968f3309563cc415a8e691a9a3ca40598ee503bf0024223404f9e6604b4133804f01e23ca41dc81e103be3cac1f384ab1e6209545b18e69035a244416680b30806042426f86d483c304b47728d4d09563cc414381df0e4a3caa0efc601009d04b60278ee501e23ca4785834308ee3ca40788f0b0686132c3008a6f1e55013e7998ee501e23ca477c849f025a099c2558f31009e3c642eb8e6910c2042448884e70ea5013e772812d1e663be424f84ab1e620a1c13380f1001a061c0d6803910c239a408490e7122200c4155804f019d04b67728f331df2127c0968f2b036a12b40cf412d9dca3ca424d8f331df23ca478588a1093e00341b681ad03c2077c0c3827f0cee14ec1b8834d025a0b9a1b6cf33093e3c2c1b68e690bfa1a3c797436d81e23ca42958343071a16641fe836d041a12fe2e185f8895b03c415682c5122239a2255cf2901e21f9a24fcd4d0366067c0788f29055a0b1415e8e691e1622841a18677019603ea226c6011e550b2e16587f30209111e49d800686a702cc273835281e33ca424d84fb01e20de63b08f2a81e31804794849b01e2162c79540f181e23c6427d8f29093e0f72078cef91e5203c41bc8f0b088e0af415d8f330a3639a21bcc379088f17f451c8f2e86f3176c79440f19df23b942fe85ff1e5e3ccc0788f0b057a43846e98861217103c679480b9088e03c479984fb1e520ab433b8379089a3cd43a083dd05fa0f840d681990d761962226cf29055a06f418882c50a221132078cf29093617fc79985fd1e5e03c40bd8f0a81e317f42ff80f11dca21dc79440f19e6613ec79484e91e5e03c478582bd0d8e0f7c32a81a081e33cbc79480b901e20ab4223d0e1088d03c654685551e5e19dc0de827f062203c479a80111e5a12a610190f4894f0ff410644a1855a23e224fc3e105e10fe614c83f889370ea478c44898c023be2241c00d122a39a223fc6071df10fe633b83f90a7511de2738f1885bb0b743f784b71dc6132c171847285bb13ec2838e6105ba11dc4888d4488ef0fbc30886031dd90b7673082ad05ba3b7c0cf8a29035a351429583e108e511d628283b488e7184459481d19dda180c77841c984fe18143008f531e920a4c0cd85111bbe1b3c0e881c91aaa041477841a3834611bc233906e88c31554877445782121d3222acf1108a30c6c7a7444d84ce229c8ce8447a172374a21dca091fe9108610a825a87eb35b46cd81b51ac10f46023842487330e642b684c68787155446041c788ea071a1d5c1e321710d6602581e88497191c321835904950db62a4854306850d562708127041a109c1b68354873b16843cc438f8d5e0e3c355439b815a42e21aac00509910cde19b872f06aa06521c8ce430e3a38fa1c7c3550e5d0e1e25284008707150428e4381816a47121b9c04b21cd0cbe1b9832e86fb080c4df437986121e121bbd0030e823ff21b7c5670be50db62de85c508450dae025890e86cf11341fa83d086cb23ac25c435b841a0e7c28c84c886a3191c109837906fa19ba1a7c6710c8d0d1e307819c867709f41a48278824f15b40934335888e10f4106432d9e4e0c6c78441cb83661f7a0e4c1c90396066a193c4330c7506060c0826c863f02e44c541838406060a187c71b16950c16286876085fb1f7c0cf82f984fe0ab433b42ef836a0052165c1bf16d90b1e0d6828c822f04244d4803704c601f40f2839b060a045c067411f8436047a153c4fb0f150a5e882842114c107460e886ce85230a5c18f428f88ce43da073c50701cd0a36289840284e70034001887521e909c61438a0884cb10cc1e142618636384212cce5308ce41ea12bc44b065909260228c028403011410042458dba1b0211fc46500a508ae5918f6c83cf17fc74041e3800a43cc60989b903a719d42a481c788f608320e2c0a91dd217f42ff86011dda3bc476f88a902f70af451c417583760a520b7c445065905b6020803d1c1505ae114916682cf02b43db415d9d6602bc79241558152399a09ec55502e504e6020887c811f04e40478df88273))) (q (q (ReplayFast.packedGroup 6 0x18147768465047e107473088550aaa132426384fb0a3219e45498d4507ce3b8c1b3838285d70af409281f3034235146e5821b06a60bac401440381d23ba401980b908063b7c303860505a23bc4776854d08ca0104027841d0aaa2a343e2871109961a7c777440381720a5c1bdd0b91b950dd61d48ef686a70ea477141038abe111a074c57f006617f42ff860101d23c1478088db1df503a601985ff0bfa15fc1ba80e906a63d4c020846502063d5c1bd879f080635521a9c5fd0afe03a41a98a3b1e750d4e1a980328aff0ea407443538452119451c865d0d7a2a6a074c0330bfa17fc07483530b160dd67788ee711b63bb21a9c6010bfe17f41ba85af1dee3c9479083531e4d0dd676f8ef11dda162451c8a9b01720ab416284fb037a0cec73080ff06ea0cc2074c0330bfa17fc2bf80e90b1716bc7928f2111b63c6a074c57f0bfe3bc40748ee68aff00cc2fe85ff0c0215fc05690b90b15163e56a8f208b172b747808f531bb607cc78945899dbe3bc4776817b1dc115fe01991010afe02e43008ef7052e37422bfc5af0172180476f82971b9515e601f8467020515ce7a688db1e710c2637985ed061209e22b7c31b030115b622982b68ad7141c3c6410389ee040a2b3c4650faa1072165c31b0082060202bc77b09ee029c00382cb07aa1294204805701b50606001818103f5156611f85538c0a3c822a4c5af0065151610080068a8311942f34539896200cc7798aa31dda11945f484170c22132c21587ea8a673d145338e6c85bb0b74777452d89ee147e22983d48a3b3bac7768515845204de232813689ff3ba47a18f450082080c87443cf8856132c1e744e1a172376a26cc2bb13a10f0602087fd00060f045f44135817200cc0cf82ad026a13ec3e580ce896b2aac0008468895b3d2c19f8f4489573d0419f8f3a894f08a40fe449f900219ea24dc5151221122678b89811e95120e05590bd121624441e585430d2d11fe1338d571e962ca457383e1125e39d423bd0bd079703c41e5444d8ffa23ac5f444478a0a0f7452584b4880710ac0a643e58ef60fec02a43cb921624442e4811686db01041b690ca87130bbc6ef896721710dee0d9800913a2061c156827f050e254c13c8f1486f306cc00489d11052061a1b6c2030dfe18ea1a9c22908ca28da1a7c5050f190d361f3800d0cda11a219fc465045201040fe841d0e021972173c2e7063a0af441e90df1e950c7618e8f0e85cf19dc05c829704fe16ec4f542e3817202cc15942db857a0b1473242d587c2042454f42cf834a3d0a155cee30cc63ba2074c0331dc603a402740f9896203e418890d681d3141407487ef1ddd087e1f0867a83f30d7c78441e1a172373a0e7cf0f0cd63d1a067d0b91ba1013e0d28eea8067013c303803280df033c0ca40339e6600cc51d8f19009e181c0198f3300de00cc79981e10a0a0de40e7804e83c3013c30380331e6628ec0278f190c0e07820f2caef09961df43ef41e19dca078479988bd009e0b3c0f28d4d0066003460a8c19055614140fc8f2b14de0f9c23484cd07b20e2425d41e19e663b9416a81e11e6200cc269804f09fe39a43ef827f050e09dc78541e19dca0b547968f33001a078479a82db1a9a087c79785fd1e561c2c0ff846907ce0b8a10fc033043e3cca16dcee505aa3cb4006870b03fe0b6c1f88be305c71864215834e85b7113402742d580663ccc79682d51e62134c0d684ff15de39a41f081e50a56353216ac04f03c23cd40f28d4d05560b3e3028f2e855700cc10fc075009e12c40fc8f2b0a0a158419f8e69055a1b4a0fcc601009d079602781bf0899078601980e9966e0042017c2a9218a1dec01780ce809f013c797860301d1013e77c8295009e046c7858ef903c2235473441e19df2013c0d6819103fe064c13f811b1e1609ac0cc81f90076439a0efcc350e3a10ac10f404f9dca3be40f08f2b05563cc40278f0b0bae39a405390b905de374a027c1df1cd200cc02781e503be39a4604803283bf03a416b80b103be42f404e90b902410aae77c8ee503c23cac0da81df009e0aac78582cb0e6a39a2165d0e7014e13dc1ea80570fc50aae77c8ee503c23cac0da80ab166a23e2131c1b3033e0ab4413810483bf077c734804f0066097e28384b703cb132c17186fa83bf3b9405381df1a9907862ff80e882c706b43e440e9806603a4799412d8a0a19e2074c5050bee013a067c4f7235e0f5202ac0ab017a23e414e84f701a603541ea86f700ae03a2027cef9009e015409680331e3201d42ff8f2b02c6078478583e70df60f7473484fb0212244416d82cf04d609fc067825f0329078678c812d006601d447441638bfe3cac0198075055a447478582bb1cd2162c488412d9e323b94019812d1e62134c00685ff0ab23caa096c12d02c63c2c15682bb1cd2244427d85ff06f1058e019807511f20ab4096d0df0bfe3caa02acf1900663ccc02a806f8e623cc202acf3300663be478c804f00de01d400382a9218a26ac02a81ad0f9239a2037cee51e323ccc77c806f1e160af4019804f00ea09ac13f8483164604245fc40f1935214ac131830103c901be78c803300de3cc43988f3280df3ccc02780331e3201d4096806f09960a741e580d3021e0dc408482e680df2c8c019404f9e3200cc6a6804f00de3cc426985ff05aa3caa037c06f009e) (ReplayFast.packedGroup 6 0x3dc4113880d105e39ea169c373115e11143d68459008e0b4c03987cf0e721a0475783210cfe3acc2ff8eaa87133ab44e7905085a722bc22287ad08b222c441787390d020b4a1c1c1b300120dfe1a3800286f70aec38a826e86e7011c1b987391dc626e422c90e70d0239821b9c8fb06f60aac1b9837f1a9606cc14a8f2104ae3c7c10183b286ff399c0b084590d010dce1b9837b86f600346e881311cce0dfc7908a710c063c921bfd0e10a220ab415d83110f8e3c221bdcbaf0e7237421bac2bb122a05fe135817f033d0dae2b8842883e307c441b435385ba17c41d5432b8c0637d2190c5050cd10c3e3018f7e85fb0c3c32242eb87d21e8c5ec42e387fe044454f42dd808e0b7421284290ae210da16ec04708f6071c21b856885b7180c7fe42d39d5a0df46dd416182c242e2012c6190c820092168c46f13350b3e2ba87d282430b5c090417d82fa43a2155c075217109de0be89be83c711141b581e283a7080c0c241d1808e43ea0e7cc13088a26e41bf814e8393011c60990f3137205440e941c38452292209dc0ad0ec904d61e9813b0981040e056898a81f300cc02c81d1002a3b9c074804f01f2040c15540f99e823d543018f5b0912099c4968ef31eb612247a5819704c611fa02cc04f01d200cc07c8465026a070c2af88db00b20f6c20b8be910060f8421584cb079a0b420e1cf070c0e236c7ad413581f200cc326804f01d2065c30481350cfe19347a585330e4e0c6c188809d1e1d04d6074864d0066119407c804f1dd2200c29c8ee281f300cc326804f002a03a479b8f4108ca03e477d86071e7e1d0411f86571cd619c433985731e821e7c21586430e361c1418881c30b9503e632684aa812707247a986051e09016677e86071e91013e049804f00b203e409a81cf04ee01d416782d30c06181451d8f0485a701d41678f010c0e28ec7a942cf8aa63bda13bc277036a067c4c082bb12ce180c49b427780ea3c4c784860314763c5209ac0150126016407c8ee71e763c3414081b50c060d7c79f4059809e0054019805904ee299c03a8005026a223c3038a3b12cd04d6533813484ef3bec303832a826b439c733404f802a00cc13b804f02690a0677d86051e75013e00a809304ee03e414082cf05a606d40cf89810576013c1c442d385de069a167c2ef03c10a0677381cf9dc23bb430186051de2260476f40f981d23d1406786031e9203a40498f0f002a3cdc7748033039e03e41674277806609dc02c82810716236c16882e905d6181c0fc42d19dee181c7924281806609dc00a82811e360ba40d34281983e069a13bc059006600540748f371dfa119430390f71e91016602c867f00b200cc07484650c9a13fc2d78f1d0a422d2202cc03301d23ba41c58ee300b23b7c00a8ee70c0e3bc4019846508e60f8459183cf0f3d024e0558092819f3bf43028f44812700cc00a8093019e04d609a81c98c0e180c7804135826a181479d8f53051e138209acf051df60a3c17540cf8066005404980cf0c0e3bec53380411cc6027418889d305d5033e326803301d2005430482d1019e04d45338e7303860b4c13b83110642072209ac033002a03a4326860911b6033e0208f3f047e39ac0e1831113a6069a049c0ab002a03a404981350502033c027c603009d033e17790df055a09e413f85bb019e069c51d81f9a172377a0d3d0b91ba905de39f9102826b024c33f80e90501024e07480151dce00cc02c8eed0c063bc41558ee71de2141448f847280b303a4774803307163b8c01980e91dd2005477381970c9a182416e84650a3a1e7c2158176809f0bbc27040158066013c301860700b20054780846510060dd200ac135009e180c02c80150962024a09ac04f017200cc3038059002a04d41c18374826b06d417e83a90269005602780150066180c3038ef31dbe0cfc776404f80b200cc02781a705b63c14302838b1ea5069e056803300b20b8c02781f9080600cc074801500b20b8c02781f90c120ea47938f2108ca014c18e87411cce352c14680070212069c01d80fb083a13ec2aa880b01e63c8a0fcc0ad0705013e02c82e301d200cc1a983a9009e0d34792404f836a07e420f804e86a70ea402c82e301d202e40da819706f20d4c17e8f250f9212847338f2316c60f8423b435385fa352a171c0331de201641a984b105c60b9e3b0850d10a90b8e401846706f501660748447002a03a477480590c0618147a48efd05ce0ab41718a6113d5016607480151e9600cc02c8607095a3bf202ccf4509623d2411f885b00b227aa201c60506e90cae4d8823f10990c761f7861085b70ea4792404f863a3c5200ac0e90066013c00a85af088e02b41d4804105b63bdc302858e85b712c416d8603012706d40cb82ef033e067411484e1012622fa16dc1b509620bbc0cf832b01660b6c4d8435b81660d6a00ac04f01d2005430386030806111c1ba867f07523c8200ac04f01d200cc2018447002a0ea402080b91dee3c9430285591e42399c0e1831113a6033a00ac1b5002a02e4195c3a9019d06fe00481bf07de0cac012861112e21ba2250c0b90942437a223c3a91e39100e2a4804e87070f9c53784cb12e2131427d8a9309c21814175d0b91b990a0614b89ea809f03a40198ee90806013c77886070c063b7c776846505021842027cee1008212c402782eb1dbe)) (q (ReplayFast.packedGroup 6 0x10b60f38aa8847f079c8be8f9483cf10b40f38e7f092e08fc7b1833f063e3e9a24bd17d1f21079e21683d10986125c2758a6708ca200c0f344eb94ce236c74344978986125c8838736898739ec28384c315363e0a261d1c51dc5125e8be8e7c8887125c111442d905e45f402c441787d218fa1e3c3e9078d0f461e8891307a223ec7ca8eed23120ba46f8436b8a36132211fc23f06d50f4647d812f00b10dae3038fa48657110c86741c78096071c214430f89d613c421681c706d507a638e863682d7011c0f4413588de43da05cc46f18e502d605a81351ee63e4c05c8f9102d63e0c1f38b29061d05ae7c8830f1ec23e4c0928b291abe0f8446e877b02d63e5c73e82c508e902e67b080b921720a5c6f4430f8c063e6209ac13506560c3c00281430e850c3e1878f771eba04945948d5b07c23b840b5804d028639e2195c32b026a0f4442c8b2907ab180c7b643d18c060ede51d8f6c865704d41958603000a050c190841686570edc14b832b163637b2195c32b16520f8409286631aba05ac73d8ee3009a050a1dbc29706560e0628283df08b226e2195c6031bea012c85e81431d0d08be27b90f28287141c3334135826a3dd40a18f711eee200c22c82431dc1050e0568ee10aee090c22c84e709860f7a09ac1351f3a0e547744135826a3d8c0a188591ebe02e411783da85a3137c1cc41438a720edc6ac4135870204d477380b90942050c401822f822a116421583d0828743f46f34135870204d41db8ee6826b0e0477384a102de345c092832a816b16d409a81431ee63e5401980b51f2605d46af822f231237a2117c46f0d0239f40b583e10c7d050e1178ee9045e3b841178eed045e16d409a814322fa01d477141438286012c85e825f1cc1050e02390bd02860b44237825f1b690b4677582d10d0236d2117c5b5026a0e047bb8f7b045e3dc43b08561100628e427d8e7908de0ab43c58de4845f01344fe825f1cf104d62da822f07aa04d47b98533231637a2299c0b7052d04d611785b507aa0e547bd81352316379209acf77026a11bc4018f7087ab28f47ba422f845e00ca1b3c4e721e508be77385331dc104d67bb822f14fe356c1688f7908860d9c09a83d4866b012c0e38335084914e61f7853907b916d62da8f6088d711ac7b245b592d245f2235c8031ebd0236046917e82670c44124409b8082026c235822d026614422d9d0b91c75169e113819d0d5226fa2d2ca971c19168609780328b370aec530883d1c85165e113887c8b23016479d4569857615a22c7ce270f9e3aca100cbaf0401162e11e8efe8b1304bc77b41e5836a07922bfc2a91c2900864da80211d1915d62ac80028ae70c6c73a4355815a0d522b4c84703fe29aa2acc0410065154e2a98a37209a459c82a4553a09e459c82b454d9136000a29cc4fb10850e562bb804d072914ce05c917c8a4302cc8be44c389f6130a28ec42b140d14666fa800d1c4d13fe27f800d0016356a27fcf71001235ca270cde3001a37e226ec4dd1a2e003468e44dd8012002c6f344d989d226620bfc2bd02fd13060158014895b0c6c86b44ab83262b240ca44a181720a5a193c71d064d12262fd819086ab0aa458284e901b21d2a031c1d700c504d626e835480e3122c03840b182f204d204ec0b10139018e022806288070004201447f81521b8219bc5a5066d02f605580bc805f00bc4d542498152092223bc0a7121511ce05588f8888f05e418f40278016009a1f8c0ab11ed0d8e04c83ae804b06ec1f88b11004a29fa141c2bd04d609bc1da8245033e0a1414183630b6606dc467441f8a1a1ae220bcf7f01623a1a201c1b5068d0b6e16d900087ff0aec0bf43cf8152013a1e6c00900050f2e2fe9016803b01240ab87e30b4200721e4c049027e22b21d5c7e11d39087e0d6821e82fb00040be439d8a0a141c759417d82fa0a521bfcd87040a362a1a9c4fb07c20d4a18fc103009e02a418f4121844e04821bdc1b506fd0dce08480d086cb29340f6823086a714ac5a98910863f040c8b6804e8607180c70b42e38c063aba16fc5ff1d650b4e1b2841a8593106c20e84b90916118c2c6883107ba13f48a840bd817a23e4181877a84ef06d45b1412184ee067204ec09d0242001a0f8c7130b3a1cf20b5c3cb21cd04d60cb81b307e9040e09d810305a604d4773857b105e0dec73f413582060b4c7ba83811dcd040e16983ab026a040c3d688af0af601cc22c842b06e6111445881f1059240fc81e816b20750b261648865217107c62bd88af0f9e11143d6837308560b7c0f88ea909b236120f8cbd903e10b7e17182dc83e300e469b41038756040c1d582d303e20d4c78d41f18756012c169800d05ba0bac6a782e31e6e06d400181f10e1504d61d582d3026a1eb4457857b05be0dcc1e6857b0f5a22bc1b982df08562f641648d7720260b743e783ff1d3219ec2ff81ad0f92406209ac3ab00960b4c1e48575063e262c5cd842918c2214c23d83cf1e120e7409a43cf88b210ac1648f0f0bfe014c78a43c985a63c3417b83ab82760b4c1d583c91baa22bc2228e1d105e00e46df43c985a60f2445788b1088a1e9c1be903c87931e9c1e443cd888a3fda1e4c1cf1e350eae3f2917c86e702dc1e442d386e622bc22282d3075601cc16f87cf0e723dc47c489cf1cf50eae1698373115e11141c087391bce) (ReplayFast.packedGroup 6 0x1bec3f090ef1d0d0e06129842b1f3601047cd8fa700f20e0420d439780f20edc21b83f107e60bdc1cb43f3832e072405a8f9313023e621f8c1971f4e3ed47d68fb308ea04b44c082ad058a359c7c084831d110ede2ff83b707e20f5405581c9072d0fc67c88a3b1f310f5685c8078876f3e9c51d8fb4872f01e47ba8fa306361ef43ce8e7f0f9e2a8a1c0caa304be1f3c744435d952e03e2037d0c5135601bc12e8850868f02ac14c8c25035a18f219cc19f0f3a0ab424b433780da0c662d3807880bf053449c805f07e50bb627b877b1356094c1548627066e1aca031c063032100861338020825305441fa40af815e04a2027c04f0981093e02188ac84570a0427041cf83b612020e3c16f039d01be154806e838b05447b141b9838e0a020dbc179050105460a88280803b02a400e41a580020d1a0a7c0410e3a1e7420d862f0e060c6421a8463123101e603c812f1b95051e09780f8811b002c209407b825e013a03cc07b050201e40468f63063e3d8c0a783f11ee904e61138138811b0a040468147036e079a0a3c281011a10dc7b68f6107023d7c01e800302621d1c73b408d80f2023421b84670af20f7c282846703ce3e3440185fd1f55023603c808d020606e40468103086e0ce2051c1470146126a046c281011a06920dcc3f11ee5023621b824e80f301ec140807903720714140808d1ebe3dac2698437045507160e2808d03ce10dc2fe8467051e11e47c641c580f2040c0468f971f06134c21b8b231f31023603c807b050202340dcc31f1ec506de14783d4811b0a040468437076d0236140808d05d206960b481e6811b0ba403c8227007a040c6258c4f0772079c2fe8f93000607f40ce8313062e06ec0db81b9072d01e603d8281034a0714046828100f23d7c7b78f6b09a61ce45f48f6080f3069403d8079034a023401e85970e723e3a046c1a500f60a0404681c59ec6053e4e08fa6811b069403d8281029e01e47b780fd1ec101e601e85971f36089c4df8467083a225c03c81ff154610ac046414f888a26e40a784590aaa1bf425c41a583ce180c0f38281034a10340b441a5838a01ec176835d03ce3e147c884670bfa200c0d2435d83ce17f42ce41c5839e01ec0e282ed9f4a3e6407e8fb4838b079c140807b038a17f414780b4838b0ba47c841a5851e3e7203dc3a900f505a62fe80b480f7079c140860308d601ec17681690206069419c8f72834b06940f98f8d0c663eba0d2cf710c663de20b4cf5f1eda3d9c0d28f6102d207143b242ed88d600f41768227049e3dfc7c08a6103fa0b14285882f1cf10bb603d846b1ede3d747af8f6d1ece0c6c31982a11ec2148473b407b80f617f41768103085202d419cc1f31f310bb67af8f6502d3200c3b0845908ce13ec0b88f6080f717f403d80b502d2093e01e822703e621f47da416990b23d84070c49107b501ee23585fd08ce00f425887cb083210742d4858712e22164249852f044e06744df9105034201ec176824f06720d740b480e108be29044e08c4888d717f413380b508ce1284235459d851e2ca47c183e71f25149e2f185268b0302844dd41a9835236ea2bec6071a5515c618887e88a072c8c6ef44f1953a38d2275c5c30af9125e188827488f3200c7d5418b846210cc2aa818a886f180c0f342818502125a214c0ad0a050eb6303903685030eb40978280875b0eb440784ea81bb011c06e8427085211e421b44eb89d6073c006804702623c6c0a18e6689d713c42b88baf101e13ac54e8e2a89d713ac2b8807522d915c61408baf1baa1ce4275c60509d62ebc6e8880f1c46386c2328dd11c3a1a044178dba8a733a8c3318e9a8a6715843df901e89e324ec88d44eb87522a745d784eb09e2203c71544f189d62ebc407882f04be36f2275c1cf0501112618d87e8879f181c72d43c39a5209c4696436f87523c9a140c1970066005402c860501260a041478dda86b703cc27483c2861f09fc01342b59c1a01d470441e3a0aa42a44f08dac813f0dbc1ad809f135104a60ab8128838f42e40568150830b15640fd41678b5646020a8c1e302a21f9485c41518c0a078c85c81e70c0e11240a889b1109a0ad40b34151830a18040e3815113620c3c426886504aa1434309883a861f21c4432863110fd05460028151061e21344d883d307c20952190c25f0ecd078e0f190b9079e06120f1d0b90c0e078c03a800502860c840ae44c3840618ea23dd08f21262b1482143358a0a2c8c135869b0d89071e00884ef09ea0cd42b881c68893065c2244185a17202ac0c2444981520a020c2c18521722a5c7a08f0d0c0e213418d82a113610dde1bb9000830b18140c241c9808211320c2c1c9030a42e403a80a90ab2130a0e4c185217202a42604185a17202ac24b90b900ea0724054832d030a3c22107c7e91ff506163028075030a0cf4267844b08f61604224859d041e190c3008c5c830b3c7c10181fb03ee000410d8184898b04bc79344c3806601642268f20898301647aa44978c0a079a0c2c26f055a29a40c241059b260414836428180b20a02043c459010d0dae059836a885b143445543d181662c6a0f3c1e7015a079c1e88075100d0f461e881e701523b8a0afc3e702bd08fe00583e902bf057c1ee41e783ce45f4260415f89f6057c26241e787a2079c7c48fa1085a3a1411f80410e6d)))) (q (q (q (ReplayFast.packedGroup 6 0x8243f4826901623832082c06f00aa017405e8009045e02c41be80470262050c0a640b19636111412780c321e5002608280b10692074c004817d02de367a082c20306fa0ecc1b4804b21ce041427b877b04a6129421584090986153c38d86b304fe082412f8d38817b074402a405d80ba2b5c02a405d80ba01540378183017a36720c1c25f027205dc02590e7070634ea0bbc3831a4904e601e82a080bb017402a806f15ae04e20a6cdb91b9209c46e3413984060ecc09c8d771b4617fc18d90d71b4104e6101837d076604143bd85ff07c20a2c37d8b290096439c6a0410584be041402590e71a6234fc1388d42820b0f0c68d405d80aa017403740bd8386071c846405d95ae01740558b1b050901761f2805d07f60534540842b09da080c0558639027219c40d685ff061218a202ec0ab1636080c1d9837d025e345202ac05500ba01bc05e817704a610ac082901520ca0b2c84841058306100c17781050ade08d48044183a0da08d484e417780de017402a80bd02ee420c80a8359212105de075840305de04142b78e11075615ac80441059ca6270c85c40eba13a40741389098817b02f407584f70ef6094c1f0842b0406130c38d810521160db483140eb84060df4075840321be08243f4826907e903ae845901304e2421a05ec0eb04a610ac3bd83e109ee080c261871b017a04160da82090c3609fc36d86b2817b0df405e81050df6218a075c20306fa03ac86f8209080609fc3f4831104d205dc19090b882ef0d946e740eb817a41d48388271200d02f61be80410fd2024485c825f10f50246726831b1c1d0156055805d00de024402a908305de16ca02ac06f00ba0244055805520da0bbc85c8e2e80ab01bc02e8055012202ac0cb80bd05de437c15690b91ca60cdc04e8482817b0104055909d0bce119c85c8e44812302f404880ab06fa04e40da83408123080c055837d027206d40d781b1020a010407587e921d2089404841059c5a46240194091840602442f3831508b642e47248bc3222207a2048d0b91c99015602a805d00de02440df80b10406074c1d980011aee15bc6d1409180ba024427b877b04a6129420485e90a9e0e3a048c05500ba01bc0488177020a402414390768123080c1be83b306d2060c0ef8d911b2e02446ba41df80821fa42b5831b1a621f3c6a441839b0236c40488da880ab01740378055030606fe8418d9d037e41920c1c0b1027306940cf87e9055a28fc0c1405580aa02ac09c817720da098c6c94177808205dc2b585e708ce077c69287e11a75077e02083cc82ef42740df8dae8273080c1d981771b22100c2b8813882ef080c1d9804101d61fa4874821b062204e46d38da91b4a07a438e85e70ce205dc29b4139a1be0824156827f15110176144806f00ba0fec3bd824c80bb01bc0ef805d0bfe1dec1f0825308560a2414583db04b20b4c71d901502724192169c397165241e2145c20306fa0ecc68d8d2d095a34aa02ec06f00ba0a2685c80a901d10176144805d05a60a2c1e68d9285170ba42268e5283bf0f94055806f03be42e4126c14d08560a2c126837d0722130a145c14d08560a2c1cb825f1d720ede41780e8872f0b4c11a825908310a2e1be84c3051638cc38e8e368517010411a841b0fd216546f041df8156077c85c828980ba093683282e91c75077e05590b903be017416982a11c5e393c2a08e5280bb080c1be805d076608a409b8d1e83bf02ac326828500bb182c101837d076634a46968b6f1a3e07a461a81df01d61254126828b051201721c0d01d1c8a270484e43699a4634b468d8359880615ba1a4c37d03a6002469042a18242000a142c29706f234920e4c46513421e7a09ec8fb0279052e80a825f1d3904f608d813d029604f41a481c904be3ae20a5c14b21ce1f3c01d82a11e7104f609e8284869340544158ec2866f38ec717856b1b850c962d38e0c85db169c6dc414b82960b4e020803d1c5d0a1676b88d5204d08d62af90ca8297052c2d38e3a829711342d38e2e828f169c708413d8b4e3d3c3e78e5280df01e4017814706b2012c7cf90e71d06079c09e8c4480af0bdc03c402f866e00bc02b405f843608ec11a819b09b62f72017c1970c5600bc47d805e805f00bc176806e80bf017c169811b050a0b4c08d805f02950c2e18580d085a7017c08d83b7072d0a162098f0c82970fcc0a5882b0b49052e0548e991b7e3adc763831b009201043ce855503f607fc09f8231032a04ac1a48a5280bf029c1c0805f105e0fc202fc05f02361f8470c8e371c9a01044c08e5f122e180c72c405f80be0b4c3f081c9176e2eec7198e0b0e3a0c6c51d87ff0e0a0b04136814b0e0e16b41b482af050a08748a542d3853206540ff8c25035a029c59a82750622061414c8325039d017e053811b0fc238dc02f80411bc20b4c2aa8231008a04fc031834b0881104e46a8e6a87eb383454b8f0c87e7406c46a8eca876f0edc54b83f18ab20a821dbc3b7039223546de43b78392382a1cbc397152e3c5c46a8e74872f386446a8dc887031f848b68dd48543113401940b5905e378202bc05700f205bc0f3405780f20e5c1c082a100ae0bdc05a8e7f10563dd205ac057032e072405a882b1cf90a861c080790bfe0edc7d287e100f20bdc73f8f7506360a821dbc77b07c20edc5948f98876f1dec1f080790abe) (ReplayFast.packedGroup 6 0x428c09b9072804302c400d801f010601a439c802103e638e40898dd48043065c7208a6102620082034c0b10036007c041864d0df201a404a81f300dd025672090690c66423a034c00901d601a2041c0830129034e1ce84ba81070e8400488d501063acc0ae8f25053e042c4ce40958012041200fc0b10036007c04a81330012034c081880307ce116408f9069037e424a08fc2bd04aa068451c8f3b023e3b12081d08902f64212069c0d301d70af486b8b29164606840fa83bf00050256004809502ee070a04ac2bd147241244c0903e803f006c0818009012a006e00f80b10c06006c3f080eb0267235458d811780ea2132089c49d100503ae00488d5152e399a00dc6b50036034e46a80d301d6419c8468ce719ca42140208b990866431c3b0845b01121f62075c16b0265034e46a82c1055a034c0a580410006249c00584fb029a3b6408b8ed281a72354021816b0ffe00cc18880af02dd007e00f860301d6044c30185a7052a376a00fc603022602c409e801f01a6082c0ea40d397ce05940ca827f0546066c3ac80d282cb07fc20582110eb205941888323030905960f88718803f067c156819d032e007c0c1813f02ca0c44136827f032612ac5269161021644aa0b2c045049208c42aa84b90976132c27d847f068a059436c4183833a089c6eb8699100504f6004808f022706b40c98191053e102c3ac827f01a731443e6408f832e0674301808e816302c44d582a9030604f405889ab055217fc06986210d5e13bc16e40d38bfa26ac0d6835f001226ac0d681c701a6424c0b5906881a726ac0eb81dd0552076c03a80d903920c8c063811301a6077489580d0839315644a082291ea5071e1af81c3a0b640dc28a905483071ccc31086ac827b02c42ff85fd135606b486281ff137e0d7c14a8e56816317f4058411789a61fbc08b8a5080d3169c72880691cb604de5cc84d30fde045e1eb826481070b0446a8f25055a3acc041823b109104162d38104818f055c12440498092031c05f40b1816217fc09b813d022e030c1d09092822f045c03a87ff062205ac58d818282d711940208a9d07b60ef4555413d801205dc09e83a120b504f600482290ffe0c4409e84650ad21fdc79284431d6504f60b58049006504de09e813711aa21340e19093211a2c6c0629066838723544268009037e2c6c09941bf808205ec23d4137826e045e46a82c107423b6c15690af022e3d4a09bc075026e2c6c0df41378452002409b85690fee078c76a81dd08ad06fe3ff8311030700cc46a87cf02dd04f6004813d207e05ec821413d801205dc09e905920b60af419a41778012012c87383a111aa3aca0b7cebd0c5a43c20b5c7ff0622002401980af0e423a9a057c13f015d05363c589111aa5052e83e8033022e3aea099c8d500663adc3ff81570265021602480af02ae021200dc009027a40cc02080030582235479082ad1d5e21240ab878b08ee086c27d8d89033a006c1ee413d801208a409e87cf0452052c09b838882972354753413d9e3e04dc0194117854e1fba063c157044604ac19480c7039d02c605885ff020504161d08e26820703ac2d383a11bbd03ae054857b009a1eb463084870b9a290a034ce2b1c6a38cc0348b22819b169c71880c3939a0a52058c0090bfe025604a80410d86245c7118e551cae1cc471e40958b4e0e8471a406b8b4e38ca034ce2b09a6386a004c3a90011016e2298215048244dc323805b03d501760588094803f08a452a400980120c7c00f805d0012046c02187e1152e01a41d8806b202a40140e490170c06031480c406b84be399200fc05d003e0024081844706b9007e02e8043076201743f08a9700d6007a034c51f08a6085461480cd00d1007e0cb801f058101ae02e8603152e1f8446a8033039239c202ec12f00b900b6066802d00d502762d38dce80bb002402e844700f2180c04a88fb0b4e0272058c453084102760198ddb0a2a376202ec05d0012111c18c406f9c7238fc5df828280bb377c51d8dd480ab067c0ce82ad04360e12027c543081100261d48008805f045c0788476801300bc5d48008805f00bc0b58008805f01540378009009e00bc29680b1013a2d2422987e107c2030c02e831b04de435415d8ec680bb3c341e4805c818741ac3089094813b0274058c12f0ab202c42b78e0d05de404a058c0b11c85017680b81c31aed013e004805d0186147c265804f01d32a5c019404f97d22a5c02740c380ba00bc004809d9692147c229852d09da168c34384092172030c127405d80aa01bc02e812f00661564027856f17e6179a02ec00900de00bc28f84cb16920f84097860300b90156004816b00aa01bc17b812f013a37541778f36813b03ac004851f09962d241f080550a5a01bc09780e901561bec14b810507b602740d1867f1b8904161bc8d1481d7002428f84cb16920f8402a852d015601bc30190b9025e03a602e80b11c7202f671f82771c8102c617782e920c501762818b2905de0ba48394055801205ac017c12f01d100260048179005e04f2004c0eb00de017405e800900aa45f405380a908aa02c41c084030302052a075c06f00ba02f40048055045e041407584030cfe05bc1e68daa820b0e041778176801302f402e805500de0024082837d029a38e48459013163620f415d885a829b0df4101840321be)) (q (ReplayFast.packedGroup 6 0x3c7a07ac0c301ba157c0ed80410012006c2d387fd085603ac076cfff0932414a075c0b11ff638243ce8311065a09243ee815908150376004801b068e400c00d80090b4e38a446a8f270f9e3ad2061c009003640e406e80c318510376004801b207240d40cb90310b4e386c0618193032a07fc61a842b00660344063820b07922142063ca4d01a204fc054804303b614042058159224e043427c85990255030e13f8299087502c618d869c813f17f47904027952e3d0200dc01b0276006c01380f50532156433b82ad048e0c440584055815a13a44ed4027832e006c02a85fd0c06030c0638027013e0154063801b0bfa180c01380ad0d8608fc06e80eb07ce1d8408a880304aa13ec215843308b228b426484df073e03b41d58687042a191a076c1471a360bb43438be706a22442075d0b91c1d037685c8e16813f17f43019007201a403c1828e97013e1f84705409fa00e0c1474b83e70012027c6ba828d035a2d8a04fc22714fd009e02a80c7032e006c2fe86030186193400482db1ff23ffc7fa86c31c1204946b98be7004e0ed41ee82c507c2027c74a402789f614340138e94818f006c01580c6819b1b0c46a858e818f006c30180ad00660e8436181f8818702b427487e705521abc4cc84071725027e289809e811f10cc08a406380be018c46a80c315ba3ff2031c5a700c6010456a8e230f9e3aba031c0cd0f9e3a9a02ac06300a901c646a8071044234f2031c39b0035017e2ac89171e41015600d802b0ab2169c48b8dda8037046c00d401f8e4e40b200dc01b00aa002400f8ff700be245c80b86032032018c025807308fa439c74c850d0f0605846bb4063803e006c192405f807622940034055803e006c8028009003e006c7fb8221202e015480988030d861164706805f1aee0096005802480bf2f9c02f90c080ab007c00d82210795007e08d801e8093085406e401f80aa023c024801b032e0104361891700c603ac00f80c70a6630a4120829f035a017c0cf8603055a14e44248f0f0cc63c5200fc01f1e2503ae7078e130cc60c0a031c1db00c617f4789813f1852085444082a303360c8c0ac824880c7373c10a893900c50366233800308320ef44b84055811e012400d805501b1037604c89ba80ab006c02480550ab640742b083aa80ab012400d81db0082245c2ad8f1101ba408486289ab0416102c0d6832302b21d7402a40dd8ab6010448b80dd0c06408c398902481bb408409b902881b3036402080dd08ce38440378e0e81bb200c528901c81b3010436189170bfa384a063c6030021030e061900a811f023c1558048811f012400d808f0b4e383c7058561026236e205fc2a901b20372047c049003600242d385ff1c2e141459480ed0a021fbc2bf4049811e0124055829905ca0c4413c82ad008202c60fd81ff03dd0126047801b0012065c05880c700923fe405f8ffd0c0640040088fff08ea04b415682c51ae63a5423b81571e1102fe004817508ca1a046b98e9502122a6c27d80bf1e11012602080090bfa3ff42328a9b0d02107427d87711d2a3c242aa8048818f006c0048ffb0082245c7fe8603040a4002047c0b10036002404740b18012006c08d8088812b0024044408f82363fd402590e702863a52044c5a71c1102162d38e2a810700f46d9407191aa34d2010c673004101be1f3871f0ec2000403840698f960d4c4b840278bf224440ad82e0803f30a410a8241027e26ec14f8881013207aa00dc01b0162007c01380690b4e235413f862b074209b4135831106260c5c15682af00de200c1f389cd033a0a5430d8619043608743b6848f08da20842188bd3186e21245fd406f9da2392c0638f4880d318ac0c98195035a07fc4df88d5033e067414a82ad055e0af410d808910060f9c3b085b10c361864298848f08da205440c87ed0ff6455c238850f012a1b9a013c009004e23542d3827f00120e84135826d1d6605747138f25055a0c440424027832606540d681ff137e01a2008c9ab05521ccc00886ad09de28cc07b401f803602c400f8c2904fe0a7c46a85a7139a1ad4315819f033a0a5430182ad055e086c037880307ce1d842d8861b0c3213ec36d85310ce2123c23686d9102a20643ac87fb22ae084c28782fd0dcd007e00d8009139a007a010c6370c2e1c6c36d86ac8037006c05889ab035a43140ff82a90d2a00844df8083033e23540ce8295055a0abc15e821b12ce022440183e70ec2186c01384fb0db61abc26587d9011e36844888ec8811f13f437388230fda188c25c40899c963b444248f48810743140ff89ab035a26fc041819f11aa067414a82ad0c06086c79d8ec5109238f2041c6b5218a07fc4d581ad137e0aa434a819f11aa067414a82ad055e180c10d806f10060f9c3b0861b09fa1b6c37386af1046132c3f684b90c461f62037ce471e8a21247664021935606b486281ff001226fc010806986be389c0cf88d5033a0ab4759821b10923c92010c9ab035a002400fc19f11aa067414a808f055a180c10d8f2110923aba00dc01b003e020c0108133004201b4058801b003e020c3268069074241a48448ceb211e33b4020843310061d8486387d908b62354044406981d601a440183e70ec213f4037804100e242ac04ad0f109a6103c3ec407184ca12cc863406f99a6335c83f84d321e201c43ec4069a136) (ReplayFast.packedGroup 6 0x33622380a9065a083c12b84a71ff9030e17b80b10736002406140c785ee0e6c0048ff68163004c17b80b081873fd42239003191a322c7fb806380821ff42af84b90f1a163427e8063059102c60048f70815f0cec13e80ff0f16056c198409f84321b7c1a5827a813b06940d68a6d0cf502560cf81ad034219ec10d83e110cd0156044840b054a0152046cf0d00ea3c22012c0251e9102260ec8afc80b708542b6805a810b0f6c10f819c80fb01043eb40719e6e3cfc1828e6a80cf3b042fe8ec480c7157c020833f0ffa179c24584630f1a1de428287a5029e10e202ec71d0d49016e02e805a80bf37142868e5680ab066c20581d48093428430190a6804b392c3e78ed0803717f482d401380260fe400d401f8262018a00dc025002602b400d90b90129006e004801b004a017c00f8be7002623542d380552316399c0568049000d0156004801b11aa004c7148dbb1c360c6c0318dd121ae0332012c0250026015405690b90139015601580128093018c0cb8049055a0b840cf815b035a17e425e852a8093244423b84fb00fa0f741f089a8804b00940248013015a42e402f88d500aa169c0338dbc804b006c009801f015a42e402f90e7105e018c24481ad0049018e873836b0a36048c1b58b8d0a3612fc22e405f802602b458d801b0092017c098805591aa169c6d94025833e169c15e8dde803f002400f8089004a006c8018e951ae601547fa833f1ffa180c80082550bfa1a9a012c19700260224012801f003601244cf872b00c609046148215053e06b40cb829500e235f42fe80c680e3002c1f48a5f0789018e0098089009201540cb8025003e02b400d80631afe36046bd8d75064e01040ff808d1a91018e035801280bf02b42bb805e80ab004c0568b1b00a900961aa84d8803f00240cb8013010a136400f88d501123aac6998eb10bde05d41718eb2803f022404280550086235400f8e6d1a5e0bac0128032803f004c00d8197010a007c056805f0aee022403580630c0601c2044c7e100a9021600480850036022446a8eb50636435c16f4089810a0154009801b00120f443e7832d00121564253809e810b004c02a80ad0fc217fc11f806280d702b411f406391aa006c6a184ad1a81015603580090112002403580550b4e374202ac00900d6006c2d38e290636015486b8e2680ab002400d8013004e01ac2d38e250026006c0048e29063602b446a8dbb06d615542bb879d1c42180c0314027804e13a486289ab01e61f9c02a856306ae16f42cf8bf70182160a035c12f002602b42d3823f1a29019e020801b002602b402f8555218e0104009801b015a017c2bb85550b4e023420e81ff042a096413081fa804f03cc08c80548027046c013801300ce01ac4528b1a80d7009c1928067804e004c0338b1b11aa2132033c0270036019c2cd8dbf13823b2a013c027002601ac0048095163602a4784406b804e004c033801b001201ac58d88d502a901ae0358eb50f6a38a2035c9c1107a0aec6dd4067814e45f400940278e72004a00fc3a507460a8c108818c8027007c00980270036007c862804903fe0aa4033804103f60c4404285ca80cf01ac013c01b003e431410a804903fe0aa400489bf004e019c02081fb062202141968455086608d478b40858152293402f824909ea13aa033c0091fea0aac70540278036431410a81ff055200240338041010a009c0fd831106ca156c7a74085808243140ff82a9004e3c9c0fd831106c9019e00d804911aa218c0198a4d03da017a013c0411125007e1a38027003e021402080670092006c0579015042a22940468f0c815f431c78685550152017a013c085004e028e0208a5c811b017c28e87dc810b019c035c0e90109019e00f80270782009c024801b00ce01ac8068043107a235401982ad1d7a02bc197884880cf007c03a84d30092006c033402780360234835801b0d86009c721408d803e02c4046801b014640ac3908edd105e3d62051c04100ea006c26986c3014642e470c40a3985209fc10a801b11aa12e458f826b04da206c2aa82ad062208c47ad8d570bea028c2b9408d803e02c4020801b011a40ac8568a5110361b0c46a8f5908b236c472e83631db90236020801b011a07ec0ff819504fe09b42ad9026811b006c188808d204e062c78b408d86221b0c269801b11aa12e40468555046211446ab85731bc20b5413240b18036420400d901100ea006c2d388d521e200cc71b8ebf0aaa04fc022918e80cf12e4019855500bf04fc02284410461012615182110329007e06180410012006c0cb80dd00be02c410a8c29048244dc13f829900ce3fdc18d887d003e3c6c56f903f0092031e56381ea80cf44dc02081971412169c3fe8e090856010c15b8b6b00cd02c600480b1208240f407a811b1fed02c6004801b0b4e01040cb855f0ffa179c22c80b101560a640c98195035a07fc0fd819d0622086c13a83650602374486084aa816310ac07680b101d63fec14f879d03260c2c196405f81ba002402f80c7207a30a414c8ff706361c848828ea90fc23872063c0092082169c70e80f51fee0a640ca80c71e3503d600485a71c3a010c18d88d50f3a22647548f1b0aaa464202fc0dd0186010400480f5042a1ff4215825b0fba017a07ac0c301ba157c00480f501560a6461281ad17d2132c5268f230672))) (q (q (ReplayFast.packedGroup 6 0x4401786030bfa111c0128071214e00744e090b91c9501c61f3893b0a510096223802500df0f9c0f24025a14e41cc07e84150049019e00683d480ab00440098085001a013600e82bd0006228c86b40298022004c03c8f8508c205ca008c0290c0618140088fcf0a0a17f47e48c6318ca00bc34a804d07da0fac59184bb02ce0f7a026c0290c0618140088b291f9d004601485fd0c0a193403a8011009a14144bf834f16462ebc26884cd097615542ae805507ce11a41ec842b08b2122c31184230fda319c635877280ab3f4c58d8dfe809b180c2fe86051fce1584033401180520044026802f00ea180c2fe860500aa3f9c037800d017e3db2037c2010f01015603a866300aa17f4302864d175e033c0398dfe80ab17f4302800d017e3d92026c6030bfa181402640118052180c2fe8605002201367f986631fd1004601486030bfa18140088fd50cc63f4a008c07b005201342aa802f0bfa181400882a9218a26ac02a8eff00de3bf202ac25d06160e9a008c02f0c0617f43028010809b01044fd80298c0a3f1c2fe8fd70c06013402390e700521d82026c04d0c0a2a747e8404d8c0a3f447e3802f0002003400581c51ada431402a82151fb202dc2198099008608ec0438418805f180c2fe8605005e01347e38fd700e23f4444f87611bfa1f8401440718c0a00bc0268fc70c0a17f47eb83e70c063f7c12a81311d19013601780710c0a180c7e780bd1f8a3bdc0268143013902f61478df9152e3bda038c5fd0c0a01c47f283e70c0618145948ff080e3180c2fe860509a601c45918fe680e3180c30283e70df6198c033ce930fc204c4703889f1fa900be03385fd002600bc7c5904b088e025482f402f80ce00bc2fe80131f0e180c826866b003900be0338013156a019c3018447005e01b604a9060805f111c30285fd0c06019c036801315ce04b43358b290ee20f8404a8eb5005e3632036c0131f0a40ec034c447012a4112033c5fd0026019c03490871f46111c04a909680d3019c034402fa1ce042401780f10a4a0472034c0130c0617f4302806900da0f9c0388b291f6101c603680750026111c0da90b106be1f248158edd21be098c15684831b6101b60098fa9088e4292034c06921460d3c8388f47009a439c0a18ece80d30f9c5948013012a3ec2033c06700d2134c537807500260f52034c5fd00ce180c034807100d90256201856f003901c605480a700e101b61f3801300da41a413b8f9080db004c58d80bd00f101a6009834d00f23e9417390b880cf004c30185fd01aa3e74844806900ce366c0d987c910b60342033c5fd0c064224326806d20c6019c85c8095057a2072036c4d509ae17f40098f9d088e422c301908919ba337c066813121063b0438e82c50a1a09540cf86c707be0eec1f181b1035e1d142db863b040e117a034c0d50bfa004c7ce86032112003432680d700d2418c02381311d821434242406980263e7403680679c7201a4233805300cd035e0098f9d0a7e366a06ac6030bfa01d400983d5088e1cc485389b720e6011c87387bf1da1033612b8e390193270400e40c79c0e09546db40bb825e373205bcfd11fb23f1c3198dfc81632b546fd40a1815a0e6416884e301420832057c427180a1092050c1270a2d019601a8031022202ec1c38064813f02b456a409da1ce3a2a046c1b3034a206a042c07507a901b662d8aef08560f8424f4057949a03540a28330803b018c02b801d013e0214036800d07722ebc15a917c80db0214025806d077245c404681e0810b031c2a485af070621748028d75034a027404c80951d2e06641d784590109027e031801d00ae02c404f80a1015e2172050c0b70aee131c26484cb09f6316c05083de813f02c4031801d00ae462c1c1885d080606940d68f0f1a921d3433d855107c20ff4093809e8163018c00e80570162031e0b6885c8163018c00e84b10b5e228485c40af807a373a050c42b0311027e1ee86a315dd0076009819703ce05a402b80131dc2004c02b8063013e0104001807923163dd409f81e7077213fc3a383c9013239e406d801c813f004c02b80631dc201e40218f7d027e02a40588f7521e21efc2aa918f1cf1015e0e880630026015c22380cd01560344050885d0076156401e8403034a06b400680af013e10ac62d83c50996134c1f08a4d0cf60a7471940af8156347c6c880af1b2e0a7452685ff09962c8c6cc40af89a61fbc3df8b2309f634d46cc82d7015d028605580d10026217401d8559007a06940d6800d0192031c04f842b18b60f1426583e1149a19ec13f84a91c5d027e063813f01561f7403280a1013d03260648d8e81a306cc1f4830f039502f617783e70179031e0638293021e0342066c0630b5e015e00980568163462c03c4063802602c403c8063001204e470440638162018c00480cd01ae387402381430351035e1ca8dd0819b004c09c807880c702c4004801300f2018c09c8e1a80c7004c03c813900c5031e148813f01ae066c10b858080c7031c70e801300f2111c7148bb1176a018a063c0c7002601e42238e29067e388c2fe8e1f036a437c17c8186818f004c03c84471c52137419f8e23018e20bc60d84770bfa0ab486f8e1e818f004c03c84471c520cfc7118dbb0bfa387c57386030a3102c685c80b105ee030c0638009019a1dc41c1809d1ae5) (ReplayFast.packedGroup 6 0x56097801509d20aa44d585fd0c061abc18680cc80d701ac6be40e9806e392a073c07b1c11038e0048e7a80b300dc03d404d9b2a347c6c888911b25010e02c80431e010016002804c8113001404440dd800a057a02bc00500ad019e002806681b700141ea40d7800a2c6204dc0050135035600281a681a300143c340cf800a151a066c0050a95031e0028b1a8187001415c40bf887a1a2c1258c60817b1d0438240b3825e3bea056c1dd0157122487340a9806e02ea014c0550051029e4e7801c81330054059408b802603e203bc0630f2501d6002917c807304bc7834007800a001a01bc0052171008e0978f04800b00140118076800b030c04580050c0e02ac01c803700ea223401c8099014e01d420f80a91e4502ae05380390a0e00dc03a904d0cf2362a002c0390962054404c8075014e0014055408b807212c40a8809900ea029c002808b015727dc302860704fe02f40a1905b14ce40da045c039014e1bec05583ef011502ae01c80a70d02141c25d85ab096e161437d8535091a1a5403a8b7916fa4542045c037007201d44464077807201d4061888a806f00e40568601007201d444580238012026405382bb0342067c0d6821b014e00e42838099057601d400283dd0d02039c07283e108b2052403b81010046022c01b8d1c8133029c01c825f017e00e403a84b101563fe400e8601013102fe05380390a0e01d405580c31916323405f8f710962007404c80050d0212dc37d84bb07c203bc1f583ed0b0a16ac41c85dd02021814303825101ca038c0a18bff20020b0c0a940c3815a00e205fc01d015600e4258817902a20264056c25f014d00e60568038817b1adc05340b78ec2200c27d845908ca05c42d04039816e222400480130fca02a40538f1b00723b9a05bc60110ca001405b91710c0e029c12a8f3e816f0f841f780b707a605440029171238627dc6a740b7816e180443240b790fe181c05387610a1a26ba053c0a7016e001488d812f017a181c4b38a3b1cd502f600489dc816f045c0aa40b380861642058cbeb0ce618dc2c9872c813b04bc6a3405b80b600b204ccfb900ea3eda049c7e10175023e47d85a0811b04bc781402b805600ca044c03d0a8900fe01f80d88097012c00f8a5b0501012e14087c3011a018c03d86050096349c6968d1b0112344c216857c8113023403186950c02012c6918d2d0c0a349c30380b31a561d0436e82450d7e0ab427d80ff01f602141b08523080a34743498b1280970a04016828101821804025808d00c601ec1ed82810c0e18140d18bf3048206b4044408d850200b414087c30c0a0a04060821513b2023444d80931c4502360468093011e34844f08e2a8127347470d831d1c3d023e52b86010d25023671e8d271c46134c1e3408996c6397c0518e34810f1a4c0258d1c810b00b4140407b80da02ec039c11b050101b6133801c80970fa41f78e1e803f007c0258e3f04be37744178dc6805b30a41208b4908a60854016851e8097012c70a811b00e5012e00f804b00c63974051806d1c65012e140804a80e70a047028009003d01b647d801e80970024702401f803e012c3038e04809738940098079001a015472e801d122a28246ee808d1b8e09fc1b98d28803f396c00f8e0500aa012c72e401f803e38fc72d8e250c02198c724401f9c4a007c0368dc700f20a047028039003901b600f8dc71c4a004c702806d1c920f9c12a83ce80db004c3008e04803f389400f80131c0a0d0c694889b07d21c341e28003007610441758e32803f0a0470280b300c63974712804b1cb6007c11f8d2880d3030403c4065815a17fc6ff8065075237e40368dfb100611641218dcc80cb17fc6ff83a91bf2019403c80c10c0617544014065875237e46ff800d02bd018e031860700d201cc1d4806515da388a039c0630c02018c0328069075201cc5768e4680e702b4140860b10061d840af84651136017c037c1cd051901a609d8063050238d405683a91c3608fc3008d1f1c5a073414683e704aa36f2032c60500c702b4032806300aa01a46fc82cf1bf6159c3018e0280d3015403487651bf501a602a806f00d237fa037c40d00ca200c02a86030ba901b60478e0080cb0194034c05500c617f43b280b11c05019602a8e071bfe019470283a91bf20f9c11f8b63018e0b1c68c406589ca01546fc80650456002c68c808905522322032c00300c7015401d843f008237ea02ac013088e01e2017c2cd005d013617f830680870054008402f85b2084a014c0091c5100960048eb480230044004802f0052181400880250c0628ec7ea402f804a181430180110c9a28ec174825f1c0e3a4c3e78092804b181401280111df602a401491891fa20ba46fe402991f60042012c009002300440098025005e00a40348f84805300bc01280110c06010c014804d02fe018a014c011004a180c0178043002601e401489810185010e0098f8d088e01b2017c0250022004c30185fd209a3e1c223804b209d009600886030bfa00940218447005e422c844804b895a0072017c02f002201bc021c0250022004c30185fd00f242e40098fa51f3a012c0dd80430251012e00987c910a9010e00980790132010c42a816300c90096008801300ea019c02a80110c0617f401280131f56004c0258a9d1f31012e009807900961e02012c05500ea)) (q (ReplayFast.packedGroup 6 0x79a005c3f9004e00c400381dd002600dc05d83a90026001c0078d690016105c7db403587523eda013c007006206440ff800f0026002c01382b301be024a018c601000d009e2ff8006803f0bdc0394007809200dc003806308521e8427d84af0cca00ca003c035006e0a040248007000a0ea40138607009a039c00f8e211c5200c4713404d845a11bc2a94035806e00d40038049017611bc11680050cb60f6c1f0804d05e23f2a026c23d0ce616846098fc8802b00dc0f380bb045a00144d980151f9500d60268049002601b400e822903ce00d40ce817d088e43540da8baf01210136003804d03ce004c04683a910ee3edc000882f1ded01360248007009a0ea40028fcb0406037c01b802e809b01240038005003a08a401a8009009a13cc43e84031c3d0136223905706fa38a2025c12f1e0101261d48007025e3c82003c007006e01d40978dd7007f00fc01940318e3a0c6c05e400b803a3efa003c0070016079c006885f00e21682017c1b70175002e017800b00a100be003839b006220bc03a80330c6600bc6ed4031800e0e6c00080310c6600bc03d8e128063001c024839b000a00c444d804b009e347c116804c809f226c038404b80e23652024c39b002602ec319804580ea1682017c4330969001e01783f9000a001c80e8001105e3d0a003c02f000e00140229021006e307c7084045808a00dc0028baf025e3762022c001005e0ee4037889a800f004c0028fbd1fd6001c05b8038805f00140f3800d005e06e402283e706f63fac31f80a8808b001480e8035175e3912017c0750372099c00e80050b423fac1c58fe0800f004c0028feb006e13cc05d4005808a001402585a1067a159400384cf089602842518642800b013c017800500da0cac267806108b23f3c02981311d1500be017800507ce0384023402f80ae00bc027404780921682017c02f0bfa011c22580bf006e02ba02bc04f00c2013c002806d1fce133c22c813100a63a3a027c5a100970014024c42900b10116002802f085e0a7423984e906e2015a003c005005e0e4c052853a800b0ea400280450372001c000802f185220bc13f832d04d9001e0228005000206e40768007113624ea022c0050092011406d85a1002600bc0518038808b00dc0344005803a001402f8049003a00140608f5c800b06e400280450f861814035404583721f0c02780611aea352401b80450136012a030c0c10371013e0028417006e012a002c1b9005e009c30083a91ffe06e47fc8607200200140d681cd009d00161d48ff90c0a3ff40178fff200606e48008377002e1b744058245009613ec28682ad1d2a00143c581ab21c603b43538333065a025c040840514561852002cd731d2a0014003404980c2007403380610752012403f885d04e607d4568407f875200bc097832c8093435c2fe807f0c9a00bc30180490c6a418203fc6030bfa0c6c04a80c921ae03a2033c0610752019c04a80610752019c01780350c6a04e47144067801e00d40178067209e1e9c7264067806a003c00080c9105e375a030c179037201840bc81b9025e3bd2030c02f00720c6c86a835b011900be01780c1006e16842148062800b0734002404f81de2d8a017c12f096204ec04c400583222f740c9802f0356019c03f8004801f003c027801303ce0034028403b8076001a028c93b000d013e3008051009e079c00080ad01390146007800b0c020224001404f801e00343008035175e02ea01ac7e10001006e09d8038801f003c0008131076d003e1d4800e802b0d9c27381410b41003e300802a8003005430383a9006a000400a81b9001e18040188037010e0952007c0150c0200540dc8031001e00dc00d8367175e13c200dc015037200c40078037003600d600a81b90062003c5d7401b9c960374713400f802a06e401b80011136003c0168c2904fe1adc00cc12f1e49003e00a889b037205e4000801b0a1a0afc01a83dd01ca006417a853d001e1e5c083401b802a226c01b801b1b1634ac1b382e91b31006e00a889b00360f841f7860105e2413200dc015113606e402789d900c200540dc89d903fe00dc71380df0035013e00a81b9009e204c06680f0809f005444d8037009e04ec03183a912e240da027c0151136014402790ce80a3099c202905520ba418418d812f133e1c74199870915b1013e22784e70472013c1e940358d6e0002018c1cd000e18044fb878f0c0e014401a8031019e032c1d484010a4e28b2033c233046e066a00ac0750002017c00a80670576293c223883d21020ffc54e401580020aec009801503ce20f401b80150002020c223800d025e0dba041c447175e029c72c4067802601e48c5808a80bf168421480a88057004c2c44001875200ac00989dd00be000430280751d7500ae0dc89dd006e01e402a80671d6a03246dd4001813e000402f802b018e203c041822d03fa1e842b984fb0cc900ae02f802a813f00dc02f8baf010701d46de406790ba04bc041405f8082000c03380d70c0a181c04f83e70ec218444b8803700bd027e03386050c02000404f8ecc80cf019c00989dc81af035c033801301c5035e1d480410c0a027c757406780ce06e406b80e387523a2a06bc04101c6111c2b7802480cf019c54e4061a19e139c1fb806101ad03c615485d881db18040e683a9051903ae6b482fb1f79) (q (ReplayFast.packedGroup 5 0x3b7a000c001000a004c0598013000a28ec0114005806e002c300801f010a001403a812f17e6373c1749009200e1ec4805400b8002054401b800b00ea04bc01982e9014637646f080c50c0e377a003c00f01b6001c008812f0262156400d854c80230044097801500ea15d200ac747006e01d401f8db28023000403a812f007e0352003c00f01b6005408d8007025e3c22003c0010032005c003840d0c0e0e74069812f00222a9200cc0190037073405540198c0e180400b80070032411c8268205004201f200cc0170c0e006c1f78b290031008618d84c48037001c1bf80a31b190046003840d006e1f2c03b4007800e006c0108001101e004479040218002006c0089032803700ac00d860100ea40c41d68001205a40bc339802d00420afc7538135004d00868178cab195e20f4137826b06260c5c13f89f71b0600bc4088020805f1a540d681c1031e45a40ff879b016100b637282b10c2e0bcc135402b8c023fe47fd802b0ce602e401b8e08805700040088ffc8037006c03a8ff4803701d400d8601205e40c400290330ce602e4013ce1b0f9e00ca00dc0010c02181c00d902d205e40dc81a85091d4d006e40780750065005600a8017800204bc78d4015801e180406d800f0c0e04bc78e8f250a0a1f0c33c8d4a801f003c01580da801f011406d801300820364054400d801a16840078015018e00ba00ac03d10ba1622007c08f001b10340bc812f0085002e01b802c800f0a64068400580220006005800f0272002c002800f003a0034000803700aa02d2002c037000a002c02a800f000e005472980950bfa391200ac00f0272002a007c03700f2004c005c00b00ea017a006c203003a0c6c224883d034a06640fb400b8c0a001e00386010016011c006400b802a001400b8feb001e023400d800b001a19dc13f81bd062201742ab879c801f005c0028feb0016003433b827f07520a6c0078fcc802f002c00681bd06221444054400f8952079a006c00d002a001c007800502f206e47de82031f7e037c054400d800e1804006803700c604ec0f38015000e003c0028fbf0b4208b41d48fb714d627a4075400d802a001c00786011f7e00e401b80bb002e17fc7e1400b800e003c00e8007001e00340188035001a00c4003800f000a00547de800b0b4218cc054400b800e003c00a800d006200147de8fbf0016079c1018131006e0acc06f8064802b001c007801c801b01b40028031002a00347f580051dfe15dc1c684fb006e1e8403d400d8062002c0f383a9001a080c013807b007a030a013d0fd002900360068588802b01b401883a90016009c00a8fcc804f1684020800b10ba) (ReplayFast.packedGroup 2 0x76001c0028001001621740c0800306360484004400b800e00141ba80008013001400480290fc20092004c005088e0002003c01d000b00140068000800b06e40bc800181b6004c0038005006e02ec000805b0c06036c003800500ea1684009812f0b16012a000c007000200240038005025e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32216 : (runProg 6 (evenMask 217) (s32216,get4 s32216 0) p32216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h13 h21 h35 h50 h51 h53 h57 h67 h70 h74 h85 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s32216 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z7695,(R u1 Z4 1)⟩,⟨(R u21 Z1099 21),Z5376,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1865 u99 99),(R Z6294 u13 13),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u115 (R u113 Z2605 113) 115),Z7102,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨Z346,Z4787,Z7816,Z346⟩,⟨Z1309,Z5574,Z1309,Z1309⟩,⟨(R Z2024 u99 99),Z6436,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2865,Z7314,Z2865,Z2865⟩⟩,⟨⟨Z565,Z4951,Z565,Z565⟩,⟨(R u96 Z1444 96),Z5751,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u35 Z2197 35),Z6680,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z3121,(R Z7419 u13 13),Z3121,Z3121⟩⟩,⟨⟨Z900,Z5186,Z900,Z900⟩,⟨(R u96 Z1607 96),Z5998,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2344,Z6838,Z2344,Z2344⟩,⟨Z3336,Z7521,Z3336,Z3336⟩⟩⟩,⟨⟨⟨Z160,Z3832,Z7723,Z160⟩,⟨(R u21 Z1152 21),Z5407,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1906,(R Z6324 u13 13),Z1906,Z1906⟩,⟨(R u115 Z2663 115),Z7132,(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨(R u70 Z391 70),Z4848,Z7839,(R u70 Z391 70)⟩,⟨Z1348,Z5655,Z1348,Z1348⟩,⟨(R u112 Z2061 112),Z6518,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7350,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z658,Z5032,Z658,Z658⟩,⟨Z1499,Z5815,Z1499,Z1499⟩,⟨(R Z2237 u99 99),Z6741,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3165,(R Z7449 u13 13),Z3165,Z3165⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5231,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1647 96),Z6115,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z6867,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3451,Z7548,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3883,Z7751,(R u21 (R u1 Z213 1) 21)⟩,⟨(R Z1198 u85 85),Z5521,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1955,Z6349,Z1955,Z1955⟩,⟨Z2780,Z7156,Z2780,Z2780⟩⟩,⟨⟨(R u74 Z491 74),Z4875,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1378,Z5692,Z1378,Z1378⟩,⟨(R (R Z2130 u97 97) u121 121),Z6560,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7377,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u70 Z705 70),Z5068,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u32 Z1532 32),Z5848,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2269 112),Z6777,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3222,(R Z7473 u13 13),Z3222,Z3222⟩⟩,⟨⟨Z1008,Z5287,Z1008,Z1008⟩,⟨Z1730,Z6143,Z1730,Z1730⟩,⟨(R u112 Z2430 112),Z7062,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3528,Z7585,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4756,Z7768,(R u70 Z293 70)⟩,⟨(R u96 Z1242 96),Z5545,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u35 Z1984 35),Z6408,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R u115 Z2819 115),(R Z7293 u13 13),(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨Z531,Z4907,Z531,Z531⟩,⟨Z1408,Z5724,Z1408,Z1408⟩,⟨Z2167,Z6632,Z2167,Z2167⟩,⟨Z3056,(R Z7400 u13 13),Z3056,Z3056⟩⟩,⟨⟨Z773,Z5134,Z773,Z773⟩,⟨(R u32 Z1575 32),Z5869,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2318 u13 13),Z6799,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3260,Z7493,Z3260,Z3260⟩⟩,⟨⟨Z1035,Z5332,Z1035,Z1035⟩,⟨Z1818,Z6240,Z1818,Z1818⟩,⟨(R u112 Z2473 112),(R Z7081 u13 13),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3618,Z7618,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3759,Z7707,(R u1 Z38 1)⟩,⟨(R Z1121 u6 6),Z5389,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R Z1869 u99 99),(R Z6299 u13 13),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u115 (R Z2626 u99 99) 115),Z7118,(R u115 (R Z2626 u99 99) 115),(R u115 (R Z2626 u99 99) 115)⟩⟩,⟨⟨(R Z351 u67 67),Z4802,Z7821,(R Z351 u67 67)⟩,⟨Z1322,Z5578,Z1322,Z1322⟩,⟨Z2030,Z6448,Z2030,Z2030⟩,⟨Z2870,Z7319,Z2870,Z2870⟩⟩,⟨⟨(R u74 Z593 74),Z4975,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1452 96),Z5766,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2205,Z6692,Z2205,Z2205⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7434 u13 13),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R Z908 u17 17) u50 50) u146 146),Z5194,(R (R (R Z908 u17 17) u50 50) u146 146),(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1630 32),Z6012,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2351 48),Z6844,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3392,Z7527,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z184,Z3861,Z7727,Z184⟩,⟨(R u21 Z1161 21),Z5438,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6332 u13 13),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z2680 u114 114),Z7136,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4852,Z7844,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u74 Z1353 74),Z5660,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2071 112),Z6532,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2991,Z7355,Z2991,Z2991⟩⟩,⟨⟨Z665,Z5041,Z665,Z665⟩,⟨Z1508,Z5824,Z1508,Z1508⟩,⟨(R Z2241 u99 99),Z6745,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3179,(R Z7461 u13 13),Z3179,Z3179⟩⟩,⟨⟨(R u115 Z980 115),Z5252,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R u96 Z1651 96),Z6119,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),Z6873,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3456,Z7554,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4733,Z7755,(R u65 Z231 65)⟩,⟨(R u32 Z1206 32),Z5528,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u70 Z1959 70),Z6359,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R (R Z2785 u114 114) u117 117),Z7160,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R u74 Z498 74),Z4883,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1382,Z5697,Z1382,Z1382⟩,⟨(R (R Z2135 u97 97) u121 121),Z6606,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R u115 Z3030 115),Z7381,(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z724,Z5076,Z724,Z724⟩,⟨(R u96 Z1546 96),Z5855,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2279 112),(R Z6782 u13 13),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3226,(R Z7477 u13 13),Z3226,Z3226⟩⟩,⟨⟨Z1016,Z5294,Z1016,Z1016⟩,⟨(R (R (R Z1737 u33 33) u50 50) u162 162),Z6152,(R (R (R Z1737 u33 33) u50 50) u162 162),(R (R (R Z1737 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2434 112),Z7067,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3566,Z7591,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z4761,Z7801,(R u70 (R Z298 u66 66) 70)⟩,⟨Z1255,Z5558,Z1255,Z1255⟩,⟨Z1991,Z6418,Z1991,Z1991⟩,⟨(R u115 Z2830 115),(R Z7299 u13 13),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨Z541,Z4921,Z541,Z541⟩,⟨Z1412,Z5731,Z1412,Z1412⟩,⟨(R u74 Z2172 74),Z6640,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3077,(R Z7405 u13 13),Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5146,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1579 32),(R Z5895 u13 13),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2329,Z6807,Z2329,Z2329⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7497,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1039,Z5339,Z1039,Z1039⟩,⟨(R u35 Z1822 35),Z6252,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u112 Z2477 112),Z7087,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3672,Z7622,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3763,Z7711,Z141⟩,⟨(R u70 Z1138 70),Z5395,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1875,(R Z6310 u13 13),Z1875,Z1875⟩,⟨Z2647,Z7123,Z2647,Z2647⟩⟩,⟨⟨(R Z374 u6 6),Z4816,Z7826,(R Z374 u6 6)⟩,⟨Z1335,Z5583,Z1335,Z1335⟩,⟨(R u48 Z2039 48),Z6504,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2891,Z7327,Z2891,Z2891⟩⟩,⟨⟨(R u74 Z606 74),Z5001,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1466,Z5785,Z1466,Z1466⟩,⟨Z2218,Z6712,Z2218,Z2218⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7439 u13 13),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5201,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1638 32),Z6106,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2361 48),Z6857,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,Z7539,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3875,Z7743,(R (R Z188 u66 66) u67 67)⟩,⟨Z1173,Z5455,Z1173,Z1173⟩,⟨Z1929,(R Z6336 u13 13),Z1929,Z1929⟩,⟨Z2750,Z7148,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),Z4858,Z7852,(R u65 Z446 65)⟩,⟨Z1364,Z5679,Z1364,Z1364⟩,⟨Z2083,Z6540,Z2083,Z2083⟩,⟨(R (R Z2997 u114 114) u121 121),Z7359,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z669,Z5052,Z669,Z669⟩,⟨(R Z1516 u85 85),Z5833,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2248 48),Z6768,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3184,(R Z7465 u13 13),Z3184,Z3184⟩⟩,⟨⟨Z991,Z5263,Z991,Z991⟩,⟨(R u96 Z1655 96),Z6129,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),Z6882,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3464,Z7564,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4739,Z7759,(R u70 Z276 70)⟩,⟨(R u32 Z1215 32),Z5534,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u70 Z1966 70),Z6377,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2796,Z7165,Z2796,Z2796⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4892,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1397,Z5706,Z1397,Z1397⟩,⟨Z2141,Z6616,Z2141,Z2141⟩,⟨(R u115 Z3042 115),Z7386,(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨(R Z747 u13 13),Z5087,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1556 96),Z5861,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2286 112),(R Z6787 u13 13),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3235,(R Z7483 u13 13),Z3235,Z3235⟩⟩,⟨⟨Z1021,Z5305,Z1021,Z1021⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6160,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2456 48),(R Z7072 u13 13),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3591,Z7605,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z309,Z4767,Z7805,Z309⟩,⟨Z1281,Z5563,Z1281,Z1281⟩,⟨Z2001,Z6424,Z2001,Z2001⟩,⟨Z2840,(R Z7303 u13 13),Z2840,Z2840⟩⟩,⟨⟨Z548,Z4931,Z548,Z548⟩,⟨(R u32 Z1420 32),Z5742,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2179,Z6652,Z2179,Z2179⟩,⟨Z3092,(R Z7409 u13 13),Z3092,Z3092⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5164,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1599 96),Z5958,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2335,Z6814,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7512,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u21 Z1045 21),Z5357,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1834,Z6270,Z1834,Z1834⟩,⟨(R u112 Z2481 112),Z7091,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3708,Z7630,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3828,Z7716,Z156⟩,⟨(R Z1143 u85 85),Z5401,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R (R Z1894 u33 33) u53 53) u165 165),(R Z6319 u13 13),(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R (R Z1894 u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7127,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u70 Z380 70),Z4827,Z7834,(R u70 Z380 70)⟩,⟨(R u74 Z1341 74),Z5624,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2047 48),Z6510,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2959,Z7346,Z2959,Z2959⟩⟩,⟨⟨Z651,Z5014,Z651,Z651⟩,⟨(R u21 Z1481 21),Z5801,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2228,Z6735,Z2228,Z2228⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7445 u13 13),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z941,Z5224,Z941,Z941⟩,⟨(R u96 Z1643 96),(R Z6111 u13 13),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),Z6861,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3434,Z7544,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3879,Z7747,(R Z192 u67 67)⟩,⟨Z1193,Z5480,Z1193,Z1193⟩,⟨(R Z1950 u6 6),(R Z6342 u13 13),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7152,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u65 Z452 65),Z4864,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1373,Z5686,Z1373,Z1373⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6546,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3006,Z7372,Z3006,Z3006⟩⟩,⟨⟨(R (R (R Z693 u6 6) u10 10) u13 13),Z5062,(R (R (R Z693 u6 6) u10 10) u13 13),(R (R (R Z693 u6 6) u10 10) u13 13)⟩,⟨(R u32 Z1521 32),Z5838,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),Z6773,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3207,(R Z7469 u13 13),Z3207,Z3207⟩⟩,⟨⟨Z998,Z5269,Z998,Z998⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨(R u48 Z2410 48),Z7057,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3510,Z7581,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z4744,Z7763,(R u70 Z283 70)⟩,⟨(R u32 Z1221 32),Z5539,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1977,Z6385,Z1977,Z1977⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7169,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z512,Z4899,Z512,Z512⟩,⟨Z1403,Z5715,Z1403,Z1403⟩,⟨(R Z2159 u10 10),Z6624,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3048 u121 121),Z7392,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z764,Z5113,Z764,Z764⟩,⟨(R u96 Z1560 96),Z5865,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2301,Z6793,Z2301,Z2301⟩,⟨Z3250,(R Z7487 u13 13),Z3250,Z3250⟩⟩,⟨⟨Z1029,Z5310,Z1029,Z1029⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),Z6168,(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,⟨(R u48 Z2465 48),(R Z7077 u13 13),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3614,Z7613,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u135 135),Z4777,Z7810,(R (R Z323 u3 3) u135 135)⟩,⟨(R (R Z1304 u81 81) u121 121),Z5568,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2017,Z6429,Z2017,Z2017⟩,⟨Z2852,Z7309,Z2852,Z2852⟩⟩,⟨⟨(R Z560 u67 67),Z4942,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1430 32),Z5746,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2183,Z6664,Z2183,Z2183⟩,⟨Z3105,(R Z7415 u13 13),Z3105,Z3105⟩⟩,⟨⟨Z883,Z5172,Z883,Z883⟩,⟨(R u96 Z1603 96),Z5989,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2340,Z6833,Z2340,Z2340⟩,⟨Z3330,Z7517,Z3330,Z3330⟩⟩,⟨⟨(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),Z5367,(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149)⟩,⟨Z1859,Z6284,Z1859,Z1859⟩,⟨(R u112 Z2485 112),Z7097,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3715,Z7691,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z3739,Z7696,(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨(R u21 Z1102 21),Z5378,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1866 u99 99),(R Z6296 u13 13),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u115 (R u113 Z2612 113) 115),Z7103,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩⟩,⟨⟨(R Z347 u67 67),Z4789,Z7818,(R Z347 u67 67)⟩,⟨Z1311,Z5575,Z1311,Z1311⟩,⟨(R Z2025 u99 99),Z6437,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2866,Z7315,Z2866,Z2866⟩⟩,⟨⟨(R Z588 u10 10),Z4971,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1446 96),Z5752,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u35 Z2200 35),Z6684,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z7420 u13 13),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5188,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1608 96),Z6002,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2345,Z6840,Z2345,Z2345⟩,⟨Z3337,Z7523,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z161,Z3858,Z7724,Z161⟩,⟨Z1155,Z5413,Z1155,Z1155⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6326 u13 13),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u115 Z2664 115),Z7133,(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨(R u70 Z392 70),Z4849,Z7840,(R u70 Z392 70)⟩,⟨(R u74 Z1350 74),Z5657,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2064 112),Z6520,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7351,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z659,Z5034,Z659,Z659⟩,⟨Z1502,Z5816,Z1502,Z1502⟩,⟨Z2238,Z6742,Z2238,Z2238⟩,⟨Z3175,(R Z7450 u13 13),Z3175,Z3175⟩⟩,⟨⟨Z967,Z5234,Z967,Z967⟩,⟨(R u96 Z1648 96),Z6116,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z6868,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3452,Z7549,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3884,Z7752,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1199,Z5524,Z1199,Z1199⟩,⟨Z1956,Z6351,Z1956,Z1956⟩,⟨(R (R Z2781 u114 114) u117 117),Z7157,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R u74 Z492 74),Z4876,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1379,Z5694,Z1379,Z1379⟩,⟨(R Z2131 u97 97),Z6564,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3022 u57 57) u187 187),Z7378,(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩⟩,⟨⟨(R u70 Z706 70),Z5069,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u32 Z1533 32),Z5849,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2273 112),Z6778,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3223,(R Z7474 u13 13),Z3223,Z3223⟩⟩,⟨⟨Z1010,Z5288,Z1010,Z1010⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6145,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2431 112),Z7063,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3536,Z7586,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z4757,Z7797,(R u70 (R Z294 u66 66) 70)⟩,⟨(R u96 Z1244 96),Z5547,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u35 Z1988 35),Z6409,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨(R u115 Z2820 115),(R Z7294 u13 13),(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4913,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1409,Z5727,Z1409,Z1409⟩,⟨(R u74 Z2169 74),Z6636,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3060,(R Z7401 u13 13),Z3060,Z3060⟩⟩,⟨⟨Z774,Z5136,Z774,Z774⟩,⟨(R u32 Z1576 32),Z5870,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2319 u13 13),Z6800,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3261,Z7494,Z3261,Z3261⟩⟩,⟨⟨Z1036,Z5333,Z1036,Z1036⟩,⟨(R u35 Z1819 35),Z6241,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u112 Z2474 112),Z7082,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3619,Z7619,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3760,Z7708,(R u1 Z39 1)⟩,⟨(R u70 Z1133 70),Z5390,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1870,(R Z6300 u13 13),Z1870,Z1870⟩,⟨Z2628,Z7120,Z2628,Z2628⟩⟩,⟨⟨(R Z352 u67 67),Z4807,Z7822,(R Z352 u67 67)⟩,⟨Z1325,Z5579,Z1325,Z1325⟩,⟨(R u48 Z2032 48),Z6493,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2878,Z7322,Z2878,Z2878⟩⟩,⟨⟨(R u74 Z594 74),Z4992,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1456 96),Z5767,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u35 Z2206 35),Z6696,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z3134,(R Z7436 u13 13),Z3134,Z3134⟩⟩,⟨⟨Z920,Z5196,Z920,Z920⟩,⟨(R u32 Z1631 32),Z6014,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2352 48),Z6846,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3393,Z7528,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z185,Z3863,Z7731,Z185⟩,⟨(R u21 Z1163 21),Z5449,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1924,(R Z6333 u13 13),Z1924,Z1924⟩,⟨Z2734,Z7145,Z2734,Z2734⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4854,Z7846,(R u74 (R u65 Z440 65) 74)⟩,⟨Z1355,Z5661,Z1355,Z1355⟩,⟨(R u112 Z2073 112),Z6537,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2993 u114 114) u121 121),Z7356,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z666,Z5046,Z666,Z666⟩,⟨Z1511,Z5825,Z1511,Z1511⟩,⟨Z2242,Z6746,Z2242,Z2242⟩,⟨Z3180,(R Z7462 u13 13),Z3180,Z3180⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5256,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1652 96),Z6120,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),Z6874,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3460,Z7555,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4734,Z7756,(R u65 Z233 65)⟩,⟨(R u32 Z1209 32),Z5529,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u70 Z1960 70),Z6369,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R Z2786 u114 114),Z7161,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u74 Z501 74),Z4885,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1385,Z5700,Z1385,Z1385⟩,⟨Z2136,Z6608,Z2136,Z2136⟩,⟨Z3032,Z7382,Z3032,Z3032⟩⟩,⟨⟨Z741,Z5080,Z741,Z741⟩,⟨(R u96 Z1547 96),Z5856,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2280 112),(R Z6783 u13 13),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3229,(R Z7478 u13 13),Z3229,Z3229⟩⟩,⟨⟨Z1017,Z5296,Z1017,Z1017⟩,⟨Z1749,Z6154,Z1749,Z1749⟩,⟨(R u112 Z2435 112),(R Z7068 u13 13),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3572,Z7592,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z4762,Z7802,(R u70 (R Z299 u66 66) 70)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5560,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1993,Z6419,Z1993,Z1993⟩,⟨(R u115 Z2831 115),(R Z7300 u13 13),(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨Z542,Z4923,Z542,Z542⟩,⟨(R u32 Z1414 32),Z5732,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2176,Z6645,Z2176,Z2176⟩,⟨Z3078,(R Z7406 u13 13),Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5151,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1580 32),Z5914,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2331,Z6808,Z2331,Z2331⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7498,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1040,Z5352,Z1040,Z1040⟩,⟨(R u35 Z1824 35),Z6256,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u112 Z2478 112),Z7088,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3675,Z7623,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3764,Z7712,Z152⟩,⟨Z1139,Z5396,Z1139,Z1139⟩,⟨Z1880,(R Z6312 u13 13),Z1880,Z1880⟩,⟨Z2648,Z7124,Z2648,Z2648⟩⟩,⟨⟨(R Z377 u6 6),Z4818,Z7828,(R Z377 u6 6)⟩,⟨(R u74 Z1336 74),Z5585,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2041 48),Z6505,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2892,Z7330,Z2892,Z2892⟩⟩,⟨⟨Z616,Z5007,Z616,Z616⟩,⟨(R u21 Z1471 21),Z5787,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2219,Z6732,Z2219,Z2219⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7440 u13 13),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5202,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1639 32),Z6108,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2362 48),Z6858,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3399,Z7540,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3876,Z7744,(R (R Z189 u66 66) u67 67)⟩,⟨Z1180,Z5459,Z1180,Z1180⟩,⟨Z1930,(R Z6338 u13 13),Z1930,Z1930⟩,⟨Z2754,Z7149,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z4860,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z5680,Z1369,Z1369⟩,⟨Z2084,Z6541,Z2084,Z2084⟩,⟨(R Z2998 u114 114),Z7360,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z670,Z5053,Z670,Z670⟩,⟨(R Z1517 u85 85),Z5834,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2249 48),Z6769,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3189,(R Z7466 u13 13),Z3189,Z3189⟩⟩,⟨⟨Z992,Z5264,Z992,Z992⟩,⟨(R u96 Z1656 96),Z6130,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),(R Z7053 u13 13),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3465,Z7565,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4740,Z7760,(R u70 Z277 70)⟩,⟨(R u32 Z1216 32),Z5536,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u70 Z1969 70),Z6379,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2797,Z7166,Z2797,Z2797⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4894,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1400,Z5707,Z1400,Z1400⟩,⟨Z2144,Z6621,Z2144,Z2144⟩,⟨(R u115 Z3043 115),Z7388,(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨(R Z748 u13 13),Z5101,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1557 96),Z5862,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2287 112),(R Z6789 u13 13),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3236,(R Z7484 u13 13),Z3236,Z3236⟩⟩,⟨⟨Z1025,Z5306,Z1025,Z1025⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6161,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2457 48),(R Z7074 u13 13),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3593,Z7606,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z310,Z4768,Z7806,Z310⟩,⟨Z1286,Z5564,Z1286,Z1286⟩,⟨Z2006,Z6425,Z2006,Z2006⟩,⟨Z2841,(R Z7305 u13 13),Z2841,Z2841⟩⟩,⟨⟨Z551,Z4933,Z551,Z551⟩,⟨(R u32 Z1424 32),Z5743,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2180 74),Z6656,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3101,(R Z7410 u13 13),Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5165,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1600 96),Z5966,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2337,Z6829,Z2337,Z2337⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7514,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u21 Z1050 21),Z5359,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1844,Z6272,Z1844,Z1844⟩,⟨(R u112 Z2482 112),Z7092,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3710,Z7632,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨Z157,Z3829,Z7717,Z157⟩,⟨Z1148,Z5402,Z1148,Z1148⟩,⟨(R (R (R Z1896 u33 33) u53 53) u165 165),(R Z6320 u13 13),(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R (R Z1896 u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7129,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u70 Z382 70),Z4839,Z7835,(R u70 Z382 70)⟩,⟨Z1342,Z5649,Z1342,Z1342⟩,⟨(R u48 Z2048 48),Z6512,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2962,Z7347,Z2962,Z2962⟩⟩,⟨⟨Z653,Z5017,Z653,Z653⟩,⟨(R u21 Z1484 21),Z5806,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2231,Z6737,Z2231,Z2231⟩,⟨Z3158,(R Z7446 u13 13),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5225,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1644 96),(R Z6112 u13 13),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),Z6863,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3436,Z7545,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z194,Z3880,Z7748,Z194⟩,⟨Z1194,Z5484,Z1194,Z1194⟩,⟨Z1951,(R Z6344 u13 13),Z1951,Z1951⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7153,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u74 Z486 74),Z4866,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1374,Z5687,Z1374,Z1374⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6548,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3009,Z7373,Z3009,Z3009⟩⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z5065,(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,⟨(R u32 Z1522 32),Z5839,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),Z6774,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3208,(R Z7470 u13 13),Z3208,Z3208⟩⟩,⟨⟨Z999,Z5271,Z999,Z999⟩,⟨Z1723,Z6139,Z1723,Z1723⟩,⟨(R u48 Z2411 48),Z7058,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3512,Z7582,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4751,Z7764,(R u70 Z287 70)⟩,⟨(R u96 Z1229 96),Z5540,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u35 Z1978 35),Z6392,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7170,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z518,Z4900,Z518,Z518⟩,⟨Z1405,Z5716,Z1405,Z1405⟩,⟨(R Z2162 u10 10),Z6628,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3052,Z7393,Z3052,Z3052⟩⟩,⟨⟨Z767,Z5114,Z767,Z767⟩,⟨Z1572,Z5866,Z1572,Z1572⟩,⟨Z2306,Z6795,Z2306,Z2306⟩,⟨Z3251,(R Z7488 u13 13),Z3251,Z3251⟩⟩,⟨⟨Z1030,Z5312,Z1030,Z1030⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R Z6234 u13 13),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u48 Z2469 48),(R Z7078 u13 13),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3615,Z7614,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u135 135),Z4779,Z7811,(R (R Z326 u3 3) u135 135)⟩,⟨(R (R Z1305 u81 81) u121 121),Z5570,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2018,Z6432,Z2018,Z2018⟩,⟨Z2853,Z7310,Z2853,Z2853⟩⟩,⟨⟨(R Z562 u67 67),Z4946,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1431 32),Z5748,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2189,Z6668,Z2189,Z2189⟩,⟨Z3108,(R Z7416 u13 13),Z3108,Z3108⟩⟩,⟨⟨Z894,Z5174,Z894,Z894⟩,⟨(R u96 Z1604 96),Z5990,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2341,Z6834,Z2341,Z2341⟩,⟨Z3331,Z7518,Z3331,Z3331⟩⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),Z5368,(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149)⟩,⟨Z1860,Z6285,Z1860,Z1860⟩,⟨(R u112 Z2487 112),Z7099,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3716,Z7692,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3741,Z7705,(R u65 Z28 65)⟩,⟨(R u21 Z1104 21),Z5380,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1867 u99 99),(R Z6297 u13 13),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u115 (R u113 Z2614 113) 115),Z7104,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩⟩,⟨⟨(R Z348 u67 67),Z4791,Z7819,(R Z348 u67 67)⟩,⟨Z1314,Z5576,Z1314,Z1314⟩,⟨Z2027,Z6440,Z2027,Z2027⟩,⟨Z2867,Z7316,Z2867,Z2867⟩⟩,⟨⟨Z590,Z4972,Z590,Z590⟩,⟨(R u96 Z1450 96),Z5760,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u35 Z2203 35),Z6688,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7421 u13 13),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R Z906 u17 17) u50 50) u146 146),Z5189,(R (R (R Z906 u17 17) u50 50) u146 146),(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨Z1624,Z6006,Z1624,Z1624⟩,⟨(R u48 Z2349 48),Z6841,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,Z7524,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u132 132),Z3859,Z7725,(R (R Z164 u3 3) u132 132)⟩,⟨(R u21 Z1159 21),Z5414,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6328 u13 13),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2673,Z7134,Z2673,Z2673⟩⟩,⟨⟨Z404,Z4850,Z7841,Z404⟩,⟨Z1351,Z5658,Z1351,Z1351⟩,⟨(R u112 Z2067 112),Z6526,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7352,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z660,Z5035,Z660,Z660⟩,⟨Z1504,Z5817,Z1504,Z1504⟩,⟨(R Z2239 u99 99),Z6743,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3176,(R Z7451 u13 13),Z3176,Z3176⟩⟩,⟨⟨(R u115 Z969 115),Z5248,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u96 Z1649 96),Z6117,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2388 112),Z6870,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3454,Z7550,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3885,Z7753,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1201,Z5525,Z1201,Z1201⟩,⟨(R u70 Z1957 70),Z6352,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R (R Z2782 u114 114) u117 117),Z7158,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R u74 Z495 74),Z4878,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1380,Z5695,Z1380,Z1380⟩,⟨(R (R Z2133 u97 97) u121 121),Z6568,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7379,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z5071,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨(R u32 Z1534 32),Z5852,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2274 112),(R Z6779 u13 13),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3224,(R Z7475 u13 13),Z3224,Z3224⟩⟩,⟨⟨Z1014,Z5291,Z1014,Z1014⟩,⟨(R (R (R Z1735 u33 33) u50 50) u162 162),Z6146,(R (R (R Z1735 u33 33) u50 50) u162 162),(R (R (R Z1735 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2432 112),Z7064,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3563,Z7589,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z4759,Z7798,(R u70 (R Z295 u66 66) 70)⟩,⟨(R u96 Z1245 96),Z5549,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u35 Z1989 35),Z6411,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨Z2821,(R Z7296 u13 13),Z2821,Z2821⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4917,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1410,Z5728,Z1410,Z1410⟩,⟨Z2170,Z6637,Z2170,Z2170⟩,⟨Z3061,(R Z7403 u13 13),Z3061,Z3061⟩⟩,⟨⟨Z775,Z5137,Z775,Z775⟩,⟨(R u32 Z1577 32),Z5871,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2326,Z6802,Z2326,Z2326⟩,⟨Z3262,Z7495,Z3262,Z3262⟩⟩,⟨⟨Z1037,Z5334,Z1037,Z1037⟩,⟨(R u35 Z1820 35),Z6243,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u112 Z2475 112),Z7084,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3620,Z7620,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3761,Z7709,(R u1 Z45 1)⟩,⟨Z1134,Z5391,Z1134,Z1134⟩,⟨Z1871,(R Z6306 u13 13),Z1871,Z1871⟩,⟨Z2645,Z7121,Z2645,Z2645⟩⟩,⟨⟨Z353,Z4808,Z7823,Z353⟩,⟨(R Z1330 u10 10),Z5580,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2035 48),Z6495,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2879,Z7325,Z2879,Z2879⟩⟩,⟨⟨(R u74 Z595 74),Z4994,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1457 96),Z5772,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u35 Z2209 35),Z6700,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3141,(R Z7437 u13 13),Z3141,Z3141⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5198,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1633 32),Z6020,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),Z6847,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3394,Z7529,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z186,Z3873,Z7741,Z186⟩,⟨(R u21 Z1164 21),Z5453,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1925,(R Z6334 u13 13),Z1925,Z1925⟩,⟨Z2748,Z7146,Z2748,Z2748⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4855,Z7847,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1360,Z5666,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z6538,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2994 u114 114) u121 121),Z7357,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z667,Z5049,Z667,Z667⟩,⟨(R Z1513 u85 85),Z5827,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2243 48),Z6747,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3181,(R Z7463 u13 13),Z3181,Z3181⟩⟩,⟨⟨Z989,Z5257,Z989,Z989⟩,⟨(R u96 Z1653 96),Z6126,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),Z6876,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3462,Z7556,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4736,Z7757,(R u65 Z238 65)⟩,⟨(R u32 Z1210 32),Z5531,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1962,Z6370,Z1962,Z1962⟩,⟨Z2787,Z7162,Z2787,Z2787⟩⟩,⟨⟨(R u74 Z504 74),Z4887,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1394,Z5701,Z1394,Z1394⟩,⟨Z2138,Z6612,Z2138,Z2138⟩,⟨(R u115 Z3033 115),Z7384,(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z742,Z5081,Z742,Z742⟩,⟨(R u96 Z1548 96),Z5858,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2281 112),(R Z6785 u13 13),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3232,(R Z7479 u13 13),Z3232,Z3232⟩⟩,⟨⟨Z1018,Z5298,Z1018,Z1018⟩,⟨(R (R Z1759 u97 97) u114 114),Z6156,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2436 112),(R Z7069 u13 13),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3575,Z7593,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z300,Z4764,Z7803,Z300⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5561,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u35 Z1995 35),Z6420,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨(R u115 Z2832 115),(R Z7301 u13 13),(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨Z544,Z4929,Z544,Z544⟩,⟨(R u32 Z1418 32),Z5739,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2177 74),Z6647,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3080,(R Z7407 u13 13),Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5153,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1581 32),Z5934,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2332,Z6811,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7499,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1041,Z5353,Z1041,Z1041⟩,⟨(R u35 Z1826 35),Z6264,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u112 Z2479 112),Z7089,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3680,Z7624,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3826,Z7713,Z153⟩,⟨(R u70 Z1140 70),Z5397,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1886,(R Z6317 u13 13),Z1886,Z1886⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7125,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z378,Z4819,Z7829,Z378⟩,⟨Z1338,Z5586,Z1338,Z1338⟩,⟨(R u48 Z2044 48),Z6506,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2946,Z7343,Z2946,Z2946⟩⟩,⟨⟨Z645,Z5010,Z645,Z645⟩,⟨(R u21 Z1475 21),Z5788,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2225,(R Z6733 u13 13),Z2225,Z2225⟩,⟨(R Z3155 u117 117),(R Z7442 u13 13),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5204,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1640 32),(R Z6109 u13 13),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2363 48),Z6859,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3432,Z7542,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3877,Z7745,(R (R Z190 u66 66) u67 67)⟩,⟨Z1184,Z5464,Z1184,Z1184⟩,⟨Z1932,(R Z6340 u13 13),Z1932,Z1932⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7150,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u65 Z449 65),Z4861,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1370,Z5681,Z1370,Z1370⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6542,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2999,Z7361,Z2999,Z2999⟩⟩,⟨⟨Z671,Z5056,Z671,Z671⟩,⟨(R Z1518 u85 85),Z5836,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2253 48),Z6771,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3191,(R Z7467 u13 13),Z3191,Z3191⟩⟩,⟨⟨Z993,Z5266,Z993,Z993⟩,⟨(R u96 Z1657 96),Z6131,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),Z7054,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3467,Z7566,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z4742,Z7761,(R u70 Z281 70)⟩,⟨(R u32 Z1218 32),Z5537,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u70 Z1970 70),Z6380,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2807,Z7167,Z2807,Z2807⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4896,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1401,Z5708,Z1401,Z1401⟩,⟨Z2150,Z6622,Z2150,Z2150⟩,⟨Z3044,Z7390,Z3044,Z3044⟩⟩,⟨⟨Z749,Z5108,Z749,Z749⟩,⟨(R u96 Z1558 96),Z5863,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2295,(R Z6791 u13 13),Z2295,Z2295⟩,⟨Z3248,(R Z7485 u13 13),Z3248,Z3248⟩⟩,⟨⟨Z1027,Z5308,Z1027,Z1027⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6162,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2460 48),(R Z7075 u13 13),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3595,Z7610,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z315,Z4773,Z7807,Z315⟩,⟨(R Z1301 u81 81),Z5565,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2007,Z6427,Z2007,Z2007⟩,⟨Z2843,(R Z7306 u13 13),Z2843,Z2843⟩⟩,⟨⟨Z557,Z4935,Z557,Z557⟩,⟨(R u32 Z1425 32),Z5744,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2181 74),Z6658,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3103,(R Z7412 u13 13),Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5166,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1601 96),(R Z5970 u13 13),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,Z6831,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7515,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u21 Z1056 21),Z5361,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1857,Z6276,Z1857,Z1857⟩,⟨(R u112 Z2483 112),Z7093,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3712,Z7689,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3830,Z7718,Z158⟩,⟨(R u21 Z1149 21),Z5404,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R (R Z1897 u33 33) u53 53) u165 165),(R Z6321 u13 13),(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R (R Z1897 u33 33) u53 53) u165 165)⟩,⟨(R u115 Z2659 115),Z7130,(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨Z385,Z4842,Z7836,Z385⟩,⟨(R u74 Z1343 74),Z5652,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2050 48),Z6516,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2965,Z7348,Z2965,Z2965⟩⟩,⟨⟨Z654,Z5019,Z654,Z654⟩,⟨(R Z1489 u13 13),Z5810,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2234,Z6738,Z2234,Z2234⟩,⟨Z3163,(R Z7447 u13 13),Z3163,Z3163⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5229,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1645 96),Z6113,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z6864,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3437,Z7546,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3881,Z7749,(R u21 (R u1 Z206 1) 21)⟩,⟨(R Z1195 u85 85),Z5505,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1953,(R Z6346 u13 13),Z1953,Z1953⟩,⟨Z2774,Z7154,Z2774,Z2774⟩⟩,⟨⟨(R u74 Z488 74),Z4871,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1375,Z5689,Z1375,Z1375⟩,⟨Z2116,Z6552,Z2116,Z2116⟩,⟨Z3018,Z7374,Z3018,Z3018⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z5066,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1523 32),Z5840,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),Z6775,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3210,(R Z7471 u13 13),Z3210,Z3210⟩⟩,⟨⟨Z1002,Z5273,Z1002,Z1002⟩,⟨Z1725,Z6140,Z1725,Z1725⟩,⟨(R u112 Z2428 112),Z7060,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3514,Z7583,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4753,Z7766,(R u70 Z288 70)⟩,⟨(R u96 Z1238 96),Z5541,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1980,Z6405,Z1980,Z1980⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7171,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z519,Z4903,Z519,Z519⟩,⟨Z1406,Z5720,Z1406,Z1406⟩,⟨Z2164,Z6629,Z2164,Z2164⟩,⟨Z3054,Z7396,Z3054,Z3054⟩⟩,⟨⟨Z771,Z5128,Z771,Z771⟩,⟨(R u32 Z1573 32),Z5867,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2307,Z6796,Z2307,Z2307⟩,⟨Z3252,Z7490,Z3252,Z3252⟩⟩,⟨⟨Z1031,Z5328,Z1031,Z1031⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R Z6236 u13 13),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u48 Z2471 48),(R Z7079 u13 13),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3616,Z7615,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z328,Z4780,Z7812,Z328⟩,⟨(R (R Z1306 u81 81) u121 121),Z5571,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2019,Z6433,Z2019,Z2019⟩,⟨Z2862,Z7312,Z2862,Z2862⟩⟩,⟨⟨(R Z563 u67 67),Z4948,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1432 32),Z5749,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u35 Z2191 35),Z6672,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3109,(R Z7417 u13 13),Z3109,Z3109⟩⟩,⟨⟨Z895,Z5177,Z895,Z895⟩,⟨(R u96 Z1605 96),Z5991,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2342,Z6835,Z2342,Z2342⟩,⟨Z3333,Z7519,Z3333,Z3333⟩⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),Z5372,(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149)⟩,⟨Z1863,Z6288,Z1863,Z1863⟩,⟨(R u115 (R u113 Z2602 113) 115),Z7100,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,⟨Z3719,Z7693,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3758,Z7706,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1113,Z5381,Z1113,Z1113⟩,⟨(R Z1868 u99 99),(R Z6298 u13 13),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z7105,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨(R Z349 u67 67),Z4795,Z7820,(R Z349 u67 67)⟩,⟨Z1316,Z5577,Z1316,Z1316⟩,⟨(R Z2028 u99 99),Z6444,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2869,Z7318,Z2869,Z2869⟩⟩,⟨⟨(R Z591 u10 10),Z4973,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1451 96),Z5762,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u35 Z2204 35),Z6689,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7422 u13 13),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R Z907 u17 17) u50 50) u146 146),Z5192,(R (R (R Z907 u17 17) u50 50) u146 146),(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1627 32),Z6008,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2350 48),Z6843,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3341,Z7525,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u132 132),Z3860,Z7726,(R (R Z165 u3 3) u132 132)⟩,⟨(R u21 Z1160 21),Z5417,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6330 u13 13),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2674,Z7135,Z2674,Z2674⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4851,Z7842,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1352 74),Z5659,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2070 112),Z6528,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2988,Z7354,Z2988,Z2988⟩⟩,⟨⟨Z663,Z5036,Z663,Z663⟩,⟨Z1505,Z5819,Z1505,Z1505⟩,⟨(R Z2240 u99 99),Z6744,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3177,(R Z7452 u13 13),Z3177,Z3177⟩⟩,⟨⟨(R u115 Z971 115),Z5251,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R u96 Z1650 96),Z6118,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2401,Z6871,Z2401,Z2401⟩,⟨Z3455,Z7551,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3886,Z7754,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u32 Z1203 32),Z5526,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1958,Z6357,Z1958,Z1958⟩,⟨(R (R Z2783 u114 114) u117 117),Z7159,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R u74 Z497 74),Z4881,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1381,Z5696,Z1381,Z1381⟩,⟨(R (R Z2134 u97 97) u121 121),Z6604,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7380,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z5072,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨(R u32 Z1535 32),Z5853,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2275 112),(R Z6780 u13 13),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3225,(R Z7476 u13 13),Z3225,Z3225⟩⟩,⟨⟨Z1015,Z5292,Z1015,Z1015⟩,⟨(R (R (R Z1736 u33 33) u50 50) u162 162),Z6148,(R (R (R Z1736 u33 33) u50 50) u162 162),(R (R (R Z1736 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2433 112),Z7065,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3564,Z7590,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4760,Z7799,(R u70 (R Z296 u66 66) 70)⟩,⟨Z1254,Z5550,Z1254,Z1254⟩,⟨(R u35 Z1990 35),Z6417,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2823,(R Z7297 u13 13),Z2823,Z2823⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4920,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1411,Z5730,Z1411,Z1411⟩,⟨(R u74 Z2171 74),Z6639,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3075,(R Z7404 u13 13),Z3075,Z3075⟩⟩,⟨⟨Z777,Z5143,Z777,Z777⟩,⟨(R u32 Z1578 32),Z5872,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2327,Z6805,Z2327,Z2327⟩,⟨Z3264,Z7496,Z3264,Z3264⟩⟩,⟨⟨Z1038,Z5338,Z1038,Z1038⟩,⟨(R u35 Z1821 35),Z6244,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u112 Z2476 112),Z7085,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3660,Z7621,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u6 6) u10 10),Z3762,Z7710,(R (R Z61 u6 6) u10 10)⟩,⟨(R u70 Z1137 70),Z5393,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1873,(R Z6308 u13 13),Z1873,Z1873⟩,⟨Z2646,Z7122,Z2646,Z2646⟩⟩,⟨⟨Z372,Z4811,Z7825,Z372⟩,⟨(R Z1333 u10 10),Z5582,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2038 48),Z6502,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2890,Z7326,Z2890,Z2890⟩⟩,⟨⟨(R u74 Z605 74),Z4996,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1458 96),Z5784,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2212,Z6704,Z2212,Z2212⟩,⟨Z3147,(R Z7438 u13 13),Z3147,Z3147⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5200,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1636 32),Z6022,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),Z6856,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,Z7530,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z187,Z3874,Z7742,Z187⟩,⟨Z1167,Z5454,Z1167,Z1167⟩,⟨Z1927,(R Z6335 u13 13),Z1927,Z1927⟩,⟨Z2749,Z7147,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z443 65),Z4857,Z7849,(R u65 Z443 65)⟩,⟨Z1362,Z5671,Z1362,Z1362⟩,⟨(R u112 Z2076 112),Z6539,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7358,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z668,Z5050,Z668,Z668⟩,⟨(R Z1514 u85 85),Z5830,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2247 48),(R Z6764 u13 13),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3182,(R Z7464 u13 13),Z3182,Z3182⟩⟩,⟨⟨Z990,Z5260,Z990,Z990⟩,⟨(R u96 Z1654 96),Z6128,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),Z6877,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3463,Z7559,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4737,Z7758,(R u70 Z275 70)⟩,⟨(R u32 Z1212 32),Z5533,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u70 Z1963 70),Z6371,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2795,Z7163,Z2795,Z2795⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4888,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1396,Z5704,Z1396,Z1396⟩,⟨Z2139,Z6614,Z2139,Z2139⟩,⟨(R u115 Z3034 115),Z7385,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z744,Z5086,Z744,Z744⟩,⟨(R u96 Z1549 96),Z5859,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2285 112),(R Z6786 u13 13),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3234,(R Z7482 u13 13),Z3234,Z3234⟩⟩,⟨⟨Z1019,Z5303,Z1019,Z1019⟩,⟨(R (R Z1760 u66 66) u97 97),Z6158,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2437 112),(R Z7071 u13 13),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3589,Z7595,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z308,Z4766,Z7804,Z308⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5562,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u35 Z1996 35),Z6422,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R Z2837 u117 117),(R Z7302 u13 13),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z545,Z4930,Z545,Z545⟩,⟨(R u32 Z1419 32),Z5740,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2178 74),Z6648,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3081,(R Z7408 u13 13),Z3081,Z3081⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5156,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1582 32),Z5957,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2333,Z6812,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7500,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u21 Z1044 21),Z5356,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u35 Z1828 35),Z6268,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u112 Z2480 112),Z7090,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3684,Z7627,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨Z155,Z3827,Z7714,Z155⟩,⟨(R u70 Z1141 70),Z5399,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z6318 u13 13),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7126,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R Z379 u6 6),Z4820,Z7831,(R Z379 u6 6)⟩,⟨(R u74 Z1339 74),Z5597,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2045 48),Z6508,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2958,Z7345,Z2958,Z2958⟩⟩,⟨⟨Z646,Z5011,Z646,Z646⟩,⟨(R u21 Z1477 21),Z5796,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2227,Z6734,Z2227,Z2227⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7443 u13 13),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z936,Z5206,Z936,Z936⟩,⟨(R u32 Z1642 32),(R Z6110 u13 13),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z6860,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3433,Z7543,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3878,Z7746,(R (R Z191 u66 66) u67 67)⟩,⟨Z1191,Z5476,Z1191,Z1191⟩,⟨(R Z1948 u6 6),(R Z6341 u13 13),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7151,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u65 Z450 65),Z4862,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1371,Z5685,Z1371,Z1371⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6543,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3005,Z7370,Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z692 u6 6) u10 10) u13 13),Z5059,(R (R (R Z692 u6 6) u10 10) u13 13),(R (R (R Z692 u6 6) u10 10) u13 13)⟩,⟨(R u32 Z1520 32),Z5837,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),Z6772,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3205,(R Z7468 u13 13),Z3205,Z3205⟩⟩,⟨⟨Z996,Z5267,Z996,Z996⟩,⟨(R u96 Z1658 96),Z6137,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),Z7055,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3509,Z7578,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4743,Z7762,(R u70 Z282 70)⟩,⟨(R u32 Z1219 32),Z5538,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1971,Z6384,Z1971,Z1971⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7168,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4897,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1402,Z5709,Z1402,Z1402⟩,⟨Z2153,Z6623,Z2153,Z2153⟩,⟨(R u115 Z3045 115),Z7391,(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z761,Z5109,Z761,Z761⟩,⟨(R u96 Z1559 96),Z5864,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2300,(R Z6792 u13 13),Z2300,Z2300⟩,⟨Z3249,(R Z7486 u13 13),Z3249,Z3249⟩⟩,⟨⟨Z1028,Z5309,Z1028,Z1028⟩,⟨(R u35 Z1770 35),Z6164,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u48 Z2462 48),(R Z7076 u13 13),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3596,Z7612,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z320,Z4774,Z7809,Z320⟩,⟨(R (R Z1302 u81 81) u121 121),Z5566,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2013,Z6428,Z2013,Z2013⟩,⟨Z2844,Z7307,Z2844,Z2844⟩⟩,⟨⟨(R Z559 u67 67),Z4940,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1426 32),Z5745,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2182 74),Z6660,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3104,(R Z7413 u13 13),Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5168,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1602 96),Z5986,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2339,Z6832,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7516,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5362,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1858,Z6280,Z1858,Z1858⟩,⟨(R u112 Z2484 112),Z7096,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3713,Z7690,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3831,Z7720,Z159⟩,⟨(R u21 Z1151 21),Z5406,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1899,(R Z6322 u13 13),Z1899,Z1899⟩,⟨(R u115 Z2662 115),Z7131,(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨Z386,Z4843,Z7837,Z386⟩,⟨(R u74 Z1347 74),Z5653,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2058 112),Z6517,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7349,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z657,Z5028,Z657,Z657⟩,⟨Z1498,Z5813,Z1498,Z1498⟩,⟨(R Z2236 u99 99),Z6740,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3164,(R Z7448 u13 13),Z3164,Z3164⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5230,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1646 96),Z6114,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z6865,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3439,Z7547,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3882,Z7750,(R u1 Z207 1)⟩,⟨(R Z1196 u85 85),Z5508,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u70 Z1954 70),(R Z6348 u13 13),(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2775,Z7155,Z2775,Z2775⟩⟩,⟨⟨(R u74 Z489 74),Z4874,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1376,Z5691,Z1376,Z1376⟩,⟨Z2122,Z6553,Z2122,Z2122⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7376,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z5067,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨(R u32 Z1531 32),Z5841,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),Z6776,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3211,(R Z7472 u13 13),Z3211,Z3211⟩⟩,⟨⟨Z1005,Z5284,Z1005,Z1005⟩,⟨Z1727,Z6141,Z1727,Z1727⟩,⟨(R u112 Z2429 112),Z7061,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3515,Z7584,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4755,Z7767,(R u70 Z289 70)⟩,⟨(R u96 Z1241 96),Z5543,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1981,Z6407,Z1981,Z1981⟩,⟨(R u115 Z2818 115),Z7172,(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨Z522,Z4904,Z522,Z522⟩,⟨Z1407,Z5723,Z1407,Z1407⟩,⟨(R u74 Z2166 74),Z6631,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3055,(R Z7398 u13 13),Z3055,Z3055⟩⟩,⟨⟨Z772,Z5131,Z772,Z772⟩,⟨(R u32 Z1574 32),Z5868,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2312,Z6798,Z2312,Z2312⟩,⟨Z3253,Z7491,Z3253,Z3253⟩⟩,⟨⟨Z1034,Z5330,Z1034,Z1034⟩,⟨(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),Z6238,(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2472 112),(R Z7080 u13 13),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3617,Z7616,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z340,Z4782,Z7815,Z340⟩,⟨Z1307,Z5573,Z1307,Z1307⟩,⟨Z2023,Z6434,Z2023,Z2023⟩,⟨Z2864,Z7313,Z2864,Z2864⟩⟩,⟨⟨(R Z564 u67 67),Z4950,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1440 96),Z5750,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2192,Z6676,Z2192,Z2192⟩,⟨Z3115,(R Z7418 u13 13),Z3115,Z3115⟩⟩,⟨⟨Z897,Z5183,Z897,Z897⟩,⟨(R u96 Z1606 96),Z5992,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2343,Z6836,Z2343,Z2343⟩,⟨Z3335,Z7520,Z3335,Z3335⟩⟩,⟨⟨Z1095,Z5374,Z1095,Z1095⟩,⟨Z1864,Z6292,Z1864,Z1864⟩,⟨(R u115 (R u113 Z2603 113) 115),Z7101,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,⟨Z3733,Z7694,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32216 ok32216)
