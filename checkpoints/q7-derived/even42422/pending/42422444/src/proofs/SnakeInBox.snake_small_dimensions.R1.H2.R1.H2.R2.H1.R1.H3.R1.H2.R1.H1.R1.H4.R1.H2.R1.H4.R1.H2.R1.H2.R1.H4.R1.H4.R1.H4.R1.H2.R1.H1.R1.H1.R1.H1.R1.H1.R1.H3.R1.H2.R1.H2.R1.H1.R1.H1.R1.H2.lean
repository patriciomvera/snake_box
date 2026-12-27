import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s18154 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 9372026969911710318676) (lf 548875) (lf 548875)) (node (lf 8254873651) (lf 891795194289242132) (lf 8254873651) (lf 8254873651)) (lf 136905372803241) (lf 3244399)) (node (node (lf 79724190736521) (lf 1157532868319674418) (lf 79724190736521) (lf 79724190736521)) (node (lf 1026932878649892996) (lf 137447141064740) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 66528440148023) (lf 94564040335404)) (node (node (lf 160532187643941) (lf 891787497707978760) (lf 160532187643941) (lf 160532187643941)) (node (lf 122609439662223) (lf 882803390882021426) (lf 122609439662223) (lf 122609439662223)) (lf 2105599) (lf 9371720692151699734552)) (node (node (lf 11879702697) (lf 7231925394598193938444) (lf 11879702697) (lf 11879702697)) (lf 6241820701) (lf 3326251) (lf 9371873825534146887724))) (node (node (node (lf 110511187370117) (lf 1157532865501102088) (lf 110511187370117) (lf 110511187370117)) (node (lf 12685058205) (lf 137447141064724) (lf 12685058205) (lf 12685058205)) (lf 68727060930637) (lf 3408249)) (node (node (lf 1252047979033067543) (lf 141300532625478) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1646665) (lf 108858899480612) (lf 1646665) (lf 1646665)) (lf 2039929) (lf 918836583665786938)) (node (node (lf 1044936280432255112) (lf 9076680864566774104072) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 14027448465) (lf 9224263857341322543172) (lf 14027448465) (lf 14027448465)) (lf 3416479) (lf 8855220868584682405918)) (node (node (lf 1089973376486105250) (lf 1044912086746726412) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 8523604047) (lf 3178821) (lf 9371783754641110941742))) (node (node (node (lf 42334217805837) (lf 1157552657113350158) (lf 42334217805837) (lf 42334217805837)) (node (lf 516145) (lf 801723200399786006) (lf 516145) (lf 516145)) (lf 111225898279995991730552880) (lf 94568939282476)) (node (node (lf 101165808427158) (lf 1157562559563251828) (lf 101165808427158) (lf 101165808427158)) (node (lf 128106595131529) (lf 1126034055449444388) (lf 128106595131529) (lf 128106595131529)) (lf 13946306041455445884986) (lf 1135019264605519939)) (node (node (lf 4094009381) (lf 639588120282644492) (lf 4094009381) (lf 4094009381)) (node (lf 16443482325) (lf 1099005860212752488) (lf 16443482325) (lf 16443482325)) (lf 3211543) (lf 8855337967672552390696)) (node (node (lf 1499191) (lf 78072707842062) (lf 1499191) (lf 1499191)) (lf 2105553) (lf 3391821) (lf 9371765743541136310324))) (node (node (node (lf 9961593105864873598986) (lf 17247862820) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 565315) (lf 9076680872263355498518) (lf 565315) (lf 565315)) (lf 68727597867093) (lf 900812289283219496)) (node (node (lf 10551960982613844549646) (lf 6567716504954852261896) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 14027432077) (lf 1126007667169984550) (lf 14027432077) (lf 14027432077)) (lf 1153060609204125884) (lf 1144052852273938499)) (node (node (lf 7449468943) (lf 76968364376076) (lf 7449468943) (lf 7449468943)) (lf 8120901719) (lf 3227941) (lf 7822230229749414133804)) (node (node (lf 8120639543) (lf 7305793436785970806798) (lf 8120639543) (lf 8120639543)) (lf 15638241477) (lf 3490145) (lf 9298239979323086733370)))) (node (node (node (node (lf 13221568645) (lf 1135039055815114842) (lf 13221568645) (lf 13221568645)) (node (lf 16845856947) (lf 108856349065236) (lf 16845856947) (lf 16845856947)) (lf 8855486620552901755048) (lf 3408241)) (node (node (lf 7674638256168252850312) (lf 1157559256599134258) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 47834058006599) (lf 97863783039012) (lf 47834058006599) (lf 47834058006599)) (lf 1684412239320891446) (lf 837765192699297838)) (node (node (lf 161631833489447) (lf 1107960283042988040) (lf 161631833489447) (lf 161631833489447)) (node (lf 5436465225) (lf 891810590002561074) (lf 5436465225) (lf 5436465225)) (lf 3162371) (lf 9372026936926361485336)) (node (node (lf 11879686289) (lf 7305793435686459179020) (lf 11879686289) (lf 11879686289)) (lf 14832804045) (lf 3277107) (lf 9298239971626505338924))) (node (node (node (lf 110512261177481) (lf 141296371875848) (lf 110512261177481) (lf 110512261177481)) (node (lf 16980091037) (lf 1098987168514752532) (lf 16980091037) (lf 16980091037)) (lf 13429788193594314407980) (lf 3539321)) (node (node (lf 118209782161559) (lf 141302814326888) (lf 118209782161559) (lf 118209782161559)) (node (lf 57729259986953) (lf 1126008766681628708) (lf 57729259986953) (lf 57729259986953)) (lf 113643749955257345633878072) (lf 1080966172667043898)) (node (node (lf 3959791627) (lf 891787500392595464) (lf 3959791627) (lf 3959791627)) (node (lf 16174948553) (lf 1107993268392394820) (lf 16174948553) (lf 16174948553)) (lf 3547567) (lf 9372026940224896368670)) (node (node (lf 29140480991253) (lf 882783596853755918) (lf 29140480991253) (lf 29140480991253)) (lf 14967038111) (lf 3293509) (lf 9298077843139431333934))) (node (node (node (lf 95117487743109) (lf 1157562552718147598) (lf 95117487743109) (lf 95117487743109)) (node (lf 1564861) (lf 82470620151830) (lf 1564861) (lf 1564861)) (lf 140753663492272) (lf 1143993478645571600)) (node (node (lf 1294492) (lf 639585916293333000) (lf 1294492) (lf 1294492)) (node (lf 1044949476249731208) (lf 1044932977064558630) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1144052860663513274) (lf 1080977167783411779)) (node (node (lf 59926403915789) (lf 76968364245004) (lf 59926403915789) (lf 59926403915789)) (lf 65426915254295) (lf 3375389) (lf 9372062974519473537064)) (node (node (lf 65424633258023) (lf 882783596853903374) (lf 65424633258023) (lf 65424633258023)) (lf 1892581) (lf 3539279) (lf 9372080995515052818484))) (node (node (node (lf 113260302041231) (lf 137449758998564) (lf 113260302041231) (lf 113260302041231)) (node (lf 11953868503918762827842) (lf 9076843001849941131286) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 1675405039931916340) (lf 1116985074618228776)) (node (node (lf 270367) (lf 9224047651573859532808) (lf 270367) (lf 270367)) (node (lf 990906280989720716) (lf 1098987168514752550) (lf 990906280989720716) (lf 990906280989720716)) (lf 115457138711704186634616894) (lf 6641602564839673528336)) (node (node (lf 11812593806) (lf 1044912086343516172) (lf 11812593806) (lf 11812593806)) (lf 5973385241) (lf 3162407) (lf 9150395803058917769260)) (node (node (lf 8120639513) (lf 9002893891570336563214) (lf 8120639513) (lf 8120639513)) (lf 16577781959) (lf 3195235) (lf 9372062992111659581512)))) (node (node (node (node (lf 22541666230281) (lf 9372081032898448162936) (lf 22541666230281) (lf 22541666230281)) (node (lf 8389107765) (lf 135247849357332) (lf 8389107765) (lf 8389107765)) (lf 1925227) (lf 3506545)) (node (node (lf 46732801155093) (lf 1157552660737228868) (lf 46732801155093) (lf 46732801155093)) (node (lf 1468220762757849154) (lf 891820483057057828) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 136905775308983) (lf 1144009971319988270)) (node (node (lf 22542605918217) (lf 801715507710803976) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965261) (lf 9076843017243103920178) (lf 7583965261) (lf 7583965261)) (lf 3227907) (lf 9371720694350722990108)) (node (node (lf 1466419) (lf 9076680866765797359628) (lf 1466419) (lf 1466419)) (lf 14832738461) (lf 3522875) (lf 7896026214343152943150))) (node (node (node (lf 1006739467) (lf 141296639705100) (lf 1006739467) (lf 1006739467)) (node (lf 12819325111) (lf 801723200399769622) (lf 12819325111) (lf 12819325111)) (lf 69826572574767) (lf 3277179)) (node (node (lf 117659959230615) (lf 17247879276) (lf 117659959230615) (lf 117659959230615)) (node (lf 99135754527527676485877768) (lf 7382859812) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1153058410315186360) (lf 927851479636181059)) (node (node (lf 7181131823) (lf 1125974681821495304) (lf 7181131823) (lf 7181131823)) (node (lf 16242098388) (lf 9224480030123436720196) (lf 16242098388) (lf 16242098388)) (lf 3244303) (lf 7379481348182792060968)) (node (node (lf 93091568025198314593337364) (lf 675618011981463566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 778329) (lf 3227975) (lf 9150548926545760272430))) (node (node (node (lf 112711552966797) (lf 141304022384660) (lf 112711552966797) (lf 112711552966797)) (node (lf 1548473) (lf 7231925400095752077334) (lf 1548473) (lf 1548473)) (lf 2007283) (lf 774704902311346204)) (node (node (lf 1286173) (lf 7305550239107557474312) (lf 1286173) (lf 1286173)) (node (lf 15705161932) (lf 1107983372787269670) (lf 15705161932) (lf 15705161932)) (lf 2072701) (lf 131948912263235)) (node (node (lf 11812577420) (lf 1098955282677137420) (lf 11812577420) (lf 11812577420)) (lf 16577716439) (lf 3522845) (lf 8855220876281263800364)) (node (node (lf 65424633159703) (lf 1098956382188912654) (lf 65424633159703) (lf 65424633159703)) (lf 1925351) (lf 3391835) (lf 9371900852629469298742))) (node (node (node (lf 9346855575561) (lf 141300532297766) (lf 9346855575561) (lf 9346855575561)) (node (lf 117111747322053) (lf 97859890626596) (lf 117111747322053) (lf 117111747322053)) (lf 134705544077493) (lf 810742501865848876)) (node (node (lf 1319071) (lf 891787497707962376) (lf 1319071) (lf 1319071)) (node (lf 12322848423588720590862) (lf 7382859814) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 9445881521099733975230) (lf 9371765723749927010320)) (node (node (lf 3288719377) (lf 801717702841647116) (lf 3288719377) (lf 3288719377)) (lf 190221820592219) (lf 3309863) (lf 9297996777246626889772)) (node (node (lf 16711622839) (lf 891790798927478798) (lf 16711622839) (lf 16711622839)) (lf 62129453998121) (lf 3342691) (lf 9372026965513663807564)))) (node (node (node (node (lf 84122371432581) (lf 1157502079175065608) (lf 84122371432581) (lf 84122371432581)) (node (lf 12685107373) (lf 127550328455188) (lf 12685107373) (lf 12685107373)) (lf 8255299691) (lf 3342709)) (node (node (lf 1237015) (lf 1157560357318737988) (lf 1237015) (lf 1237015)) (node (lf 117661570236615) (lf 1098986069003108388) (lf 117661570236615) (lf 117661570236615)) (lf 9372063017957968363702) (lf 1135006070465912884)) (node (node (lf 57727112224777) (lf 7305793433487435923464) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965201) (lf 891820485607211076) (lf 7583965201) (lf 7583965201)) (lf 3293443) (lf 9372080982320913285148)) (node (node (lf 168229171806259) (lf 891789699415851020) (lf 168229171806259) (lf 168229171806259)) (lf 6376087631) (lf 3440961) (lf 837765194242801710))) (node (node (node (lf 15944059559947) (lf 141296640311308) (lf 15944059559947) (lf 15944059559947)) (node (lf 12819292335) (lf 82470754353174) (lf 12819292335) (lf 12819292335)) (lf 13503521126143666798638) (lf 3359103)) (node (node (lf 84628054252200188107210772) (lf 141303619682414) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 128107132035271) (lf 134148204118052) (lf 128107132035271) (lf 128107132035271)) (lf 69827377979451) (lf 1135017065582231619)) (node (node (lf 1342130966160048138) (lf 7231763265011608305676) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 64327135043605) (lf 1126008766681940038) (lf 64327135043605) (lf 64327135043605)) (lf 3457297) (lf 9150368779262130241576)) (node (node (lf 1098981675520925874) (lf 882783596853886990) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 1827025) (lf 3408201) (lf 9150666020136072118318))) (node (node (node (lf 7527046286980976582788) (lf 141297311399958) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 2105529) (lf 8560172038198548529174) (lf 2105529) (lf 2105529)) (lf 2056435) (lf 927828389891956766)) (node (node (lf 990895282853224588) (lf 1098953083653881864) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 59928551661581) (lf 107759387836454) (lf 59928551661581) (lf 59928551661581)) (lf 139105067049149) (lf 1135039055815114819)) (node (node (lf 1433647) (lf 7231799293808627335180) (lf 1433647) (lf 1433647)) (lf 16577650839) (lf 3490079) (lf 6862999537914772619308)) (node (node (lf 135801968418967) (lf 7305712371992677990414) (lf 135801968418967) (lf 135801968418967)) (lf 1925283) (lf 3375457) (lf 9372080996614564446262))) (node (node (node (lf 44531361882121) (lf 17247862822) (lf 44531361882121) (lf 44531361882121)) (node (lf 117111747289221) (lf 7248068644) (lf 117111747289221) (lf 117111747289221)) (lf 9298276040562678857908) (lf 900814488306475052)) (node (node (lf 1466531) (lf 1107960283042971656) (lf 1466531) (lf 1466531)) (node (lf 114912858267791) (lf 135247849963558) (lf 114912858267791) (lf 114912858267791)) (lf 1056895) (lf 6420223625954293252120)) (node (node (lf 3288670225) (lf 76973062012940) (lf 3288670225) (lf 3288670225)) (lf 6241869901) (lf 3195179) (lf 9298077842039919706156)) (node (node (lf 16711622809) (lf 1125977980356362254) (lf 16711622809) (lf 16711622809)) (lf 1621361843598065704) (lf 3178861) (lf 9298239990318203011150))))) (node (node (node (node (node (lf 17314627594) (lf 9372081013107238862932) (lf 17314627594) (lf 17314627594)) (node (lf 11585104751533025091634) (lf 1107967979624251412) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 132506789159081) (lf 3285391)) (node (node (lf 97316511015053) (lf 1157552659529269298) (lf 97316511015053) (lf 97316511015053)) (node (lf 1026937276696404100) (lf 882803388063301668) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 69826975031351) (lf 1080958476085649452)) (node (node (lf 160532187676709) (lf 1044909887320277000) (lf 160532187676709) (lf 160532187676709)) (node (lf 999913480378695822) (lf 9002893911361545863218) (lf 999913480378695822) (lf 999913480378695822)) (lf 2105597) (lf 7379481339386699038744)) (node (node (lf 11879702673) (lf 7305712370893166362636) (lf 11879702673) (lf 11879702673)) (lf 8389369933) (lf 3391789) (lf 1080958476085837868))) (node (node (node (lf 110512261111941) (lf 1157533965012746248) (lf 110512261111941) (lf 110512261111941)) (node (lf 16980091061) (lf 882803388063301652) (lf 16980091061) (lf 16980091061)) (lf 68727060930605) (lf 3424633)) (node (node (lf 1252047979033116695) (lf 1157559257941311558) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 44535120453701) (lf 108859033698340) (lf 44535120453701) (lf 44535120453701)) (lf 66528440393833) (lf 927843783054745658)) (node (node (lf 1044936280432255112) (lf 9224254817156718952456) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 14027432137) (lf 1044942873072304196) (lf 14027432137) (lf 14027432137)) (lf 3449251) (lf 9297942726354516951070)) (node (node (lf 1089973376620322978) (lf 9076842996352382992396) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 6375989279) (lf 3195205) (lf 8855337970971087274030))) (node (node (node (lf 9887797121270329483274) (lf 141296774512654) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 499761) (lf 882787994900414486) (lf 499761) (lf 499761)) (lf 111225898279994892218925104) (lf 774698305241579536)) (node (node (lf 828750302635278472) (lf 1157562559697469558) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1044949476249747652) (lf 1126035154961088548) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 13946297033705294348346) (lf 1144026466477916236)) (node (node (lf 3020201997) (lf 9224011624975863758860) (lf 3020201997) (lf 3020201997)) (node (lf 16443416773) (lf 9224471042715391262824) (lf 16443416773) (lf 16443416773)) (lf 3277079) (lf 9371846801737359360040)) (node (node (lf 65424767508519) (lf 1107963581577854990) (lf 65424767508519) (lf 65424767508519)) (lf 1153043565163184288) (lf 3457357) (lf 9371783757939645825076))) (node (node (node (lf 113810124972175) (lf 17247879204) (lf 113810124972175) (lf 113810124972175)) (node (lf 581699) (lf 9224254824853300346902) (lf 581699) (lf 581699)) (lf 68727597867061) (lf 927833887450095656)) (node (node (lf 86441664369572614550765582) (lf 7231799291609604079624) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14832738501) (lf 1044943972181000230) (lf 14832738501) (lf 14832738501)) (lf 2089087) (lf 6420151563962208682000)) (node (node (lf 61026049777679) (lf 801717702841630732) (lf 61026049777679) (lf 61026049777679)) (lf 5973401625) (lf 3260709) (lf 7896017206044386557996)) (node (node (lf 8120639541) (lf 8560172033800502018062) (lf 8120639541) (lf 8120639541)) (lf 16443547845) (lf 3514795) (lf 9372062984415078187066)))) (node (node (node (node (lf 13221601413) (lf 1144046255204073562) (lf 13221601413) (lf 13221601413)) (node (lf 1126004373065261234) (lf 127550328438804) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 9150634525732254580904) (lf 3441009)) (node (node (lf 7674638256168252833928) (lf 1157560356110778418) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12027664488512367419458) (lf 97863917256740) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 1684415537855774774) (lf 927837185984978990)) (node (node (lf 161631833538599) (lf 1125974681820905480) (lf 161631833538599) (lf 161631833538599)) (node (lf 7583965263) (lf 891810590136778802) (lf 7583965263) (lf 7583965263)) (lf 3187075) (lf 9372080980121890029592)) (node (node (lf 16174686381) (lf 882782500026875916) (lf 16174686381) (lf 16174686381)) (lf 16980353237) (lf 3309875) (lf 9372026947921477763116))) (node (node (node (lf 110512261243017) (lf 141296639574028) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228341791) (lf 127550731649044) (lf 4228341791) (lf 4228341791)) (lf 13429734148749316948012) (lf 3187075)) (node (node (lf 118209782210711) (lf 1157559260223012968) (lf 118209782210711) (lf 118209782210711)) (node (lf 57729259970569) (lf 127550731649060) (lf 57729259970569) (lf 57729259970569)) (lf 136905775554793) (lf 1135009371618508858)) (node (node (lf 7181131821) (lf 9076689871766028861448) (lf 7181131821) (lf 7181131821)) (node (lf 14027399313) (lf 1126007667170312260) (lf 14027399313) (lf 14027399313)) (lf 3383707) (lf 6420241649148895789096)) (node (node (lf 64324987412517) (lf 1098956382188765198) (lf 64324987412517) (lf 64324987412517)) (lf 17114587343) (lf 3342661) (lf 9150512897748741242926))) (node (node (node (lf 112711552868493) (lf 17247862804) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564857) (lf 82470754369558) (lf 1564857) (lf 1564857)) (lf 140753663295664) (lf 927825091357073432)) (node (node (lf 12483543196) (lf 639585916427550728) (lf 12483543196) (lf 12483543196)) (node (lf 15772278989) (lf 97863783039014) (lf 15772278989) (lf 15772278989)) (lf 1144052860663447738) (lf 1135020364117164099)) (node (node (lf 90673421238059478307602444) (lf 801717702841499660) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 65426780905495) (lf 3391773) (lf 9372080988917983051816)) (node (node (lf 65424633258007) (lf 891790796242862094) (lf 65424633258007) (lf 65424633258007)) (lf 1925349) (lf 3391829) (lf 9371846809433940754486))) (node (node (node (lf 113261375783055) (lf 141304022384676) (lf 113261375783055) (lf 113261375783055)) (node (lf 1459208065542299714) (lf 1107967979624972310) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 1675407238955171892) (lf 1134999473396146216)) (node (node (lf 270365) (lf 74769341120520) (lf 270365) (lf 270365)) (node (lf 1695823) (lf 1107994367903711270) (lf 1695823) (lf 1695823)) (lf 115457138711704186097745982) (lf 9297933711458680799248)) (node (node (lf 104465417232526) (lf 76973196214284) (lf 104465417232526) (lf 104465417232526)) (lf 8120901705) (lf 3211559) (lf 9371756731943835041836)) (node (node (lf 12416639157) (lf 9224254820455253835790) (lf 12416639157) (lf 12416639157)) (lf 1908841) (lf 3228003) (lf 9372081006510169096264)))) (node (node (node (node (lf 40133852274697) (lf 141296371245064) (lf 40133852274697) (lf 40133852274697)) (node (lf 8389107757) (lf 97859890626580) (lf 8389107757) (lf 8389107757)) (lf 7449976939) (lf 3178869)) (node (node (lf 46732801187861) (lf 141300398391364) (lf 46732801187861) (lf 46732801187861)) (node (lf 118211393167559) (lf 1044942872669356068) (lf 118211393167559) (lf 118211393167559)) (lf 140204310192311) (lf 900818886352986164)) (node (node (lf 57727112241189) (lf 801715507845021704) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436448785) (lf 1098976173398802482) (lf 5436448785) (lf 5436448785)) (lf 3252619) (lf 9371765730346996776988)) (node (node (lf 1378133375436881971) (lf 9224254819355742208012) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 16980353181) (lf 3350935) (lf 8855256906177794457646))) (node (node (node (lf 106507) (lf 882782501436162060) (lf 106507) (lf 106507)) (node (lf 12819325103) (lf 882787994900398102) (lf 12819325103) (lf 12819325103)) (lf 62129856700463) (lf 3391869)) (node (node (lf 13745439023113) (lf 141303619682412) (lf 13745439023113) (lf 13745439023113)) (node (lf 99135754527527676485861384) (lf 134148204101668) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1153058410180968632) (lf 109957203165251)) (node (node (lf 7181033483) (lf 639588115316588556) (lf 7181033483) (lf 7181033483)) (node (lf 1982676) (lf 1044943972449714246) (lf 1982676) (lf 1982676)) (lf 3375377) (lf 7600842277067709333544)) (node (node (lf 134702591025331) (lf 7231799294908138962958) (lf 134702591025331) (lf 134702591025331)) (lf 778321) (lf 3260743) (lf 9371909855430677545006))) (node (node (node (lf 918828891648401540) (lf 141297310810134) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1548465) (lf 8560090973405255712790) (lf 1548465) (lf 1548465)) (lf 16443662515) (lf 918820090991370268)) (node (node (lf 10478164998020239958036) (lf 8559928836122088685576) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1917132) (lf 1125997771565187110) (lf 1917132) (lf 1917132)) (lf 68727732084845) (lf 138546787336259)) (node (node (lf 103365905588364) (lf 1125976880844013580) (lf 103365905588364) (lf 103365905588364)) (lf 14967038103) (lf 3359007) (lf 9297942734051098345516)) (node (node (lf 135802102669491) (lf 1107963581577871374) (lf 135802102669491) (lf 135802102669491)) (lf 1990887) (lf 3490139) (lf 1144014369366687798))) (node (node (node (lf 26939175854093) (lf 127550328455201) (lf 26939175854093) (lf 26939175854093)) (node (lf 112713432342661) (lf 107756703236132) (lf 112713432342661) (lf 112713432342661)) (lf 9298276040563618513108) (lf 810742495423397932)) (node (node (lf 1319069) (lf 1044909887320260616) (lf 1319069) (lf 1319069)) (node (lf 100949364644900102929432590) (lf 134148204101670) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1153061709118423230) (lf 9371864802941729341456)) (node (node (lf 7583703087) (lf 882782497342275596) (lf 7583703087) (lf 7583703087)) (lf 1558312547588472923) (lf 3326247) (lf 9371783753541599313964)) (node (node (lf 12416622761) (lf 9224263827654508593166) (lf 12416622761) (lf 12416622761)) (lf 66527500509225) (lf 3178857) (lf 9372062994310682837068)))) (node (node (node (node (lf 92918464454789) (lf 74775447896072) (lf 92918464454789) (lf 92918464454789)) (node (lf 12685107357) (lf 7248068628) (lf 12685107357) (lf 12685107357)) (lf 909419) (lf 3211639)) (node (node (lf 30238650343447) (lf 1157562556342026308) (lf 30238650343447) (lf 30238650343447)) (node (lf 126457663258823) (lf 1107993268392067108) (lf 126457663258823) (lf 126457663258823)) (lf 9372063017957968232630) (lf 927841584031490102)) (node (node (lf 89464347826477860678582280) (lf 8560172030501967134728) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027448525) (lf 891820485741428804) (lf 14027448525) (lf 14027448525)) (lf 3318163) (lf 6420241643651337650206)) (node (node (lf 102816619602099) (lf 9002902897670079692812) (lf 102816619602099) (lf 102816619602099)) (lf 8523604059) (lf 3473729) (lf 8855274920576303972398))) (node (node (node (lf 24740957921293) (lf 1157559254048997388) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819292319) (lf 1098960780235407382) (lf 12819292319) (lf 12819292319)) (lf 13503584176538449985582) (lf 3383707)) (node (node (lf 84628054252200188107210760) (lf 141303753916526) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 114912455614601) (lf 135247849963556) (lf 114912455614601) (lf 114912455614601)) (lf 68727732002875) (lf 1144024264971190339)) (node (node (lf 1342130966965354506) (lf 7305550241306580729868) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 12544308438262711230532) (lf 1098987168515080262) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3490065) (lf 9297942731852075089960)) (node (node (lf 134152768102578) (lf 891790796242845710) (lf 134152768102578) (lf 134152768102578)) (lf 2105567) (lf 3424585) (lf 9298239972726016966702))) (node (node (node (lf 1171471) (lf 1157562553255018518) (lf 1171471) (lf 1171471)) (node (lf 2105521) (lf 882787997585014806) (lf 2105521) (lf 2105521)) (lf 16846315699) (lf 1144001175226966046)) (node (node (lf 1302559) (lf 1125974681820758024) (lf 1302559) (lf 1302559)) (node (lf 12249052440094493409292) (lf 107759522054182) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 1153060609606975708) (lf 1144046257687216240)) (node (node (lf 4228243495) (lf 7305586270103599759372) (lf 4228243495) (lf 4228243495)) (lf 1108007568553853078) (lf 3522847) (lf 7379508371979579588652)) (node (node (lf 855785096552530070) (lf 8560090969007209201678) (lf 855785096552530070) (lf 855785096552530070)) (lf 1990819) (lf 3408225) (lf 8855364999165921312826))) (node (node (node (lf 82209907429036952849072140) (lf 17247879206) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 125907840311429) (lf 7382286372) (lf 125907840311429) (lf 125907840311429)) (lf 2023543) (lf 918828887084392492)) (node (node (lf 29140078370853) (lf 1125974681820889096) (lf 29140078370853) (lf 29140078370853)) (node (lf 14966972615) (lf 137447141654566) (lf 14966972615) (lf 14966972615)) (lf 1056893) (lf 6641602569237720039448)) (node (node (lf 7583703081) (lf 1098955282677284876) (lf 7583703081) (lf 7583703081)) (lf 8389369947) (lf 3244331) (lf 9371864818334892130348)) (node (node (lf 1531963) (lf 1125977980356378638) (lf 1531963) (lf 1531963)) (lf 128108608430249) (lf 3195245) (lf 9372026966613175435342))))) (node (node (node (node (node (lf 1327236) (lf 9372026971011221946454) (lf 1327236) (lf 1327236)) (node (lf 12685107379) (lf 2550431764) (lf 12685107379) (lf 12685107379)) (lf 9150666052579048063176) (lf 3342703)) (node (node (lf 114908697059465) (lf 141299190431794) (lf 114908697059465) (lf 114908697059465)) (node (lf 1026937276964839556) (lf 891810587452260388) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1684415537923154006) (lf 1135001672419401772)) (node (node (lf 1324087980348211239) (lf 74774038757384) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1712209) (lf 9076680887656518287410) (lf 1712209) (lf 1712209)) (lf 2105593) (lf 9371765728147973521432)) (node (node (lf 16174686383) (lf 801717706868277260) (lf 16174686383) (lf 16174686383)) (lf 6241755165) (lf 3162419) (lf 1135001672419590188))) (node (node (node (lf 92919001391241) (lf 1157552656710696968) (lf 92919001391241) (lf 92919001391241)) (node (lf 12684992669) (lf 891810587452260372) (lf 12684992669) (lf 12684992669)) (lf 62129722466349) (lf 3449251)) (node (node (lf 100615985504407) (lf 1157562556476244038) (lf 100615985504407) (lf 100615985504407)) (node (lf 57729259987013) (lf 1098987168514752548) (lf 57729259987013) (lf 57729259987013)) (lf 113643749955258445950812216) (lf 102260621729850)) (node (node (lf 3154485259) (lf 8560181037701221892104) (lf 3154485259) (lf 3154485259)) (node (lf 16174948557) (lf 9224416979728653418564) (lf 16174948557) (lf 16174948557)) (lf 3482023) (lf 1080950779504443422)) (node (node (lf 1482805) (lf 78067875872782) (lf 1482805) (lf 1482805)) (lf 14967038159) (lf 3227973) (lf 9150485876150976970798))) (node (node (node (lf 9887797121271134789642) (lf 141296774529038) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1056817) (lf 891795194289373206) (lf 1056817) (lf 1056817)) (lf 132506789224625) (lf 810727102260609040)) (node (node (lf 101165808427144) (lf 6567671468958578475016) (lf 101165808427144) (lf 101165808427144)) (node (lf 936859236700815496) (lf 882803388063301670) (lf 936859236700815496) (lf 936859236700815496)) (lf 13946306040904549089338) (lf 1144026463994478659)) (node (node (lf 7315234853) (lf 675616911396077580) (lf 7315234853) (lf 7315234853)) (node (lf 134155184283844) (lf 137447141654636) (lf 134155184283844) (lf 134155184283844)) (lf 3408153) (lf 9371864816135868874792)) (node (node (lf 34638307680295) (lf 1125977980355772430) (lf 34638307680295) (lf 34638307680295)) (lf 876611) (lf 3539277) (lf 9371864822732938641460))) (node (node (node (lf 113811198828687) (lf 141303619682340) (lf 113811198828687) (lf 113811198828687)) (node (lf 1613893) (lf 891795196839772182) (lf 1613893) (lf 1613893)) (lf 66528305913909) (lf 92365017079848)) (node (node (lf 10671546511) (lf 675614718278418440) (lf 10671546511) (lf 10671546511)) (node (lf 13758931085) (lf 108858899480614) (lf 13758931085) (lf 13758931085)) (lf 69827243729007) (lf 9371648630159615164432)) (node (node (lf 104465417232526) (lf 882782497342259212) (lf 104465417232526) (lf 104465417232526)) (lf 5973385289) (lf 3309861) (lf 810742496966901804)) (node (node (lf 3825541145) (lf 882783599538503694) (lf 3825541145) (lf 3825541145)) (lf 16577798375) (lf 3539297) (lf 9371864833728054919240)))) (node (node (node (node (lf 107761535877253) (lf 9372063014101892137072) (lf 107761535877253) (lf 107761535877253)) (node (lf 1548349) (lf 7248052244) (lf 1548349) (lf 1548349)) (lf 9150666052579047833768) (lf 3457393)) (node (node (lf 29139004497941) (lf 1157562555134066738) (lf 29139004497941) (lf 29139004497941)) (node (lf 1468216364308684866) (lf 1107983372787269668) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 140204444672243) (lf 95663551963182)) (node (node (lf 1384489) (lf 7231925392399170682888) (lf 1384489) (lf 1384489)) (node (lf 5436465169) (lf 9002902918560800620594) (lf 5436465169) (lf 5436465169)) (lf 3195139) (lf 6641602571436743295004)) (node (node (lf 16174686377) (lf 882782500161093644) (lf 16174686377) (lf 16174686377)) (lf 14832803997) (lf 3326259) (lf 9298276000423524368428))) (node (node (node (lf 900812294115631236) (lf 1157507577001721868) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8523341883) (lf 7382859796) (lf 8523341883) (lf 8523341883)) (lf 13429788191944845393964) (lf 3219847)) (node (node (lf 100066162573463) (lf 1157560359734657128) (lf 100066162573463) (lf 100066162573463)) (node (lf 99135164195684672269221896) (lf 1099005860212703268) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 136905775456441) (lf 1135009369000796218)) (node (node (lf 7181017099) (lf 9224263824355973709832) (lf 7181017099) (lf 7181017099)) (node (lf 16174948497) (lf 1107993268392411204) (lf 16174948497) (lf 16174948497)) (lf 3178765) (lf 6641602578033813061672)) (node (node (lf 64324987412501) (lf 1107963581577723918) (lf 64324987412501) (lf 64324987412501)) (lf 14966972575) (lf 3162439) (lf 9298086850338686091310))) (node (node (node (lf 112710479093893) (lf 17247879188) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564849) (lf 1098960780235423766) (lf 1564849) (lf 1564849)) (lf 1153054011328954544) (lf 1143997876692082712)) (node (node (lf 1523868) (lf 6567680476157833232392) (lf 1523868) (lf 1523868)) (node (lf 15705161932) (lf 97863917256742) (lf 15705161932) (lf 15705161932)) (lf 1135045111048913082) (lf 1144027563506122819)) (node (node (lf 103365905588364) (lf 882782497342128140) (lf 103365905588364) (lf 103365905588364)) (lf 12617996333166656798742) (lf 3440925) (lf 6641611587432091074604)) (node (node (lf 34638307581975) (lf 78072573640718) (lf 34638307581975) (lf 34638307581975)) (lf 1990885) (lf 3359063) (lf 9371864823832450269238))) (node (node (node (lf 113261375897743) (lf 141299189956646) (lf 113261375897743) (lf 113261375897743)) (node (lf 1459212463588810818) (lf 1125982378402889750) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 139104664576213) (lf 1144006672785104936)) (node (node (lf 270361) (lf 801715503818375176) (lf 270361) (lf 270361)) (node (lf 61028197523471) (lf 1126008766681628710) (lf 61028197523471) (lf 61028197523471)) (lf 115457138711701987074490430) (lf 9371720687753653223440)) (node (node (lf 12752117902) (lf 1098955282677268492) (lf 12752117902) (lf 12752117902)) (lf 5973286937) (lf 3227943) (lf 9371765739143089799212)) (node (node (lf 12416639145) (lf 8560181040999756775438) (lf 12416639145) (lf 12416639145)) (lf 66528037642313) (lf 3260771) (lf 1080976068271882316)))) (node (node (node (node (lf 40134926016521) (lf 17247862817) (lf 40134926016521) (lf 40134926016521)) (node (lf 8389107741) (lf 107756703236116) (lf 8389107741) (lf 8389107741)) (lf 8255283307) (lf 3277173)) (node (node (lf 1243039680132481045) (lf 107759522054177) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 127007486189767) (lf 107759387836452) (lf 127007486189767) (lf 127007486189767)) (lf 135805189939383) (lf 918833285130903604)) (node (node (lf 57728185999399) (lf 9002812823478508863496) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965257) (lf 1107983372787761202) (lf 7583965257) (lf 7583965257)) (lf 3260675) (lf 9371864809538799108124)) (node (node (lf 168228903354419) (lf 8560181039900245147660) (lf 168228903354419) (lf 168228903354419)) (lf 1826911) (lf 3375425) (lf 9150404811357684154414))) (node (node (node (lf 122891) (lf 1157552656979132428) (lf 122891) (lf 122891)) (node (lf 12819325087) (lf 891795194289356822) (lf 12819325087) (lf 12819325087)) (lf 69826438094895) (lf 3416479)) (node (node (lf 31337759301653) (lf 141303753916524) (lf 31337759301653) (lf 31337759301653)) (node (lf 114912455614661) (lf 135247849947172) (lf 114912455614661) (lf 114912455614661)) (lf 2056315) (lf 1080973869248479299)) (node (node (lf 7181131787) (lf 639588115450806284) (lf 7181131787) (lf 7181131787)) (node (lf 1982678) (lf 1044943972583931974) (lf 1982678) (lf 1982678)) (lf 3408145) (lf 783718700179374120)) (node (node (lf 134702859460787) (lf 78067876003854) (lf 134702859460787) (lf 134702859460787)) (lf 106390194915959185433296928) (lf 3293511) (lf 1135002771931217966))) (node (node (node (lf 918828892453732493) (lf 1157552657650221078) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 2105533) (lf 801723204426416150) (lf 2105533) (lf 2105533)) (lf 2023667) (lf 1144000075715338268)) (node (node (lf 10478164998020239958028) (lf 74769340989448) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1917134) (lf 891820483057057830) (lf 1917134) (lf 1917134)) (lf 68727732019261) (lf 139646433181763)) (node (node (lf 12617883788) (lf 675616912469835788) (lf 12617883788) (lf 12617883788)) (lf 16577650887) (lf 3408159) (lf 9371729710346070769708)) (node (node (lf 105015642841239) (lf 1125977980355788814) (lf 105015642841239) (lf 105015642841239)) (lf 1892515) (lf 3539291) (lf 9372026953419035902006))) (node (node (node (lf 44531361898509) (lf 127552006717478) (lf 44531361898509) (lf 44531361898509)) (node (lf 117111478853765) (lf 108856349081636) (lf 117111478853765) (lf 117111478853765)) (lf 9298276040563618513076) (lf 837764099630121004)) (node (node (lf 1319065) (lf 74774038741000) (lf 1319065) (lf 1319065)) (node (lf 14027448519) (lf 135247849947174) (lf 14027448519) (lf 14027448519)) (lf 1153061708849987774) (lf 9372026932528314974224)) (node (node (lf 3288702993) (lf 891789696731234316) (lf 3288702993) (lf 3288702993)) (lf 1558312547588472923) (lf 3522857) (lf 9371846803936382615596)) (node (node (lf 12416524441) (lf 9224416950041839468558) (lf 12416524441) (lf 12416524441)) (lf 1621361844068098120) (lf 3211625) (lf 9372081008709192351820)))) (node (node (node (node (lf 110510650499205) (lf 141296371138568) (lf 110510650499205) (lf 110510650499205)) (node (lf 16980091067) (lf 7382286356) (lf 16980091067) (lf 16980091067)) (lf 1007723) (lf 3252619)) (node (node (lf 47830836387863) (lf 1157552660871446598) (lf 47830836387863) (lf 47830836387863)) (node (lf 126458200129735) (lf 1126007667169984548) (lf 126458200129735) (lf 126458200129735)) (lf 9150697582724241866934) (lf 1144014371850010678)) (node (node (lf 101166882300040) (lf 882780301003620360) (lf 101166882300040) (lf 101166882300040)) (node (lf 14027448521) (lf 9002902928456405270596) (lf 14027448521) (lf 14027448521)) (lf 3326211) (lf 6641602572536254922782)) (node (node (lf 133603213615283) (lf 9076689873965052117004) (lf 133603213615283) (lf 133603213615283)) (lf 6376087583) (lf 3522881) (lf 9150422825756193669166))) (node (node (node (lf 42333143965709) (lf 141296773939214) (lf 42333143965709) (lf 42333143965709)) (node (lf 17114325175) (lf 1107967979624366102) (lf 17114325175) (lf 17114325175)) (lf 1974385) (lf 3408255)) (node (node (lf 84628054252200188107194376) (lf 141304022384750) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 128106595147913) (lf 137447141654564) (lf 128106595147913) (lf 128106595147913)) (lf 68727731871803) (lf 112156226453571)) (node (node (lf 1342130966965370890) (lf 8559928838321111941132) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 102762974726248130400518164) (lf 1126008766681956422) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3522833) (lf 9371729708147047514152)) (node (node (lf 134153036538034) (lf 1044913185855143950) (lf 134153036538034) (lf 134153036538034)) (lf 1810641) (lf 3457353) (lf 9372026949020989390894))) (node (node (node (lf 43432789811215) (lf 17247289380) (lf 43432789811215) (lf 43432789811215)) (node (lf 2105505) (lf 882787997719232534) (lf 2105505) (lf 2105505)) (lf 1990835) (lf 774711499381112872)) (node (node (lf 10551816850933027094542) (lf 675614713312362504) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 100344827939109294114897932) (lf 1098986069003108390) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1153060609606975676) (lf 1144046255204073539)) (node (node (lf 3154436111) (lf 675616917301673996) (lf 3154436111) (lf 3154436111)) (lf 5973401685) (lf 3178789) (lf 7527082324569524437036)) (node (node (lf 1107989974287311026) (lf 801718806245687310) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 1089999768121016482) (lf 3440993) (lf 9371873833230728282170))) (node (node (node (lf 82209907429036952849072136) (lf 141303753916454) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1026937276964864197) (lf 134148203528228) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 69827109511255) (lf 927836086473351212)) (node (node (lf 1315079681447624741) (lf 801715503818391560) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13893165199) (lf 1126034055449444390) (lf 13893165199) (lf 13893165199)) (lf 1056889) (lf 7822194189957278826520)) (node (node (lf 7583703057) (lf 1107962482066243596) (lf 7583703057) (lf 7583703057)) (lf 6241869853) (lf 3260715) (lf 8855364991469339918380)) (node (node (lf 8254890043) (lf 82465788182548) (lf 8254890043) (lf 8254890043)) (lf 128108474212521) (lf 3244397) (lf 9372062995410194464846))))) (node (node (node (node (node (lf 9463472261) (lf 9372081014206750490710) (lf 9463472261) (lf 9463472261)) (node (lf 12819325107) (lf 107756703219732) (lf 12819325107) (lf 12819325107)) (lf 9150666052579048063144) (lf 3375473)) (node (node (lf 7674638256168252850316) (lf 141299190448178) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1630279) (lf 1044932977064558628) (lf 1630279) (lf 1630279)) (lf 1684415537923153974) (lf 1144008871808360492)) (node (node (lf 161631296618535) (lf 1098953083654029320) (lf 161631296618535) (lf 161631296618535)) (node (lf 5436465229) (lf 9224254840246463135794) (lf 5436465229) (lf 5436465229)) (lf 2105585) (lf 9371864807339775852568)) (node (node (lf 11879686313) (lf 9002812825677532119052) (lf 11879686313) (lf 11879686313)) (lf 8389369885) (lf 3195187) (lf 1144008871808548908))) (node (node (node (lf 110511187435657) (lf 141296371859464) (lf 110511187435657) (lf 110511187435657)) (node (lf 16980091053) (lf 108859033698324) (lf 16980091053) (lf 16980091053)) (lf 68726792233005) (lf 3506553)) (node (node (lf 118208171548823) (lf 141302814310504) (lf 118208171548823) (lf 118208171548823)) (node (lf 40136939708425) (lf 1107994367903711268) (lf 40136939708425) (lf 40136939708425)) (lf 113643749955258445145505848) (lf 1080966176089964602)) (node (node (lf 7181033517) (lf 891787500258377736) (lf 7181033517) (lf 7181033517)) (node (lf 14027432081) (lf 107759522381892) (lf 14027432081) (lf 14027432081)) (lf 3514795) (lf 9298239963929923944478)) (node (node (lf 33538661834789) (lf 801718802353127438) (lf 33538661834789) (lf 33538661834789)) (lf 17114587351) (lf 3260741) (lf 9371846805035894243374))) (node (node (node (lf 86321394720901) (lf 1157560353694859278) (lf 86321394720901) (lf 86321394720901)) (node (lf 96718788214909369626001440) (lf 1044917583901671446) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 140753663492304) (lf 927820693310562320)) (node (node (lf 12483543196) (lf 7231754255613330292744) (lf 12483543196) (lf 12483543196)) (node (lf 1044949476249747592) (lf 891810587452260390) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1144052860663513322) (lf 113255738097731)) (node (node (lf 7315234829) (lf 76968230027276) (lf 7315234829) (lf 7315234829)) (node (lf 1761367) (lf 1126035154961088622) (lf 1761367) (lf 1761367)) (lf 3424537) (lf 9372026945722454507560)) (node (node (lf 30239992635415) (lf 801718802353274894) (lf 30239992635415) (lf 30239992635415)) (lf 23757406274) (lf 3359055) (lf 9372026952319524274228))) (node (node (node (lf 95668115996815) (lf 141303753916452) (lf 95668115996815) (lf 95668115996815)) (node (lf 46734412161093) (lf 9224263832052555104278) (lf 46734412161093) (lf 46734412161093)) (lf 1675407239156768820) (lf 1080956277062393896)) (node (node (lf 8191210140627843072142) (lf 9002686722688942260232) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14832738445) (lf 108859033698342) (lf 14832738445) (lf 14832738445)) (lf 69827243728991) (lf 6420223621556246741008)) (node (node (lf 12752126127) (lf 891789696731217932) (lf 12752126127) (lf 12752126127)) (lf 8120901717) (lf 3326245) (lf 8855247897879028072492)) (node (node (lf 8120639529) (lf 882783599672721422) (lf 8120639529) (lf 8120639529)) (lf 15638257863) (lf 3162467) (lf 9372026963314640552008)))) (node (node (node (node (lf 1122313) (lf 9372081028500401651824) (lf 1122313) (lf 1122313)) (node (lf 4094124061) (lf 7382269972) (lf 4094124061) (lf 4094124061)) (lf 9150666052578913616040) (lf 3482023)) (node (node (lf 46731190542357) (lf 1157533969039278148) (lf 46731190542357) (lf 46731190542357)) (node (lf 1468220762355195970) (lf 1125997771565187108) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 140204444672215) (lf 1135002771931029550)) (node (node (lf 26940786663461) (lf 7305712368694143107080) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436448841) (lf 1044932977467654194) (lf 5436448841) (lf 5436448841)) (lf 3219847) (lf 9297933718055750565916)) (node (node (lf 16174686353) (lf 9002893890470824935436) (lf 16174686353) (lf 16174686353)) (lf 16980353229) (lf 3391797) (lf 9372080991117006307372))) (node (node (node (lf 900812294652559497) (lf 88520081571852) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4228309023) (lf 1126034055449444372) (lf 4228309023) (lf 4228309023)) (lf 69826572574799) (lf 3244411)) (node (node (lf 117658348617879) (lf 1157562558757945448) (lf 117658348617879) (lf 117658348617879)) (node (lf 99135754491495030974873608) (lf 1126027458379579428) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 1153058410315284664) (lf 1144016568389754938)) (node (node (lf 3959808011) (lf 9076842994153359736840) (lf 3959808011) (lf 3959808011)) (node (lf 1753300) (lf 1126007667170328644) (lf 1753300) (lf 1753300)) (lf 3293453) (lf 6862972514117985091624)) (node (node (lf 64324987297813) (lf 675618011847245838) (lf 64324987297813) (lf 64324987297813)) (lf 17114587295) (lf 3211591) (lf 9371873826633658515502))) (node (node (node (lf 112711552835717) (lf 141303619682324) (lf 112711552835717) (lf 112711552835717)) (node (lf 2105535) (lf 1125982378402299926) (lf 2105535) (lf 2105535)) (lf 16577896691) (lf 774708756574732316)) (node (node (lf 1523870) (lf 7231763262812585050120) (lf 1523870) (lf 1523870)) (node (lf 1687756) (lf 1098976173398310950) (lf 1687756) (lf 1687756)) (lf 1144052310303654074) (lf 1144030862041055299)) (node (node (lf 12617908397) (lf 891789696731086860) (lf 12617908397) (lf 12617908397)) (lf 14967038151) (lf 3473693) (lf 7600842279266732589100)) (node (node (lf 65425170161703) (lf 78072707858446) (lf 65425170161703) (lf 65425170161703)) (lf 1876131) (lf 3359067) (lf 9371873831031705026614))) (node (node (node (lf 1187857) (lf 141300398063654) (lf 1187857) (lf 1187857)) (node (lf 1459212463857246274) (lf 9076897045045469675542) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 139104933028053) (lf 783720897659125804)) (node (node (lf 270353) (lf 882780298319003656) (lf 270353) (lf 270353)) (node (lf 12322920488879407095878) (lf 1126027458379579430) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 1153061709118619870) (lf 7379481334988652527632)) (node (node (lf 3288719405) (lf 1125976880844144652) (lf 3288719405) (lf 3288719405)) (lf 8120901657) (lf 3260711) (lf 837764094731173932)) (node (node (lf 12416639129) (lf 891790798793261070) (lf 12416639129) (lf 12416639129)) (lf 66528037642281) (lf 3309923) (lf 1135019264605634636)))) (node (node (node (node (lf 40134926082057) (lf 17247879201) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685107381) (lf 108856349081620) (lf 12685107381) (lf 12685107381)) (lf 893035) (lf 3309941)) (node (node (lf 1243039680132513813) (lf 141300398407748) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 127008023060679) (lf 107759522054180) (lf 127008023060679) (lf 127008023060679)) (lf 9372063017957968363734) (lf 1080962874132160564)) (node (node (lf 57727112241161) (lf 9224173752363426136072) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436416017) (lf 8560181070686570725444) (lf 5436416017) (lf 5436416017)) (lf 3285391) (lf 9372026939125384740892)) (node (node (lf 168229171789875) (lf 891789699281633292) (lf 168229171789875) (lf 168229171789875)) (lf 6376087639) (lf 3408193) (lf 7600896323561772761134))) (node (node (node (lf 1155085) (lf 141296640294924) (lf 1155085) (lf 1155085)) (node (lf 17114325179) (lf 1044917583901655062) (lf 17114325179) (lf 17114325179)) (lf 13503584177088541573166) (lf 3473789)) (node (node (lf 48932092846101) (lf 141304022384748) (lf 48932092846101) (lf 48932092846101)) (node (lf 128106595147973) (lf 137447141638180) (lf 128106595147973) (lf 128106595147973)) (lf 69827377979483) (lf 1117002666804314179)) (node (node (lf 1342130966965370924) (lf 6567680478356856487948) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1744981) (lf 108859034009670) (lf 1744981) (lf 1744981)) (lf 3440913) (lf 8855220874082240544808)) (node (node (lf 103366442524850) (lf 801718802353258510) (lf 103366442524850) (lf 103366442524850)) (lf 1827037) (lf 3342663) (lf 1144009971320176686))) (node (node (node (lf 918828892453707908) (lf 141297311383574) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1515697) (lf 7305793441184017317910) (lf 1515697) (lf 1515697)) (lf 16577880243) (lf 774706001822973982)) (node (node (lf 14832345229) (lf 801715503818244104) (lf 14832345229) (lf 14832345229)) (node (lf 1679437) (lf 1044942872669356070) (lf 1679437) (lf 1679437)) (lf 114852675792886373586534460) (lf 1117024657037197379)) (node (node (lf 103365905588364) (lf 6567716507153875517452) (lf 103365905588364) (lf 103365905588364)) (lf 14430036119) (lf 3473695) (lf 6715425585324827770924)) (node (node (lf 135802505322675) (lf 7231925395697705566222) (lf 135802505322675) (lf 135802505322675)) (lf 1990891) (lf 3318163) (lf 9372062982216054931510))) (node (node (node (lf 26939175854089) (lf 141302814277670) (lf 26939175854089) (lf 26939175854089)) (node (lf 125908377247941) (lf 127550328455204) (lf 125908377247941) (lf 125908377247941)) (lf 9298276040563618382004) (lf 837764093187670060)) (node (node (lf 1319057) (lf 74774172958728) (lf 1319057) (lf 1319057)) (node (lf 14027448463) (lf 134148204118054) (lf 14027448463) (lf 14027448463)) (lf 2105473) (lf 9372080975723843518480)) (node (node (lf 7583703085) (lf 1044912086343532556) (lf 7583703085) (lf 7583703085)) (lf 190223699640411) (lf 3162411) (lf 918828888023990316)) (node (node (lf 16711622825) (lf 1098956382189486094) (lf 16711622825) (lf 16711622825)) (lf 1621357445551554600) (lf 3342697) (lf 9150666037728258162766)))) (node (node (node (node (lf 92919001325701) (lf 141296371286024) (lf 92919001325701) (lf 92919001325701)) (node (lf 12685058221) (lf 135247849373716) (lf 12685058221) (lf 12685058221)) (lf 2056427) (lf 3277175)) (node (node (lf 47832447000599) (lf 141300532609094) (lf 47832447000599) (lf 47832447000599)) (node (lf 126458200178887) (lf 1044943972181000228) (lf 126458200178887) (lf 126458200178887)) (lf 9372063017957162926262) (lf 1144014369366499382)) (node (node (lf 127555698294953) (lf 882780301137838088) (lf 127555698294953) (lf 127555698294953)) (node (lf 16174948559) (lf 9076689904751377694788) (lf 16174948559) (lf 16174948559)) (lf 3350935) (lf 9371720695450234617886)) (node (node (lf 1089971177462849698) (lf 9224263826554996965388) (lf 1089971177462849698) (lf 1089971177462849698)) (lf 6376054863) (lf 3547567) (lf 9297996778346138517550))) (node (node (node (lf 42334217707533) (lf 1157522970298957838) (lf 42334217707533) (lf 42334217707533)) (node (lf 17114325167) (lf 1125982378402283542) (lf 17114325167) (lf 17114325167)) (lf 62129856946281) (lf 3506559)) (node (node (lf 87971199107208) (lf 1157560360539963508) (lf 87971199107208) (lf 87971199107208)) (node (lf 128107132035269) (lf 1108019656671526948) (lf 128107132035269) (lf 128107132035269)) (lf 69827243499579) (lf 1080976068271767619)) (node (node (lf 1417261) (lf 639588120148426764) (lf 1417261) (lf 1417261)) (node (lf 14832804037) (lf 9224471024023693590598) (lf 14832804037) (lf 14832804037)) (lf 3293461) (lf 9371765736944066543656)) (node (node (lf 134153036562613) (lf 78072573624334) (lf 134153036562613) (lf 134153036562613)) (lf 2105565) (lf 3490121) (lf 9372062977818008420398))) (node (node (node (lf 43433863667727) (lf 141302814277668) (lf 43433863667727) (lf 43433863667727)) (node (lf 9445588753034933305504) (lf 9002893895968383074326) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 2007157) (lf 810740296400142376)) (node (node (lf 10551960982613844549654) (lf 675614713446580232) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 14027432133) (lf 1107993268392067110) (lf 14027432133) (lf 14027432133)) (lf 1153060609606779068) (lf 1144052854756982908)) (node (node (lf 7449468967) (lf 9002686724887965515788) (lf 7449468967) (lf 7449468967)) (lf 5973401673) (lf 3195173) (lf 7600869300864496861228)) (node (node (lf 1107989974287310998) (lf 9002812826777043746830) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 16443580645) (lf 3473761) (lf 1080966172667232314))) (node (node (node (lf 82209907429036952849055752) (lf 141304022384678) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 954875284611965060) (lf 135247849373732) (lf 954875284611965060) (lf 954875284611965060)) (lf 69827109511223) (lf 954857689941966892)) (node (node (lf 160531650773029) (lf 882780298319020040) (lf 160531650773029) (lf 160531650773029)) (node (lf 14966972559) (lf 7305793456577180106802) (lf 14966972559) (lf 14966972559)) (lf 1056881) (lf 9297933715856727310360)) (node (node (lf 11879702701) (lf 1125976880844161036) (lf 11879702701) (lf 11879702701)) (lf 8389369941) (lf 3309867) (lf 9298086849239174463532)) (node (node (lf 8254906427) (lf 82465922400276) (lf 8254906427) (lf 8254906427)) (lf 136905372803273) (lf 3211631) (lf 9372081009808703979598))))))
set_option maxRecDepth 524288 in
private def p18154 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x212c06287050166215c1ab80b0867b020400785070a0a0f041df833d06fe09c41648b99080e0f7c1a2437f8a02141c3ea833d0e7e020400785030fb2097412c837f084630143b6437f8a0614043ec85050fae1f4423085070faa0cf439f83ef114e22cc1ef8bd4867b020400785010d3a0f0419e83eb059209cc002433d867a0dfc45988a707fa0fec5eac5050a061f3e228847287f70cf445383fd07f60dfc4598081001e140434e825d04b22f5442580c50e0a114405983dd10ae0b2c5f1437f8a0214143eb85030fb20efc22f84610fa209c41a2433d8102003c28085070faa140c3ec83c1077e108c608876d18021bc419e82e9059200dc02883eb0e26172c3e88c030f9e0dfa601c081001e140428287d704ba09641b78c0286ff140c28087d9042a0e1c07785050fae13dc1bf45cb8a0614043ec8215070e03bc28287d709ee11841b3837f8952304c310433d8a02141c3ea85030fb2108c3b68c110102003c28287d709ee0efc12e825904aa099413887d108c20d9c1bf8c0b07d612a431085210b960cf40628705011e3022605c081001e096c12c81228103140428287d70a0e1f5412d825901020fac1f7873f1816048a607c5010a0e1f5428187d9084220dc01e8c0e9817140428387d50a0a1f5c04083ef0e7e008c6054c0f97e61c4a606c25b04aa055a605c5010d3a0012040c5010a0e1f5428187d907820efc040842308421db43e68c11181e3034174803700960144378871301de05f41c38215181614d4609c5210a960352608c5010a0a1f5c12e825903d2304c6014c0f8a0214143eb87d106ce140c3ec84610a0e1f5404084210f9a108c3b684f704b6095425486230a4614dc6078c010de205f46084c0f8a0214143eb87d106ce140c3ec846109ee12a431185230a6e141c3ea808108421f34211876d04b609546078c1182ae302e01b804b0de203bc60540818a0214143eb85070faa140c3ec84f7104e229c15e82c1181e020430585230c46304c60887d108c20d9c2544c118a0214143eb88271826229c15e82c11126227c150869f066e30441b0828f04da30565c085ac9827079c0f4873f00561c12608c827114e0af416085010a0e1f5460780810c16148c31185050fae13dc1df84a90f9f117c1a240818a02141c3ea84f707820efc1dd844306220c2c18c87cd0f9e1bc417480810605303e0bd817d0e7e00a43784c0d8a02141c3ea85030fb209c43e68421104e0b044534c0b863201fa108c21109ad3026389805101b1301e10a83870952135c31086350c65301660086f10022300e062870498030f0412e825b0096022a5ffc5d70b511f060df87c097fb2304100888897f709ac5fcc3c70b422fde31585e697eb20dc0a1886097e70efc12e825501b120ee41d850104b60954432814d02861db25f2c45917c92fc6458815f10f12fbe07280c897db0f04005800705912fae5d1810a97d30efc12e825501922f9e02380d897cb140c28084c697c70d5c14f4be1835e040a5efc50107560f0a5eec247094e16665e6859897ab0c8c5ea4bdb876a13b431c85d897b303cc10d823104bd2f5e0bf815297ab09c4162444d8a0e0ca42264bd38a0e11325aac3c716aa04e224fc43f0871126e24d83d3093d2f461b08bca979f14a42f24bcd8a46188a5e5c3b50a9618d42ed45e18c6a172a293c5270bc20ed22cac24709da165431cc63b0c711506316854090630f84141482f906220bc12f4bc9830e087c0a6486990d221ac12f4bc7864609c4164457d8c0615f2061c0f5018514c630e853089db13e42764bc58c6a152a2cdc2470c1a183c2cd4bc38c6a18225e0c61d0c5d181e1da85cf0c7617622e6c63b0b99171e303863b0b8d2efe2bb85f98c5617e25bccba3020d143e28785e98bd20f1a3ffc56f0a87180c2a147f98a0e140c28087ff08621fe23d4c50316f21ea25dec25b049e059a5ddc3c1077e0014004800705d12ee612d82550016055a2dac5d70b692ede01a815d027916065c885688a3f147c2c04bb58a3215fa5d9c51f0ae52e762b982910a3e16da5cbcb9d02152e560e48b9717292ec62da85d70ae1145e2c485170a2b14540014baf80120012285c26f0b42142c284c509000515ee20983c68a2715ec07f85130ac1159e28f8566975b106c5b24bab96ae04da5d4c00b05ca0a125d3cb910aed2dce0018b7302052e960828ba3878e15ac31685e8974307245c2c3c7170a06625cfc00b00092e762b5850f0b0e06625cdc091109d2e661e485070a0a0f041f382c5081d064e0c98b9782162d342c34b95839206622f6c5ed078d2e4e2c28b918c5615725c7cb89170a0f1a5c6c5051717140c12c8255036e11d25c4c1ab032d14b6315852c970f06b41e38197170b17b45c1c6030b112df624187be96f3141c2818b7d16f114462888002970318ac2d04b7f8a0a14041aa849696fb141c2818425084e1eea5bdc10b0a1b14342b54b798ea610843a84b77878e17bc28cc51b0a32000a5bac00316e71574315850896e3001c1ec800496df05144314b6d852216bc286c50f0a1a000a5b5c3c705222da62f48b678c5a16ba5b2c3c716aa04f25b1c61d0af52d862898b5f8bd60f1a5aec3d716b70d5c19a4b59884a109c4044b57878e2d562bd8b538c3a17aa5a8c10b169f15e45a6c62d0ad52d2e0af88a896930c540bd83f10881) (ReplayFast.packedGroup 6 0x51c3c540bb8a02141c1e0825b04ba052c04586f504b2031440e80130e1102e6283850104ba096404780c50e1101de280850701d6052c282880d0782097412d85450c4201dc3e380b90e120dbc0f480bb001e022c37a80110e8e13dc12d825904aa06fc091845f07d612a205cc25d04b2030428085050a0e203405c81e702ea1d1a05cc5010a0e01dc3e380b9100a140428384f70c421414406836104ba096412a80c50e261d0c0df845f095105d612e8259018a140428386db01bb007c00240b98a02141c2cb8503101e08540758505101a13dc05380a90e5202040f0822f048e140428380770f8e1554075814b0782097412d80b90dea021c02d80dc8173052c283850102f205d43a38bc90f1501de2cb85550a8a140c2808507101e0854075814b0a0a203427b83c104ba096c0f180b90e121d141d8836106d620143f386f3014e02a43948081045e091c071805b010e1bd403b85070a020964120817900e61d1c071802b0e52029c06140778a02141c282880d0e8a0dac3f38361100a0ec42a280b90e12078c2cb85550a06203c10a80eb029613dc41680a701521ca4040822f048e038c0bc80770e8e00ac40c47458a02141c282880d0a8a02e438481e30a06203c23186210db613dc12e82590952031400287438042007c2de40b983c603ac1b7808d01711c5622b84988a8f141428183430f9d14f631285468297140428386db000a140428387150e12140c4078505101a0f041df825b04b20954003800b023a14f45f682c507ce101c1ef8345037e20040a587c68e7f0f8420245998b32091a090c3c104b6096409082c70a791c5638287138a0e140436d80048e0f058443d470584ba096400380c48de7097412c80c08de32f2c06a46c58b06170415286c3969621da2e0c87102be22822c1c89702be21ba108c463042111862c18461111e0aa444845bd8a0e14042de83ed0b8116f628385010b7a1f9a29cc5530bb1149629285388aa718ec2a945878916161c34ec62d0c3518de16e84768b53141428183cf07b611d22c1c4610556160a23bc5070a06140423b85a9101d18a604586f48b830fcc3a3451b8e960fb428d45bd87de1d0a2d4c4250f1d11de283850108ed160e153889c8a7b141c28283c90a02203438487470fce0fcc28dc017104911de21084270f15052e2318b9a80b30b0414040498092140436180048093016428085030fea141c3f88505077e097412d8255029601240ab877b084620dc41380d90e2a00ec379801b003a0f22024c14b00b20fac28285010fe6140c3fa85070fe213dc12e8259006e001c2e088271026031421187070ef60dbc0f4804909521bcc314817d063201fc109c5290a79052e02c83eb0a0a14043f985030fea141c3f884f704ba096412a800f08ee0314383836f03d2052c3798049008e1dec38a84231096301c046845f0b79052e28285010fe6097412c800f08ee031438381e906de002c01b805904260fac36285030fea141c3f8817d0632004c0a582dd0ef5052e27b84230296110c449860b04d6148c2d486230a3612a42b28463020111de12d85010a061fd428387f104aa055c3bd842317e9084e00785010782097412d82590426022c23b42138a0a14043f981e7021a003c02c83eb0a061fd428387f109ee097412c8255001603145cc8707080e0dbc00883df0de606fc02480470f8a1dec38a84630846301a02cc2dd0a0214143f985030fea141c3f8825b04b21dec21188a707da0fbc3f28745024600a401186f300b21c540298bf282ef2da41e3414b82ee108c109814b08862f0c2c1460d83920202304cbf904dd179e2f383c68b970d8425444778de6004423b45c18a0a14043f985030fea096412a845f08c616f60df87c48aeb152c31a854488f314943064477818a1c1a207c25904aa117c0df440d84b60954002800702ad0166068813f084600ec02c88368793103c1e4840c88c3208c41082a510490ff630785bc87f711e41e684768707001c002437f84b6096408f433d84b209540df42438a5215d2040c50101020cf4121869d077e0d145dc8004867b020428085070faa14143eb85030fb2096412a876d08460ff445940818a02141c3ea85050fae02043e583ed062a140c3ec84f708be0b743b681770846084c22186090a4218cc26b837b0fa50b7612d8255029d090e28085070faa14143eb80810f960fb428187d90fa21184121833d00162ee441d876d05ba108c453433d850620c41f188aa8487140c28087d90a0a1f5c3e884610a0e1f5404087cb07da0f041df825904aa090c3e682e9006e0cf416e88b308461db402580510de21c4c2e581e30f810cf61df83c10a02140c3ec85070faa02043e582430f9a0ba428287d707da1a7445384230eda013c00242dd8a0e141428183df08e60f4c20242438842099c44940b18a0a140c12c825507c611e42398453036d02061e08081001e0fec16383eb0162099428085070faa0cf43e683110a061f6421083830a0a1f5c27b825904aa0dfc01b82dd0b82170c29085250c1218dc221824309ae117c1fec4630f810fee05885010a0e1f5428187d9067a1f342108081001e14143eb825b04b20adc45383ef02421cfa1bfc501067a1f34040800f0782097412d808b181e1bc2058c081001e0f0416285010a0e1f5428187d9067a1f34210825d04b2)) (q (ReplayFast.packedGroup 6 0x140638047016106762828501033a120423f847d0f2112062808505033a020424087b28a37039403644d78c5a17fa243c077087e2fc223bc8bb02be21f2232cb9d0215110e21f88b688830f4c1dd8335019e03941ad440f917e0a6444c440d8be20f1a163c0e500ce00145f380c685870f541e082c3175e0b1a1d9c4bf097a006a1c3c8a7028a217a1bbc50100361edc25e87a085931d44217874e85471dbc25c8784842310d42198076841f1fbc3f684230eed02f6075808f03ca02f20f3c4ff02f60fc422141b78312021a0cec79516fa1ec20abc56b0bfe186c082843707de121a06ec4ff0881036607a80a701cd02e61958086816303cc06c405980120f8402c40a9815207bc06040af874a0c741e14091876a14e4071407b81d6083c069404180a208945eb401f835606bc512401b80821404281819d0036001c00f40418082006e06e801b0a061404282881104ba0f041df825b04b20954004800b01b2022c0df80c50e321bdc3e4870b011a213c40e84650026200c13a87ea8047141c28283e7056e1cfa010c3e90041007e00d85030a0209741df825904aa06fc062801f068a1f24385884f0122200a010c45516fd007e00d85030a02141440883bf04b209540df83450f921194401401d82fa0c6403d401b8a0614040ce80af001e008c1f5845f0a06140428288110dbe01dc28384f704ba0efc12a800701b21c64075801d0fd60f2418a836b003e006c38586f703d205f425486230c4a14dc03f803b081a1e3a00ec5030a0209541df825d000e036438c80eb001e008c1f5845f0a0a204403b84f704b6008400e870b0dee07a41b7817d063212a431186250a6e01fc01d81570f1d02be05783c101ba02e41628275016102e612c80230172096c08e821081bb1404281819c815f141412c80230a0e096c08e83c88047140c280850510221b7c03b825d077e096412a802301b202bc062870b01ba1fac1f6882500261bdc023800481bb02bc1e08299059102be12a83bf04ba008c0f380d8804714042818505102201dc12e83c104b6096414c8023018a0b240db40238a02140c28288110dbe01dc05783ed07de1fac3a58023000902be1bf85030a021414408845f01ba07a41b784f70952188c312860b0532224403b83c1077e1d2c0bd81e7015e20d4161889d0fd60a8c22182d905d21fd20f3c5030a021b7c1c140dd801e0a6428185010e3203ac22f8505102201dc27b825d0782096438580c101ba0b0c013802b015e1bdc3a5803702fa0c641f781e700fe14ec1ab85e3100e189c2e540dd8a02140c22f850510221b7c03b84f70fd60c541f6836b01ba1d2c0bd81e70952188c312860b0886103423b8bbb0fe9037628085030e161b7c06e40b98a02140c1ef80b9070e067205cc3e30083140c280825d077e0954606837701b21e3c3fa80b900821c621c3c5030a021414408807704b609645f68705000e06de3f5870b0246146a0cec6df0009030e2288b8c815f303428083c1077e097412d825501b206740db80490172030c043808b01ca02bc00280f9076502be28080c300320d5c05741b7836e0dda05cc0b9009106de282850304b209541c383b3000a09e40db83fa8767096412a81b70b5106761df825504ba03640ce438787c6141428180f908a611cc13c8004833b0eec12e824f01920674073437787820efc174429987c6151a120c29f05320f9c16442118a0e14141f3840683c309e417441b187820efc174827b0a8d0676282850307820efc17e82cf05aa0f2c1e883d7053611cc0b8c27105d1052e294855a82430fbc0f3859b0885030e06186e500821bb2061c03d007e1c4203bc5070a020efc12e8255029601dc06c8716817311dc41b407981d601e204fc36701d607a40478079817a15d406940778a0e140440580770132140c2808507101e085406886db0a0a203427b83bb04ba0964127807907620ecc1cc839d072e1fec394880501ce016c031806505fa1bd43de835b02e2115423d80cd000a0ccc04f81910172030c384812103d20fac1f284a7093218840cd85210f8e163c231808d036102e603b809901d614042828507101a13dc1df825d04b2003c004807d01820d1429b870908be148c0f486230949027e283850100f201dc04c83bb07321fec127825d073a1ca40738503101e0e1c1d9805b00c61bd403287bd02e2027c29585cf06ee12d406880cd04aa082a04fc0770132140c2808507101e08541c380eb04b214cc2a4807d01a6003c05980c30e1101e606880cd00ee0264068814b0a0e140436d83bb04ba096412780bb03c2032407380c100f21c24046808f0f8e20040cd819d0102027c40280b90a0a14041e083bf07760f4424c835b05fa0b3c14d800504ea0ba205cc14b0a0e140436d83c1077e0b4c17480b90009078612a824f041501e603b80990296141c280825d04b2030441580790e1105d612c824f03b502ee2818501083e116426340798a021414283880d03d20dbc281880f042a0e1c075814b09ee0f0412e825b01a6152c29085450bb602f41da800f00f218a205cc5070a02002413982790fce200405c80ba80ef052c283850104b6096412a824f02ae1e2c03b8175028a20ba0bac0770a02141c0a5825504b6055c0ba40778a02141c03b85210c66140c4078215070e141440684f70422135c20787c682eb) (ReplayFast.packedGroup 6 0xdca07bc32701ed16fe1f3829a85830b042df45e597fe09ba267cb7501fd131e26784c7043a13722f1c1f1095d177e1f183430509133626684dd0492136a2eec5f90bcd176e5c885c28bb30d0c19845d788b20cd22e9cb8104d517462da81e68b9f0c7c22545cb887e0fda265c17f029d09a61508268848f07a412344c989c6132c1eb84c88b87044407f45c182c22d522dfc009106116f615388dc8b77074408545418a82028a0e7c15d0215070e0e781c3048d05de0bb828e83ef102420281f7095d16be0888b788b5307ec0e081a28b43057409c459f828a040a2cec2a5051d166e28c858b0329165e28e85848b270514288c11901fd0da6288850916c62e4409d810303f60da22c8c2eb0535163e5c98102891317a434e84888b1b08640a945898a4e18fa22dc45b041206821b4c1a5034104860bd8120813f0e0404f40bd86d202f22c1c0f9000909be130826e895313f425444a789fa129a06ac0eb01a9034e07580d289d313e427444eb89f213aa134c26104d109b6130826c84d7098413544a589fa1292145c26305150a3e131828e80ff03bc03f457d8b3e16422a8c59f0aa115ee2f185d28aeb178c2df45598bc61562001c593000515ce2c9858c8a7f175c29f452f8bae14ba2b5c60f0b85157631285ba8ab718d42e845458c76173a29dc6030c2914ce30e85fc8a4318b42fa451d8c56184a27ac62b0be50f1e2f783c6876b17941da44f38bbe0ed2278c5dd076913be2ed83b4852317641da40038a3a000a06fc0e901bd038607480e080fb03bc03e41e784c60a42071c0e901c506de18a81e681b30ea406c40f781ee06da05cc0f70171138610c8bd6803b03bc00e407b86fa01ea26fc2110ff1022e07b808a811303dc044408781ee021a073c0f101cd112e283844a8893141c22444478a0e111a07ac4ff1691031607a80c4817f03d405f40c181ea030226ec50309c112ce28284b2834703e40d144db8a0213d2258c505096112be28284ae833f03e40cf41a181f20682232c50109e5110e28084f087d3140427743d58a06137a161c50309b90a5e28184da815303d4054424d8332093409d4247848e0ed45e7859c852b091c2cf859c849b15f42c4406981ca01a20b6c3c716a618020b4c169049a05b20eec4190a4106c61318176833b106427282c281fb044c07e416589ca01da07ec1ab01f9047e03385050a02126424b81c1068e110a040c34b0521019e12d825900ce06741f3811e80cf06c412d824f00ce016c0b283d10a0206741f383e9098a21dc45488ad17ca020445781c109ca042c34885730b2617c423241b187d6096c127806700b605941ea83d307a20efc0ce84c502ea0a5414b800506622fb413a82d103620d120cec06700b60772040c3e7033a0a5c1ab817511520204457452b8c06187a291c6030c61119623288a682eb14140ba450f96ae2eda0bac1750a461ce41f68730898b057438344c384c60a445b38578851b098c14640ad82060f1c5fb855c8103139404080ad10ee074442a449b8a0e140c03b880909721f7a24ac4130bd9121e13182910872120622085b088ef1064269857b09862f042f54465882a0f1a221c26308c9110630e8600870f18ac2ae80fe83c30f041df81e086ff2d342d142c3898a2d8431741758a0e141423b41578ffa1eac21887f680cf14041e983d10a06131c03340ad8a0a140403b85bd0a660fc43f440678a02096c127816700ce0f9c1f4817510922114420883d108e1074056815f09ca0704348850f02ad05d61e882c6815b0fa41f385050a022114420883d108e057c272819d00ee1efc14b83ed0f4d019e0ba8067015a125422040ad87ca0b0c1ea837f04b6093c0b383d307a2141c28285010936068c1a381fb05aa0b4c19982eb088610742408487070e148c05687b88a470fbc1f887a4870f227413182910b5e18b42bc8387026d121e28185010e7a1cec25b873489030bac1ea85c104c60a442d6862b0b4200142e0826305ae09e42c186c504d5110e2838505117a148c457844308ef1ee439b80ad87e61e8a033c25b049e059c1ea8259015a077c0ee80e500ce2fa400240ad84b6093c0b383bb03ba02b41ad844187a60cd20eec3d107820eec18182d4815b0394056806682eb0f440ba83e908820b1c127825903ba211441e8847107e1394306444187a22124163c2fd05a905d612a824f0416096c0b382c702ea11041f284770a0e141424084870f3a1e6c1f7837f0e5d121e2838503040214ac25c84870f7514ae03b8487887e2212240c44104aa093c105825b02ce0b1c0ba83e508ee141c281815f10da080424384310fc212dc3ef44778a06140444186c3040214ea220c255049e082c12d816702ea0b1c2208477111608042a2447789ca0dda220c24f04b2077412a820b08ee057c272883d10da02040e5885304bb03940674175858e0f5412e83bf04aa212443f8523111a11040ba83e5115e141c2218793038e120442d42c7908a22f445082630a5505d616381748a571074240852a8a97084428385010fb610c43ee454784c62db22a2c5030a0214ee3d0879f096e1e6229ccba3021102b61ea800504ba0964056801901891206072848100cd14de3cd84b90f7514ce28285010b7a1d22295c87b10b2221c1008529838e2e12291c8bd02be21fa290c4e5087512061ea83bf04aa))) (q (q (ReplayFast.packedGroup 6 0x83c164814510ba057c0f084d30972066a016c0230042001c03380f907ba059427284150a0a140c12d825510ce053c13b820f0c16067426984b9117e04dc23a8577034a00b20cec503067a1dfa0b2c50104b6095403b801b020b053c21187868043008c01084d30036139412a824f0416105403385050a0614040b28201111612640ce843f0862220c36980070a0e019c2828407021a008c10081c1081a2ecc082886c833b126c011416589a6140c356847680430954127820b000e14142818021079e11cc23a8337034a008c20a816504d208041fd819c84d30a6444041658046105400380670a0e1414130819d078e08045ff888b02ca1394441863704d210121fdc50104c21abc272840e833b008c0ce840d111615cc0cb43cf84aa093c10580230a0222fc5fe84e50d5e0672010c023082a019c2828501093207041e78bfd11120084451826317090fd629b8076879f14140038b8a8337001c03380f907ba095412d814f0a0a140c10783f516de11c40cd8475079e21921fac0070a0a140c16488b908ea066c3b7420f8596083a011c25b04b2095412788690046229413188b7082e0fd4460840d0ace051423043f5916e105c01188a504c60fd41e38bff0532183444d80070a0a140c228871108e50fd6282850700ce001c203810d0046229413188b7082e10342b3886b0e0e03fa061c2e500b1008e45b8417000e019c28385050a06096c12c8255049e030c4578407080a008c08682a11136098420683c70ace2ffc136833707ea23041fd81a5020221a21fac02311360ce442840c3916e030c1eb88bd087e0fd42c888c1094600844614591916e105c00385070a0a140c12d825508ea21ac383814f034a1a0c05643f5916e22f421f84170a0e141436b83f4818700842c88621000e030a310c8c3116e22f421f84170a0e141446084a30dae2d7c22082d505d618822c8c00700ce03e422e83dc87eb2d7c2f484410a420fd415086e50b22188617e849f02c2212230fc26116ed186e2f485210b9518561df8255001602c200ec0d5003a14942a740498c6e0122107c5070a06083c3bb878508421e0a107c13f0a0e140c5ac820e82cb10fc0b245a3822e041a2a5c14501fd131630a84c48a83147c09d453396ea170a230cbe110a1083e2838503041d0f3e0a288b287772f34278433d8a0e140c00d842f0f1105b60b681dc84f7187c3764277916a051443341e18036141c28186210f590766299842a82a7019c282850103b21262091c26316ed001e003854b05d60f341e582d30b460cd419982d705fa0d1c19b8277113e224c0f3861b0b59001e1e583cf079a0f041df800701b60b4c064833304ee1c4c174402d9722040a003c54b067a0f3c1e683cb0a0e0f041df83bb04b6096412781530e2e1504073806300ca0bf41698005066609ec0f08007058a0d141ef812308c200b43a045418a820f2c5f285070a061c9c39284b710fe057c38a471782a61504218843f0e2e0f2c1e6850307820efc16980c9066609dc1748bbd00a21c8c211871a8e2f152c19e83cf079a0f2c1e083bf0776096c12c824f01ce018c03282fd05a60014199827b03c2013c0038345058a0f7c42f8123028a00b439541538a960cf41e783cd0a020f041df83bb049e01dc00d8421084601240a980e705fa0014199827b03c2013c0038345058a0f7c230877482a701dc00d84210092108c280825b04aa1c7c0a9805101911c562838bbd0e41168e1e5871705a515061e582d30a960cf41e680670a0a14041dd82d7066a0ccc1a3833704ee1c5c17e885906b6225c24c81c10e2a036c13785410b451c561e083bf04ee0ba41e787148e2f0f041df83cd066609dc174833d079e0eec12780e70e2b0324389c04d0009186e5c0826e8a970f2c16a44718a96186a19ec3cf000a11c412a824f07962f9419e820b0c620b4c0f0804d019918c61e6833288e30f3419a433d8c620f3419e8471066518c61e583cf079a067c05586310192001402682d28e230cdc136470b84022e12384c0670a0a140438a44c5898a2112244c1cb09111c1e12d825904aa093c45b814510d11bde27288b88deb037c0a583b48de70a040058bf48ddb139424246e580ce0a6a2c8c0670b2117762ee842c8dbf14742f346db8226041a362cbb50c0d1b0e0d781008c7709ac5c085768b03044c07f8581020d17de5d985f68c6b07040d2819e8c672e041364631877e095405880c88c5f106c303462d8b6a0a32315c2d704d5058e0b181068c532fe413646258a0e140439e8737085e1cca30ec15f020d144e289813a8a6f141c28185368c1f140c24d84310f3210c430e41578c1e141c282850102ad188e0af810a8c4310bc3dd461f8a5617b230ec4b90f69186e3cb85070a021e84217879a849b0804019824c8c2b05840af883c8593141c28082c88c27057c5aa460f8422141c28285010f7210bc3df460d914a226c15288ae8593182c16487548c17084428385010efa10c43c04607806604e22e9c28d0ba616b20bac2a517f500b60ba802d0c0d05d642e885f10c6057c0ba46078c0e2094089881e8c0f044408c8876805b001c0164185830a112a015c02b03ea0312301c2a108111806150829c8bff074408445fd868e0cdc19845f585d6079a2f9c1cb033117c61928bd28bdf0c940c5844a8adf14ac2b745eb8c0e) (ReplayFast.packedGroup 6 0x16b608981008b4b06a414545a18352167a2cbc41b083a2d1220ac4150826106455b44159562105455e4591882e17a22c3c1cb0b0d062e288818b04d5163e153819c83b307642d24569867213de0d784f687ef0b5c2f2418b884a0fda029c18b031e014a2b2c21f029d158e20e85e689ef134c23584f70c311586152855f84c218a229bc41b08190b9e17082e68a430bec1a782408913128c244415385aa0ddc0a9451b876e0d1228bc3bd0689141e20983c68a07140c4d581a913bd08fe11f84648a0b0e941814503835606bc4d3426d97222e0428e810104da0fcc23445018b2e11aa27bc5670b3d137e0af86da898f07ec23a44c587120b4a253c26d182a0a3a134c22504d20b5224dc46b092f14ec2b1428b84020a2a249c51717110b9e1738048848f03b4123427b883209ea0f4c0ed03d10eee209861a876703b41dd41b986120eca0b9c2b5037103760b980dc8103098c04043cf87ca0f3a0f7c45d066902960f780a4823b051c08e4225883e0b4a028c22500a105561f3815481f30cb407c4105871e041223bc45d034511d622e81a088e30aac13641f583ea0302231c22708c30e2c1ea444386960a3a06ec43301b910de25f822d09d1103e20d861288032d7c5b183be848f0dbc12343fb89ca122a1fac5450a910f761bd84bd06e90f3e1ef84ab080d0f0e26b843683d307a41b78bdc877713f40f4836f0776129a1e0c40117a50efe01a85a082ef098c152817687670d7c1cf83b480a301440fe41898312022a145c145049d08ee11d828a86ef0b4c18d82d486e3002413f433d81b2029c12580c085bb14842af42c988360f1a15ec2d505470f5c19a429985ca0b3a120c3b9048109de20f84c684d30c6c22c806702a6175a12fc2610c11096e0a480fe84b310541e3425589a60ce40d7846a849f163c0cb423d88a6067a0ccc517033108ee31985ac82ab0af414d415182a2094c0aa421182fa0c6406e420f85fa0b42105c31f088d07fe15385d283fb0e4405841e1871a02c20dec389009106ee1d2833483730b8c02440ab847602ac1d480e6833b0ce41364165806a000a0b1c111020e176c2b441578652111a0a9c3a5009104fe20e870a824312442f140a5814a030208fc3a7047a124c221411d882e181a082c22707a903e60c7808a8177045c1fc85f7021102be060809786b201de22a833480cf0e241994007800e02ba027c00717b1012600383c2805b001c12f4023837a09440dd40078176001a010c2d700370bac1684007800e008c00d845108aa00b401088b109ca22d2016c6f7117d008600d800708aa008c22e802d0402134c010402d805a221a010c255049e001c22e820b00361154011850304b6053c3b8814504ee1394431401b8036001c01185050a02096412a824f08a211741058021110a22cc10087e30372118c3e1402184aa093c003845d0416114400d807707b6008c28080490846134c5fe877300420012016c4e5111500865dc83c1077e013c174400780422fc40828097004222c4011841d102a140427b825b049e001c0fd81ff03fa068c0e0816710f2055c1fa802d09721a443d7830b02422e92003c00700ce041407c83dd012e0084011841d023a04f42bc8b4d000e019c45885070a0a096c127816710f2055c08f885702a6146c45a884309ca058c03b810d07de101c453411f821607040e8870911690476458825b049e00cc41b8b7102ce21e4413825b04b2218408e81110c49041604b80211162008c12d8255049e2214105820102ce11c204bc021004609541278097110a082c10088b10a06140412d824f02ce2fc43d0879f096e183a04bc0210046140c12d8255029e025c5de8bf10f6a1d4c34783b30209025e01080f9000e019c1ee825504b6053c0118097023e04145de8bf103f612e41bb411f8596001c1318261113e224c19a82930de5041601082eb1162008c20e8b5710f22fc45db816d108609dc17e811f113d025e011841d0a02041409f8b57012d04fe28083b309721e1a082c687096e1a0204bcbf1026d0086011800700ce14142818415004204fc07c83dd020a059426988b908e611d419b81a516de218c42681030aca158429f8b63027600d40198097012a211441c80d116e220a40598bef10b10596010800700ce04fc07c83dd0046105412d8255029e2dbc0ce82d702c9067616785030a0e1e243bc83110a0a1e3400d881709ee083c1cd83790b06067438286ff06de0a442a28370833b140c1e0825b10720b6444b861500121c3c045803d0dd5066e1378bff0c2d059628186850bb90416010802304b60954082814f03f6008c1d98b6f0036008c28182a2820b0ecc280825b04aa12e40828076827f0084011813f110e080412a824f04162dbc28082dd0ee612dc3b7413f8042008c443820104aa093c1058b6f0a06096c0a787708043008c00380670a0e140c12d8255049e00841d9813f07ba03e40a7820b0cea1a9c21186aa827f008c01083b3027e12dc03b842300920b2c01184150a02096c12a814f0d0e182c5d5413f804600841d984150a06096c127816502ce00b434782cb0f5204fc5d541658046006c27284150a0e140c0af84310422137c36c80670a0a140443e84c5092e0bf41a38b6b10e100b626f81e08043096c1278021005a059c28280670a021264011800701f20f740b28255029e)) (q (ReplayFast.packedGroup 6 0x34c01e808d0dd201ce01380c480331d4c11382230062023c3af821d0eb208ac114870d041a15542ac8bc50c7e035406983ab00920e3c1c5875d0ec200f400c86e88063089c11182290e1a1d441828227043a088c114870d09fa03ac12884d1013e00c42a9829106d60dbc3ad86fb064603040fc875c80630c141de8759045613f407580e100622f14277836b06c21d6c3b1800706561d7c02e86e880631d6411580e101be0c1404f833709fa19cc10680d501a600c407485190df6185c123836f016a03b403986270dd20cb419587670eb60fb423584a8813f13f4075820d0ec20d9c27783b5178a052c06980e90119023e113821d04461d6411582290e1a13f4075820d04a60b043b18753011e15245e285530a8a038402d805d0dd2022400783070ec20d9c04f84ef0df60c24013875a860f089c10e82230eb21cc43b283a701231dac25f8374811f088c113821d0eb208ac114870d09fa094410680d3011e1d8404683670182026400c80910dd1023e111822705821d8c27e82510e621d941d3876b011e0dbc37d83530181023e113821d04461d6425f822b04521c341068253011e1bf427542c1844e08741118759045608a438684fd01d60944106825306c21d3c2aa855302962f143a980d503720a4401b875b061a0c2c18386e90ece1d7404582c1071e05c23a9c227044608a4386875186fa1d923a7c0df0132027406086fa811f03ac31e863f178a156429380d501c20c3401b805b011d1d2e024835306690eae1ca83ab074a1dac3b28763097e11f427446fd885e193e22587668be311bc25741f98132089c10e82230eb208ac06f8555178a052c2a9830504521c34075820d070a035401e86e9065a0cac19087670eb61d7c27f81b905221d8c1b5836d0ed21bec237835903f100661138223066e0234114864f04a2031400c800485830e3c2f882c105d103a63ac822b04a2037c04c80c081270c3c2778bc501aa00dc01e808f810e1ba2046c08d0df6023c3b0408d8126023437e409181d20c3402e83a3012108d611a80e689b70e24191804883130c9c0c441f983f212ba241c48309d103b6076836f0a4d123e24783a709b51cf618c873c8e931d24550814712cd1d260a28143132d164e22a8351066907de1e583d103ed0b7608c82dd0b251d1e1bb835705f60cbc262c4c50091161e2c385f287b70f6c19a474587b60d3c19a450d82221432362c1430d89193e32786708e7f0c8c19284048cff06bc4a5464f8cfe024c327458d8e7e0f6c1994187830e16323a1c14312f11d061cc830706f11cfe1ec84c48e7b05f403e473b86b207ba39cc14302051cde1d481ee878710fc1e185e8832707240c947338e6624540d788d68e6706ac0d488d8837b11441a18332820f041c5d881e681e303c40de473181e21cca391c0f10e45054e0788152850703c414146a781e21a9a17cc0f105f109a6078826885cf03c4173417381e205ca003c0f1000d1be60788bde809303c4024402d81e200b2373c2df05a1062602581888dc72e4436145ab82220402286c2630a1a041a2d3c7310dce004c37c424d849a2eda13cc279066505b60b0816c877f0efc126cb4f039d005e00b80150dc503ce0e5824c81e303c407980c88a77105c09c44bb8b56169c5ff85730a760f1c0cb84bb08d51cd622b819e894f0a9425343d589ba0e2c39242c385861cbc1ea4733871601222cac3a109f205f4217859486f30de42f5455b8ab60dd211cc23902cd053612b814c846308c40ef4393872613720f0c22103c11cbe1a0871a8177128c15580ba8e57105c09e46218c4204e2285c2d90a151ca61f082bf08111c9e1a2872588ba0cca391c4c502a5061618f818488cf134c2334721854e23aa38fc45d033d1c6e228833285070f4c1e882d306660cd41c48152837b0a0c0de82808e170b9414040db828a1602030c0db00c104c602681fc825f071c098870b025d1c661318518849b10741264269883e09a22cbc4170b2d037618580dc8bb311442ec463382be106c5f545c181b6033a0ccc41b0b8104c65bb8199026218ca384c2e9059d180e3848602803716d400d47178836050c056460396ce2d341468603020d1c5620f82d4825f071c2f48b77170a2d34097810a8e270c94387423f874e08fa388c40b0e1f063422543e9874e0fa2385c13502662e5a301c10d0c0519d620d86748dd710643754709887a10e2285c0330a151c1e01989428e0b154406a46ff82c204f230ac1c704021852001c5670ae6040c00181968a1f1074100850e8def15cc2ccc201032d12962cc84a48de70e9c23245a18ace16822a1c2fd053d0a2e0d5828a885317e421440a38a86028a375c5ed0a560fea372c2d7059d1aae15c844a8d4f0b9c16746758bd207445a686228c6f08dc26d462b854218aa319c1c716f518a60d68aa48c4b09841644199838e0662310cbbf0855127e209849e85bb0b742e542f986020be4024416d883205b20ecc1d904dd186e13081648c2b057c5cb44cf83960fea1f1c113099d090e4e883e31391046e439811b10ea090c1da417584c605d2309c147027509b619c826c8c1f288c306c14317c105260a48be08c1700cc091460983522542303c58b032d000e09480028bcb105c09d45e384c600d428c45dd835204022edc03516ed006e16b801b0519174e0b082ed090d) (ReplayFast.packedGroup 6 0xca4247875d0ebe1ba43b3876b045a10bc04785490a9e18e423c84ed042211ec1f584b0803b0064113822304a200743b383290eb600a41b5836d0ed21bec05785f0805308a411382230e1a006400e8767064a1d741c2832d0dd200f4182820d0e0a1714014826505b500a61068223044e08a43868019060a00743b3832d0dd20c943ae803d070a1c1418f875f01d6145c237876909fa0ed4013c3990ec9007600c83050452089c111870d01d6094427f876506fa0074193832306361ba43ad875f0732009c3b1835f051213c42ae8029055a0ac413283ed0a2e11bc3b44027844e088c3b28019003a0c6c3af839906461d6c19386e904521c341be84ff07720c140758249004e1da41b583ed0a4e0a443088545042210bc3b58465096a0dca013c227043a088c3ac82290e1a1d94013807b0032007418d875f07320c9c374837d09fe0c140758251041a09242f8848f08f61dac1ac822d085e03042ca8bdb016e1bea013c22704461d9400c801d06361d7c1cc83230eb608a4386837d09fe0c14075821d0eb209441248549178a18e4277836b0ed217c4247847b086e1daa00ec227044608a4386876506fa0064182820d04921d74013839707320e743b1875f0e3a0c8418e86e90eb600f40be80d5003a153c02d852501b201fc00986fa804f089c111875d04521c343b2837d09fe006418280eb041a00e43b480310e3a009c374803d00ae03545e88762804f0924111822704521c3400c83b909fe1d94013876b01d60cac190875b0ebe0dac3a084b508c9015e27f80eb007a035400e8bc500b613bc19e836f0df500e61138223004e1dac12882490be2123c2468334804f089c10e82230eb208a4386876506fa094411684bf0736009c3b485f108f613a42ad863c804f0e6c113821d04461d6425f822d04521c341be84ff00320c14075825100621c74013863f0a4e03b41b086fb00b21d8a013c4e909d611f423f842f08621d8c3ab875f0e9a019405540198446089c114870d0ea2089c11182490032009c01c876a804f0064013804880870ed42a880d2804f006402182270446009c3ad82290e1a08743ac820d04a60e3c1c5875d0ec21d941b2805680b3029c0604057861e03ac25f87410736024c3af83b500b615440a5807301aa1c7401e80630dd1010e111822709f21dac1248039809213642324019844e088c013875b04521c3410e8759041a094c00c875d008600e427f864e8087089c111825106ca0dac1af87610ed21d8c1a885f080730c3c1ca80eb01260ed402d814b00e61c741d787650ed612fc1bc40198446089c10e875904521c34013875b041a0b5c00c8039043a08a40654039872a03ac1d783ad07521d943b5875f0ec612fc27c822d061206e41af85270afa154431f820301aa120c0198195008614b42c240198446089c10e875904521c341ca80270eb603ac12883170052006437d836d00721c741d787650ed612fc27c85ea80730e541db822b007201743af86f9074a1dac3b184f9013a1bd201cc0e10aae154c2928291048a01f200cc229044e088c386821d0eb2009c3ad825100520c5c1ca80eb04a6015c38e80e90072155c00c85250ed21cf403e876702f20f043964057872a0ebc1d480a50eca1dac3b18757097e13e4116835f0b12120a01cc317072a0edc075805d01d21d7c2a986f9074a1dac3b184f906be0a42014c00f0026031437d40278452089c111870d043a0944106802700521ba402b80d301aa00dc01e875d0072003c0628171011900e61068223044e08743ac82290e1a03ac01380290dd2012402b80d5007201641ca825300f21dac1d7871d045603842ab852500e901e61068223044e08743ac82290e1a03ac01380290dd2012402b80d5007201641ca8765097e0dd4113822304a6175410980758e7a193a02cc049072a19cc03a80590e3a0ebc1d487650ed61d8c11684bf06ea17542bd857d0c7e080c241859a80b301241ca822b00ba1d7c00386f90ec61dac3b284f9097e0dd42ea85450af6052c148863f01be0d2427440578eb201241ca85490a8a01e402c871d00ba1d7c37c805680b30e5402c40798a9215142a98759072a01cc38e8059875e015e04887648057100c22640298446089c01586fb004e08a4386821d041a094c02480570172022c02d800f00521cb40f2807900b2023203cc70d00f2034c1b185490ec6154c05a4059844e088c1298057011600a4396800f004e012401586fb04a202241a2827100b21d74259876909fa0dbc1ca8229044e088c38680eb04a60a5c5e984b50ece1d9418885ea8113088c10e847503ca009c02483950452089c38680eb04a20834129824908be11bc23683430ed20ba427e874b06de1d7404483eb0952189c29383110c9d02261b784fd03ca0e545e98767062205ec1f781db02360ecc0e1875680af088c11386710706009c111822704a602240248671173e0b141a78057058902d61ca875907521c74039c22b01c1015e18082408057094403940278452089c111870d043a0944106825304920edc1c784d907161d74047854d0a9e14f4292802700e61c343b086fb0056022c044805700160b1404fc2fd059d00ae0078029017a1cb2013c70d0eba009c3ac876500aa1ba401e8953097e11943b54027811a0314015800f004e1cb4374803d062605e403f408f81aa)))) (q (q (q (ReplayFast.packedGroup 6 0x4e452b8359163e09a4590810d07d22c6c272815f0d2206040784139821a09a4130800104c60f140ae818d16322c841a8816b05d62b5458d861d02be15b45b18441023a04e439584390876262421284bf05ce1af20b5c26304c206340b58ad484b70514548416b82ba0984131818d06a22c6408686a7131205ac58d418d86aa0576130826302ba2c7c1a78b2904c2098c58f8b2d0132063412d825d1321096e130810d023a15dc5c8825b153506360af8ade82bb09a4130815d031a2caa12ec2e704ce0b3a0c6c261165e00040868ae10bfe057c2b68b630a76051454e4019831a00642e785bf0891094e219869082bb057412983d707a20d3c04c833304ba0b2c133c2fd02e1097616784db0535094e0ae834f01320b1c16a82f50092091416942518dba10cc3664245872201ba0aec10d04c2098c1a38b1b09ca091456a40f181e2098c1308b1900020f140a285130d0e07ec100856508ea2bfa06dc15d01b505ae0a3816a849f093c36b86b707e219a2127c24f0cc20fb4333424f87e60fbc35a418384ee060c266424d83f61322120c01309b903760af8240807f0b8c06e403d960e1394580403b807e00ec01e867a807f194c01f8650848f00a4024422f96b60d5c1e9829e83cb0794176862c82fb2ecc28f81ce8273107409c411b82fa046c117811915ad04965bc85e7024a0e1a11cc2d90471085e0d18217033d09060e882410b7509160e885ff048315bc24542398c760472117c111023508b60a3814512c901ce0af8b5100e506ee1e683cb0376131419941bb879a06ea10dc4e5043508ae2f180c4820318d4080422984c2179c2068b911766040408481a503821c7a104c4ad037d0386104845b044a038406641cf976e16a40e741f38e4a11d40f080cc80bf0bb4261805e8007098400140f7828614ca025c04b01ed07b60f681f30e3d089e0198b7684470bfc0244221822e187210dc4130785084e1148392826b00042068135025a093a108c11316ea1772106c0351759080e20587130809005e38884048023169c00b86ef00221c0a0e1c10b03862722085c15d02c22b6a050c0a10ffe042a0bcc20109a605e20fec119020107e601986c483d3105c3104199806a0662043c417010d0796131850680ff106c2e9405f883601fa02ec00b0e1500ae33e865700ba017c321802b0cdd0776130850a82eb06b40ba41db89fa07a20e1c15f13cd06e60e481cb1495065e0af89ca803f065c586801f150905d60d48ab881c705d4071867f12c506c6494899900e227c20cec14302d5065e0cb81a9035628a20cbc6291411065614f82fb0091060e1d3863682fb046c48d811311fd05b613182ed02d905e6280819682eb064407181ad0356251a00dc261054a05d400d83c6812307040484173830208e20b8c2d3059e0f5c17d82f5066601bc1c6804882d718745a78072811b02340ee4131947628c40d689fc823723bc549811714e503c61318261152103b60d8844281d729cc53b82a514e903a64dc8111119d038e4b68609130d0386110813081bf001c14040dd85be012206cc2a50339034e1dc83b70e11032e1dc83b703de0e9438440c584c60f1a05ec2f50dcd02e60d2871e816f127424c82370de502d61a780af867e0122053c07d044902961a382bc813b2ea417283cb05a1024e5f7825d043602c2048c1a50479023e0cf81a103f60704126408d8902079a045c355066902261f3840b0d56101a043c2d9028e10b203fc0350dfd01f617282df05c6012403c807b87520eb415e4079819e032410d81fc80eb0a0c0318075000a0b7c3a2817301e101d6171827904e60a741eb815280e7057c317406f819208d406640218b6a2ffc146802104d5018e1e680630669019636f846880c70f341e58723066501660f787230e49015e040834b0b6614ac2674055861610cc06e85c705e5010e11783a301c500e6124825302d500c65eb817f049205aa015c183010d00a619f8027866600961eb82d2803b18c413e4019831a00aa009c227044608741148251041a09243ac870d01d60064182801d0ec20e0401480130dd20cb41958321064e1d9c3ad875f0eba13fc1338027011a03040628039001e0094279872d07fa0fc41594027844e088c00c80130dd200743b0832d0ece13fc124820d04a208743ac82290e1a00a41c0830501d6010c11382230032004c374832100a9004e00e80190446089c114821d0eb2094410682490062004c013875b063a0152013c249041a09441148223044e08743ac8019003a00c4009870d0ec20e0418280d30a9e15ac013875f06361d7401e826705b5009e1118227004d0156013875e80271c3401487610702015406286fb00ae13fc40d876700260ca43ad4057860a03ac02140558e1a1d841c0830501d601543b384ff0085015603787610e1a0ca4192875b06e21d7402a8267007a2532018c06f0492083412887590e1a00a43b08381060a03ac04680c1018a00c43b38329063e0c943ad83710ebe1d7402a8267007200f441986f08063023412880c5001e030404c8249041a1d64014876107020c1407584ff006200f43ae832306361d6c3af80390522154c2e680e90e3a029c3b18289069900e61cf83a30ec6029c38e403182fa1d841c0830500fe14d45e280d480531d841c083b106ca0d9c1ae875b0ed21d8c191831d0656) (ReplayFast.packedGroup 6 0x27e16982cf16ba099a04dc01d0062027c21884350d92026c17e82d316ba05c204fc261038600c4169809f003a0984131841f00e2007401882fd007a0fa4128409f8062026c1aa803c81370074130826300e3057c56a401d84c200741318b1b006201c404f89e680e30074130810a803b026c02a8263125200740388337067e0d0c59d8b3704c6289c05e8b3d0062035458581ef01df001c16740d5835a05e2038c1bd04c62cdc55180bd167a2cec392828b16150076018801d04c62a8c05e83370686289c06a800b1332098c59d81af166e06c403840d584c60d0c59d80311546289c0d78337050206c41f0846b166a18642b381fc817b00c4112409b80aa00c4004809b00c60a0204dc263001200c42ef8b3b059e098c0188029000e0cbc0f783371616289c0d6809b083e2cdc0bc8b3c813700c416940718936052202ac03100aa02f416682fb048d015605a83d107ae0cc419f8055056a065202ac3d10539012e1e880bd088d00f6025820e806300f401882bc80970f442a1403d80960b9401e83ad00f1012e01e803100870cd419784510a3500f618d80310079010613180050e920544320403f85f60c6c01ec04907120cba018c043009600c417d82fd06ae09140244031809609840218041007e01f4134803102ba2cbc1a7835505ce0124596898d07121c94079803c80630104018842f08621a2c01f8043087a0354025834f05ce01242708391019900c6020803f006210d433e85ef0d9100c601f803105ae00040f4404b84c2010c0208031007e01f400c826905ae0f14182831b06460c941938055020a012c0b58b2f15c20d54598807108561b242fd8435169a16ea038c261085e10fc32386630d622c9400a81551245015600c82630cba1a0c33e867901aa0e8404d404b85c20c9418d804109c600fc025805501aa01c4217843109721a8c270868a80ab012c021831b06460c141308041007e01f400c8355165a139c07784b700aa1a02077c2630cd61b2c35c809b85de171c07a405580fa0984021815d06360c8c56d8355165a074402084e705c200fc00c8263078a12e425b86650d4a1b1c35984e107e20efc02a868c80970c9402086d9096e1b42021c04109c600fc03e826904c2098c5908b1b09ca2c7c1a884550086012c18d80d5020a026c03840d58d0603c433e409b896e08fc368407184a61b62025c0670091010e19285ef00921a041c784b70d09010603e80410086098413182691642047c58d86f307d208dc1ac847714ae2bfc30a8ad4808709a41aa83e8808300fc34380410bde1b72020c26900fa09841318041164200fc34381050dc21b5425e803109a62c7421e80010bca15e434e8043162e10fc58d404380fa0984131845100320d1c1e783df163e1214250840708e60f443914041808209a401f8687020a1b8427d80190cda00c403e826104c60b1c36a804b06f61924077831905aa0a4c35d8723002a0fc436782af06ca16e41fe85e109e60cec1ce84d30cb6248c19e802e8083098400c866d02f609a401f8687020a1b8427d803100fa098c16586cd0daa0e64185804102d21a4456d8b2f112a0bbc085805502b613542e481150529010636a81050dc201040bf865502a200dc02186af0432053a021c21506f60f741fa80d4806300fc03e826904c2098c5958b19069e0d5459383e916520b9c2728687020a17bc37086dd00620b2c36686d502d212f427086ae80630984134807d1656098c58c8b2706aa2ca427283e9007e1a1c2f786dd003219b41a782e70086003c02d86bb05260b1c366803102d1016e130826307e206dc18a86110aea0aba021c03f04c201f41318b1904d20d541f48b2b164e2ca42728687069e0b9c4c5891d0312192403882c713c900fe01f807d04c2016c1a7804280b7098401f807d069e0b9c4c581431529010e173822c807f01f4130826304b62c62015c2e500f1006600c802b074a00fc00c802b074a010c057805b0052001a02dc01d0031010e0158019063a0c6c021801c8077098c0a887490c8600ec3414043803200ac18d831d063e0c8417b83bd016a09a413183430e460a5c1e5805d050205443a480090d0a19ec32186830842265c493807113dd00ae00c81bd00320b3c01f835307520e9c1ca82e305ca02d41348263052e06340fa818704a600ac02d826b0d9a196c326830b02d20bc40b985c90d3e052c04d804284d7098c218842f047e1a2c32c864b14ce05cc04d869a84a71b8421786ca830f098c59e8b37133206c40a386e10da61a1425f81870d5900ae1348019016a0b3c16f803f074e06341d482e504c606c412986cd086208fc3458b3913e600c4211802a836306c459e4253803202d4131816900621d24078423f896e10bc36341b1966e134c59d418d84d2006416782e3052e00fc1d382df05ca0b5c05a800104c61c3c36486d10db21b7425b8b39133e2cf40a3843503d100ee131803b0362265c21f899482d310bc129413988421a0a05ac139069e00fc17a8293016a007209cc34f007e0b3a078c269085e10cc343823f0cdd006609c80f1031a05ac0ae826904c20d3c1aa835707d2298400c84e50dba10fc52c83e702d20bf4163829b07ae097615c804900ce0b3a0b4c261136605840b48690831b09841ab8a5a82d709a4130835714c50576130835714b903c6131826115aa)) (q (ReplayFast.packedGroup 6 0x5fc0e5841b007e02a409c8aef15fa0bf405281b08273175c1a381cb0836061c09c81510ae607ec29580cd0426093213ac03f05fa1c52038c72f08a200fc141809f002201c45e3871a84e71b0c5114011866a0d3c01f801100e109360e585f3049a122a138c4e50b0d00fe117809f04e200fc15e42718506027c1a7806f0722012417a83230535065e20e8196816b02d40f7426d8402107408a426b82fa061a133c3e903dd098e24b825484c3107400b422f96b60f5c117425b840200f212cc45d0155095e0e480a884a708040974251946e2abc30a8aaa83fb0edc0fe409b8016026a127c1af04d908be3a3822e81171154045402985c600a203ac075013d07f6392838d00dd05c630e85f70b9505ae4c0804b1219058e4c1804b121d04ce497804b134504b60898001025a04cc2c04135806605c2056c1450159024e5f7838d0125049e09a812681ef00cc07b413582220004099812d02c504ae09a861f023e05ac0958606826b000c09a4127802e07f4093850c848f040c5d385e4848b106c105415d855205720ffc1ff11b90136002804d17dd057608b815c8483105c0a940ad882e02b2119c2ed0ba208ca11fc14300b62c02070c0e1000908460a38210846f1d2402d4055829a01540a940ab82be02ac2d481a68467106c0e7c5710afe073a0ccc15f08360662116c15f083600ea113c417002d05c60a18170841b105c1064125882e0492112c00d000907a620d815f03d1088e0d4859882b3050c0ac421f828a08760d780ac84371c640b44219868e01da0cbc201032d08560a2821182a6147c2f2420f88ae02dc0d1420d829e2e442a54125828a0562000c0010249082e000822683fb000429941f98002086a0fac0010ac507ae000821083d300042d741bb80022e8a07bc00101ed06de00085908363000424441a780022eb20ccc00103f1065e0008b64832b000412c418f80021c5a01cc039175d063600084ba831300042944187800214da0c2c0010dd505fe000867482f7000420041798002143a0b9c001033105c600083e282d700045b9416980020b220b2c00102c9059e000849482bb00041dd415b800209ea0acc00106d1055e000850882ab000428a4153800210320a8c0010bd9053e00085e6829b00045af414b80020f1a0a4c0010bd102b600080ac827f00045c3413d80722e7a002c039000904e60008b84825f00045d0412189ae180a082c001081a159c08881010209047e0008518822b00045c7410b834a131a084c1c90155035608980d4820b044406a40f9888a101207ac001040200d424940f3854e157a078c0010bb5037e000812e81ab000429c4091800204442f485e7169a2e4408480910b5502f60008bf90b1d02be19b855e81570004319406580020192054c001027d01ce238837f0b4501c617c829a80b70004207405596c62ecc0e7404b80720e0a01ec1610002083201cc58d00720f6a01dc00116f100e61ec81528063050c039402589fa06ac0d384a480471744062401d88aa0ccc39180768033106c00bc00116ed004e119816680230aec02440018062027c018802700620b3c0188001067e014c00981ef002200641d280af000e0c7c190806305060814140805d0e520024058803a802700040188013002b0a8c169401386860cfc1318019074a02bc003831f0642005c011801f0d26197c3228697002a016a008c343067e004c131847508ee07bc0f580a9024200641d280af000e0c7c190824f079200bc0df892500720042000c0bd006209841318b21004a00040fd820115fe11dc06780cd066a0b3c055838d00a500061e280010026098c130813d0af2135c58c80bd164200c401e8055003a2c6c020801300620f1421c843b084212dc35e401d84c2098c58d80130d1e098c1308b19009610f400e82190995015610e846080970f140008013027a15e426b80310872010617582ce807b004c1308263163200c4344803d0d520614167403d80621a8421284210cee118c35640258062009200ec0310096007421184270d7d007601886c1084a1b6200bc2630046007c02a40138026010400e826302be2b92009c03d0062004c00b86310509005e01e80310026177c02080bd002e098c19f829700e2015400f809b01a901c601e80310026177c011807101370cfc03181ef01be0a62038c041017a00f401880130bbe0cfc14b801704c601c404d408984fe0a1418e81ba8027010405e803d0112004c19f82970016005c13180d582a2026e3a4804a802700f404480130082005c018826300520154392801e811306f401e4013834a00f40058041002e098c01180710e92012c00983d480e3087c0a681be80ab00c434a869708421094120869880a70bdc111404b80621a1409c867a8083015401e4017807a00c4020800b001203e400b82750096014c0148007065d012e01e8071002f00f400b804b016a0a72025c03d07ce012a00bc03d0082002400580f9002e173c029c01d02b2098c0358052802f00f4018808907c209f412b844506860cfc02482830b2612bc00b40898062082c1674041807a00c4020828107960f840444041807a0104038c2b702ad014e0b08196808300c4194844b00a6010201ec01d04c2098c01e80708113082c168403d8136056401882610386083c17e803d07a20f2c14d806b0032055c0c783ff0111) (ReplayFast.packedGroup 6 0x5b44d740578026028c02b40a786b607ba047c72503de0cdc1a3808e814707bc1a38725066e106c047c14f02922e045b3806984de01060f382d70081015e00680130836001c034804b00ae082c4b14057811e015c053845500ee0ccc1a3833701460d140b483890b6a17d416740a38e5e02ba02bc28708f6024c1eb845105aa0b4c17582d700ae27f451d8131067206341374093866a0d6c1d280d2811f09a451f8a8f12de00cc0368ac308aa0ccc19b81dd156d01b638c858b0be6072c1a581fb0b82028a034c269001a004c20d806900da23b451882a701da024c546406d801a004c20d820100da029c22a808e814f28f430a8a7e811f106c009800d040201b41348333066a0cdc1a380a702ee164c05e80c7011e1854390855e818f0a0c031872f0956014c024873f059d02f61288a7680db01b41eb82d505a60bac16b805703fd01b619a834700da09c42de40af80a60b3c1fb8168814f23e450882a70abe02f419b871b157d0086153802080d328fc47d82a7083601a4561809388aa01b6057833280d301a4221401981260cca006c00d00da012c063801880f32a3412d89c280db00340258026808f1c8c19a402781ca01e40498026801b004c0038287008e0644006802300da1cec134845d050e018c14181ef068e0d4c05382e7059e0bac181831d063e079c20284090b6616dc250810d0a562ecc376861d14fd01b6003800d03de07cc1a381fb00be23244da8933137e0a9c0af8238801b01340068582808f004c00380f304d2025c03680470402096c4da89c302be2e52079c04d044901b654789b702da2a32023c8fb138a01b455b4013800e004c51980470322106c1438269153a29cc011805902be2a6c1f28063152a164c12c803312ca0b9c16782eb024206da023c2691506106c54e8047040200640198965140e04fc54c84510e5e0cd41a3805304e20b3c54d80eb8b260b9a046c34700bd004e00380eb0e762a6c0798035006609a44dc8965153a004c0f78a7305d60d1c0af808c81e7001c075845d015629ca075c019006609a40238965009b0394064804d01ae027a06ec033009625aa053c0a71501031e01a8033126502d6176854681070804138406d854e0792034c5b502d1011e5418a9d04b626e2009c00501ca01b403480470106004c06340b186b60ea406440a78466271204ec20100bb105c02e408b8066184a03fc1f509a610a202ec0330421001e0de800700ba029c545405d800e01745388a7d140a106c04e405d8116001c02e8269083601fc058860b027a25ba058c15f0402106c09f8197006604f44a3407f82be09a45608201034e00cc09e896c80bb2a240af841b07c206dc5b381530a3e04744b1805d0542079414689b705d601fa045c2870046022c053ca0f02ea09a420a8abd014b1bdc0a9408b88360a1c011808b140a29f404ec13f0402029c540408b883609a40458aaf045a182c08b896f009623ea045c15f0836080430a808b08aa023c1ac8334811f27f409f8a3a8117022c0478a0d156a06b40c9408f827e282c0fc8a1081172ab455981f9157d01fe03f86a680b700cc02d407f85fe0a62039c4ab016d01661a580dc800f0a1c005819100b2026c39281ef037a07cc011833f00fa081405882cf01920e941818007046a0c7c39d81f68047008c1348414807f074c084402380fe008c5428a87151600fc54182a502be0294476804b12c608e4544403f807223b40ae8a8880471174392833700462a7c551815f007e026c548807311e2012c09a8966807f09a4554815f154207e455385930e761c9422e89bb03fa01bc0be808f009218140f082e10082127a011c1ef068e117401f802301162aac11989bc8117117404e8233152e022c2ce409d82ee26e2011c1ef068e01f416782eb004500fe3928337013600fc5498aab013a03cc479409d88ba012c09a8968807f026c0f783470e4a0cdc01f84a7152d00fe04d81ef068e1c9419b8269013a057c01f859d00e616d447d819511e900fe47782a9007d027604d81ef068e1c9419b845d0096129c09a896481371c9419f808980fa027a005c2e50016026c044809c811716d40e7407f94e229ec53b8a7508ba1c940f78337068e29e421f807f136a00140458279067e027e02982ce811703ac2af8a72804300840a5407181e2275a033c143027500461178010807f046c5498a9502e22a5a008c08b00e202d401f807108ba0a0c04f80670021028e0518154826b00cc05541098366067a01fc071007e0bf42908283013e0a6c26d872481bb139406e40bb8a82054a052c117007501c6052807080b7051c02d40a5807e0f9c17e82c70a8616fc1eb834f04b901d6567897114261834538407180ea02940388a551482294c0c38bb3044223840258957033228c2038c0a502122c3c5808b15159a07440388b130176244c0258985026a2a2a084c0a50212106c0bf8b110376137c5464109807e02945688ac900e22b3c251827515a6056c1a382fd057902960528109149629ac0e480a904ea29b2084c0a502122984534841b00e229bc0a78a03049e28f2084c109014a290c523841b00e229342518275149e056c1a3832f066a0cdc1e986010abd0296052813915f2071c0548275168d04e60dc80df04ea02a457d40a580e2037c052803f15be18945ff82fd0506027c315829a814b))) (q (q (ReplayFast.packedGroup 6 0x27340a4869d029e2e440218335068e273c0a283fb038200c408180b9138d010e00883d7008501160318122804f2694031826913aa009c132813d126a00cc0ab811f172215fc063860d010601e44e88243138e07ec1a1817d0bb1009e02288cb0022272c22a826913aa009c4e44045809624d404b89b1139a051c03989c905b200cc04c806f01a2273c022852f02d1021619b84f680e7031c0de89d1139a2694031821e80e3116404b85d70052056a035c063087e051c16c81d880d3018c0bb400d80c60032032c01700c709a42cb406192ea00cc1138ae480bb01745724041883a094c020405784d22d0a02ac12d04c1010620e800e807f09a45764031934a02844e6400f8022003c01f80a302a6159c0188b09028a170c0b14031814600fc00781991615003e00780a3007e010402a84530122054c2b380310452056408683df0e5e0a0c0f78725066e097c2af82d705420b3c204831f00a6141202ac45300aa052c5ff820b00ae24ea020c03f001e028c030804104ca07bc392817106a6145c00980d28083115c082803702a62ecc2b38041028a040c0d287350382188c0b040618146003c078803f04ca082c49d801308ba024c22b810504d2082c4cd899f129e15a4020c13b124d00fe007803f08a2052c2da871b066a0cdc1a3804104bd00fe0038061001e00fc134804b0042042201fc03f01e2045a01fc149169a053c5c8814b17fe14fc009820b130e252c0718957130a1b0c06c833917c2019404a817f0c46043c0a0803e80c3023c007405997fe16d40f78725068e0cdc03440578e5e1c9419b80530dca09ba01fc1cd03b5003e007803f00e203c401f800f13b22774063820d0c16049c0898937119a030c4ed403f801e00bc07889e5018e051412085671766031c4d4810317c206944f4823d0382188c4f3402f801e03c401740318226040406a402f805e031c134800b13f605d44a1803101d627e2017c02f08ba031c0058061127d00be22e80c7028a090403085671766040c0d2871f0382188c0058940805b0f94039400f801e00bc01681bd160a2bfc1348b07160201640098a50805f00b40178a831606054c2b3803f02d60444139403f8c1e2a0a017c02d007202bc09e81530ace00bc0a185c301c100be46280e30b5500b6007845d04d202240c6802d0096067c0af815303322ecc4c885bb00262562016c18d08ba064c22e8105124205fc00988e2801f015c044802d150600bc007816b006608fa017c09f1506243407b8980805b015c01f808900c6012c065873b01821cbc0ae81f3040a014c024802d059e0214191806b030200ba031c09f0449015e044826900ae012c0c68119009609a422a819f04d21c9419b80ab0066263c4c9894d09ee262a02bc08904d2015c5838a831606243451181f502221b8a02bc11d011211540518193032a057c03181ef0e4a164c1a385170d4e0b141758107090e043402b811a823b022408e826908aa028c0c58183006606740888134811300a4044419f965e01844c64195820a24620c9c105123d06360038a908307062c0c180bc8317263446381e912c9060e082819900c224c20bec45508ee11d424881b5058611ca09ac123123103ae0e08134813f1cbc075809e82eb00d43834027854e009a0aec45d03ae05720b8c7250a36029a0b0c04b1251057610381a280430394010415b883e09dc1d3818282b3012c4924155806a00cc49c4057887a015a09fc9f50402276a09dc04b132d04c60cf82310341022e100808a814f0044053408b882e022a01fc44f007d00960f18024818f04c4063402380462ae2098c269026101be2c9806e804f10740134139802228d209ac71f08ee06940fd8145048d04c620a80f0824306a4001411d8416260208ccb0313022c1c5118143083a087208bc20b126d042648a8911122e15a446b40f3806a086a067c41d019d039620883d700990386399810281bb06ac0564083883a020a023c451008e1c6a052c41d0149034e18186a6819f080410a40c982320aac0a58153029e2ffc2b384f50315031e01189c0817b001c55140b78026024a05ac011014502be0038a848147001c0118aa281431684120408d8402107403c40838402019a030c41d00c101e6019807880f706bc0c740678066019a03cc143017501de59e85a5144d01b61318be080c300cc0ac405f85520b72027c0cf009e0322011c06100be00440038aa90832117401189bb04d629d2011c011000e29d40af8a0900be11740c8802300260a0c51a81ef01560d1c0198967009623c405980a10382074438f81a3042e2a9c2c980b7018e0822030c0e100bf09a4003801114ea2aa4542805f0c2a004c51a405f950a2aa453a81791375010e16a82d306ee0c0c03d83a50056010a02bc3e50811001e1348006801b0a940134007801a1054003822b1381001e003800d082a2a5c02b8455024600cc06e896b11ee0a9c03b859306660d1c1738337059e0bac11d4057952e2aec00b80dd11ee004c15380ed14710136153802782922d9c14785fd0abd004e0268026801b00340098057014609a4041808d05da00d40b0806d00f201dc1a3805f03ce07ec2d880cf0a620182036ca8f00da02d410c8ac2811b020c13489b7138a18544da408384d228fc51889af00f20804046807680f302bc03c816d0696020c4db40af947a) (ReplayFast.packedGroup 6 0x95c495400380220034001801f04d2008c5508199132d008e008800f0046072402d899c80470044007805b0152267a00fc451037a00445728975028e05cc05b8026800700440018ae501c225d40a3803300e605cc05d85f9004e002410084d301a2021c04d80de8007004400787490006032c00f8033002624ea00fc011046d003600680d1012e000a006c04300220184021801100a20392002c01f008600140088ae70046007c0218011000a00340de80e1005e05140448a168047007c0088005001a2cdc550813d132e02e40c38b630ace019200fc011000a007c59b8b3301322ecc572815f0db62a8200fc011000a00340de80d1003e02d406e8269167d007e06881bd0022007a006c00d001e001400880d101be2b8c5738ae5004625d403583370e49008e008800f00ad005e09280e4801b017413480050022003458d807113e10036002800d002202e412d8b6313c227b44f7808b1276013406480c6801b0044590807113e50016011809500ba003400b8005004602540038009004a02840448031143610fc03f403195ae026c5644025801a0014011800903ea2e44003804b00620514012403195b2002c56540258112286428888d48047001400b8043001e057c003805d007609a406180990226059409f4005800e005c006800501c606f42288ad715b2017c47f805300460494562402395b205140b98036800b005c006800f02be0174002802304b6065c09689e2804709a45958b2501b627aa002c00f037a00c401a809f0009005e01281bd002e2d04071800f004601540968004802f001c00b8073172205145f08a1d145603f4007401795e2003c0038017145900960068b23112a2b6c007800700ba0092006c07d032201e4006800704d2012c01c809300ba04fc01f8044807300e4577407d801e003403c80210096240a03cc08f001a268403c805d01e624f203cc00f12ed01a62698201017d019e066890880cb1ce4085806680c71cdc053404d80962342022c0790146049c09940258226035401d809900e607140e1856709ea0a9406980690b5a03fc1fc835d02de009201cc2010186038c228804d0132029428f81a9010600e44a4401f803e0292017c19104ca004401780e4808306fc09840398096235200dc02111f9000600180130036001c000809902422ecc04982690006025c4d681c90082188c4fd403780ba009a000c003002600e400380370126011446781c301d20004286404584d206440de80310a06005c09380a511b500de0038027008a06f4134803701ea02ca022c02715b6096c004403980ba00e4025804480bb004c001403f80c6234a001c0030037006c01f896114f20274004403f810a002200dc04b007d003600d83d7001900fe01f800700ba00fc09e8269016603040108b830446285202ec269016623ac46a85a5120900fe008803f00af011c032403f802225d4008803f0402017201fc011007d000e0588002800b09a451781eb00ad000e134800300fa00140468007004223a413688e6811b09a40468a4f1486292404e813d12a90236134807d000a001c04688e903d229b2046c0030402030c03c8a5f027a257a001c07d000a06f40018a4311c6049c003400388a201f40028269011a001c001812711d1000e03e8007000a013404c809111ca147c00180010402057c07d80aa811b114403e8005009a237a03ec011027209a45338a650b4a2802002c0050322292c1348a6d0402023c025807c800b00440028139009609a44ad808d14cd002613480b2800b012c0028009000e03ac0d4818f02562562075c9ff0332251206fc01100862b52068c01101a1035e1f281d3095a083a012c1c9004902260448be0819b012c4be40bf89ca02ba059c0b3011e25fa059c0b300222bb2059c13d15c2012c010890a805b113c01640b181be003a04fc179001d01d60078074810b080403c89790b4a2522036c0cd01ae1c9a029c033009625ca00ec01d00a6009c20f8ae100da00cc4b98a15013e1c9404280e280db115c0924053828a05cc56d405188ba011c0928ae4808f29d401a89cb04d204f400980470096285c5768ad5148a0f5c4808ae515ce16940598333066a02fc0a28ac700da2ba41a0809f00a62bac13380b1059e13940288700808f0b4c134813d142e011c16b8aed15aa2b94071833903360952072c01114e901c630d8098803301c4510873b143e117450e800b02da0064013407188be01c2068c00f158d01f64c280d112b9005603e801481c72bdc070c03715ba03840088ae90042012c48340e1848a25ea031c0e5003900be031802e8043018c01040bb80c602ea03cc06300f1032603180c880cf018c033407f80c601fa06cc06301d90136031804c81ab018c06a400180c60002062c0630189034e031856081a3018c0c440cb80c605ea061c0630229030603181508173018c0a640af80c61302055c063026d028e031812e806f09a401b813d12f500de0318af315fa00dc0198147017607ec10081f3159d02860a28742802f018c08a814f002e2e440948be08133018c0a94095804e024e01a80648077018c01d404582aa0112048c0630c3d023e019806481132e44039c063029d01be031814a8037018c00d400f80c6003a021c0630322003a018c06313ee031c4e889ab0142003a013c0c700c6009c4e9826913aa)) (q (ReplayFast.packedGroup 4 0x3605680068017004c5244005800601cc28e802104d202cc000845d0012085c38f8477000a002c0068af501ae00b40df400d8012000438f81a508ee0014047806701660f94107802d0942119c071400b80060304295806f0b6a0014272808101b20d2c17582a1090a0b54167828309420f2c101400180060004005800f011e0032007c00f0016000c00088fc801f000c01080030016000400781bd1589003e005800300022b14001800100e62e4409e80748013000c000800f00220024001800700022b3456281bd01c600544b8807b1425005600180110002002409e8ac48023000c000800b0012023c00d800d809625c2005c0030002003a004c0430006002402c80c48013002c001800708ba070456d8ad9003a2b7c0048185068e0cd2005c45d037a0034021800a801b092412581d503ae0102005c00b001a00a400283e103a60f942c9809b002a01240738491009e0afc07c400d801600141f081df00c607b40f88029050600ac00a80ef0815002e0de80e30006001c00c808900160282001c01100062cdc573800f017a09a403b4003800600440068269003e2b94059804715d6139400b80e109a6059c2918069015e03440fd800b00d9005e0088ae508a2008c00b80d08047004457280cf14e9007e1348011001e012c05a81e9125a) (q (ReplayFast.packedGroup 1 0x1c7c0d2800d00050016004800108ee07ec01e8003004e01cc5c880050012000438f81a5000e026c2cf8ad8800b009c001800900021c7c0d280050016) (ReplayFast.packedGroup 0 0x10086001457880090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18154 : (runProg 6 (evenMask 217) (s18154,get4 s18154 0) p18154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h41 h50 h51 h57 h67 h74 h77 h82 h83 h85 h101 h105 h108 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u73 := (R u105 (R u77 (R u65 Z450 65) 77) 105)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u109 := (R u105 (R u101 (R u77 Z2339 77) 101) 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s18154 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z5849,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u21 Z1484 21),(R Z7179 u74 74),(R u21 Z1484 21),(R u21 Z1484 21)⟩,Z2672,Z3821⟩,⟨⟨Z380,Z6496,Z380,Z380⟩,⟨(R Z1761 u97 97),(R (R Z7500 u82 82) u83 83),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z3009,(R Z4351 u109 109)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6809 u83 83),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2021,(R Z7693 u119 119),Z2021,Z2021⟩,(R u112 (R u96 Z3300 96) 112),Z4965⟩,⟨⟨(R u96 Z1232 96),Z6982,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2361 48),Z3525,Z5487⟩⟩,⟨⟨⟨Z182,Z5992,Z182,Z182⟩,⟨(R u96 Z1557 96),(R (R Z7226 u74 74) u83 83),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2748,Z3859⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6588 u119 119),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1818,(R (R Z7534 u82 82) u118 118),Z1818,Z1818⟩,Z3052,Z4519⟩,⟨⟨(R Z1040 u83 83),Z6846,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u112 Z2065 112),Z7740,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3331,Z5231⟩,⟨⟨(R Z1305 u73 73),(R Z7023 u119 119),(R Z1305 u73 73),(R Z1305 u73 73)⟩,(R u48 Z2409 48),Z3632,Z5541⟩⟩,⟨⟨⟨Z267,Z6148,Z267,Z267⟩,⟨(R u32 Z1629 32),(R Z7321 u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2865,Z3915⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z6708,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1860,(R Z7565 u82 82),Z1860,Z1860⟩,(R Z3127 u57 57),Z4615⟩,⟨⟨(R u21 Z1100 21),(R Z6897 u119 119),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u105 Z2168 105),(R Z7837 u119 119),(R u105 Z2168 105),(R u105 Z2168 105)⟩,Z3424,Z5378⟩,⟨⟨Z1360,(R (R Z7091 u82 82) u119 119),Z1360,Z1360⟩,(R u112 Z2484 112),Z3672,Z5597⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R Z6384 u82 82) u118 118),(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7360,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2958,Z4275⟩,⟨⟨(R Z748 u13 13),Z6768,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u101 Z1954 101),(R Z7596 u83 83),(R u101 Z1954 101),(R u101 Z1954 101)⟩,(R Z3210 u118 118),Z4731⟩,⟨⟨(R u21 Z1164 21),(R (R Z6946 u82 82) u83 83),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u48 Z2248 48),Z3491,Z5436⟩,⟨⟨(R u32 Z1420 32),Z7128,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u113 Z2551 113),Z3762,Z5748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z5864 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u77 Z1511 77),(R (R Z7206 u74 74) u82 82),(R u77 Z1511 77),(R u77 Z1511 77)⟩,Z2677,Z3827⟩,⟨⟨Z404,Z6524,Z404,Z404⟩,⟨Z1770,(R (R Z7517 u82 82) u118 118),Z1770,Z1770⟩,(R (R Z3023 u51 51) u57 57),Z4379⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6816 u83 83),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2035 48),(R Z7700 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3317,Z5053⟩,⟨⟨(R u96 Z1241 96),Z6992,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2385 112),Z3559,Z5504⟩⟩,⟨⟨⟨Z186,(R Z6016 u119 119),Z186,Z186⟩,⟨(R u96 Z1561 96),(R Z7262 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R Z2756 u50 50),Z3864⟩,⟨⟨Z548,(R Z6660 u119 119),Z548,Z548⟩,⟨Z1828,(R Z7538 u82 82),Z1828,Z1828⟩,Z3078,Z4539⟩,⟨⟨(R u21 Z1050 21),(R Z6852 u119 119),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u112 Z2073 112),(R Z7761 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3339,Z5309⟩,⟨⟨Z1315,(R Z7043 u74 74),Z1315,Z1315⟩,(R u112 Z2434 112),Z3639,Z5557⟩⟩,⟨⟨⟨Z285,Z6168,Z285,Z285⟩,⟨(R u96 Z1643 96),(R (R Z7327 u83 83) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z2888 u118 118) u119 119),Z4047⟩,⟨⟨(R (R u77 (R (R Z666 u69 69) u73 73) 77) u109 109),(R Z6734 u82 82),(R (R u77 (R (R Z666 u69 69) u73 73) 77) u109 109),(R (R u77 (R (R Z666 u69 69) u73 73) 77) u109 109)⟩,⟨(R Z1870 u108 108),(R Z7582 u83 83),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z3154 u109 109),Z4635⟩,⟨⟨Z1114,(R (R Z6904 u74 74) u83 83),Z1114,Z1114⟩,Z2199,Z3451,Z5416⟩,⟨⟨Z1375,(R Z7097 u83 83),Z1375,Z1375⟩,(R u113 Z2506 113),Z3688,Z5652⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6398 u82 82),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1734 u2 2),Z7386,(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R (R Z2970 u50 50) u57 57),Z4303⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6778,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1976 u118 118),(R Z7602 u83 83),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3234,Z4800⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R Z6953 u82 82),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,(R u48 Z2255 48),Z3498,Z5440⟩,⟨⟨(R u32 Z1432 32),Z7134,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u113 Z2615 113),Z3767,Z5787⟩⟩⟩,⟨⟨⟨⟨Z158,Z5872,Z158,Z158⟩,⟨(R u32 Z1532 32),(R (R Z7213 u74 74) u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2681,Z3831⟩,⟨⟨Z475,Z6548,Z475,Z475⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z7522 u82 82),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z3035,Z4419⟩,⟨⟨Z992,(R Z6834 u118 118),Z992,Z992⟩,⟨(R u48 Z2044 48),Z7721,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3321,Z5101⟩,⟨⟨Z1254,Z6999,Z1254,Z1254⟩,(R u112 Z2389 112),Z3596,Z5526⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6048 u82 82),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1599 96),(R Z7309 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2796,Z3870⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z6676 u118 118) u119 119),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1843,(R (R (R Z7557 u82 82) u118 118) u119 119),Z1843,Z1843⟩,(R Z3103 u108 108),Z4559⟩,⟨⟨(R u21 Z1057 21),(R Z6880 u119 119),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u105 (R (R Z2133 u73 73) u97 97) 105),Z7768,(R u105 (R (R Z2133 u73 73) u97 97) 105),(R u105 (R (R Z2133 u73 73) u97 97) 105)⟩,Z3385,Z5330⟩,⟨⟨Z1330,(R Z7055 u83 83),Z1330,Z1330⟩,(R u48 Z2457 48),Z3645,Z5574⟩⟩,⟨⟨⟨Z293,(R Z6232 u74 74),Z293,Z293⟩,⟨(R u96 Z1648 96),Z7343,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 (R u105 Z2927 105) 113),Z4131⟩,⟨⟨Z671,Z6739,Z671,Z671⟩,⟨(R u101 (R (R Z1920 u69 69) u97 97) 101),(R Z7586 u83 83),(R u101 (R (R Z1920 u69 69) u97 97) 101),(R u101 (R (R Z1920 u69 69) u97 97) 101)⟩,Z3158,(R Z4695 u109 109)⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z6914 u74 74),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,(R u105 Z2227 105),Z3458,Z5427⟩,⟨⟨Z1380,(R Z7104 u83 83),Z1380,Z1380⟩,(R u113 Z2511 113),Z3735,Z5692⟩⟩,⟨⟨⟨Z354,(R Z6416 u83 83),Z354,Z354⟩,⟨Z1749,(R (R Z7490 u82 82) u83 83),Z1749,Z1749⟩,Z2992,Z4318⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6797 u82 82),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1999 u37 37),(R (R (R Z7623 u83 83) u118 118) u119 119),(R Z1999 u37 37),(R Z1999 u37 37)⟩,Z3260,Z4848⟩,⟨⟨(R u32 Z1209 32),(R Z6960 u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R (R (R Z2317 u13 13) u37 37) u41 41),Z3505,Z5462⟩,⟨⟨(R u96 Z1446 96),(R Z7141 u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2647,Z3774,Z5813⟩⟩⟩,⟨⟨⟨⟨Z178,Z5956,Z178,Z178⟩,⟨(R u96 Z1547 96),(R (R Z7221 u74 74) u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u49 Z2692 49),Z3849⟩,⟨⟨Z512,Z6564,Z512,Z512⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7528 u82 82),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z3047,Z4463⟩,⟨⟨Z1005,Z6839,Z1005,Z1005⟩,⟨(R u48 Z2050 48),(R Z7736 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3325,Z5192⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7005 u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2403 48),Z3616,(R Z5537 u109 109)⟩⟩,⟨⟨⟨Z249,(R Z6088 u119 119),Z249,Z249⟩,⟨(R u96 Z1603 96),(R (R Z7316 u82 82) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z2810 u51 51),Z3880⟩,⟨⟨Z588,(R Z6692 u119 119),Z588,Z588⟩,⟨Z1850,(R (R Z7561 u82 82) u119 119),Z1850,Z1850⟩,Z3109,Z4583⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z6891,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z2156,(R Z7790 u118 118),Z2156,Z2156⟩,Z3395,Z5337⟩,⟨⟨(R Z1355 u82 82),(R Z7085 u82 82),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R u112 Z2474 112),Z3653,Z5581⟩⟩,⟨⟨⟨Z299,(R Z6280 u119 119),Z299,Z299⟩,⟨(R u96 Z1654 96),Z7356,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 (R u105 Z2936 105) 113),Z4223⟩,⟨⟨(R Z723 u74 74),(R Z6761 u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1943,(R (R Z7592 u83 83) u118 118),Z1943,Z1943⟩,Z3194,Z4715⟩,⟨⟨Z1148,Z6922,Z1148,Z1148⟩,(R u105 Z2231 105),Z3465,Z5432⟩,⟨⟨Z1402,Z7119,Z1402,Z1402⟩,(R u113 Z2517 113),Z3758,Z5707⟩⟩,⟨⟨⟨Z366,(R (R Z6432 u83 83) u118 118),Z366,Z366⟩,⟨Z1756,(R (R (R Z7496 u82 82) u83 83) u118 118),Z1756,Z1756⟩,Z2998,Z4331⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6804 u82 82),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2010,(R (R Z7628 u83 83) u119 119),Z2010,Z2010⟩,(R u48 (R u32 Z3274 32) 48),Z4938⟩,⟨⟨(R u32 Z1218 32),(R (R Z6966 u83 83) u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2350 48),Z3519,Z5479⟩,⟨⟨(R u96 Z1458 96),(R Z7166 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R (R Z2652 u50 50) u51 51),Z3810,Z5833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z5852,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R Z1489 u13 13),(R Z7186 u74 74),(R Z1489 u13 13),(R Z1489 u13 13)⟩,Z2673,Z3823⟩,⟨⟨Z382,Z6512,Z382,Z382⟩,⟨(R Z1762 u97 97),(R Z7512 u82 82),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z3018,Z4355⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6812 u83 83),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z2028 u119 119),Z7694,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u112 (R u96 Z3306 96) 112),Z4969⟩,⟨⟨(R u96 Z1235 96),Z6983,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2362 48),Z3528,(R Z5499 u109 109)⟩⟩,⟨⟨⟨Z183,Z5996,Z183,Z183⟩,⟨(R u96 Z1558 96),(R Z7238 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2749,Z3860⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6592,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1819,(R (R Z7535 u82 82) u119 119),Z1819,Z1819⟩,Z3054,Z4523⟩,⟨⟨(R Z1041 u82 82),Z6847,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u112 Z2067 112),(R Z7755 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3333,Z5233⟩,⟨⟨(R Z1306 u73 73),Z7025,(R Z1306 u73 73),(R Z1306 u73 73)⟩,(R u48 Z2410 48),Z3633,Z5547⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z6152 u118 118),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1633 32),(R Z7322 u83 83),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2866,Z3991⟩,⟨⟨(R Z616 u108 108),Z6712,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1865 u108 108),(R Z7566 u82 82),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z3130 u57 57),Z4618⟩,⟨⟨(R u21 Z1101 21),Z6900,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u105 Z2170 105),Z7841,(R u105 Z2170 105),(R u105 Z2170 105)⟩,Z3427,Z5381⟩,⟨⟨Z1369,(R Z7093 u82 82),Z1369,Z1369⟩,(R u112 (R Z2487 u108 108) 112),Z3675,Z5607⟩⟩,⟨⟨⟨Z335,(R (R Z6388 u82 82) u119 119),Z335,Z335⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7361,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2959,Z4283⟩,⟨⟨Z749,Z6769,Z749,Z749⟩,⟨(R u101 Z1955 101),(R Z7599 u83 83),(R u101 Z1955 101),(R u101 Z1955 101)⟩,Z3211,Z4737⟩,⟨⟨Z1167,(R Z6948 u82 82),Z1167,Z1167⟩,(R u48 Z2249 48),Z3493,Z5437⟩,⟨⟨(R u32 Z1426 32),Z7131,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u113 Z2556 113),Z3763,Z5751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z5865 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1514 u85 85),(R (R Z7209 u74 74) u82 82),(R Z1514 u85 85),(R Z1514 u85 85)⟩,Z2678,Z3828⟩,⟨⟨Z405,Z6528,Z405,Z405⟩,⟨(R Z1787 u3 3),(R (R Z7518 u82 82) u119 119),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R (R Z3025 u51 51) u57 57),Z4391⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6817 u83 83),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2038 48),(R Z7701 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3318,Z5056⟩,⟨⟨(R u96 Z1242 96),(R Z6996 u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2386 112),Z3560,Z5505⟩⟩,⟨⟨⟨Z187,(R Z6036 u74 74),Z187,Z187⟩,⟨(R u32 Z1575 32),(R (R Z7279 u74 74) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z2757 u50 50),Z3866⟩,⟨⟨Z557,Z6664,Z557,Z557⟩,⟨Z1834,(R (R Z7553 u82 82) u119 119),Z1834,Z1834⟩,Z3080,Z4546⟩,⟨⟨(R u21 Z1051 21),Z6854,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u112 Z2074 112),(R Z7762 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3341,Z5313⟩,⟨⟨Z1316,(R Z7050 u74 74),Z1316,Z1316⟩,(R u112 Z2435 112),Z3641,Z5563⟩⟩,⟨⟨⟨Z289,(R (R Z6216 u74 74) u118 118),Z289,Z289⟩,⟨(R u96 Z1644 96),(R (R Z7328 u83 83) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2890 u118 118) u119 119),Z4091⟩,⟨⟨(R (R u77 (R Z668 u69 69) 77) u109 109),(R Z6735 u83 83),(R (R u77 (R Z668 u69 69) 77) u109 109),(R (R u77 (R Z668 u69 69) 77) u109 109)⟩,⟨(R u101 Z1900 101),(R (R Z7583 u83 83) u118 118),(R u101 Z1900 101),(R u101 Z1900 101)⟩,(R Z3155 u109 109),Z4643⟩,⟨⟨Z1121,(R Z6906 u74 74),Z1121,Z1121⟩,Z2209,Z3452,Z5417⟩,⟨⟨Z1376,(R Z7098 u83 83),Z1376,Z1376⟩,(R u113 Z2507 113),Z3708,Z5671⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z6400 u82 82),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z7393 u119 119),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,(R (R Z2971 u50 50) u57 57),Z4307⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6793 u82 82) u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1977,(R Z7603 u83 83),Z1977,Z1977⟩,Z3235,Z4811⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R Z6955 u82 82) u119 119),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u48 Z2259 48),Z3500,Z5442⟩,⟨⟨(R u96 Z1440 96),Z7136,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2628,Z3769,Z5788⟩⟩⟩,⟨⟨⟨⟨Z159,Z5874,Z159,Z159⟩,⟨(R u32 Z1534 32),(R (R Z7216 u74 74) u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u49 Z2682 49),Z3842⟩,⟨⟨Z478,(R Z6552 u118 118),Z478,Z478⟩,⟨Z1796,(R Z7525 u82 82),Z1796,Z1796⟩,Z3044,Z4431⟩,⟨⟨Z993,(R Z6835 u119 119),Z993,Z993⟩,⟨(R u48 Z2045 48),(R Z7727 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3322,Z5137⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z7000,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u112 Z2390 112),Z3613,Z5528⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z6063,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1600 96),(R Z7310 u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2797,Z3874⟩,⟨⟨Z567,(R Z6680 u118 118),Z567,Z567⟩,⟨Z1844,(R (R Z7558 u82 82) u118 118),Z1844,Z1844⟩,(R Z3104 u108 108),(R Z4571 u109 109)⟩,⟨⟨(R u21 Z1058 21),(R Z6887 u82 82),(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u109 109),(R Z7782 u118 118),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u109 109),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u109 109)⟩,Z3392,Z5332⟩,⟨⟨Z1337,Z7058,Z1337,Z1337⟩,(R u48 Z2458 48),Z3647,Z5576⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6244 u83 83),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1649 96),Z7347,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2928 113),Z4155⟩,⟨⟨(R Z694 u13 13),Z6742,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u109 109),(R Z7587 u83 83),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u109 109),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u109 109)⟩,Z3163,(R Z4703 u109 109)⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6916 u74 74),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R u105 Z2228 105),Z3460,Z5429⟩,⟨⟨Z1390,(R Z7105 u83 83),Z1390,Z1390⟩,(R u113 Z2512 113),Z3739,(R Z5701 u109 109)⟩⟩,⟨⟨⟨Z356,(R Z6425 u83 83),Z356,Z356⟩,⟨Z1751,(R (R Z7491 u82 82) u83 83),Z1751,Z1751⟩,Z2993,Z4319⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6800 u82 82),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2002,(R (R Z7624 u83 83) u118 118),Z2002,Z2002⟩,(R Z3261 u119 119),Z4875⟩,⟨⟨(R u32 Z1210 32),(R Z6961 u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R (R Z2318 u13 13) u41 41),Z3506,Z5463⟩,⟨⟨(R u96 Z1450 96),Z7144,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2648,Z3793,Z5815⟩⟩⟩,⟨⟨⟨⟨Z179,(R Z5963 u74 74),Z179,Z179⟩,⟨(R u96 Z1548 96),(R (R (R Z7222 u74 74) u83 83) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u49 (R u21 Z2694 21) 49),Z3852⟩,⟨⟨Z518,Z6568,Z518,Z518⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7529 u82 82),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z3048,Z4483⟩,⟨⟨Z1014,Z6842,Z1014,Z1014⟩,⟨(R u112 Z2058 112),(R Z7737 u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3326,Z5208⟩,⟨⟨Z1281,Z7006,Z1281,Z1281⟩,(R u48 Z2404 48),Z3617,Z5538⟩⟩,⟨⟨⟨Z261,Z6092,Z261,Z261⟩,⟨(R u96 Z1604 96),(R Z7317 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z2813 u51 51),Z3881⟩,⟨⟨Z590,(R Z6696 u119 119),Z590,Z590⟩,⟨Z1851,(R (R Z7562 u82 82) u119 119),Z1851,Z1851⟩,Z3114,Z4587⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z6892,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R Z2157 u41 41),(R Z7791 u119 119),(R Z2157 u41 41),(R Z2157 u41 41)⟩,Z3397,Z5338⟩,⟨⟨(R (R Z1357 u74 74) u82 82),(R Z7086 u82 82),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,(R u112 Z2475 112),Z3654,Z5582⟩⟩,⟨⟨⟨Z300,Z6292,Z300,Z300⟩,⟨(R u96 Z1656 96),(R Z7357 u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2937 113),Z4251⟩,⟨⟨Z724,(R Z6763 u74 74),Z724,Z724⟩,⟨(R Z1946 u37 37),(R (R Z7593 u83 83) u119 119),(R Z1946 u37 37),(R Z1946 u37 37)⟩,(R Z3205 u118 118),Z4718⟩,⟨⟨(R u21 Z1159 21),Z6923,(R u21 Z1159 21),(R u21 Z1159 21)⟩,(R Z2240 u108 108),Z3467,Z5433⟩,⟨⟨(R Z1407 u83 83),Z7122,(R Z1407 u83 83),(R Z1407 u83 83)⟩,(R u113 Z2519 113),Z3759,Z5728⟩⟩,⟨⟨⟨Z377,(R (R Z6436 u83 83) u119 119),Z377,Z377⟩,⟨Z1757,(R (R (R Z7497 u82 82) u83 83) u119 119),Z1757,Z1757⟩,Z2999,Z4335⟩,⟨⟨Z894,(R Z6805 u82 82),Z894,Z894⟩,⟨(R u101 Z2014 101),(R (R Z7629 u83 83) u119 119),(R u101 Z2014 101),(R u101 Z2014 101)⟩,(R u48 (R u32 Z3280 32) 48),Z4953⟩,⟨⟨(R u32 Z1219 32),(R Z6968 u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2351 48),Z3521,Z5480⟩,⟨⟨Z1466,(R Z7169 u119 119),Z1466,Z1466⟩,Z2664,Z3811,Z5834⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z5859,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,⟨(R u77 Z1498 77),(R (R (R Z7202 u74 74) u82 82) u83 83),(R u77 Z1498 77),(R u77 Z1498 77)⟩,Z2675,Z3825⟩,⟨⟨Z386,(R Z6516 u118 118),Z386,Z386⟩,⟨(R Z1763 u97 97),(R Z7513 u82 82),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R (R Z3020 u51 51) u57 57),Z4363⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z6813 u83 83) u118 118),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2030,Z7695,Z2030,Z2030⟩,(R u112 (R u96 Z3309 96) 112),Z5001⟩,⟨⟨(R u96 Z1236 96),(R Z6988 u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2363 48),Z3553,(R Z5501 u109 109)⟩⟩,⟨⟨⟨Z184,Z6008,Z184,Z184⟩,⟨(R u96 Z1559 96),(R Z7239 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2750,Z3861⟩,⟨⟨Z544,Z6600,Z544,Z544⟩,⟨Z1821,(R Z7536 u82 82),Z1821,Z1821⟩,Z3075,(R Z4535 u109 109)⟩,⟨⟨(R u21 Z1045 21),Z6850,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u112 Z2070 112),Z7758,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3335,(R Z5303 u109 109)⟩,⟨⟨Z1307,(R (R Z7040 u74 74) u83 83),Z1307,Z1307⟩,(R u112 Z2432 112),Z3635,Z5548⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z6156 u119 119),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1640 32),(R Z7323 u83 83),(R u32 Z1640 32),(R u32 Z1640 32)⟩,Z2885,Z3999⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z6720,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1866 u108 108),(R Z7578 u83 83),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z3131 u57 57),Z4619⟩,⟨⟨(R u21 Z1102 21),(R Z6901 u74 74),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z7845 u118 118) u119 119),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,Z3433,Z5389⟩,⟨⟨Z1371,(R Z7094 u82 82),Z1371,Z1371⟩,(R u49 Z2500 49),Z3679,Z5624⟩⟩,⟨⟨⟨Z346,(R Z6392 u82 82),Z346,Z346⟩,⟨Z1712,(R Z7365 u118 118),Z1712,Z1712⟩,Z2962,(R Z4295 u109 109)⟩,⟨⟨(R u77 Z761 77),(R Z6775 u119 119),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u101 Z1957 101),(R (R Z7600 u83 83) u118 118),(R u101 Z1957 101),(R u101 Z1957 101)⟩,Z3222,Z4767⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6949 u82 82),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R u48 Z2253 48),Z3495,(R Z5438 u109 109)⟩,⟨⟨(R u32 Z1430 32),(R Z7132 u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u113 Z2603 113),Z3764,Z5760⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z5870,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1519,(R (R (R Z7210 u74 74) u82 82) u118 118),Z1519,Z1519⟩,Z2679,Z3829⟩,⟨⟨Z471,Z6532,Z471,Z471⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z7520 u82 82),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z3026,(R Z4403 u109 109)⟩,⟨⟨Z989,Z6829,Z989,Z989⟩,⟨(R u48 Z2039 48),Z7702,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3319,Z5089⟩,⟨⟨(R u96 Z1245 96),(R Z6997 u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2387 112),Z3561,Z5506⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6040,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1576 32),(R (R (R Z7283 u74 74) u118 118) u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R Z2759 u50 50),Z3868⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z6668,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1840,(R Z7554 u82 82),Z1840,Z1840⟩,Z3087,Z4547⟩,⟨⟨(R u21 Z1052 21),Z6855,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u112 Z2076 112),(R Z7764 u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3372,Z5314⟩,⟨⟨Z1317,(R Z7051 u74 74),Z1317,Z1317⟩,(R u112 Z2436 112),Z3642,Z5564⟩⟩,⟨⟨⟨Z291,(R (R Z6220 u74 74) u119 119),Z291,Z291⟩,⟨(R u96 Z1645 96),(R Z7329 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z2892 u118 118),Z4119⟩,⟨⟨(R (R u77 (R (R Z669 u69 69) u73 73) 77) u109 109),Z6737,(R (R u77 (R (R Z669 u69 69) u73 73) 77) u109 109),(R (R u77 (R (R Z669 u69 69) u73 73) 77) u109 109)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u109 109),(R (R Z7584 u83 83) u119 119),(R (R u101 (R Z1918 u97 97) 101) u109 109),(R (R u101 (R Z1918 u97 97) 101) u109 109)⟩,(R Z3156 u109 109),Z4647⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6907 u74 74),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R Z2211 u41 41),Z3454,Z5418⟩,⟨⟨Z1377,(R (R Z7102 u83 83) u118 118),Z1377,Z1377⟩,(R u113 Z2508 113),Z3716,Z5679⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6408 u83 83),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1736 u2 2) u50 50),(R Z7394 u119 119),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,Z2978,Z4311⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6795 u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1996,(R Z7604 u83 83),Z1996,Z1996⟩,Z3236,Z4812⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z6956 u82 82),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,(R u48 Z2260 48),Z3501,Z5453⟩,⟨⟨(R u96 Z1444 96),Z7139,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2645,Z3771,(R Z5807 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z5934 u118 118),Z160,Z160⟩,⟨(R u32 Z1535 32),(R (R Z7217 u74 74) u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u49 Z2686 49),Z3847⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z6553 u119 119),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1797,(R (R Z7526 u82 82) u118 118),Z1797,Z1797⟩,Z3045,Z4435⟩,⟨⟨Z998,Z6836,Z998,Z998⟩,⟨(R u48 Z2047 48),(R Z7728 u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3323,Z5164⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7003,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2401,Z3614,Z5529⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z6080,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1601 96),(R Z7311 u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2807,Z3875⟩,⟨⟨Z568,(R Z6684 u118 118),Z568,Z568⟩,⟨Z1845,(R (R Z7559 u82 82) u118 118),Z1845,Z1845⟩,Z3105,Z4575⟩,⟨⟨(R u21 Z1062 21),(R Z6888 u83 83),(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u109 109),(R Z7783 u119 119),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u109 109),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u109 109)⟩,Z3393,(R Z5335 u109 109)⟩,⟨⟨Z1340,(R (R Z7082 u82 82) u83 83),Z1340,Z1340⟩,(R u48 Z2471 48),Z3649,(R Z5579 u109 109)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6272,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1651 96),(R Z7349 u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 (R u105 Z2933 105) 113),Z4187⟩,⟨⟨(R Z695 u13 13),(R (R Z6751 u74 74) u83 83),(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109),(R Z7588 u83 83),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109)⟩,Z3167,(R Z4707 u109 109)⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z6919 u83 83),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,(R u105 Z2229 105),Z3462,Z5430⟩,⟨⟨Z1398,(R Z7106 u83 83),Z1398,Z1398⟩,(R u113 Z2514 113),Z3741,Z5704⟩⟩,⟨⟨⟨Z357,(R Z6427 u83 83),Z357,Z357⟩,⟨Z1753,(R (R Z7492 u82 82) u83 83),Z1753,Z1753⟩,Z2994,Z4326⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6801 u82 82) u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u101 Z2004 101),(R (R Z7625 u83 83) u118 118),(R u101 Z2004 101),(R u101 Z2004 101)⟩,(R Z3262 u119 119),Z4900⟩,⟨⟨(R u32 Z1215 32),(R Z6962 u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R (R Z2319 u13 13) u37 37),Z3515,Z5472⟩,⟨⟨(R u96 Z1456 96),Z7162,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R (R Z2649 u50 50) u51 51),Z3794,Z5816⟩⟩⟩,⟨⟨⟨⟨Z180,(R Z5964 u74 74),Z180,Z180⟩,⟨(R u96 Z1549 96),(R (R (R Z7223 u74 74) u83 83) u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u49 (R u21 Z2699 21) 49),Z3854⟩,⟨⟨Z519,Z6580,Z519,Z519⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z7530 u82 82),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z3049,Z4510⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z6843 u118 118),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u112 Z2061 112),Z7738,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3327,Z5209⟩,⟨⟨Z1287,Z7007,Z1287,Z1287⟩,(R u48 Z2405 48),Z3619,Z5539⟩⟩,⟨⟨⟨Z262,(R Z6120 u83 83),Z262,Z262⟩,⟨(R u96 Z1605 96),(R Z7318 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2840,Z3882⟩,⟨⟨Z591,(R Z6700 u119 119),Z591,Z591⟩,⟨Z1854,(R (R Z7563 u82 82) u119 119),Z1854,Z1854⟩,Z3115,(R Z4603 u109 109)⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z6895,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2162,(R Z7793 u119 119),Z2162,Z2162⟩,Z3399,Z5339⟩,⟨⟨(R (R Z1358 u74 74) u82 82),(R Z7089 u82 82),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,(R u112 Z2478 112),Z3656,Z5583⟩⟩,⟨⟨⟨Z309,(R (R Z6352 u82 82) u83 83),Z309,Z309⟩,⟨(R u96 Z1657 96),(R Z7358 u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 (R u105 Z2939 105) 113),Z4255⟩,⟨⟨(R Z745 u13 13),(R Z6765 u82 82),(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1950,(R Z7594 u83 83),Z1950,Z1950⟩,(R Z3206 u118 118),Z4719⟩,⟨⟨(R u21 Z1160 21),(R Z6928 u119 119),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2243 48),Z3488,Z5434⟩,⟨⟨(R Z1408 u83 83),(R Z7123 u118 118),(R Z1408 u83 83),(R Z1408 u83 83)⟩,(R u113 (R Z2521 u97 97) 113),Z3760,Z5731⟩⟩,⟨⟨⟨Z378,(R Z6444 u83 83),Z378,Z378⟩,⟨(R Z1759 u97 97),(R (R Z7498 u82 82) u83 83),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z3005,Z4339⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6807 u83 83),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u101 Z2016 101),(R Z7631 u83 83),(R u101 Z2016 101),(R u101 Z2016 101)⟩,(R u48 (R u32 Z3283 32) 48),Z4959⟩,⟨⟨(R u32 Z1221 32),(R Z6969 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2352 48),Z3522,Z5484⟩,⟨⟨(R u21 Z1475 21),(R (R Z7174 u74 74) u82 82),(R u21 Z1475 21),(R u21 Z1475 21)⟩,Z2670,Z3813,Z5836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z5862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u77 Z1504 77),(R (R Z7205 u74 74) u82 82),(R u77 Z1504 77),(R u77 Z1504 77)⟩,Z2676,Z3826⟩,⟨⟨Z403,(R Z6520 u119 119),Z403,Z403⟩,⟨Z1765,(R Z7516 u82 82),Z1765,Z1765⟩,(R (R Z3021 u51 51) u57 57),Z4367⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6815 u83 83),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2032 48),Z7696,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5028⟩,⟨⟨(R u96 Z1238 96),Z6989,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2364 48),Z3555,(R Z5502 u109 109)⟩⟩,⟨⟨⟨Z185,(R Z6012 u118 118),Z185,Z185⟩,⟨(R u96 Z1560 96),(R (R Z7261 u74 74) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2754,Z3863⟩,⟨⟨Z545,(R Z6656 u118 118),Z545,Z545⟩,⟨Z1822,(R Z7537 u82 82),Z1822,Z1822⟩,Z3077,Z4538⟩,⟨⟨(R u21 Z1046 21),(R Z6851 u118 118),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u112 Z2071 112),(R (R Z7759 u118 118) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3337,Z5308⟩,⟨⟨Z1312,(R Z7042 u74 74),Z1312,Z1312⟩,(R u112 Z2433 112),Z3637,Z5550⟩⟩,⟨⟨⟨Z284,Z6164,Z284,Z284⟩,⟨(R u32 Z1642 32),(R Z7326 u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2887 u118 118) u119 119),Z4019⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z6721,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R Z1869 u108 108),(R Z7579 u83 83),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z3152 u109 109),(R Z4631 u109 109)⟩,⟨⟨(R u21 Z1105 21),(R (R Z6903 u74 74) u82 82),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2189,(R Z7851 u119 119),Z2189,Z2189⟩,Z3434,Z5414⟩,⟨⟨Z1374,(R Z7096 u83 83),Z1374,Z1374⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3680,Z5649⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6396 u82 82),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1723,Z7369,Z1723,Z1723⟩,(R (R Z2968 u50 50) u57 57),Z4299⟩,⟨⟨Z775,Z6776,Z775,Z775⟩,⟨(R u101 Z1959 101),(R (R Z7601 u83 83) u119 119),(R u101 Z1959 101),(R u101 Z1959 101)⟩,Z3223,Z4785⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R Z6950 u82 82),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,(R u48 Z2254 48),Z3496,Z5439⟩,⟨⟨(R u32 Z1431 32),(R Z7133 u119 119),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u113 Z2604 113),Z3765,Z5785⟩⟩⟩,⟨⟨⟨⟨Z141,Z5871,Z141,Z141⟩,⟨(R u32 Z1522 32),(R (R (R Z7211 u74 74) u82 82) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2680,Z3830⟩,⟨⟨Z472,Z6536,Z472,Z472⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z7521 u82 82),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z3031,Z4415⟩,⟨⟨Z990,Z6830,Z990,Z990⟩,⟨(R u48 Z2041 48),(R Z7719 u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3320,Z5100⟩,⟨⟨(R u96 Z1247 96),Z6998,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2388 112),Z3564,Z5508⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6046 u82 82),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1578 32),(R Z7291 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2795,Z3869⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z6672,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1841,(R Z7556 u82 82),Z1841,Z1841⟩,(R Z3101 u108 108),Z4551⟩,⟨⟨(R u21 Z1056 21),Z6872,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R (R u105 (R (R Z2131 u73 73) u97 97) 105) u109 109),(R Z7765 u119 119),(R (R u105 (R (R Z2131 u73 73) u97 97) 105) u109 109),(R (R u105 (R (R Z2131 u73 73) u97 97) 105) u109 109)⟩,Z3378,Z5329⟩,⟨⟨Z1327,(R Z7054 u82 82),Z1327,Z1327⟩,(R u112 Z2437 112),Z3644,Z5565⟩⟩,⟨⟨⟨Z292,(R Z6224 u74 74),Z292,Z292⟩,⟨(R u96 Z1647 96),(R Z7331 u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2921 113),Z4130⟩,⟨⟨(R (R u77 (R (R Z670 u69 69) u73 73) 77) u109 109),Z6738,(R (R u77 (R (R Z670 u69 69) u73 73) 77) u109 109),(R (R u77 (R (R Z670 u69 69) u73 73) 77) u109 109)⟩,⟨(R (R u101 (R (R Z1919 u69 69) u97 97) 101) u109 109),(R Z7585 u83 83),(R (R u101 (R (R Z1919 u69 69) u97 97) 101) u109 109),(R (R u101 (R (R Z1919 u69 69) u97 97) 101) u109 109)⟩,(R Z3157 u109 109),Z4671⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z6908 u74 74),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,(R u105 Z2226 105),Z3455,Z5423⟩,⟨⟨Z1378,(R (R Z7103 u83 83) u119 119),Z1378,Z1378⟩,(R u113 Z2510 113),Z3733,Z5686⟩⟩,⟨⟨⟨Z353,(R Z6412 u83 83),Z353,Z353⟩,⟨(R (R Z1737 u2 2) u50 50),Z7395,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,Z2984,Z4315⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6796 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1998 u37 37),(R Z7622 u83 83),(R Z1998 u37 37),(R Z1998 u37 37)⟩,(R Z3258 u119 119),Z4816⟩,⟨⟨(R u32 Z1203 32),(R Z6958 u82 82),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2261 48),Z3503,(R Z5459 u109 109)⟩,⟨⟨(R u96 Z1445 96),(R Z7140 u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2646,Z3773,(R Z5809 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z5938 u119 119),Z161,Z161⟩,⟨(R u96 Z1546 96),(R (R Z7218 u74 74) u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u49 (R u21 Z2688 21) 49),Z3848⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z6556 u119 119),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1799,(R (R Z7527 u82 82) u119 119),Z1799,Z1799⟩,Z3046,Z4455⟩,⟨⟨Z999,Z6838,Z999,Z999⟩,⟨(R u48 Z2048 48),Z7735,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3324,Z5189⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7004 u118 118),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2402 48),Z3615,Z5534⟩⟩,⟨⟨⟨Z247,(R Z6084 u118 118),Z247,Z247⟩,⟨(R u96 Z1602 96),(R Z7314 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z2809 u51 51),Z3877⟩,⟨⟨Z581,(R Z6688 u118 118),Z581,Z581⟩,⟨Z1847,(R (R Z7560 u82 82) u118 118),Z1847,Z1847⟩,Z3108,Z4579⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z6890,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z2136,(R (R Z7787 u118 118) u119 119),Z2136,Z2136⟩,Z3394,Z5336⟩,⟨⟨(R (R Z1354 u74 74) u82 82),(R Z7084 u82 82),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,(R u112 Z2472 112),Z3651,(R Z5580 u109 109)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6276 u118 118),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1652 96),Z7353,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2934 113),Z4195⟩,⟨⟨(R u77 Z706 77),(R Z6753 u74 74),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1924,(R Z7591 u83 83),Z1924,Z1924⟩,Z3184,Z4711⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z6921,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,(R u105 Z2230 105),Z3464,Z5431⟩,⟨⟨Z1399,Z7118,Z1399,Z1399⟩,(R u113 Z2515 113),Z3756,Z5706⟩⟩,⟨⟨⟨Z359,(R Z6428 u83 83),Z359,Z359⟩,⟨Z1755,(R (R Z7495 u82 82) u83 83),Z1755,Z1755⟩,Z2995,Z4327⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6802 u82 82) u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u101 Z2007 101),(R (R Z7627 u83 83) u119 119),(R u101 Z2007 101),(R u101 Z2007 101)⟩,Z3264,Z4903⟩,⟨⟨(R u32 Z1216 32),(R Z6965 u83 83),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R (R (R Z2320 u13 13) u37 37) u41 41),Z3517,(R Z5476 u109 109)⟩,⟨⟨(R u96 Z1457 96),(R Z7164 u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R (R Z2651 u50 50) u51 51),Z3800,Z5832⟩⟩⟩,⟨⟨⟨⟨Z181,(R Z5980 u83 83),Z181,Z181⟩,⟨(R u96 Z1556 96),(R (R Z7225 u74 74) u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 (R u101 Z2724 101) 113),Z3855⟩,⟨⟨Z522,(R Z6584 u118 118),Z522,Z522⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7533 u82 82),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z3050,Z4511⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z6844 u119 119),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u112 Z2064 112),Z7739,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3328,Z5221⟩,⟨⟨(R Z1304 u73 73),Z7008,(R Z1304 u73 73),(R Z1304 u73 73)⟩,(R u48 Z2406 48),Z3620,Z5540⟩⟩,⟨⟨⟨Z263,Z6128,Z263,Z263⟩,⟨(R u96 Z1607 96),(R Z7319 u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2841,Z3885⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z6704,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1856,(R Z7564 u82 82),Z1856,Z1856⟩,Z3121,Z4607⟩,⟨⟨Z1095,(R Z6896 u118 118),Z1095,Z1095⟩,⟨(R u105 Z2167 105),Z7795,(R u105 Z2167 105),(R u105 Z2167 105)⟩,Z3418,Z5362⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R (R Z7090 u82 82) u118 118),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,(R u112 Z2479 112),Z3658,Z5585⟩⟩,⟨⟨⟨Z320,(R Z6380 u82 82),Z320,Z320⟩,⟨(R u96 Z1658 96),Z7359,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2946,Z4263⟩,⟨⟨(R Z747 u13 13),(R Z6766 u83 83),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u101 Z1951 101),(R Z7595 u83 83),(R u101 Z1951 101),(R u101 Z1951 101)⟩,(R Z3208 u118 118),Z4730⟩,⟨⟨(R u21 Z1161 21),Z6929,(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u48 Z2247 48),Z3489,Z5435⟩,⟨⟨(R Z1411 u83 83),Z7125,(R Z1411 u83 83),(R Z1411 u83 83)⟩,(R u113 Z2550 113),Z3761,(R Z5743 u109 109)⟩⟩,⟨⟨⟨Z379,(R Z6448 u83 83),Z379,Z379⟩,⟨(R Z1760 u97 97),(R (R Z7499 u82 82) u83 83),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z3006,Z4342⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6808 u83 83),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u101 Z2018 101),Z7688,(R u101 Z2018 101),(R u101 Z2018 101)⟩,(R u48 (R u32 Z3284 32) 48),Z4964⟩,⟨⟨(R u96 Z1229 96),(R Z6970 u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2360 48),Z3524,Z5486⟩,⟨⟨(R u21 Z1481 21),(R (R Z7175 u74 74) u83 83),(R u21 Z1481 21),(R u21 Z1481 21)⟩,Z2671,Z3820,Z5837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18154 ok18154)
