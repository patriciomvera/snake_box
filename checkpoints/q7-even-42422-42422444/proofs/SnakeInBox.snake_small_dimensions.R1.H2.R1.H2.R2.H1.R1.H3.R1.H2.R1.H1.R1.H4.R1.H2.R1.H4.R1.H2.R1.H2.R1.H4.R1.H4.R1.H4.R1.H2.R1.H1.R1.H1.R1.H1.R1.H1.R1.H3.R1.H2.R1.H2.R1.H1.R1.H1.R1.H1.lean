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
private def s30288 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 702640711203520528) (lf 882803388063301670) (lf 548875)) (node (lf 3288719377) (lf 7526956208386795044880) (lf 3288719377) (lf 3288719377)) (node (lf 5436465229) (lf 9372081013107238862932) (lf 5436465229) (lf 5436465229)) (node (lf 1153058410315284664) (lf 1125974681820905480) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 43433863553039) (lf 1144003926019784732) (lf 13288456262) (lf 43433863553039)) (node (lf 1107986675685277846) (lf 7896107267041817853976) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16846151899) (lf 88520215805966) (lf 16846151899) (lf 16846151899)) (node (lf 3285391) (lf 801717706734059532) (lf 3285391) (lf 3285391))) (node (node (lf 84628054252200188107210772) (lf 1144008871808360492) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341855) (lf 7822203205952626606120) (lf 8523341855) (lf 8523341855)) (node (lf 23757406274) (lf 141299189956646) (lf 23757406274) (lf 23757406274)) (node (lf 3326251) (lf 9530359822) (lf 3326251) (lf 3326251))) (node (node (lf 1384489) (lf 981894680869027912) (lf 1384489) (lf 1384489)) (node (lf 126458200129735) (lf 9371846805035894243374) (lf 126458200129735) (lf 126458200129735)) (node (lf 62129856700463) (lf 141304022384748) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342691) (lf 7305793441184017317910) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1188989886728962057) (lf 927820693310562320) (lf 901158) (lf 1188989886728962057)) (node (lf 16174686377) (lf 8855148803294062952464) (lf 16174686377) (lf 16174686377)) (node (lf 14027432081) (lf 88519813005320) (lf 14027432081) (lf 14027432081)) (node (lf 140204578857147) (lf 9127706632) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 26939175854089) (lf 1080950779504255006) (lf 16778215532) (lf 26939175854089)) (node (lf 16711622839) (lf 7822230220953321111580) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 10804822036) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 76973196804108) (lf 3293455) (lf 3293455))) (node (node (lf 14698373267) (lf 1116988376039227438) (lf 14698373267) (lf 14698373267)) (node (lf 401441) (lf 8855401018067335692328) (lf 401441) (lf 401441)) (node (lf 16577798375) (lf 141304022384678) (lf 16577798375) (lf 16577798375)) (node (lf 3506497) (lf 2550431764) (lf 3506497) (lf 3506497))) (node (node (lf 127555161366664) (lf 1135019264605519939) (lf 127555161366664) (lf 127555161366664)) (node (lf 110514274869385) (lf 9371864822732938641460) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846332147) (lf 639585916293333000) (lf 16846332147) (lf 16846332147)) (node (lf 3408241) (lf 9224480004834669281302) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1006739467) (lf 810737553325326360) (lf 108863597101106) (lf 1006739467)) (node (lf 1482805) (lf 7379400274593406222360) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 88519813742600) (lf 1761367) (lf 1761367)) (node (lf 1153060609606975708) (lf 639588115450806284) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 7674638256168252833928) (lf 963862690173468712) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16845856947) (lf 7379454321087469649950) (lf 16845856947) (lf 16845856947)) (node (lf 6375989279) (lf 82465788272662) (lf 6375989279) (lf 6375989279)) (node (lf 3490073) (lf 78067876003854) (lf 3490073) (lf 3490073))) (node (node (lf 10551816850933027094542) (lf 1116991674574110772) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 2105505) (lf 9371783753541599313964) (lf 2105505) (lf 2105505)) (node (lf 136905372803241) (lf 1126007669787672644) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490121) (lf 1044932977064558612) (lf 3490121) (lf 3490121))) (node (node (lf 1342130966965370890) (lf 1135023665269669972) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 15772377295) (lf 9372026953419035902006) (lf 15772377295) (lf 15772377295)) (node (lf 9298276040563618382004) (lf 675614713312362504) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3449251) (lf 97863917256740) (lf 3449251) (lf 3449251)))) (node (node (node (lf 95118293082253) (lf 756694358065217564) (lf 9224480020227832070194) (lf 95118293082253)) (node (lf 1499191) (lf 6641602569237720039448) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 891789696731193356) (lf 8120901719) (lf 8120901719)) (node (lf 2105473) (lf 76968364376076) (lf 2105473) (lf 2105473))) (node (node (lf 1252047979033067543) (lf 900814488306475052) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685058221) (lf 6715425577628246376478) (lf 12685058221) (lf 12685058221)) (node (lf 1056863) (lf 17247289380) (lf 1056863) (lf 1056863)) (node (lf 3260709) (lf 1098956382188912654) (lf 3260709) (lf 3260709))) (node (node (lf 270353) (lf 918836583665786938) (lf 270353) (lf 270353)) (node (lf 1026937276964864197) (lf 7600869301964008489006) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 62129722712109) (lf 16375513121) (lf 62129722712109) (lf 62129722712109)) (node (lf 3440987) (lf 10066624534) (lf 3440987) (lf 3440987))) (node (node (lf 3288719375) (lf 1135039055815114819) (lf 3288719375) (lf 3288719375)) (node (lf 990906280989720716) (lf 9372026963314640552008) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9372063017957968363734) (lf 9127100424) (lf 9372063017957968363734) (lf 9372063017957968363734)) (node (lf 3441023) (lf 16375513124) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335443) (lf 774708755769425936) (lf 97863783039014) (lf 1335443)) (node (lf 7583703085) (lf 5829873768000938803216) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 9372081014206750490710) (lf 5436448841) (lf 5436448841)) (node (lf 69827377979483) (lf 8560090965708674318344) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 96217938927759) (lf 783715955963707422) (lf 1044943972583931974) (lf 96217938927759)) (node (lf 3825655861) (lf 9372026936926361485336) (lf 3825655861) (lf 3825655861)) (node (lf 6241869901) (lf 10805690382) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 9224254819355742208012) (lf 3350935) (lf 3350935))) (node (node (lf 101165808427158) (lf 900815593925050414) (lf 101165808427158) (lf 101165808427158)) (node (lf 17114325179) (lf 9371729708147047514152) (lf 17114325179) (lf 17114325179)) (node (lf 1876131) (lf 1318950) (lf 1876131) (lf 1876131)) (node (lf 3277107) (lf 1044913186258354190) (lf 3277107) (lf 3277107))) (node (node (lf 57727112241189) (lf 1117002666804314179) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964805) (lf 9298086850338686091310) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503584176538449985582) (lf 1157560360539963508) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3342697) (lf 9076689879462610255894) (lf 3342697) (lf 3342697)))) (node (node (node (lf 92919001325701) (lf 1080953530431176720) (lf 127550731649062) (lf 92919001325701)) (node (lf 32439284441139) (lf 7379481334988652527632) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 88519813136392) (lf 1744981) (lf 1744981)) (node (lf 9372081034555501134010) (lf 1044909887589253128) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 82209907429036952849055752) (lf 1144001175226966046) (lf 127550731681896) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 7822320292945868685340) (lf 12416524441) (lf 12416524441)) (node (lf 14832738461) (lf 17247289364) (lf 14832738461) (lf 14832738461)) (node (lf 3457297) (lf 78067875872782) (lf 3457297) (lf 3457297))) (node (node (lf 119859250954386) (lf 1144009973803499566) (lf 119859250954386) (lf 119859250954386)) (node (lf 1564849) (lf 9372026945722454507560) (lf 1564849) (lf 1564849)) (node (lf 1908841) (lf 141299190431794) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 7382269972) (lf 3195205) (lf 3195205))) (node (node (lf 3154485259) (lf 963883580894396494) (lf 3154485259) (lf 3154485259)) (node (lf 128107132035269) (lf 8855274924974350483510) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846315699) (lf 78074452492296) (lf 16846315699) (lf 16846315699)) (node (lf 3506545) (lf 311332) (lf 3506545) (lf 3506545)))) (node (node (node (lf 24740957888523) (lf 900809545872900120) (lf 127555295051826) (lf 24740957888523)) (node (lf 64324987412517) (lf 9371648634557661675544) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215052822) (lf 88520081440780) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2089087) (lf 639588120282644492) (lf 2089087) (lf 2089087))) (node (node (lf 29139004497941) (lf 1116985077504344104) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124077) (lf 6641602572536254922782) (lf 4094124077) (lf 4094124077)) (node (lf 17114587355) (lf 141297310810134) (lf 17114587355) (lf 17114587355)) (node (lf 3440925) (lf 1044913185855143950) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614550765582) (lf 900819991971561526) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1613893) (lf 8855364991469339918380) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063144) (lf 141300532609094) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490125) (lf 13288128532) (lf 3490125) (lf 3490125))) (node (node (lf 7315234853) (lf 1080981569252753494) (lf 7315234853) (lf 7315234853)) (node (lf 15705260238) (lf 8855364999165921312826) (lf 15705260238) (lf 15705260238)) (node (lf 2023543) (lf 7305586267904576503816) (lf 2023543) (lf 2023543)) (node (lf 3187075) (lf 13153894436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 112711552835717) (lf 810737553593761820) (lf 13154238532) (lf 112711552835717)) (node (lf 65424633258023) (lf 8855211858086892765208) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385241) (lf 17248124940) (lf 5973385241) (lf 5973385241)) (node (lf 1056881) (lf 1044912086343516172) (lf 1056881) (lf 1056881))) (node (node (lf 118207768879251) (lf 927836086473351212) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091053) (lf 7896017198347805163550) (lf 16980091053) (lf 16980091053)) (node (lf 106390194915959185433296928) (lf 294945) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211559) (lf 97866064740366) (lf 3211559) (lf 3211559))) (node (node (lf 1319057) (lf 963872585778118714) (lf 1319057) (lf 1319057)) (node (lf 1026937276964839556) (lf 8855256906177794457646) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 68727060930637) (lf 17248993398) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375457) (lf 1098960780235407382) (lf 3375457) (lf 3375457))) (node (node (lf 7449600047) (lf 1144050655733727352) (lf 7449600047) (lf 7449600047)) (node (lf 12322848423588720590862) (lf 8855419052257054507084) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 9372063017957162926262) (lf 1098953083654012936) (lf 9372063017957162926262) (lf 9372063017957162926262)) (node (lf 92369916026920) (lf 1099005860212703268) (lf 92369916026920) (lf 92369916026920))))) (node (node (node (node (lf 13221601413) (lf 810737552788455440) (lf 1107993268392067110) (lf 13221601413)) (node (lf 11879702701) (lf 6346391609265000529936) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 9372063014101892137072) (lf 5436416017) (lf 5436416017)) (node (lf 13946306041455445884986) (lf 107761266884616) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 95668115996815) (lf 837759151492251678) (lf 15570141288) (lf 95668115996815)) (node (lf 3825639465) (lf 7379409283991684235292) (lf 3825639465) (lf 3825639465)) (node (lf 6241820701) (lf 78072707817486) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 9224263826554996965388) (lf 3514795) (lf 3514795))) (node (node (lf 12550660253) (lf 927837185984978990) (lf 12550660253) (lf 12550660253)) (node (lf 12819226783) (lf 9150404808059149271080) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 141302814277670) (lf 1990891) (lf 1990891)) (node (lf 3424565) (lf 1098956382189502478) (lf 3424565) (lf 3424565))) (node (node (lf 57727112224777) (lf 927853684363739212) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 9371909855430677545006) (lf 57729259970569) (lf 57729259970569)) (node (lf 111225898279995991730552880) (lf 630578717038575624) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3309933) (lf 134150485868566) (lf 3309933) (lf 3309933)))) (node (node (node (lf 110511187435657) (lf 1143993478645571600) (lf 134148204118054) (lf 110511187435657)) (node (lf 168229171806259) (lf 7896125277042280857616) (lf 168229171806259) (lf 168229171806259)) (node (lf 12544308438262711230484) (lf 882794046778015752) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 68727732084845) (lf 9224416946743304585224) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 114908697059465) (lf 810740302842593320) (lf 1126035154961088622) (lf 114908697059465)) (node (lf 4094124083) (lf 9298113862040845713436) (lf 4094124083) (lf 4094124083)) (node (lf 6376087639) (lf 1318932) (lf 6376087639) (lf 6376087639)) (node (lf 3277077) (lf 78072707710990) (lf 3277077) (lf 3277077))) (node (node (lf 10478164998020239958028) (lf 900818892459933748) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548465) (lf 7822203208151649861676) (lf 1548465) (lf 1548465)) (node (lf 66527500509225) (lf 1157562555134066738) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342661) (lf 108856349081620) (lf 3342661) (lf 3342661))) (node (node (lf 3959808011) (lf 1117005968225271886) (lf 3959808011) (lf 3959808011)) (node (lf 1044949476249747652) (lf 9150485880549023481910) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66528305913909) (lf 74769206771720) (lf 66528305913909) (lf 66528305913909)) (node (lf 3309941) (lf 134148203528228) (lf 3309941) (lf 3309941)))) (node (node (node (lf 42334217707533) (lf 954852741401444376) (lf 135251876560946) (lf 42334217707533)) (node (lf 93091568025198314593222676) (lf 6641539518842936737816) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116066455) (lf 1157507577001721868) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457138711704186097745982) (lf 882782497342128140) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1243039680132481045) (lf 1144006672785104936) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107765) (lf 7822194193255813709854) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 141297311383574) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 1107963581577854990) (lf 3408159) (lf 3408159))) (node (node (lf 12819095695) (lf 963870386754863158) (lf 12819095695) (lf 12819095695)) (node (lf 1459212463588810818) (lf 9371909854331165917228) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 9150666052578913616040) (lf 1126008769299300422) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3539279) (lf 901140) (lf 3539279) (lf 3539279))) (node (node (lf 103365905588364) (lf 1144031961552699459) (lf 103365905588364) (lf 103365905588364)) (node (lf 12249124504285802504204) (lf 9372026955618059157562) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 69826975031351) (lf 675614718278418440) (lf 69826975031351) (lf 69826975031351)) (node (lf 3375485) (lf 13288128548) (lf 3375485) (lf 3375485)))) (node (node (node (lf 918828891648401540) (lf 918823944650850332) (lf 1044942873072304196) (lf 918828891648401540)) (node (lf 93696104730989123407855638) (lf 6715425574329711493144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 76973196189708) (lf 1794139) (lf 1794139)) (node (lf 2105585) (lf 1107962482066227212) (lf 2105585) (lf 2105585))) (node (node (lf 100615985488019) (lf 981879282807103532) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228341807) (lf 7822257243650597011486) (lf 4228341807) (lf 4228341807)) (node (lf 1826977) (lf 127554154201124) (lf 1826977) (lf 1826977)) (node (lf 3326247) (lf 9002812826777043746830) (lf 3326247) (lf 3326247))) (node (node (lf 160531650773029) (lf 1116994973108994106) (lf 160531650773029) (lf 160531650773029)) (node (lf 1468220762355195970) (lf 8043618181331607306286) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 13429788193594314408012) (lf 141302814326888) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3490145) (lf 1044917583901671446) (lf 3490145) (lf 3490145))) (node (node (lf 12752126127) (lf 5756068777307456864272) (lf 12752126127) (lf 12752126127)) (node (lf 14027448463) (lf 9372081008709192351820) (lf 14027448463) (lf 14027448463)) (node (lf 113643749955258445950812216) (lf 882780298319020040) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 100066497421366) (lf 134148204101668) (lf 100066497421366) (lf 100066497421366))))) (node (node (node (node (lf 40133852274697) (lf 900809545336029200) (lf 108859033698342) (lf 40133852274697)) (node (lf 11879686313) (lf 7379409277394614468624) (lf 11879686313) (lf 11879686313)) (node (lf 16174948559) (lf 141302814277665) (lf 16174948559) (lf 16174948559)) (node (lf 140204713140459) (lf 891787500258377736) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1187857) (lf 954852741804097566) (lf 137454523727976) (lf 1187857)) (node (lf 8120639513) (lf 6420241642551826022428) (lf 8120639513) (lf 8120639513)) (node (lf 14832853205) (lf 1157559254183215118) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 134149814779916) (lf 3211529) (lf 3211529))) (node (node (lf 14698373277) (lf 963865983540813870) (lf 14698373277) (lf 14698373277)) (node (lf 516145) (lf 8855337967672552390696) (lf 516145) (lf 516145)) (node (lf 16443580645) (lf 10805428262) (lf 16443580645) (lf 16443580645)) (node (lf 3375425) (lf 82465922400276) (lf 3375425) (lf 3375425))) (node (node (lf 128104984289417) (lf 981896874993221699) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877768) (lf 9372062977818008420398) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 140753663492272) (lf 8559919828922833928200) (lf 140753663492272) (lf 140753663492272)) (node (lf 3244399) (lf 1098960780236013590) (lf 3244399) (lf 3244399)))) (node (node (node (lf 900803498022609028) (lf 774708756306296856) (lf 1126035154961088550) (lf 900803498022609028)) (node (lf 8929061901273753084066) (lf 5829873772398985314328) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14765695172) (lf 1044909887320236040) (lf 14765695172) (lf 14765695172)) (node (lf 114852675792889672121417788) (lf 1107960283043577864) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6493974569610265067656) (lf 900812289283219496) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8254873651) (lf 9372080982320913285148) (lf 8254873651) (lf 8254873651)) (node (lf 6376054863) (lf 17247862804) (lf 6376054863) (lf 6376054863)) (node (lf 3375385) (lf 7305586271203111387150) (lf 3375385) (lf 3375385))) (node (node (lf 14832607389) (lf 963869287243235380) (lf 14832607389) (lf 14832607389)) (node (lf 1515681) (lf 7822230229749414133804) (lf 1515681) (lf 1515681)) (node (lf 128108608430249) (lf 107762944933956) (lf 128108608430249) (lf 128108608430249)) (node (lf 3342663) (lf 7382286356) (lf 3342663) (lf 3342663))) (node (node (lf 1342104577880981514) (lf 1144027563506122819) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1044949476249731208) (lf 7896161326730020814902) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104933028053) (lf 1044909887320129544) (lf 139104933028053) (lf 139104933028053)) (node (lf 3277175) (lf 891810587452260388) (lf 3277175) (lf 3277175)))) (node (node (node (lf 9887797121271134789642) (lf 1116982327987077144) (lf 9076843017243103920178) (lf 9887797121271134789642)) (node (lf 1098981675520925874) (lf 7822131139562495524888) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 135254360244374) (lf 88520081588236) (lf 135254360244374) (lf 135254360244374)) (node (lf 1153061709118619870) (lf 76973061865484) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 47830836387863) (lf 819749701120606252) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107381) (lf 6641611579735509680158) (lf 12685107381) (lf 12685107381)) (node (lf 9371950412022486253726) (lf 1157562553255018518) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3522847) (lf 9529769998) (lf 3522847) (lf 3522847))) (node (node (lf 1318945) (lf 1135007172595253302) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 9298239971626505338924) (lf 112713432342661) (lf 112713432342661)) (node (lf 8255299691) (lf 884769) (lf 8255299691) (lf 8255299691)) (node (lf 3359063) (lf 134148204101652) (lf 3359063) (lf 3359063))) (node (node (lf 12617883788) (lf 1144034160575987779) (lf 12617883788) (lf 12617883788)) (node (lf 14832738501) (lf 9371864833728054919240) (lf 14832738501) (lf 14832738501)) (node (lf 140204444672183) (lf 74769341120520) (lf 140204444672183) (lf 140204444672183)) (node (lf 3506557) (lf 1126008766681628708) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1171471) (lf 963859940924637212) (lf 1107993268392411204) (lf 1171471)) (node (lf 135801968418967) (lf 7896026202248525037592) (lf 135801968418967) (lf 135801968418967)) (node (lf 16846135515) (lf 1125988426924900364) (lf 16846135515) (lf 16846135515)) (node (lf 3219847) (lf 76973062012940) (lf 3219847) (lf 3219847))) (node (node (lf 963870386419851410) (lf 1116987273641484332) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228309023) (lf 9372080983420424912926) (lf 4228309023) (lf 4228309023)) (node (lf 2105553) (lf 17247879204) (lf 2105553) (lf 2105553)) (node (lf 3195179) (lf 891790798927478798) (lf 3195179) (lf 3195179))) (node (node (lf 1324087980348211239) (lf 1144016568389754938) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127008023060679) (lf 9371783754641110941742) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826572574827) (lf 7382859809) (lf 69826572574827) (lf 69826572574827)) (node (lf 3195235) (lf 7305712376390724501526) (lf 3195235) (lf 3195235))) (node (node (lf 12752117902) (lf 6420151563962208682000) (lf 12752117902) (lf 12752117902)) (node (lf 14966972559) (lf 9372026966613175435342) (lf 14966972559) (lf 14966972559)) (node (lf 136905775554745) (lf 74774038757384) (lf 136905775554745) (lf 136905775554745)) (node (lf 139648916504643) (lf 135247849963556) (lf 139648916504643) (lf 139648916504643)))))) (node (node (node (node (node (lf 17314627594) (lf 734173610343907344) (lf 891810587452260390) (lf 17314627594)) (node (lf 7583703087) (lf 7822104113566684741648) (lf 7583703087) (lf 7583703087)) (node (lf 5436465225) (lf 9150666042126304673878) (lf 5436465225) (lf 5436465225)) (node (lf 1153058410315186360) (lf 7231925392399170682888) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 43433863667727) (lf 1144000075715338268) (lf 134153707094086) (lf 43433863667727)) (node (lf 1107989974287310998) (lf 9371846792941266337816) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 2056411) (lf 78073982926862) (lf 2056411) (lf 2056411)) (node (lf 3293443) (lf 107761535320076) (lf 3293443) (lf 3293443))) (node (node (lf 84628054252200188107210760) (lf 810743601377476654) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325111) (lf 7895990182247599030312) (lf 12819325111) (lf 12819325111)) (node (lf 1892581) (lf 107762944606246) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 134149948997646) (lf 3391789) (lf 3391789))) (node (node (lf 26940786663461) (lf 1080973872671359048) (lf 26940786663461) (lf 26940786663461)) (node (lf 126458200178887) (lf 9298077843139431333934) (lf 126458200178887) (lf 126458200178887)) (node (lf 69826438094895) (lf 141303753916526) (lf 69826438094895) (lf 69826438094895)) (node (lf 3178857) (lf 107762206408726) (lf 3178857) (lf 3178857)))) (node (node (node (lf 84122371432581) (lf 963859940119330832) (lf 16375513126) (lf 84122371432581)) (node (lf 16174686353) (lf 9297870661063897497616) (lf 16174686353) (lf 16174686353)) (node (lf 16174948553) (lf 141296371138568) (lf 16174948553) (lf 16174948553)) (node (lf 140204578791611) (lf 134149546344456) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 44531361882121) (lf 1116982328389730334) (lf 16375513198) (lf 44531361882121)) (node (lf 12416622761) (lf 7379517370382741323804) (lf 12416622761) (lf 12416622761)) (node (lf 16980353237) (lf 17247272980) (lf 16980353237) (lf 16980353237)) (node (lf 3375377) (lf 1107962482066817036) (lf 3375377) (lf 3375377))) (node (node (lf 102265185861778) (lf 1116988373153112110) (lf 102265185861778) (lf 102265185861778)) (node (lf 96718788214909369626001440) (lf 9150548923247225389096) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 15638257863) (lf 11946696754) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 294932) (lf 3522881) (lf 3522881))) (node (node (lf 127555698237576) (lf 1144026466477916236) (lf 127555698237576) (lf 127555698237576)) (node (lf 128107132035271) (lf 9372026952319524274228) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443662515) (lf 639585916427550728) (lf 16443662515) (lf 16443662515)) (node (lf 3441009) (lf 97859890626596) (lf 3441009) (lf 3441009)))) (node (node (node (lf 106507) (lf 810731500307120152) (lf 8560181060790966075442) (lf 106507)) (node (lf 31339638579237) (lf 7526974227183351070744) (lf 31339638579237) (lf 31339638579237)) (node (lf 65427317907479) (lf 1157559253780561928) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153060609606975676) (lf 6567680478356856487948) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1237139) (lf 981877088682983464) (lf 1237139) (lf 1237139)) (node (lf 1126004373065261234) (lf 7600815249972386922526) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8523603999) (lf 88520752660502) (lf 8523603999) (lf 8523603999)) (node (lf 3522841) (lf 801718802353258510) (lf 3522841) (lf 3522841))) (node (node (lf 10551960966121102950414) (lf 1135006073083625524) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 9445588753034933305504) (lf 7527172396562072010796) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 132506789159081) (lf 13288874054) (lf 132506789159081) (lf 132506789159081)) (node (lf 3539273) (lf 97863783038996) (lf 3539273) (lf 3539273))) (node (node (lf 1417261) (lf 1144030864524427348) (lf 1417261) (lf 1417261)) (node (lf 14631420108) (lf 9372062982216054931510) (lf 14631420108) (lf 14631420108)) (node (lf 9150688575524852891828) (lf 675614713446580232) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3473785) (lf 1098976173398310948) (lf 3473785) (lf 3473785)))) (node (node (node (lf 112710479126669) (lf 774708756574732316) (lf 108864805060676) (lf 112710479126669)) (node (lf 34638307680295) (lf 6862963498122637312024) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401625) (lf 9395511308) (lf 5973401625) (lf 5973401625)) (node (lf 1056895) (lf 801717702841630732) (lf 1056895) (lf 1056895))) (node (node (lf 1252047979033116695) (lf 918828892922937388) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685058205) (lf 6862999530218191224862) (lf 12685058205) (lf 12685058205)) (node (lf 778273) (lf 107756703219745) (lf 778273) (lf 778273)) (node (lf 3309861) (lf 1107963581577871374) (lf 3309861) (lf 3309861))) (node (node (lf 1319071) (lf 927843788759089210) (lf 1319071) (lf 1319071)) (node (lf 954875284611965060) (lf 7822230230848925761582) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 68726792478797) (lf 16375881844) (lf 68726792478797) (lf 68726792478797)) (node (lf 3490139) (lf 1044917583901655062) (lf 3490139) (lf 3490139))) (node (node (lf 4228243495) (lf 1144046257687216240) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 9372062992111659581512) (lf 1695823) (lf 1695823)) (node (lf 9372063017957968363702) (lf 1044909887320260616) (lf 9372063017957968363702) (lf 9372063017957968363702)) (node (lf 3473791) (lf 16509747236) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 10872832132) (lf 774698305241579536) (lf 97863917256742) (lf 10872832132)) (node (lf 3288670225) (lf 7379400270195359711248) (lf 3288670225) (lf 3288670225)) (node (lf 7583965261) (lf 9298239996915272777818) (lf 7583965261) (lf 7583965261)) (node (lf 69827377979451) (lf 801715507845021704) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 113810124972175) (lf 783713201077731358) (lf 9003056051943247773766) (lf 113810124972175)) (node (lf 3825655849) (lf 9372062965723380514840) (lf 3825655849) (lf 3825655849)) (node (lf 8389369947) (lf 17248141326) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 108861046964236) (lf 3416479) (lf 3416479))) (node (node (lf 828750302635278472) (lf 918829992434565166) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819292335) (lf 7379508369780556333096) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 2105382) (lf 1925351) (lf 1925351)) (node (lf 3309875) (lf 9076842997451894620174) (lf 3309875) (lf 3309875))) (node (node (lf 57728185999399) (lf 1135017068199903304) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 9371873826633658515502) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974385) (lf 1157562559563251828) (lf 1974385) (lf 1974385)) (node (lf 3178861) (lf 127553416003606) (lf 3178861) (lf 3178861)))) (node (node (node (lf 110511187370117) (lf 1080943082922860560) (lf 1099005860212703270) (lf 110511187370117)) (node (lf 1378133375436881971) (lf 9371765723749927010320) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 64327672045589) (lf 74769341095944) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298289549712696230074) (lf 1044909887723470856) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 79724190736521) (lf 774711505823563816) (lf 1099005860212752488) (lf 79724190736521)) (node (lf 16711622825) (lf 7822338307344378200092) (lf 16711622825) (lf 16711622825)) (node (lf 16980353181) (lf 107762944606228) (lf 16980353181) (lf 16980353181)) (node (lf 3490065) (lf 801718802353127438) (lf 3490065) (lf 3490065))) (node (node (lf 119859250970770) (lf 1144009971319988270) (lf 119859250970770) (lf 119859250970770)) (node (lf 1564833) (lf 9372062974519473537064) (lf 1564833) (lf 1564833)) (node (lf 66528037642313) (lf 141299190448178) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227973) (lf 134148203511828) (lf 3227973) (lf 3227973))) (node (node (lf 7181033517) (lf 981897974504865859) (lf 7181033517) (lf 7181033517)) (node (lf 114912455598217) (lf 9371783759039157452854) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007157) (lf 8559928836122088685576) (lf 2007157) (lf 2007157)) (node (lf 3539313) (lf 127550328455204) (lf 3539313) (lf 3539313)))) (node (node (node (lf 42334217674763) (lf 900803493190197272) (lf 11946262578) (lf 42334217674763)) (node (lf 64324987412501) (lf 6198817661073102192664) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804653068487) (lf 76974471151628) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243729007) (lf 9076437672385918910476) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 46731190542357) (lf 1116985074618228776) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107771) (lf 6862963501421172195358) (lf 8389107771) (lf 8389107771)) (node (lf 14967070879) (lf 10805755926) (lf 14967070879) (lf 14967070879)) (node (lf 3473693) (lf 78072573624334) (lf 3473693) (lf 3473693))) (node (node (lf 10671546511) (lf 918834390481076278) (lf 10671546511) (lf 10671546511)) (node (lf 46734412161093) (lf 9298086849239174463532) (lf 46734412161093) (lf 46734412161093)) (node (lf 8855486620552901755048) (lf 108862456578118) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359055) (lf 108859033698324) (lf 3359055) (lf 3359055))) (node (node (lf 7315234829) (lf 1117010366271782998) (lf 7315234829) (lf 7315234829)) (node (lf 1679437) (lf 9298086856935755857978) (lf 1679437) (lf 1679437)) (node (lf 69827109511255) (lf 82472499068936) (lf 69827109511255) (lf 69827109511255)) (node (lf 3219847) (lf 1098986069003108388) (lf 3219847) (lf 3219847)))) (node (node (node (lf 112711552966797) (lf 819744752848519196) (lf 134153572876356) (lf 112711552966797)) (node (lf 65424633258007) (lf 9297933715856727310360) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901705) (lf 1157552656979132428) (lf 8120901705) (lf 8120901705)) (node (lf 2105599) (lf 76973061996556) (lf 2105599) (lf 2105599))) (node (node (lf 100615985504407) (lf 954857689941966892) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091037) (lf 7379517371482252951582) (lf 16980091037) (lf 16980091037)) (node (lf 1827037) (lf 1318948) (lf 1827037) (lf 1827037)) (node (lf 3227943) (lf 8560090969007209201678) (lf 3227943) (lf 3227943))) (node (node (lf 1466531) (lf 981886979388497978) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 9150404811357684154414) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 16778535034) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408225) (lf 1107967979624366102) (lf 3408225) (lf 3408225))) (node (node (lf 7449468943) (lf 1144050653250650179) (lf 7449468943) (lf 7449468943)) (node (lf 12322920488879407095822) (lf 9298140910026889052236) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 9372058511608756486326) (lf 1107960283042971656) (lf 9372058511608756486326) (lf 9372058511608756486326)) (node (lf 94568939282476) (lf 1108013059601661988) (lf 94568939282476) (lf 94568939282476))))) (node (node (node (node (lf 107761535877253) (lf 819744752043212816) (lf 13288128550) (lf 107761535877253)) (node (lf 11879702697) (lf 6420178585559972954128) (lf 11879702697) (lf 11879702697)) (node (lf 7583965201) (lf 9372081028500401651824) (lf 7583965201) (lf 7583965201)) (node (lf 13946297033705294348346) (lf 9224254817156718952456) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 113260302041231) (lf 900809546275553310) (lf 15570157672) (lf 113260302041231)) (node (lf 3825639449) (lf 7526983236581629083676) (lf 3825639449) (lf 3825639449)) (node (lf 8389369933) (lf 88520216395790) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 127552744914956) (lf 3547567) (lf 3547567))) (node (node (lf 14698143901) (lf 954858789453594670) (lf 14698143901) (lf 14698143901)) (node (lf 17114325167) (lf 9371765736944066543656) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 7248068641) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 1107963581578461198) (lf 3359031) (lf 3359031))) (node (node (lf 89462576903014139050622984) (lf 954875282128011340) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 99135754527527676485877828) (lf 9150666020136072118318) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 111225898279994892218925104) (lf 630578717172793352) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3342701) (lf 135249997512726) (lf 3342701) (lf 3342701)))) (node (node (node (lf 110512261177481) (lf 734172511369134104) (lf 135247849963558) (lf 110512261177481)) (node (lf 102816619602099) (lf 9371864802941729341456) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762974726248130400518164) (lf 9127075848) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727732019261) (lf 74774173548552) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 114910844559503) (lf 819747502097350696) (lf 114910844559503) (lf 114910844559503)) (node (lf 8254890043) (lf 9371909845535072895004) (lf 8254890043) (lf 8254890043)) (node (lf 6376087631) (lf 2105364) (lf 6376087631) (lf 6376087631)) (node (lf 3326229) (lf 1098956382188765198) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736230924) (lf 918833290969448500) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548449) (lf 8855220876281263800364) (lf 1548449) (lf 1548449)) (node (lf 1621361844068098120) (lf 13153894433) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3162439) (lf 311316) (lf 3162439) (lf 3162439))) (node (node (lf 7181131823) (lf 1135020366734786638) (lf 7181131823) (lf 7181131823)) (node (lf 936859236700815496) (lf 9371846809433940754486) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727329169461) (lf 74769340989448) (lf 68727329169461) (lf 68727329169461)) (node (lf 3342709) (lf 135247849373732) (lf 3342709) (lf 3342709)))) (node (node (node (lf 42334217805837) (lf 963859940656201752) (lf 137450899849266) (lf 42334217805837)) (node (lf 134702591025331) (lf 6862900447727854010392) (lf 134702591025331) (lf 134702591025331)) (node (lf 135254830145734) (lf 76968230133772) (lf 135254830145734) (lf 135254830145734)) (node (lf 115457138711701987074490430) (lf 891789696731086860) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1243039680132513813) (lf 783720904101576748) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4094009373) (lf 8855211861385427648542) (lf 4094009373) (lf 4094009373)) (node (lf 17114587343) (lf 141297311399958) (lf 17114587343) (lf 17114587343)) (node (lf 3440927) (lf 801718802353274894) (lf 3440927) (lf 3440927))) (node (node (lf 14966579343) (lf 981884785264377910) (lf 14966579343) (lf 14966579343)) (node (lf 1459212463857246274) (lf 8855419034664868462636) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 7449976939) (lf 1157562556476244038) (lf 7449976939) (lf 7449976939)) (node (lf 3375445) (lf 16375513108) (lf 3375445) (lf 3375445))) (node (node (lf 12617908397) (lf 1080983764853276739) (lf 12617908397) (lf 12617908397)) (node (lf 100344827939109294114897932) (lf 9372080998813587701818) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1684415537923153974) (lf 9002686722688942260232) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3391869) (lf 108858899480612) (lf 3391869) (lf 3391869)))) (node (node (node (lf 918828892453732493) (lf 918820090991370268) (lf 9076843027138708570180) (lf 918828892453732493)) (node (lf 93696104730989123407757334) (lf 7379508360984463310872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1558312547588472923) (lf 88520082178060) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 3162371) (lf 1125976880844144652) (lf 3162371) (lf 3162371))) (node (node (lf 819742003801809042) (lf 1080958479508570156) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228341791) (lf 7600959365160463040542) (lf 4228341791) (lf 4228341791)) (node (lf 1810641) (lf 141302814277668) (lf 1810641) (lf 1810641)) (node (lf 3424553) (lf 107761669537806) (lf 3424553) (lf 3424553))) (node (node (lf 160532187643941) (lf 1135009371618508858) (lf 160532187643941) (lf 160532187643941)) (node (lf 1468220762757849154) (lf 8855274920576303972398) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 13429788193594314407980) (lf 1157559260223012968) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3514795) (lf 82470754369558) (lf 3514795) (lf 3514795))) (node (node (lf 11812593806) (lf 5829855753602429288464) (lf 11812593806) (lf 11812593806)) (node (lf 114912858267791) (lf 9298140911126400680014) (lf 114912858267791) (lf 114912858267791)) (node (lf 113643749955258445145505848) (lf 891787497707978760) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 113260637044803) (lf 135247849947172) (lf 113260637044803) (lf 113260637044803))))) (node (node (node (node (lf 40134926016521) (lf 918823943845543952) (lf 1107994367903711270) (lf 40134926016521)) (node (lf 11879686289) (lf 7526983229984559317008) (lf 11879686289) (lf 11879686289)) (node (lf 14027448465) (lf 725156514947497992) (lf 14027448465) (lf 14027448465)) (node (lf 140204713140443) (lf 9224263824355973709832) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 9346855575561) (lf 963859941058854942) (lf 901228) (lf 9346855575561)) (node (lf 12416639157) (lf 6641602571436743295004) (lf 12416639157) (lf 12416639157)) (node (lf 14832853197) (lf 1157560353694859278) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 135249326424076) (lf 3244301) (lf 3244301))) (node (node (lf 12550660243) (lf 981880382318731310) (lf 12550660243) (lf 12550660243)) (node (lf 516129) (lf 9371846801737359360040) (lf 516129) (lf 516129)) (node (lf 15638241477) (lf 17247879206) (lf 15638241477) (lf 15638241477)) (node (lf 3408193) (lf 10066509844) (lf 3408193) (lf 3408193))) (node (node (lf 128105521160329) (lf 1080976071694614604) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485861384) (lf 9372080992216517935150) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140753663295664) (lf 630578721870413832) (lf 140753663295664) (lf 140753663295664)) (node (lf 3285391) (lf 1107967979624972310) (lf 3285391) (lf 3285391)))) (node (node (node (lf 900812294115631236) (lf 774702703288090648) (lf 7305793456577180106802) (lf 900812294115631236)) (node (lf 8929043885775664726162) (lf 6346382606463792283672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16376365269) (lf 1157552656710696968) (lf 16376365269) (lf 16376365269)) (node (lf 114852675792886373586534460) (lf 1125974681821495304) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7674566190327676371080) (lf 918826693899681832) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11585104751533025091634) (lf 6346436652957855711262) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8523604055) (lf 17247879188) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 82472901722126) (lf 3408153) (lf 3408153))) (node (node (lf 990895282853224588) (lf 981883685752750132) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105529) (lf 8855256905078282829868) (lf 2105529) (lf 2105529)) (node (lf 136904835899593) (lf 141300398391364) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408201) (lf 134148203528212) (lf 3408201) (lf 3408201))) (node (node (lf 1342130966965370924) (lf 963886879429279828) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14698537165) (lf 9371900852629469298742) (lf 14698537165) (lf 14698537165)) (node (lf 139104933028021) (lf 1098953083653881864) (lf 139104933028021) (lf 139104933028021)) (node (lf 3375481) (lf 11945787428) (lf 3375481) (lf 3375481)))) (node (node (node (lf 86321394720901) (lf 1134996726496591896) (lf 1098976173398786098) (lf 86321394720901)) (node (lf 134152768102578) (lf 6420223625954293252120) (lf 134152768102578) (lf 134152768102578)) (node (lf 1108007568553853078) (lf 801729253753634828) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445881521099733975230) (lf 675616912335618060) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 47832447000599) (lf 837764099630121004) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107373) (lf 7379481342685233922078) (lf 12685107373) (lf 12685107373)) (node (lf 778333) (lf 2550431777) (lf 778333) (lf 778333)) (node (lf 3178789) (lf 1044913185855160334) (lf 3178789) (lf 3178789))) (node (node (lf 270367) (lf 1144014371850010678) (lf 270367) (lf 270367)) (node (lf 117111478853765) (lf 9372026947921477763116) (lf 117111478853765) (lf 117111478853765)) (node (lf 909419) (lf 1319020) (lf 909419) (lf 909419)) (node (lf 3424599) (lf 82465922514966) (lf 3424599) (lf 3424599))) (node (node (lf 103365905588364) (lf 1117024659922944112) (lf 103365905588364) (lf 103365905588364)) (node (lf 13758931085) (lf 8855401035659521736776) (lf 13758931085) (lf 13758931085)) (node (lf 136905775308983) (lf 801715503818375176) (lf 136905775308983) (lf 136905775308983)) (node (lf 3539325) (lf 15570108452) (lf 3539325) (lf 3539325)))) (node (node (node (lf 17043571204107) (lf 1080953531236483100) (lf 1126007667170328644) (lf 17043571204107)) (node (lf 855785096552530070) (lf 9371765728147973521432) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1810651) (lf 141296773791758) (lf 1810651) (lf 1810651)) (node (lf 3227907) (lf 76973196230668) (lf 3227907) (lf 3227907))) (node (node (lf 1253401) (lf 1135001675037114412) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 6862972514117985091624) (lf 8523341879) (lf 8523341879)) (node (lf 1712289) (lf 141303619682340) (lf 1712289) (lf 1712289)) (node (lf 3244331) (lf 9076689875064563744782) (lf 3244331) (lf 3244331))) (node (node (lf 161631296618535) (lf 927851485340483656) (lf 161631296618535) (lf 161631296618535)) (node (lf 1035945575865450695) (lf 7600959373956556062766) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 62129856929871) (lf 17247879276) (lf 62129856929871) (lf 62129856929871)) (node (lf 3228003) (lf 97866601611286) (lf 3228003) (lf 3228003))) (node (node (lf 1450033) (lf 6641512492847125954576) (lf 1450033) (lf 1450033)) (node (lf 122609439662223) (lf 9372081009808703979598) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905775456441) (lf 74774172975112) (lf 136905775456441) (lf 136905775456441)) (node (lf 734170311808974864) (lf 137447141654564) (lf 734170311808974864) (lf 734170311808974864)))))) (node (node (node (node (node (lf 1204357) (lf 756694357259911184) (lf 11945787430) (lf 1204357)) (node (lf 3288703017) (lf 8043465042451602014224) (lf 3288703017) (lf 3288703017)) (node (lf 7583965263) (lf 9372026971011221946454) (lf 7583965263) (lf 7583965263)) (node (lf 1153058410180968632) (lf 7305712368694143107080) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 9961593105863934074890) (lf 756694358199435294) (lf 135253218738246) (lf 9961593105863934074890)) (node (lf 1107989974220161174) (lf 9371864807339775852568) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810525) (lf 141296773939214) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 882782500026875916) (lf 3318163) (lf 3318163))) (node (node (lf 84628054252200188107194376) (lf 819750800632234030) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325103) (lf 8855220874082240544808) (lf 12819325103) (lf 12819325103)) (node (lf 1925349) (lf 108862456250406) (lf 1925349) (lf 1925349)) (node (lf 3162419) (lf 135249460641806) (lf 3162419) (lf 3162419))) (node (node (lf 31338833174565) (lf 1080973869248479299) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 8855364992568851546158) (lf 1646665) (lf 1646665)) (node (lf 13503584177088541573166) (lf 137449758998638) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3211625) (lf 108861718052886) (lf 3211625) (lf 3211625)))) (node (node (node (lf 92918464454789) (lf 981874338628845584) (lf 16509747238) (lf 92918464454789)) (node (lf 8855234388183685070992) (lf 7379454313390888255504) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027399313) (lf 725162012505718792) (lf 14027399313) (lf 14027399313)) (node (lf 140204578660539) (lf 135249057988616) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 82209907429036952849072140) (lf 1134996726899245086) (lf 16509747310) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 7896026204447548293148) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 10804838420) (lf 14832803997) (lf 14832803997)) (node (lf 3408145) (lf 1125976880844734476) (lf 3408145) (lf 3408145))) (node (node (lf 119857371906194) (lf 1135002774548742190) (lf 119857371906194) (lf 119857371906194)) (node (lf 1564861) (lf 9371909852132142661672) (lf 1564861) (lf 1564861)) (node (lf 16577781959) (lf 17248436274) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 127550328438804) (lf 3547567) (lf 3547567))) (node (node (lf 1044936280432255112) (lf 1144026463994478659) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 114912455614601) (lf 9372080995515052818484) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846348531) (lf 6567680476157833232392) (lf 16846348531) (lf 16846348531)) (node (lf 3457393) (lf 107756703236132) (lf 3457393) (lf 3457393)))) (node (node (node (lf 122891) (lf 819744752580083736) (lf 891810590002561074) (lf 122891)) (node (lf 33538661834789) (lf 7600761203478323494936) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426780905495) (lf 1125988426656464904) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153060609606779068) (lf 78074720927756) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12013723795) (lf 1080956280485314600) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 7895963155152276619294) (lf 1548349) (lf 1548349)) (node (lf 14967070935) (lf 141297310793750) (lf 14967070935) (lf 14967070935)) (node (lf 3375389) (lf 882783596853886990) (lf 3375389) (lf 3375389))) (node (node (lf 10551960982613844549654) (lf 1144013272338382900) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 565315) (lf 8043699245025388494892) (lf 565315) (lf 565315)) (node (lf 136904835670185) (lf 17248600134) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391821) (lf 1098976173398310932) (lf 3391821) (lf 3391821))) (node (node (lf 4094009381) (lf 1144030862041055299) (lf 4094009381) (lf 4094009381)) (node (lf 15705161932) (lf 9372080996614564446262) (lf 15705161932) (lf 15705161932)) (node (lf 9298262528114529304756) (lf 6567716504954852261896) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3506553) (lf 1125997771565187108) (lf 3506553) (lf 3506553)))) (node (node (node (lf 112711552868493) (lf 774704902311346204) (lf 127556503011396) (lf 112711552868493)) (node (lf 34638307680279) (lf 7379472332187444281368) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973385289) (lf 10805673996) (lf 5973385289) (lf 5973385289)) (node (lf 1056893) (lf 891789696731217932) (lf 1056893) (lf 1056893))) (node (node (lf 87421443301523) (lf 918828887084392492) (lf 87421443301523) (lf 87421443301523)) (node (lf 16980091061) (lf 7379508364282998194206) (lf 16980091061) (lf 16980091061)) (node (lf 761889) (lf 107762944606244) (lf 761889) (lf 761889)) (node (lf 3326245) (lf 7231925395697705566222) (lf 3326245) (lf 3326245))) (node (node (lf 1319069) (lf 927843783054745658) (lf 1319069) (lf 1319069)) (node (lf 1026932878649892996) (lf 6863008546213539004462) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 68726792478765) (lf 17248977012) (lf 68726792478765) (lf 68726792478765)) (node (lf 3539291) (lf 82470620135446) (lf 3539291) (lf 3539291))) (node (node (lf 3154436111) (lf 1144046255204073539) (lf 3154436111) (lf 3154436111)) (node (lf 61028197523471) (lf 9372081006510169096264) (lf 61028197523471) (lf 61028197523471)) (node (lf 9372063017957968232630) (lf 74774038741000) (lf 9372063017957968232630) (lf 9372063017957968232630)) (node (lf 3506559) (lf 16778215460) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 9463472261) (lf 783715955024183312) (lf 13153894438) (lf 9463472261)) (node (lf 7583703081) (lf 7895909104260166680592) (lf 7583703081) (lf 7583703081)) (node (lf 5436448785) (lf 9372026973210245202010) (lf 5436448785) (lf 5436448785)) (node (lf 68727731871803) (lf 9002812823478508863496) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 113811198713999) (lf 810737553727979550) (lf 9076843028238220197958) (lf 113811198713999)) (node (lf 3825655833) (lf 9372080980121890029592) (lf 3825655833) (lf 3825655833)) (node (lf 6241820749) (lf 1157552657113350158) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 891789699281633292) (lf 3449251) (lf 3449251))) (node (node (lf 101165808427144) (lf 918829986596020270) (lf 101165808427144) (lf 101165808427144)) (node (lf 12819292319) (lf 7379517376979811090472) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 127550328455201) (lf 1990887) (lf 1990887)) (node (lf 3326259) (lf 78072708431886) (lf 3326259) (lf 3326259))) (node (node (lf 57727112241161) (lf 1144024267454660680) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 8855401021365870575662) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856946281) (lf 1157562559697469558) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195245) (lf 10067214358) (lf 3195245) (lf 3195245)))) (node (node (node (lf 110512261111941) (lf 1134986279256612880) (lf 1108013059601661990) (lf 110512261111941)) (node (lf 168228903354419) (lf 7600959357463881646096) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327135043605) (lf 88519813152776) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372076526007534436538) (lf 9003056017858387312648) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 97316511015053) (lf 774711499381112872) (lf 1108013059601711208) (lf 97316511015053)) (node (lf 16711622809) (lf 9298077833243826683932) (lf 16711622809) (lf 16711622809)) (node (lf 9298154428528259072156) (lf 141300532297748) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3522833) (lf 9529622542) (lf 3522833) (lf 3522833))) (node (node (lf 1286173) (lf 819754099167117364) (lf 1286173) (lf 1286173)) (node (lf 2105535) (lf 9372080988917983051816) (lf 2105535) (lf 2105535)) (node (lf 66528037642281) (lf 1157559256599134258) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260741) (lf 137447141048340) (lf 3260741) (lf 3260741))) (node (node (lf 3959791627) (lf 1080977171206242382) (lf 3959791627) (lf 3959791627)) (node (lf 128106595131529) (lf 7896107283534492270646) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727597867093) (lf 639585921259388936) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178869) (lf 7248068644) (lf 3178869) (lf 3178869)))) (node (node (node (lf 24740957921293) (lf 918823944382414872) (lf 11946278962) (lf 24740957921293)) (node (lf 64324987297813) (lf 6346391613663047041048) (lf 64324987297813) (lf 64324987297813)) (node (lf 122609976533143) (lf 141296639574028) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827243728991) (lf 76968230027276) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 46732801155093) (lf 1134999476013858856) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074925) (lf 7379472335485979164702) (lf 4094074925) (lf 4094074925)) (node (lf 14967038159) (lf 17248206870) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 78072707842062) (lf 3490077) (lf 3490077))) (node (node (lf 12819095703) (lf 927841589735833654) (lf 12819095703) (lf 12819095703)) (node (lf 11953868503918762827842) (lf 9371873825534146887724) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 9150634525732254580904) (lf 141300532625478) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440975) (lf 15570108436) (lf 3440975) (lf 3440975))) (node (node (lf 59926403915789) (lf 1135024764781297750) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 9371873833230728282170) (lf 59928551661581) (lf 59928551661581)) (node (lf 69827109511223) (lf 8559964864919107715080) (lf 69827109511223) (lf 69827109511223)) (node (lf 3244411) (lf 1107993268392067108) (lf 3244411) (lf 3244411)))) (node (node (node (lf 774704907479523460) (lf 837755297094647836) (lf 135253084520516) (lf 774704907479523460)) (node (lf 65425170161703) (lf 9371720692151699734552) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973286937) (lf 76973061971980) (lf 5973286937) (lf 5973286937)) (node (lf 2105597) (lf 76973196214284) (lf 2105597) (lf 2105597))) (node (node (lf 118208171548823) (lf 963864889196724268) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564735) (lf 7379535385880762466334) (lf 1564735) (lf 1564735)) (node (lf 1827025) (lf 2105380) (lf 1827025) (lf 1827025)) (node (lf 3260711) (lf 801718806245687310) (lf 3260711) (lf 3260711))) (node (node (lf 29140078370853) (lf 1080966176089964602) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 7527109347266800336942) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129722466349) (lf 17249026170) (lf 62129722466349) (lf 62129722466349)) (node (lf 3440993) (lf 1125982378402283542) (lf 3440993) (lf 3440993))) (node (node (lf 61026049777679) (lf 1144052854756982908) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 9372026965513663807564) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528440393833) (lf 1125974681820889096) (lf 66528440393833) (lf 66528440393833)) (node (lf 95668450910254) (lf 1126027458379579428) (lf 95668450910254) (lf 95668450910254))))) (node (node (node (node (lf 1122313) (lf 837759150552727568) (lf 1044943972181000230) (lf 1122313)) (node (lf 11879702673) (lf 6641539514444890226704) (lf 11879702673) (lf 11879702673)) (node (lf 14027448525) (lf 9372081032898448162936) (lf 14027448525) (lf 14027448525)) (node (lf 13946306040904549089338) (lf 108860778528776) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 113261375783055) (lf 918823944785068062) (lf 134155988795496) (lf 113261375783055)) (node (lf 8120639541) (lf 6420223628153316507676) (lf 8120639541) (lf 8120639541)) (node (lf 6241755165) (lf 78073983516686) (lf 6241755165) (lf 6241755165)) (node (lf 3383707) (lf 9396125708) (lf 3383707) (lf 3383707))) (node (node (lf 12550643859) (lf 954858784151855150) (lf 12550643859) (lf 12550643859)) (node (lf 17114325151) (lf 7822320299542938452008) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 17247862822) (lf 1990819) (lf 1990819)) (node (lf 3522875) (lf 1125977980356378638) (lf 3522875) (lf 3522875))) (node (node (lf 89464347826477860678582280) (lf 963882481382768716) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135164195684672269221896) (lf 9298239972726016966702) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789224625) (lf 6567671468958578475016) (lf 132506789224625) (lf 132506789224625)) (node (lf 3162479) (lf 137449020801046) (lf 3162479) (lf 3162479)))) (node (node (node (lf 110512261243017) (lf 734173610880778264) (lf 137447141654566) (lf 110512261243017)) (node (lf 133603213615283) (lf 9372026932528314974224) (lf 133603213615283) (lf 133603213615283)) (node (lf 134705007206597) (lf 10805641224) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852675792889672658419772) (lf 1107960283043561480) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 97316510998665) (lf 837761900606865448) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228341811) (lf 9372026939125384740892) (lf 4228341811) (lf 4228341811)) (node (lf 8523604059) (lf 127550328414228) (lf 8523604059) (lf 8523604059)) (node (lf 3211543) (lf 675618011847245838) (lf 3211543) (lf 3211543))) (node (node (lf 12684861581) (lf 927840490224205876) (lf 12684861581) (lf 12684861581)) (node (lf 2105533) (lf 9297942734051098345516) (lf 2105533) (lf 2105533)) (node (lf 1621361844068098088) (lf 13154656324) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3211591) (lf 127550328455188) (lf 3211591) (lf 3211591))) (node (node (lf 7181033483) (lf 1135020364117164099) (lf 7181033483) (lf 7181033483)) (node (lf 1044945627757707400) (lf 9371864823832450269238) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1675405039931916340) (lf 801715503818244104) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3211639) (lf 137447141064740) (lf 3211639) (lf 3211639)))) (node (node (node (lf 9887652997286160605194) (lf 981874339165716504) (lf 1044932977467654194) (lf 9887652997286160605194)) (node (lf 103366442524850) (lf 7379409281792660979736) (lf 103366442524850) (lf 103366442524850)) (node (lf 122060220711062) (lf 88520081571852) (lf 122060220711062) (lf 122060220711062)) (node (lf 140204578889951) (lf 9395404812) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1237015) (lf 783720897659125804) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 9150359766565317345310) (lf 8389107757) (lf 8389107757)) (node (lf 14966972575) (lf 1157559254720086038) (lf 14966972575) (lf 14966972575)) (node (lf 3473695) (lf 882783596853903374) (lf 3473695) (lf 3473695))) (node (node (lf 122606218043535) (lf 1080963977066709046) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111747322053) (lf 9298140892434703007788) (lf 117111747322053) (lf 117111747322053)) (node (lf 8255283307) (lf 15570575464) (lf 8255283307) (lf 8255283307)) (node (lf 3391829) (lf 16778215444) (lf 3391829) (lf 3391829))) (node (node (lf 11812577420) (lf 1135026961187029059) (lf 11812577420) (lf 11812577420)) (node (lf 14027432133) (lf 8855355999663247949896) (lf 14027432133) (lf 14027432133)) (node (lf 1684415537855774774) (lf 9076473698983914684424) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3416479) (lf 108859033698340) (lf 3416479) (lf 3416479)))) (node (node (node (lf 918828892453707908) (lf 927831143905607708) (lf 107759522381892) (lf 918828892453707908)) (node (lf 135802102669491) (lf 7896017195049270280216) (lf 135802102669491) (lf 135802102669491)) (node (lf 1558312547588472923) (lf 1157559254048997388) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 3187075) (lf 9395552268) (lf 3187075) (lf 3187075))) (node (node (lf 963857191877664914) (lf 1080958476085649452) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8523341883) (lf 7896107270340352737310) (lf 8523341883) (lf 8523341883)) (node (lf 2105565) (lf 7248052257) (lf 2105565) (lf 2105565)) (node (lf 3522857) (lf 882783599672721422) (lf 3522857) (lf 3522857))) (node (node (lf 160532187676709) (lf 1135009369000796218) (lf 160532187676709) (lf 160532187676709)) (node (lf 118211393167559) (lf 9150422825756193669166) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429734148749316948012) (lf 1157560359734657128) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3539297) (lf 1098960780235423766) (lf 3539297) (lf 3539297))) (node (node (lf 104465417232526) (lf 6198790635077291409424) (lf 104465417232526) (lf 104465417232526)) (node (lf 14966972615) (lf 9371927887421373104206) (lf 14966972615) (lf 14966972615)) (node (lf 113643749955257345633878072) (lf 9127116808) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 116559171977283) (lf 137447141638180) (lf 116559171977283) (lf 116559171977283))))) (node (node (node (node (lf 40134926082057) (lf 918813493921603600) (lf 15570108454) (lf 40134926082057)) (node (lf 16174686381) (lf 7822131135164449013776) (lf 16174686381) (lf 16174686381)) (node (lf 14027432137) (lf 1157502079175065608) (lf 14027432137) (lf 14027432137)) (node (lf 140204713140411) (lf 127552476479496) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 26939175854093) (lf 981874339568369694) (lf 16375513196) (lf 26939175854093)) (node (lf 12416639145) (lf 9371720694350722990108) (lf 12416639145) (lf 12416639145)) (node (lf 16980353243) (lf 1157562552718147598) (lf 16980353243) (lf 16980353243)) (node (lf 3293453) (lf 137448349712396) (lf 3293453) (lf 3293453))) (node (node (lf 14698143891) (lf 1080959579020197934) (lf 14698143891) (lf 14698143891)) (node (lf 499761) (lf 9371864816135868874792) (lf 499761) (lf 499761)) (node (lf 16443547845) (lf 141303619682342) (lf 16443547845) (lf 16443547845)) (node (lf 3440961) (lf 82470754238484) (lf 3440961) (lf 3440961))) (node (node (lf 101166882300040) (lf 1080976068271767619) (lf 101166882300040) (lf 101166882300040)) (node (lf 114912455614661) (lf 7896026217641687826484) (lf 114912455614661) (lf 114912455614661)) (node (lf 1153054011328954544) (lf 639585915219591176) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3342703) (lf 1125982378402889750) (lf 3342703) (lf 3342703)))) (node (node (node (lf 900812294652502148) (lf 783715955561054232) (lf 107764085456946) (lf 900812294652502148)) (node (lf 8929061900174174208146) (lf 6420169582758764707864) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16376307908) (lf 88519813726216) (lf 16376307908) (lf 16376307908)) (node (lf 139105067245789) (lf 9224479997138087886856) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 7674638256168252850316) (lf 927833893154439208) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107379) (lf 6420223629252828135454) (lf 12685107379) (lf 12685107379)) (node (lf 6376054815) (lf 141303619682324) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 675618016813301774) (lf 3424537) (lf 3424537))) (node (node (lf 1302559) (lf 1080962877555081268) (lf 1302559) (lf 1302559)) (node (lf 1450145) (lf 9371765739143089799212) (lf 1450145) (lf 1450145)) (node (lf 128108474212521) (lf 107759522054177) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424585) (lf 135247849373716) (lf 3424585) (lf 3424585))) (node (node (lf 1342130966160048138) (lf 1080980469741125716) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 15772278989) (lf 9371927874227233570870) (lf 15772278989) (lf 15772278989)) (node (lf 9298276040563618513108) (lf 1107960283042840584) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3408249) (lf 1044932977064558628) (lf 3408249) (lf 3408249)))) (node (node (node (lf 95117487743109) (lf 1144003925751349272) (lf 1107983372787761202) (lf 95117487743109)) (node (lf 134153036538034) (lf 7379454317788934766616) (lf 134153036538034) (lf 134153036538034)) (node (lf 5973401685) (lf 882782497342234636) (lf 5973401685) (lf 5973401685)) (node (lf 1153061709118423230) (lf 82472767504396) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 47832447049751) (lf 837764093187670060) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107357) (lf 7527055295275178770462) (lf 12685107357) (lf 12685107357)) (node (lf 778329) (lf 10804838436) (lf 778329) (lf 778329)) (node (lf 3195173) (lf 78072573640718) (lf 3195173) (lf 3195173))) (node (node (lf 270365) (lf 1144014369366499382) (lf 270365) (lf 270365)) (node (lf 125908377247941) (lf 9372062976718496792620) (lf 125908377247941) (lf 125908377247941)) (node (lf 1007723) (lf 2105452) (lf 1007723) (lf 1007723)) (node (lf 3359067) (lf 882787994900398102) (lf 3359067) (lf 3359067))) (node (node (lf 1433647) (lf 1117024657037197379) (lf 1433647) (lf 1433647)) (node (lf 14832738445) (lf 9150548940839411433544) (lf 14832738445) (lf 14832738445)) (node (lf 140204310192311) (lf 882780298319003656) (lf 140204310192311) (lf 140204310192311)) (node (lf 3359103) (lf 884772) (lf 3359103) (lf 3359103)))) (node (node (node (lf 25840603766799) (lf 1080949679992627228) (lf 127556637229126) (lf 25840603766799)) (node (lf 1107989974287311026) (lf 7527172385566955733016) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16846151899) (lf 78073982910478) (lf 16846151899) (lf 16846151899)) (node (lf 3252619) (lf 7231925394598193938444) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 1135001672419401772) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243487) (lf 7379481348182792060968) (lf 4228243487) (lf 4228243487)) (node (lf 1153043565163184288) (lf 135250735710244) (lf 1153043565163184288) (lf 1153043565163184288)) (node (lf 3260715) (lf 127552879132686) (lf 3260715) (lf 3260715))) (node (node (lf 161631833489447) (lf 954873083104755784) (lf 161631833489447) (lf 161631833489447)) (node (lf 117661570236615) (lf 8855337970971087274030) (lf 117661570236615) (lf 117661570236615)) (node (lf 69826572574799) (lf 141303619682412) (lf 69826572574799) (lf 69826572574799)) (node (lf 3260771) (lf 801723204426416150) (lf 3260771) (lf 3260771))) (node (node (lf 3288719405) (lf 6862873421732043227152) (lf 3288719405) (lf 3288719405)) (node (lf 999913480378695822) (lf 9371909876321398472788) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136905641238713) (lf 1098953083654029320) (lf 136905641238713) (lf 136905641238713)) (node (lf 684626312694005776) (lf 1126034055449444388) (lf 684626312694005776) (lf 684626312694005776)))))) (node (node (node (node (node (lf 1335429) (lf 756683906732064784) (lf 1044932977064558630) (lf 1335429)) (node (lf 3288702993) (lf 9297843639466133225488) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 9372062999808240975958) (lf 5436465169) (lf 5436465169)) (node (lf 2056315) (lf 97865662087176) (lf 2056315) (lf 2056315))) (node (node (lf 9961593105864873598986) (lf 774708756708950046) (lf 137452242026566) (lf 9961593105864873598986)) (node (lf 1515577) (lf 9371909843336049639448) (lf 1515577) (lf 1515577)) (node (lf 6241869909) (lf 1157522970298957838) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 9076680866765797359628) (lf 3326211) (lf 3326211))) (node (node (lf 87971199107208) (lf 837765199141748782) (lf 87971199107208) (lf 87971199107208)) (node (lf 12819325087) (lf 9150368779262130241576) (lf 12819325087) (lf 12819325087)) (node (lf 1990885) (lf 141300532297766) (lf 1990885) (lf 1990885)) (node (lf 3195187) (lf 137448483930126) (lf 3195187) (lf 3195187))) (node (node (lf 22542605918217) (lf 1117002669690388552) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 9150512897748741242926) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503521126143666798638) (lf 141304022384750) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3309929) (lf 8560181045397803286550) (lf 3309929) (lf 3309929)))) (node (node (node (lf 110510650499205) (lf 981863889644314640) (lf 16778215462) (lf 110510650499205)) (node (lf 1466419) (lf 7895981161854204739600) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 74769206878216) (lf 16174948497) (lf 16174948497)) (node (lf 9372081034555501134042) (lf 137448081276936) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 82209907429036952849072136) (lf 1144003926154002462) (lf 16778215534) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 9371765730346996776988) (lf 16711622837) (lf 16711622837)) (node (lf 16980353229) (lf 8657354772) (lf 16980353229) (lf 16980353229)) (node (lf 3440913) (lf 1107962482066833420) (lf 3440913) (lf 3440913))) (node (node (lf 119859250970780) (lf 1135002771931029550) (lf 119859250970780) (lf 119859250970780)) (node (lf 1564857) (lf 9150666016837537234984) (lf 1564857) (lf 1564857)) (node (lf 135255501365446) (lf 1044932977064558625) (lf 135255501365446) (lf 135255501365446)) (node (lf 3178821) (lf 7248052244) (lf 3178821) (lf 3178821))) (node (node (lf 3959808045) (lf 954876381639639118) (lf 3959808045) (lf 3959808045)) (node (lf 128106595147913) (lf 7600896327959819272246) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880243) (lf 7305550239107557474312) (lf 16577880243) (lf 16577880243)) (node (lf 3482023) (lf 108856349081636) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155085) (lf 837759151089598488) (lf 891810590136778802) (lf 1155085)) (node (lf 29140480991253) (lf 8855139800492854706200) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856315822102) (lf 725157614727577612) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 1153060609204125884) (lf 639588120148426764) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1466515) (lf 1080956277062393896) (lf 1466515) (lf 1466515)) (node (lf 4094124085) (lf 6420241643651337650206) (lf 4094124085) (lf 4094124085)) (node (lf 14967070927) (lf 88520752676886) (lf 14967070927) (lf 14967070927)) (node (lf 3391773) (lf 9529753614) (lf 3391773) (lf 3391773))) (node (node (lf 10551960982613844549646) (lf 837769597188259894) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 581699) (lf 9371864818334892130348) (lf 581699) (lf 581699)) (node (lf 9150666052579048063176) (lf 1157552660871446598) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457357) (lf 13153894420) (lf 3457357) (lf 3457357))) (node (node (lf 3020201997) (lf 981902377450422358) (lf 3020201997) (lf 3020201997)) (node (lf 15705260236) (lf 8043708259921224646714) (lf 15705260236) (lf 15705260236)) (node (lf 9298276040562678857908) (lf 7231799291609604079624) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3539321) (lf 891820483057057828) (lf 3539321) (lf 3539321)))) (node (node (node (lf 112710479093893) (lf 783715955829489692) (lf 13154222148) (lf 112710479093893)) (node (lf 30239992635415) (lf 7527046284777389129752) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901717) (lf 9396297740) (lf 8120901717) (lf 8120901717)) (node (lf 1056889) (lf 9395535884) (lf 1056889) (lf 1056889))) (node (node (lf 100615582834835) (lf 927836092177694764) (lf 100615582834835) (lf 100615582834835)) (node (lf 12684992669) (lf 7600869293167915466782) (lf 12684992669) (lf 12684992669)) (node (lf 663585) (lf 108856349065249) (lf 663585) (lf 663585)) (node (lf 3162407) (lf 7305712371992677990414) (lf 3162407) (lf 3162407))) (node (node (lf 1319065) (lf 954865386523361338) (lf 1319065) (lf 1319065)) (node (lf 1026937276696404100) (lf 7896026214343152943150) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 59930564993069) (lf 16510099574) (lf 59930564993069) (lf 59930564993069)) (node (lf 3318163) (lf 82470754353174) (lf 3318163) (lf 3318163))) (node (node (lf 7449468967) (lf 1135043456478969976) (lf 7449468967) (lf 7449468967)) (node (lf 12322920488879407095878) (lf 9298113888429124780108) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 9150697582724241866934) (lf 74774172958728) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3539327) (lf 127550731649060) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 13221568645) (lf 783705504496336912) (lf 107759522054182) (lf 13221568645)) (node (lf 7583703057) (lf 6198817656675055681552) (lf 7583703057) (lf 7583703057)) (node (lf 7583965257) (lf 9372081016405773746266) (lf 7583965257) (lf 7583965257)) (node (lf 69827243499579) (lf 9076599799773481287688) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 113811198828687) (lf 819744752982736926) (lf 1107994367904038982) (lf 113811198828687)) (node (lf 8120639543) (lf 6346391615862070296604) (lf 8120639543) (lf 8120639543)) (node (lf 8389369941) (lf 78072573599758) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 891789699415851020) (lf 3482023) (lf 3482023))) (node (node (lf 10671595667) (lf 927837191689322542) (lf 10671595667) (lf 10671595667)) (node (lf 17114325175) (lf 8855256902879259574312) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 127554154201126) (lf 1892515) (lf 1892515)) (node (lf 3391797) (lf 1125977980356362254) (lf 3391797) (lf 3391797))) (node (node (lf 26940786647049) (lf 1144024264971190339) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259986953) (lf 9150548926545760272430) (lf 57729259986953) (lf 57729259986953)) (node (lf 111225898279995991998988336) (lf 630578715964833800) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3244397) (lf 10067230742) (lf 3244397) (lf 3244397)))) (node (node (node (lf 92919001391241) (lf 1144003925214478352) (lf 7382859814) (lf 92919001391241)) (node (lf 168229171789875) (lf 7822320286348798918672) (lf 168229171789875) (lf 168229171789875)) (node (lf 12544308438262711230532) (lf 801729253485199368) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2072701) (lf 9076842994153359736840) (lf 2072701) (lf 2072701))) (node (node (lf 97316511015049) (lf 783718705078321192) (lf 1126035154961088620) (lf 97316511015049)) (node (lf 1531963) (lf 9371864809538799108124) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 270356) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 78072573493262) (lf 3178773) (lf 3178773))) (node (node (lf 10478164998020239958036) (lf 837768497676632116) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1548473) (lf 7600842279266732589100) (lf 1548473) (lf 1548473)) (node (lf 62129453998121) (lf 1157560356110778418) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293509) (lf 97859890626580) (lf 3293509) (lf 3293509))) (node (node (lf 7181017099) (lf 1080977167783411779) (lf 7181017099) (lf 7181017099)) (node (lf 128107132035209) (lf 8855337975369133785142) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727597867061) (lf 9002650693891923230728) (lf 68727597867061) (lf 68727597867061)) (node (lf 3277173) (lf 7382286372) (lf 3277173) (lf 3277173)))) (node (node (node (lf 42333143965709) (lf 927831143637172248) (lf 134152364916786) (lf 42333143965709)) (node (lf 93091568025198314593337364) (lf 6420178589958019465240) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068439) (lf 725162012774154252) (lf 135804653068439) (lf 135804653068439)) (node (lf 115457138711704186634616894) (lf 76968364245004) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 46732801187861) (lf 1144006675268616232) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 7527046288075924013086) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 1157552657650221078) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 1098956382188896270) (lf 3359007) (lf 3359007))) (node (node (lf 14966579351) (lf 954863187500105782) (lf 14966579351) (lf 14966579351)) (node (lf 1459208065542299714) (lf 8855401020266358947884) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 9150666052579047833768) (lf 1157560357452955718) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3457359) (lf 884756) (lf 3457359) (lf 3457359))) (node (node (lf 90673421238059478307602444) (lf 1144031964036055126) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249052440094493409292) (lf 9298239979323086733370) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 66528440148023) (lf 675614718144200712) (lf 66528440148023) (lf 66528440148023)) (node (lf 3277179) (lf 1126007667169984548) (lf 3277179) (lf 3277179)))) (node (node (node (lf 918820095555379332) (lf 900809546141335580) (lf 137452107808836) (lf 918820095555379332)) (node (lf 65424633159703) (lf 7822203197156533583896) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901657) (lf 141296640294924) (lf 8120901657) (lf 8120901657)) (node (lf 2105593) (lf 1098955282677268492) (lf 2105593) (lf 2105593))) (node (node (lf 118209782161559) (lf 963864884029186092) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341815) (lf 7527109338470707314718) (lf 4228341815) (lf 4228341815)) (node (lf 2105567) (lf 127550328438817) (lf 2105567) (lf 2105567)) (node (lf 3309863) (lf 801718806379905038) (lf 3309863) (lf 3309863))) (node (node (lf 1315079681447624741) (lf 1080966172667043898) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468216364308684866) (lf 7600896323561772761134) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 68726792233005) (lf 141302814310504) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473761) (lf 10066640918) (lf 3473761) (lf 3473761))) (node (node (lf 104465417232526) (lf 1144052852273938499) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027448519) (lf 9372062994310682837068) (lf 14027448519) (lf 14027448519)) (node (lf 113643749955258445950943320) (lf 801715503818391560) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 98966985793588) (lf 7382859812) (lf 98966985793588) (lf 98966985793588))))) (node (node (node (node (lf 22541666230281) (lf 837748700024881168) (lf 108858899480614) (lf 22541666230281)) (node (lf 16174686383) (lf 6862900443329807499280) (lf 16174686383) (lf 16174686383)) (node (lf 14027448521) (lf 141296371245064) (lf 14027448521) (lf 14027448521)) (node (lf 140204713140467) (lf 8560181037701221892104) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 113261375897743) (lf 927831144039825438) (lf 135255500439656) (lf 113261375897743)) (node (lf 8120639529) (lf 7379454319987958022172) (lf 8120639529) (lf 8120639529)) (node (lf 8389369885) (lf 141296774529038) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 9396142092) (lf 3178761) (lf 3178761))) (node (node (lf 14698127507) (lf 963865988708352046) (lf 14698127507) (lf 14698127507)) (node (lf 516157) (lf 7896107275837910876200) (lf 516157) (lf 516157)) (node (lf 1089999768121016482) (lf 7382286369) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3350935) (lf 82465788182548) (lf 3350935) (lf 3350935))) (node (node (lf 89464347826477860678565896) (lf 981896879892283468) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754491495030974873608) (lf 9372026949020989390894) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 140753663492304) (lf 76974940848136) (lf 140753663492304) (lf 140753663492304)) (node (lf 3211631) (lf 9003056025554968707094) (lf 3211631) (lf 3211631)))) (node (node (node (lf 756688309946753156) (lf 756694357796782104) (lf 1108019656671526950) (lf 756688309946753156)) (node (lf 6863008549520194945170) (lf 9372080975723843518480) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134155184283844) (lf 17248092168) (lf 134155184283844) (lf 134155184283844)) (node (lf 114852675792889672658288700) (lf 1098953083654619144) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 114910844559497) (lf 900812295390167080) (lf 114910844559497) (lf 114910844559497)) (node (lf 8254906427) (lf 9372062967922403770396) (lf 8254906427) (lf 8254906427)) (node (lf 6376087583) (lf 141302814277652) (lf 6376087583) (lf 6376087583)) (node (lf 3277079) (lf 675618011981463566) (lf 3277079) (lf 3277079))) (node (node (lf 14832345229) (lf 954862087988478004) (lf 14832345229) (lf 14832345229)) (node (lf 1515697) (lf 9371729710346070769708) (lf 1515697) (lf 1515697)) (node (lf 1621357445551554600) (lf 17248583748) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3293511) (lf 7248068628) (lf 3293511) (lf 3293511))) (node (node (lf 7181131787) (lf 1144027565989544014) (lf 7181131787) (lf 7181131787)) (node (lf 1044949476249747592) (lf 9371873831031705026614) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1675407238955171892) (lf 9126969352) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3252619) (lf 882803388063301668) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9887797121270329483274) (lf 1080953530968047640) (lf 9003056040948131495986) (lf 9887797121270329483274)) (node (lf 1098981675520925874) (lf 7526983234382605828120) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 135254830145686) (lf 141296639705100) (lf 135254830145686) (lf 135254830145686)) (node (lf 140204578889919) (lf 1044912086343385100) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 30238650343447) (lf 810742501865848876) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107741) (lf 9297933719155262193694) (lf 8389107741) (lf 8389107741)) (node (lf 17114587295) (lf 1157560354231730198) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 891790796242862094) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627843072142) (lf 1116992774085738550) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907840344261) (lf 9371927868729675431980) (lf 125907840344261) (lf 125907840344261)) (node (lf 893035) (lf 17248878696) (lf 893035) (lf 893035)) (node (lf 3424597) (lf 1099005860212703252) (lf 3424597) (lf 3424597))) (node (node (lf 103365905588364) (lf 1144034163059310682) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027432077) (lf 9298077857433082495048) (lf 14027432077) (lf 14027432077)) (node (lf 140204444672215) (lf 9224047651573859532808) (lf 140204444672215) (lf 140204444672215)) (node (lf 3473789) (lf 1107994367903711268) (lf 3473789) (lf 3473789)))) (node (node (node (lf 7527046286980976582788) (lf 954852741669879836) (lf 1107993268392394820) (lf 7527046286980976582788)) (node (lf 105015642841239) (lf 7379517368183718068248) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558312547588472923) (lf 1107974028415385612) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 3195139) (lf 1044912086343532556) (lf 3195139) (lf 3195139))) (node (node (lf 963870386017198226) (lf 1116987276527599660) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228309039) (lf 9372026940224896368670) (lf 4228309039) (lf 4228309039)) (node (lf 1810593) (lf 17247862820) (lf 1810593) (lf 1810593)) (node (lf 3162411) (lf 108861181181966) (lf 3162411) (lf 3162411))) (node (node (lf 30239724216359) (lf 1144016570873266234) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007486189767) (lf 9297996778346138517550) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788191944845393964) (lf 1157562558757945448) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3162467) (lf 1107967979624382486) (lf 3162467) (lf 3162467))) (node (node (lf 104465417232526) (lf 6346364587667236257808) (lf 104465417232526) (lf 104465417232526)) (node (lf 13893165199) (lf 9298239990318203011150) (lf 13893165199) (lf 13893165199)) (node (lf 136905775554793) (lf 1044909887320277000) (lf 136905775554793) (lf 136905775554793)) (node (lf 131952334995523) (lf 134148204118052) (lf 131952334995523) (lf 131952334995523))))) (node (node (node (node (lf 1188989886728896521) (lf 927831143100301328) (lf 884774) (lf 1188989886728896521)) (node (lf 11879653521) (lf 8043492064049366286352) (lf 11879653521) (lf 11879653521)) (node (lf 16174948557) (lf 725157614459142152) (lf 16174948557) (lf 16174948557)) (node (lf 139105067032763) (lf 9127690248) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 44531361898509) (lf 1080953531370700830) (lf 16509747308) (lf 44531361898509)) (node (lf 12416639129) (lf 7379508363183486566428) (lf 12416639129) (lf 12416639129)) (node (lf 14832853149) (lf 141297310679060) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 9076842996352382992396) (lf 3244303) (lf 3244303))) (node (node (lf 14698373279) (lf 1080959575597277230) (lf 14698373279) (lf 14698373279)) (node (lf 499745) (lf 8855364989270316662824) (lf 499745) (lf 499745)) (node (lf 134155989721284) (lf 141303753916454) (lf 134155989721284) (lf 134155989721284)) (node (lf 3473729) (lf 1107967979624251412) (lf 3473729) (lf 3473729))) (node (node (lf 127555698294953) (lf 1135019267223158860) (lf 127555698294953) (lf 127555698294953)) (node (lf 128106595147973) (lf 9371765743541136310324) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577896691) (lf 5534662808028219293704) (lf 16577896691) (lf 16577896691)) (node (lf 3375473) (lf 9076897045045469675542) (lf 3375473) (lf 3375473)))) (node (node (node (lf 900812294652559497) (lf 783709902542848024) (lf 8560172053591711318066) (lf 900812294652559497)) (node (lf 8929061901273685835922) (lf 6862891440528599253016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134155184283844) (lf 141296371859464) (lf 134155184283844) (lf 134155184283844)) (node (lf 139105067245757) (lf 639588115316588556) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7674638256168252850312) (lf 954855490918711336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819325107) (lf 6862945487022662680606) (lf 12819325107) (lf 12819325107)) (node (lf 8523604047) (lf 135248588226580) (lf 8523604047) (lf 8523604047)) (node (lf 3473689) (lf 9076473702282449567758) (lf 3473689) (lf 3473689))) (node (node (lf 52228882882575) (lf 1080962874132160564) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105521) (lf 7527109346167288709164) (lf 2105521) (lf 2105521)) (node (lf 136905372803273) (lf 1157559257807093828) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457353) (lf 11945787412) (lf 3457353) (lf 3457353))) (node (node (lf 1342130966965354506) (lf 1117009266760155220) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 15772377293) (lf 9150666024534118629430) (lf 15772377293) (lf 15772377293)) (node (lf 9298276040563618513076) (lf 1125974681820758024) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3424633) (lf 97863783039012) (lf 3424633) (lf 3424633)))) (node (node (node (lf 112709673787525) (lf 734173611149213724) (lf 9076897060438632464434) (lf 112709673787525)) (node (lf 134153036562613) (lf 6420241640352802766872) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973401673) (lf 882794047046451212) (lf 5973401673) (lf 5973401673)) (node (lf 1153061708849987774) (lf 9076473701182937939980) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1252030385236410391) (lf 900814494413422636) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16980091067) (lf 7822203200455068467230) (lf 16980091067) (lf 16980091067)) (node (lf 778321) (lf 8657354788) (lf 778321) (lf 778321)) (node (lf 3227941) (lf 78072707858446) (lf 3227941) (lf 3227941))) (node (node (lf 270361) (lf 900822190994817082) (lf 270361) (lf 270361)) (node (lf 117111747289221) (lf 9372080991117006307372) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056427) (lf 2105454) (lf 2056427) (lf 2056427)) (node (lf 3391835) (lf 891795194289356822) (lf 3391835) (lf 3391835))) (node (node (lf 3288719399) (lf 1135039058432458864) (lf 3288719399) (lf 3288719399)) (node (lf 121509793800333) (lf 9371909869724328706120) (lf 121509793800333) (lf 121509793800333)) (node (lf 135805189939383) (lf 891787497707962376) (lf 135805189939383) (lf 135805189939383)) (node (lf 3383707) (lf 901156) (lf 3383707) (lf 3383707)))) (node (node (node (lf 43432789811215) (lf 1134996726765027356) (lf 13288439878) (lf 43432789811215)) (node (lf 9076653869361651925142) (lf 7822320290746845429784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 141296773922830) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 97865930522636) (lf 3260675) (lf 3260675))) (node (node (lf 31337759301653) (lf 1144008874291871788) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523341871) (lf 7600842277067709333544) (lf 8523341871) (lf 8523341871)) (node (lf 876611) (lf 141303753916452) (lf 876611) (lf 876611)) (node (lf 3309867) (lf 9530343438) (lf 3309867) (lf 3309867))) (node (node (lf 161631833538599) (lf 963880282359513160) (lf 161631833538599) (lf 161631833538599)) (node (lf 126457663258823) (lf 9150485876150976970798) (lf 126457663258823) (lf 126457663258823)) (node (lf 69826572574767) (lf 141303753916524) (lf 69826572574767) (lf 69826572574767)) (node (lf 3309923) (lf 9076599807470062682134) (lf 3309923) (lf 3309923))) (node (node (lf 3288719401) (lf 7379382255796850196496) (lf 3288719401) (lf 3288719401)) (node (lf 1712209) (lf 9372026969911710318676) (lf 1712209) (lf 1712209)) (node (lf 1153058410315284712) (lf 1107960283042988040) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 734172510832263184) (lf 1126035154961088548) (lf 734172510832263184) (lf 734172510832263184)))))))
set_option maxRecDepth 524288 in
private def p30288 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15a4637804f175504563358671178219bc5e1895d0a5a2c4c0198a2b006a29ec01691cb022a18d437d8b3d009a2eae8d08aa68df70cfc19a81da8c6b19b43358bc50ce22f0419f833518de15ac0e88b3c822b19ac3388bc10826057c3368bc512b6198402380a90d4a1a2c36387d3176e2a9c0358b3d0016031c08a856b05aa1bec6948bab057218d25dbc66d0cd646a45e2495d8cd619c45e0866d178a13e427a895d0ad615a459e8bb5238a35248e483e1008e01940358a2b154e0584107849705ae2edc35291cf8d161b1c09851c58cd619bc5e1834106760a648e891b69a9319ac3378bc31776119c3368bc50b5a19c45e0895d0ad22ed42b58b3d0cc20cfc19a85f50f7e1a3435391c5236a28ac1078d48a38b19ac3378bc31776119c3368bc50b5a19842fa87bf0d1a1a9c3388bc112ba15a45da856b167a0cfc19a91cb1a93076c5dbc04700ca28ac0b091c492bb19ac3378bc30ce22f043368bc50cc230fc6b783a7075a472c5db87a30d1a1efc8e8895d177616b423385f492bb19ac3378bc3187e47446b783a7075a34ec6a4838512ba10a48e7846106e20d448e9d0e90e65474614b8299162600d453d51cf987e35bc1d383ad0cd619c45e091cb176e1e8c34687bf0cde2f0c33084f50bea47362d5843e976f19ac3388bc10cc213e427a84ef0b26102c2028413176a2edc51583e101560ff28e5c20d041e2c4c0198a2aa39319ac3388bc10cda2f141aa8bb50ad230fc1d68d6ea38f083c8e2c4130151470e168863aa3832a9c035813a8df719ac3378bc30cda2f1427a85ab0b5a1bea8dfc2d7092e17d431d91bd8f7a46ee3ea87d2a37346d45158017236f043453d51b589f20d0419f806501810d361a691b38e621b940ba51b18dc646be3b3872ea35b097c5cf51ab8d261b0a8d4c49705ae04c28d3c34f0e4f140439391a58f921dda8d1cc6f038e33da8d0c4f506820cd409d4c7598ea19ac19f833519f607440e38b3c9af735ec0f38d14a33f0b0c095519d8582048a8cdc14b0249466627c8011001a0ee234bc7c90d2d465e888817ea32b016c09d51298de244a41b8519384ce44128c8c24d02e9463e33584d309f946362a08604a3171184333828f05ee173c8c4c3230be6461e8b6871ca30b45ac0995183822a002a8c0c4e90c9e1f743b4517982ca127c8bc517f82ca0b741818342a2fb0cdc19381eea2f708440eb5179898e13f28bbc417098e328c27e459d8ce2108c2ce51758ce21672651c49909360da2650cca319420d0a8b1c71b0645430628090c103792dee2c6858695e72bcc040807f15b52bce579807d16f517a68b183228bcb179428685e89e7b099c79e51738b4e08f28b8c5a50bc145be3498774a2db1a343df516b89d21b1c3ea876aa2d31f543aa47718d221dc427447498ee61d228b3c2890ba24596191865322c71c643eec7df0fb91ad63e586b48e1f1f5438751618a360d9a8afc5450c09315662b8c550685457610c82e103a11c4609982510d921f04388515b8b4a145a654c41d06aa0ee2652cca519520d0a8acc79b0df9455e2d485168217059c0855155810e1bac34fc7b70d3d194e3318652a2a71f5436351518cd216448a7c3230f4a1e9c38f514d8faa1e823e6c7b70f99452e274875d0fbe1da28a4c39f06f51d663ef8758a28f1e7c3a5c7df0e95451637b878b8f921e2a8a1d11102f519e633c91418ef2140289fc0df21c31bb435bc79b0d6d2fde338866d0cd62fec2bf8bf6970719b48708b82a27b0cfc19681f0a27713e427a800b001e00341f05139867e0cd489bc01103b544d6893836ea2671d9c39b5131808a07940e04c03a1fa1b9a380c6710cde300a344c6890e0144be34186fea25b1a24378512b8de20dcc894c6890e714416885817ea1ff09a488290fea24f1cdc3b386ee8d031c24340867f8cfe000a892c00f0015448e09e80f8977f19c4337852f0a622efa601c52f0a62300a890c3530ceb1c9c33a86738ce6000a88fc5530a011bee21d8bba8cfb1bec0b8867d0dbd1b9634486e4a23b156c865511ba18606ea88cc01107b60da288bc1d300e9445687e86f6a1b3000c86c81748d5f1f24357457b8af61402889c1e70379444628086e90f961de2887c1ed02fd43ce28090f304614436008800aa2171ba433c8707046144260668cbca20f140c338866f09f2148c1d98550845708ac882c17f220742ec38351018cf21ba40be50ff84d208c23bec77d0a011c1638290fd8f921b6a87dd0f721e6140287cc66d06760cd412a85bea1ef092411750f58496140411790f38efa43c63cd8708a1df070c876d0c3037d43962e88b98a1c319c433690e521c143ae37c86790dd205ea593c6710cde19ac5958b270afe2c1a33dc67b000543a63e48726a1cf02ac04a50e58ce219b42b6856f1729438e0bf90d3a1a61ba2870cb350ad22cca86fc5010efe1a0e342868300054376062800aa1b7000c86cc6db0f9219ca67cc1c919f1435e1b990d58e6a434e33c86778cee000a868c50106e6433e3bc90cd8f961cd2865c50121820702864c7b70df5431e3bd850096c319bc3368b61170e16bc5c450c58bc209e422a4c0b8ada15bc60550c38a02430637d87b70ef542fe0bf90bd8df242ee3e586e8a173079c66950b78cde19b433585e50bc208cc28185bea16b357c0f38d0aa167103c106852f0b21) (ReplayFast.packedGroup 6 0x19c433584ef06760cb42cf828308ae472a557c33b066a031c12a41cf8cd619c48e48a890cda304c3378c1109f213d419f833b066a0034008819d155e46641d985230a92146421f825f17fe073c5d150b98a36151a5cbd13d199219ac33890b9172d461e8c38322a39b057c08280a90d7a1f0435351cb980a036c08a51c9a37e030c8e186710cd6278c00551c583d6346a389c7df0e25470e1a0833b001a04328dfc341067604228b5d16b026146c63e291a98ee61b028d1cd0703ce35328d0cb8117160db45c84d2d85ae04ca68ec5af2385305e14a85f48e5f34b468e833b065a335413d872e963719c43358b1b0a56305a58dc6710cd62c6c5f0513ba2121da2347c68f0d511d9634987648f3f1e7c884c7df0d9d441e0829139026533de337866b0a4a178a5cfcb9f0d0931d6337866b06760cb413d827d0b3e149422885e0968f19bc33685090a2a16fa342c6710cda19ac3428b47182530fe0608a34982f14c45944a85965a14ac5424b1b8a5a2c6a5f6ca8b0b9e2a1a5d0c66f0cda19ac60a85cf18112d1e2b68b5e8d0b19c43358684955f19c4337854f0cd630445448b2917c214c4542c01d18751a162b4856f16b5073e2d7910880ef19ac3388bed0cda2fc403b856b0d0901de03b8d2919ee19ac5dd8ba1048e32e203bccf7039e01dc33589a50cde19b454291a91afa14642d185bf0b7a09042148aaf03022d1c69d8bef875a0d925a3c353163b46c40b94aaf80ee2a148d48d7d0a3219bc2d1866d0b7a19c427a854f075a10e2542c1cf0cd6268c86e8c3f0cd60cec668810b150a03f465c472f84ce04520e7c0770cd619b45f8867117da19bc27a8341067e0cd40e7872f03b62d1c2b58c6f187e04ec557804d14660094013854e8e5f073c03b85290cde19ac5f7866d17e219c45f6866106820cec023800d235230fc60b810d0ad62a145a3846f053201742fa8a330f8e083c20980a90d261ab20e7c0770a5219bc3358bef0cda2fc43388bed0cc20d0419d8335002a2f640868a8508de0a640e78a3300ba016c5a38aaf0ad632e48df80c90b5644ea0e7c66f0cd62fbc1a0833b002a2f640868a85053211bc008804700ee2c7429489a50cda2fc43388bed041e104c00c81cf0d0b2e7c5a341cf8cc215ac0e785931a761e8c1a7868d0e5e1efc34285f50dc616bc0b94bd9867e19ac3368bf10ce22fb419a81db168e15ac8d14b1d802a19ac27c8341067e0cec58e80c118e92c76337866b17de0a5c0c0801500ee14a43368bf10ce22fb4330834106760cd4008810d220e2a142a4846f002e1464519825f00ba016c5d08b47155e16bc2b591be80ef2e7c335866f17de19b45f8867117da0cfc19d8b470ad635bc295852d17b22c740d28033005a28cc03b8aaf00e246828a6c4830c4d1c0e337866d09ea10e42e041cf841215ac16a81cf0b264534381471182ba1c428e0c4f906820cfc01980c0a37309a408a51b78e4e0d4a8dac7770a0146b63148d7698eb28cc00b8c74a35319bc3358bef0cda2fc419d83350b5616bc89dc25f174144e636387d50d75352634787a498eb04345424bc386760cd42d5825e978311bc8df4bbd867e0cd4005800d03b501de09681c30ad6013403b8c6e8aa319c43378549006a151a2a7c5510a06153a5ddc33b066a09525dac5f507362ece3e185c78f4e1cfa2e0c5c70a0e17025d5c00d00152cf639e87c10f452a9e19f833b033d29ee19d833504bd28ae34986f4822b045451587a189ea10ea08ac66b0ce22f043378bc3022a2ecc295846b081e19b45e2895b0cc20d0419d85ab173e2cf4104856b05aa164c3d087a30d161a343e987bf0c7617d424b848b09260a645538bbd176a29ec08b913b02192e7e19f833503a52c4e1a0833b21ba0422515c66b0ce22f043378bc3022a2ecc295866d178a2eec2d68a2b1626004489c8c75167a2edc2b58d6e96270d9c8b0851d1ae528ae336866b178a19bc5e18bbb0b5a19c45e08115176614ac27c84f506760cd45898bb507c2011c5cf8bb71afa15ac59e806500d628ac5538bab052a46b25cfc4f509f219ac3368bc50ce22f0408a8bb316262ed41f080470cde2f0c295895b06820cec19a8d6f0ad62cf4032806900d628ac5538bab05320a5453d8b9f001604240628254976f19c4337866d0a3216f42868546962715a41a58d3a822b19ac3388bc10cda2f1408a8bb50ad23572352c66f0cda0cec19a851d0b8e16f42d18254822b19ac3388bc10d4a2c4c08a80150cda2f141a0833b1aba15ac8dc8b3c92bb030c00546a59aba045400a866b0ce22f043368bc509f213d42b591c5167a46d451586a507c20ee4023806b0a522a9c5d58bbb176e47344ae4bb7822a0054335866f17860d0419d846f236d2576336866b178a0b5c24b81610cde2f0c330895c975719b43358bc505ae125c0b0866f178619842d6846712bb17d48e787bc8d4b19ac3388bc10cda2f142b58b3d238a045400a866f1786198427a834106760cd41a48355177616b4233848f0d4a14a42fa87bd0d161d54219810d14f6032c8e046a5822a005431ac33f0676069208ac66b0cde2f0c3388bc1067e0cec4ae85290a5a2c4c0d2866b0ce22f043378bc312ba14b4589866d178a472c01a803314f628ac0af8413022a2ed424985690c6a011c05486a50d161d141e846358cd619c45e0866d178a)) (q (ReplayFast.packedGroup 6 0x31c2de835f00151a1634280768d17003c1d083648d0b1a146ae414389f213d41f040e584c2050c1a0833b02120cd427a813b0df616ac04e866f0cd613bc22b80e50d221a4c2b5868b156e1a3455946938cde19ac5ae8b510d1b173c346468b84c2050c27784570b561bec19a84f5068204ec19d810901ca1a44337866b0d16301c06d8cd08d2319b43358ba10d1a3022345c46f051a057c04e866b0cc213d4544849705ae1d54065863b0a5a14ac3e987d90d161a443de86cd0be204c42e78b5117fa2c945ef804d00a610e48e083551465039604e866f0cda19ac3308a6d14922a2c5468a870d260b5424b828f0ad61184072863a9513125c16b863b025e28d63ec87578ee61b323aac29917811c6e338866f0a461522363c3a100791a4e337866b17d91a3606d8cd6869b0d141a644dd804e030218cc6930db1073e2968297229e164a0a1c59f19ed0276338866b09ea0d0419a81cf013a04ec55a40a3874200e2050c68518dd027e0ae80a2813b027406a866d0cd619c460982d7092e19bc60883410676027c00a80a117fe050c233815d0532032c051c105227204ba050c09f0ce219ac0508c0d013a13d405184390ce219ac4f1912481470354338866b06820cec063811d02122bdc0518a88813f19c433580a1181a027406a833b02162a2404f80c7023a2bdc051c0d70d2a045204fc6710cd6027c0518bfe813f19ac337867118220cfc19d809d01aa042c544829908de13e41a081cf018228d43368c1305ae125c0ae86610b5a032c04f812f0d161b2435d87bd0d1a04142fa8757003214a42198be106920ee2051c66b0ce2278c005866b0ce20cfc19d809d01aa042c54484f90682073c0608a3501462f8411ac019186d028e27a835b0871028604e80d50cd619c42778341065a028425984b709622fe457b8c0502ae0fdc22a40a188e204b4336866b0ce2304c0508bd10252183406384dc814311c404e80d5025a073c338866b13c613bc1a0833b065a0c6436380c7024a055c08480a3151203240658ba317fe08cc11a811501b63014050866f0cd613e427a84ef0a16178c22d83f707860dfc005835b07c102860e786710cd6278c27c84f5078e0f84050800a8d8f0cd419682c28147027406a81cf0ce219ac1a0833b021231340518a888d2b0cec196827a89bb19b4335867118260b5c24b866f1822198419d833508ee1d7434a87d10c6e16ac2d7825917450c66238809d01aa19b4335867109de0d0419d832d0582157c31385a504fe115c08a8c0501b6050a051c66b0cde19c4608829908de19b460982d7092e05740e7866109f20d0419f812f0d8e1a2c35d876b020a13a400a80a3187d050e0848a8881d30b5c24b863701cb46f42f840a18ce219ac007835906be2f845ff80a101c902760e786710cd60cfc19d8335065a076c5ad809d01d2072462a40e9813a19ac33881cf066a0cfc0ed80e8813b19ac338809d0d161f4c3368c1305ae125c3378c110cc2347431d8bc3174503a60e58b5a81cb19ac33884f9067e0d040e780c1146a0cec0868c2300322a2204fc66b0ce213e419f8341039e030451a87550d8e19b4609849702ba19bc60884f50b5a119c0508d2d0866013c1a4809e814319c433583410676032c0868a88813f0f845ec409d8cd619c40ae81cf0cde304427c8341067e1aec3de809d1746027c544846f0532040c00a80c1146a005c5948661067e0cec19a825f034a16ac29485f4813f0d0419d81090f7a073c335866f0ce2304433084f906820cfc0508c0508c2039451a80c1028600bc0188b290a9e0a5c635809f0be50396335866f0ce230440508c0501d20a5c0728b2881d319ac338809d17460284602866b0ce219843de866f182211841a0833b066a0434074913d04be16ac2fa40e9867619ac3378671182211844f18661066a002c58980e904b216ac2f840e586820cec086866b0cde19c460884610ed619b4609849702ba278c330803500522f8420884e9097a2bdc072800a814319ac338871b0cda304c16b815d0cde304433080ed01de2bdc08a828f05f20c8c3358671013a2e8c368815d039e13e41a0833f014228d405e8079028102860e786710cd6082c1038b2922ba2d6a04ec71b0da21aec336866b0ce2304c16b815d039e19bc608866109f20d0419f8295220e2a248e484dd08c211ac6028be1237e03b40778af7022a0be4191814900f202f451a80a10ce219ac19d8319041602745948149006a2bdc076810a814319ac338866f182247242358be108c2301426e86bb220e2a2414a871b0da219b460982d702ba073c3308c5101da03bc57b811505f20c8c0a4820b01422ca401a8c1ca39319ac338866f18221aec8838a89052a19b460985af0f7a278c3308341067617c42fa810d021244f4074800a828700bc0188b1a813f1dac368866d0cd619c4609849702ba073c3378c110cc213e41a0833f0b9e04540758af7097a13a40a18079013e02f451a40e98cd619bc3388c1101d2039c60285cf022944f601580291635441e14a815d08de03240804b9782be441a35ec7c10d791cbe38e8322839f19c433589e3039e25743974aaf818e0962397c66b0ce2278c0e7800b0cda304c3378c11155e2e8c2d78b97018e1cba5cbd1c9172e19ac3388a8913c6073c0058aaf0cde19b427a85c1227a16fc28e8438a27b) (ReplayFast.packedGroup 6 0x1ea40a185912166083c596802f146d050e336866b09f213bc1f281428d270394336866b09ea0d2421685508d0b19ac336813f151a19bc338854f005e110e51b84f909de0cfc1968442827f04fc06a866d0cd619bc60a8be508d6027420780150cc2057c14c81030d821b0c3b987250f8a1d0c2fa839b069210ae072866d0cd619bc60a84f506760cd412f843f174a16c4600414387fa2fea09fc66b0cda46fc5468be5002a04fc336866b0cde305414c80e5013a198427a833b066a097c5d2842b028632f41a480cd0aa104fe335866d237e2a34277832d0682055c57c8be5002a039467d8cc5027e31fa215c66d0cd613bc196834102ae2be41268c9f18f604fe09f815b0cda19ac3378c1508d60274295840f01ca198427a84ef05320364604845b0b9217cc3df87c30f8a1f043d387730eda1cfc36084e90736041421583490aa310fc600444387fa07dc336866b17f602745cd85810cda19ac5fd8b9b0102325a1e7c7a90ee61aaa072c0e50a521d542d5866d0cd619bc60a86710cc20d0427a84ef06760cd419683cf002a1a4c1d3870302762ae40ae8551151a0a6423785f50f7e1f143e087730d4e1b0408180d5088647042a4852108b61a12221c15d002a0274336866b067e0cd451b820f0826110a2a8c66d09ea03941e78693075a1d5433785508e0703941e78693075a1d54336866b0cde13d43818a8d0aa3154428686908e07011c1e7801501ca14a42d5866d0cd619bc60a809d0cc2057c14c846f0bea1efc3e086a70e06471c51b47038cda19ac3378c1508de0a641e7801502be16ac07285290cc217d43e287730d82040c06a8693074e1d54338834109de0cb4055803302ae152457c852101b21a9622d8c088d271a4c3aa80e5079e14a42d5866d0cd619bc60a809d0ce2198427c84ef067e0cec19a832d17ca151c207846b0a1a148c2df82550d4a1c0c5468039053202ac2fa83fd03ee1efc5fd8b9b0f82160410187a30b211c0e336866b13da2c4a352c33501ca0f3c338866f0a9e19b4335834109ea0cfc09d8ab90d4a2a340178a3703a219b43358b5f009a31bc0e48c568d4b03941e7866f0cda2edc3358be5002a16ac60a809d0cc213d414c8143069210e2349c3cf002a039429485ab0cda19ac3378c1513da02743388661068213d419a8005001a04ec55c815d0d262f942a7840f08d600a40128a8d146e0a6410785f50f7e1f0435380a9009a2ef45af46938cda19ac19a84f50682003409d8ab902ba005407285290b5619bc60a809d0cc20cfc0158027151a28dc14c846f041e104c2fa87bf0f821a9c221c0a9009a076c5af43cf81ca1d5427c833f06760f3c22186930765110e22183cf0d4a19b433589ed12b91a961ad86a48d27067438d4443879e19b433780e50eaa13d4221839f0d262eec38146938b461a4621c85bc888719b433583410676043454680e509de0cb422a86930b46110c342c69105062f12221c66f0cd614842f043cf8cde0cec0728671067e06742a740e58cda19ac3378c1513da02741a084f506760cd4072813b0886043454683cf17ca14ac65b8c3b003203f451b8ccf00b625721e7c66d0cd619bc60a83410676110c0868a8d08de0a6419a84f501ca04ec02387550b5627b404e866109f20ee48cc83490016043c08b80c3018e2be460786850b92167c2f885bd0f7a0d543ea8bf10e8a102c24483ce88870cd427a834101ca04ec3aa85ab0cda19ac3378c1513da027433084ef06760054006800b2306043c08b80c3018e2f4c57c8c0f02121a14179815b096e2a342e4859f053211bc2f885bd0f7610e43ef83490d9e050c0a28be501b20e8454240e58cd619b43378c15013a0d0427c833f0676110c072810d07721f4a072c4430cd619b455c866f182a027427c84f5002a28cc14c846f1aae14ac2968be5165a0ec401980e5146e011c1078413239a032c21c8c00946719b4335866f182a02745468a330cd619b43378c150c6a0272221c66b0cda19bc60a809d088618d65f2852b1aad110e1a4866b0cda2ae42d5866f182a0274330834109f20cec221810d076e2a34072829908de011c1ed8bf10816125431a8b2d0a5a17d43de87d50e8a0f3a221c66d0cd619bc60a8443052e0a6459680351519110e1d080150b5619b4335866f182a027433084ef14da2a342378d570a5a2cb40198a37041e104c54385f10b92114c604844317e20d5460080cb1965110e0ae8495009e02a435686a90e4a1e9c3ba86bf09d2110c0814a87813a104c107866d0cd619bc60a846f02ba1efc3e287c10ee61a9c36080a9020a013c0658bf106aa3002542c455181129b6336866b0cde305404e8a33806a1bee596852d1aad050e207852b08d62ed2050c66d0cd60d0427a83350df6050c09d8b5f17e202840298ab88fa72f9454681a515091d5628c851d0cda19ac3378c15013a13e427a833b066a10e42e082551aae14ac2968be5165a0ee4016866d0cd61b364f680c700151a4e337866d0cd613bc22a8695178a1794348468d8b3e146429085168a7314e428b46858cda19ac3378c1509de0cec196845704fe302408a85cf01ba335a072c6fb01ca030c342868d0285028605080768d1b19bc336833b066a1a34349800b06be09542e0469386760cd412a8b4681cb1bec34280e5022a050c63a868d8a3a19bc336816b0b46))) (q (q (ReplayFast.packedGroup 6 0x2abe64b8d871a9a0d1c55747d38d2a030c3e94aaf8aba2a1c5574b03971e2c0c2968b8c95f31d14338866b179215fc5e644dd8a4a143c286866f0cd613bc2f28af9047d017e005837d00be137257cc0c508a91efe1a390d68cc3027401680770ad235ea326c32d067609f4338866d0cd62de45bb8b7316ca18245b883bb16da15a43df43eb865a0cec13e866b0b2229ec1f58d1b0c961d145e645918ce219bc3358b6f16f22dd45b98b650b9a15f46c143eb865a0cec13e86710cc229ec0f381df1a5609a408a8ba9174e19342028591228e0faa57bd1c30046030255cc6710cde2ae45df8baf0a5a2ec255cc6710cde2c3c588852b16192ade888817c956b143c0058341067603cc011810c950f052c5438090956719bc3358b1b16552abe68d8cd31a560ae4546c26721e52a2e6c381e71a412a263258588950f030c28784f5066a002c091805b02751c0e337866b0e062a1c2e685cb16cd2a1e335866f0e0604542e78b90950b052c04b47978f961e5a53dcd8303ce347a536d12b02fd28de2c68d808f8b025c08f87c4946714ac59147c58a1e14341a084f506760cd4196823f0506052c00587c5012528b63c085008fa7052c048800b0f8b465409147c38a1e13e41d89125076d1efe68a8d7f04d234a23dac60f0c1a00b23d2cd6f039233ca3d0c76517ea182c5f947658cda19ac5e38bcd0c122f2a3aacb330afa2cba3a2c5830b0202723a1cbeb17d215ac5a247418a02433c1b7473f97ae2d0c2b58bd48d872bcc5164235846a1b0a38dc21b01791c0e5b590e5171d174e37487970f6a05e42c2852d0ba51bee2138223017d1b3e1758644863b051c36787df0d461b14052831d02611bd620e849b09f91b6633485908d9b059c07681568d53109405e46938406163a09dc16502751a1610d81d68c6b0b5c31c4551a2121ae2221c00f0a362fba21fc0ef053e0422215c4cd082e13f20d2c53f0a8200ea0a1c4e92276052209fc4750eca1b62072c46301b20402050c06b05ce45ea016c0a1034a04fc03c866d0cd627b404e802d002a02ac0058a37028605841078413014e2ae43519183021e045c3ef8bd315f2303c36782f3096e051a016c0e506760cd4335866d005a13d421f8c010cde305421585b1174a09640d286cc885719ac33683410676043454680e5034a27b46218cbd01fa257466a41a5805a003422140a1805a02820a1c02d01ca19b433589ed09ea0cec19a843f180232cc06780cb174a2a345898258805b00b4072866d0cd619bc60a834109f213d419f833b066a003c008813b0182097c0868ab9146e2e9454680c9197a308c2d8801918020d6c5f2402d8cda19ac4f6802d001500ce894817c805b00b4072866d0cd619bc60a833b066a32f40d28c010b6210aa016c02d00660eb42a84033805a146c07284f508760d9a016c13f00f20394336866b0cde30544f6809d09f20cec19a8143034a300423386930a5614b45f28b2d076e00cc0168035002a1a140058a37151a058420980a705321aa43d386bf020a0334215caaf1749069607287a082870274336866b0cde305431a83a10cda19ac3378c15013a0cfc19d81a50df504fe336866b0cde305404e833f067604fc0a1842b0d5a3234295852d17ca2cb41d081a48d5b19c433785230d570e7c85c442b81ca050c2158c98828704fc0a186ab074e0e7c221c0e50cda19ac1a084f506760cd412f810d085610fc5d28a8d088632f2355c66d0cd619bc60a809d067e0cec349852d033e2cb2221c0cd1801050e336866b0cde305404e8be50a56050c221869381ca35cc679866d0cd60cec19a86aa88870274336866b17ca103c3378c1508d604fc1b5852b07321d043b987c501ca19c4330833b066a148c2a3851b04be10ac60b8ba4828719b43358be5068213e419f8015017e28dc04d866b0cda0d0419d810d151a03943378c15013a00643568c430d26308a09fc66d0cd60d0427c833f067604fc05f8a37028604345468443189a308c04d8c7a8d830f6c03746ad88de104c10781610a560064054839b0d4b1ab411ac7250e85050e336866b02862f9427c833f068204fc05f8a370cda19ac1a0833b021a08d45464143827e13e41d980110aa231ec656814319751546072866d0cd627b41a084f506760cd40868a8d0016031c21d8259180203345d2413f813a19ac336866f182a04fc2968b2d0a522a9a221c0e50cda19ac1a084f506760cd409d825f157203245d2413f8cd619b4221813f0d4a0eb400a80e50cda19ac3378c15068213e419f80bd006600c40238b2d151a0a5c23785510dea30043818b5f00c22ae436082cf14f62e92381c66b0cda2fc4072809d0ada35f469d869319711bd607284f5087d1546336866b0cde3054237804701ca13d4032806316be2ae416985510d83032c2488b968d4b04fc342809d0cda19ac330834109f20cfc64683b11a8e050c35285910826102c51b8bf107b602f2352c13f01ca35cc34280150cda19ac3378c1506760cd43d287ab0f4e1c9437a86a5151a00d45968297032e1aae65b825f049a2e92352c6bf0f8630646a3866d0cd619bc60a866109de0a6423785f30206172422280d50d491a1604e866d0cd608341078b2d006628da09fc01501ca19b4335866f182a02743308be5081e11ac09f8a8d0d0a35cc6468d47196e1a4c1cd87410ee6) (ReplayFast.packedGroup 6 0x5a437d443f82ce10fa38cc3230e3a1bce3e086f28d4308c435081be8e130c8c274916f0e451c0e28087370eed1bc638c83228dd30c8c39287228d43456438446618296024a0fcc0ab00e107ce0f9832903f119362ac8a8880670d1c01945e5a19a1b720fbc05f0cde19ac27781f68bbf1d943da866d0cd61e822e9c00d12b91646336866b09061694313457ba2aa05fa1b7d0d506dd05be124816e8a4f098422087c489f31d9c35041f78b4e43142f1411583ee045227ac3471a890d06287800a83ef07dc1a044dd8f361ee21bbc79b0f9d07de2e88ab880bf017c26e8523154d017e02f84dd0e0201e4196833f03ee1494285833b06ee13e41e4848309ea363413e85df1a5e0ae42c844f989ba148c292805f00f20cb419f81f70a4e1c046af83770af619bc3358d111a3e198437485d289eb0ddc6af805f09ba1c0403c832d067e07dc29285230a1e142c27c84f50c9a15ec6ba85e5078a031c005919906b20f82330c6710cde2bfc5c3852d170915ee1bb8d5f00be1c04293844100f20cb419f81f70cd61c0c130910f0de21c5c3c086610dd20274495857a8dd319c433785cb0afa2e4a330c66f0cd62e2c2e58b868c9b19bc3358d111a3e348432585d3813a2e642968b0886ef357c02f84dd0e02149c2208079065a0cfc0fb85250a461434285866d0cd60f8c1bb85e51a2235d4381855b04c205fc37886e90e2e1f2c3ce86f90b1244c432582af2359149e26e833f0a460cec0cf805f09ba1c0403c832d067e07dc291852706f21932293c05f00f20cb419f81f70a4a148c286850b0cda19ac19d8b910fa635c46ba864b0e0635dc330827c89bb017c293870100f20cb419f81f709ba174c29080c30f862a9c326cd570bcb19bc326452789ba017c03c84ef067e0cec196845304fa07dc38085268bbf1434285866d0cd60cd4196914d0585137651985210bca11042ef84dd154e0abc39a8d45150e017a39ac05f0e0201e4196833f03ee13bc27c83fd0ce219bc5c28b8715fe14b46b8855b0e69179602f8a330e0201e4196833f03ee13bc27c83fd0a421434285866f0cda19ac2f282611a1605fc37487cb0df229b43148a8b150e3512545c6710cde19b43358b8517162e1c5c48b6f0c16354c6bb852b0f3129b602f84ef09f201e41fe866b0cde179428682af216e08cc1608a6d16c22a1c6a6855b22612a1e1f28d5e94db362c2ae91309467017c03c850d0a1619b433584f909de0cfc1968a331a9e347c1a381ef07fa360c1f286610cda017c0f28b890cd62e2c2ad8d8d0c161e9686191308c9b19343d28b070a562bf2519c4ef08a6017c03c84f9067e0cb40f783fd0e021c0c1308d5f1a16156c022910f0dd21f2c37c81bd1aba28cc1f28d44946719c43368b850ad62e22380c1e523890d063378a6d0cde0d043808a3294f70d1c1b74a6d86822f742968b168db705d428091a50db528de318858d13c11dee2ac8631223e184c3e6877a8f8b0d1c5364799868e44d40bf47798f6e1e6239bc7c90db605c230ac64b0c291a563bc911e8a9f0e140c0854e8ba719bc33584ef0ba51936338866f0c9919e63db87990b11198616086288ba71a5422a85e4868319c41a0405f8cd61434285866d229a017a1a0cb210e022f6a08ac66f0cd6027458d8ab30a5e2f8a02fc05f0cd60cfc19681f1022a148c2928661193a325c6468c85193615741a081e70c96098449586790ba5198629280c70a160fdc3e283c886831494291866f0cd6325c6468c851936079c3258703013a2e641bc852b1701045619f832d03e2017c06383410a42322c55387c3022a09842ef90b50cc215746af8d571a8a1f4c338866b1a161cdc1f1836d234215f45be4737868e05fc37786f10ece1c5c39b879d06de161c295852f164d1f4e338866f1605045619f832d03e219bc33584ef0bca045422a47a58a5a14bc5bf47359a8e0d1c1b987350f961be43d281ba8cc319c43378d87151635dc51b864d97262c142988b7c86830cfc19681f100be031c287834109f213bc19d864d0506322c0a580910016114c57b80f48c9b0cfc19681f100be13bc3268661022a116c6af85270aba29ec8d1874503ce0d1c664844521a1045606381148cc313bc64b8c851936079c586464d818e13bc64e8a8b1b1a1c0c22d811582962ad4048405f8a1e142c1a084f909de0cfc19d832d022a14940f8827d0c9a19841fb83c9078a2a1404b8095023a115c02f4661865a0cec13e8c97190a326c643864b2371193629284ef193a2a2c6c683f70e062a1422b45278e0635a21f5c0c3029603e208ac335065a0b0c338866b09f213bc19f81f1155e1f4c08a8695150e32141fe8c8703ce0ae45bc8b730afa2dba08ac335065a0b0c19f81f1155e1f4c08a85211aae19c433783eb0a4e2dd45b9852d154e2bea293c6710cda0ae4326860b0a4e2e52326c09d0a4f163469443eb8cd619bc08a85e5066a0cb4161833f03e22abc27781e7190a2a1c22a4115866a0cb4161833f03e21f4c557833b0a4e09f4294811507d634bc15c864d0b210fae2778b0c822b0cb419d827d067e07c419a82c314f6079c3258c851a02198408a82b904d60fac66483bb161f030c0a5812a8fa72abc287834109ea0cd464e8d21151634c458787d30a4235dc3388a3716d2099c5438cd8961f13bc19d832d04fa3634586c4530e05)) (q (ReplayFast.packedGroup 6 0x2c423a1c6710cda1d0a0fcc00d03f11a96352839896e707246be4b598ce219b4016857d16b11e363be8573a1e208b2042c0450109153e2a78d7e81c7357c0718d5d039233b22a7c1c919fd07de01686710cda2dcc5c440e397f63574071809d0b1a00b43188d570a323592071cd5d17f6153c071855303ee355c2c685730c62359428e8d3719da0d148da90fd02e2062468541f79aba154c28d85191a6e35946768345236a43f48c88cb281c71e4c386878d21761ad43bb866f00be19ac28385e304c217842208bfb1aba30046928d0b17fa07dc8878ccd1916038c1fb817f027a077404b4c018aa619c433690c7068a08c469b860b0a3630044f04c058eee15d22a7cbfb1aba181c2a78bc5173d153e2a986710cde35a4325802d0c62301428d85191a7e33ec1a291b521fa43a40b8854f069d301604e8c018b1a355a5ffc58d11e92fee5fd8d6c97fb017c337866b04f2178a5fdc5070a0a2fe6336866b22992fde1a390de96df43f40ba4b25964a021a57ccaf916dd2fd61ed83c497e700dc29e803897e30ae487947018e02325a5f7c55303da450a3ddc7bb0fba193a5f6c13b02452fae0ae82d300a645aa5f4c05f06fd1f0602f87c096bb2d742bb4be58ede46d25f1c18902f52f868978bbe97bf09340b94bdd869e43a437b4bdb831205c4601817a97b305ec3c4d12d0f112f5e130824104751d061c5874097ab156c5df4bd3a26629ea5e8c1ed02f52f363938350979724a42be891c9793079c0bd467d8cfa06fa5e3c02701812e568dd872096f3079c0bf4b738afa2e525b7cb6f0ce219ac5b98b788fa701043e947b980821ee25e2cd690c9635b25b9c57d16e515e62bc85009787440436e4bc183d6079c64247558ce219ac3aa4b4d83ce430259bcd490fc51d565a48755166d2d263a286710cd62d242bf8b4c977f010c0de4703838e1c0a5dec38b16852eee8e98a7a976f1a240e04b4394f62d0c3994bb58ab62ec61c591a6975f0b9c0eb4ba9842e166a5d3c3850a952e961858ba3853e09f25d0c09701262e6e10a80c0973309ac1184b9785c208441a14b939caa10b474c4b9198d231941a14b8f87da451c36c4b8d883e2e2e10e859a89bb13743764b87a29611d25c2c17d202517a62f486509703108438d4b7f8396015a5bec44106e52dd6281837e96e31a243ce4b6d8a460dfa584c3ad16112dae86d817096d30a843004b6596ca01ba142c6df219206fa140c285064e0a025b3c38b069d2d9617381d296c306340be4b5f84d237125aec78b23692d6e28e836496a343f45884b47855e049a5a1d0e9069d2cce33a834e965f10642cd4b2d8b1a14da595c12502ca04dc27e4b278b42146428b4b2589f21bfa559c26b15652c8e1d69160964308540f84b1b801e0e841b34b17873a0dfa589c523073e0dfa588c18702e12c360f581bc9613003c8b04afb8a462bea583c3cb0ae92c16137817e96071b5c1914aff82d6455a57ec1e502fd1d3e3a7876a95f70e7c1c04af78556180255cc2af161d2ad628d8516956709241164aaf853e03d2553c18722852a2e1578261047d2a260f281bc950f07240ba46b7815600ea33fc6b70cfd29b6125822c946712ac3efc2eb02751ef63de91bb0c6d1f561ef83688fa7026c02b47cf832205c23e5c18102e11e6e33d8673219243f40df8175055e1e6a3e4c69d0dfd1f0e12387ae8f830f8c1bf463d8b4218f431547b9813619ec34d80568f6f09243d7c22d0e0b1c140ba47ad85b6075a3d3c5a90582031c11e47a18b52031411f479b848208f23c7c22902e90c760ae831c8f0b0bec8b341cf841a073a3c1c15d230903a633280e88e230b3c38846938cd21a4a363c00f0d8d1e060b590dc81cb057c07246358cca18d23b9c6671a391d9e337918c8ec70a7413d47258cde457a1a9c34506a517d633385f48be7199c2f945ef8cce17ba098c15d026104be0ae812e82670574099464f8cc6193a328c6630ca10d461a28350869f0d141a745f18cce17c21b8c34706e102a60b080a8814b058405245938cd2164a082c15f020904060af81008207057c08146378cca18da31dc6650c7518e633286388b1f19a42c747158e4a1c5238bc7730ec51b5e3b986d680071c5c001470d8e2e1c32359c7170d651a763b3869c8e9f1e9c3a747478f4e1d1a3adc7c10eb51cf63e0873c8ebf1f543af475d8fbe1d723bfc79b0f5d1ac63cd86b08eef1edc3c7469b8f6e1a6a3bac7cb0f091a663e586988edf1f243d6476d8f921e0a280c77f0a0113a63ba84e88ed71dbc27447698eda13a2390c76b09d11c7e3b484e886471c8419146878e3e0c8a001c687000505160ad8144828f056c0a3414182b60502053c161014d0dce1a383728293056c0a445918abe1642366c4d10d991b3e33686ce8e3705a438d46a982d21aa2360c0110d811d960b591728e6b0b6c8bd47238e8a2fda060c169018102ee0b480ba817305a405c40bf82d202fa05ec1690179055e0b181568b3719c42cd45998ce216622cbc6710b2d1c7633490b2821b059c086410782ce041a084c1670211191e33686468c0b19bc302423f82d608fa32fc66b0cbd180e33786028c0319bc30045ff8cde17fa11dc16b047508e60b58238846f05ac11b423d82d608f232ec66b0cb9196e335865a8cb319ac32c46458cda1912321c66d0c85190633686408df7) (ReplayFast.packedGroup 6 0x1d5460f80930776049254fc3390666169c290823b04be14642fb854c952300140bc800d152e005c3118c1715462a440b284f7161608cc54f80cd08722aa2585c16302ca048a551c33902ca0ccc5858c2e952305940b18a9102ce03cc55180d718492a5e311833902ca0cf458e8a969833168c11d4b0b84aa091c54f46238672059419e8c29002e2a5c61480fd1986005c19c833d01922c2c0b3816301e60ce40b2833304aa08cc0914179982e0ce40b4816302ca0ccc19e832b18be30ec0bc8a191522306c60e8c4882f305a40b281790c46282a0bccc491876305c62f833906660cf41958c37183631643118c1904c205e461f86e698871a041184c3f98aa43a487e8351019a05ca60dc16902ce060400b803f183530ee0b381650c46290258ec0cb01922c7261bc16902c630ea311c16902ce188c01f8c170025308e27b84388c473164003800509e20ce40b18333067a0cac0b38c49184609840798c4f04ce09bc62d8c770b4e08ec11f819f04be148434685f70bc6188c32e4c23830205a40b18167184627fc52a8c371877077403e8091188d30de60b8c5f06720ccc19e832b18aa05e437786e7235e43f41a880cf02e5308e0c08c1718be0ce4199833d0656307606580c9163a315260cc16702ca29040b18a91000a03cc55180d7189d2a5e0ce8a96961706745854c17801e0d2458ac0050672058c0b28333067a0cac0b38b15002231540ce8c49183631640c38a9714ba03f40648c4f1616048c0798bfd8466095258ac33902ca13dc19e81671a0630c4672819d1956061c54b8a5d019610e458a4b5988362d625fcce111c3a0e2c70a4bf182962c3c061812317d3127c09d41d9874e0dfa0eac1d5066207625e7c03d006e109412d4bc5841e104c36c4bc180fa0bf40a44bbf853217c25cbc4d702ad2e0e1fb83c496ff16748ba842700752dde20c859696e712743224b43871a2d0a5b7c6450b892d6610a808d01792d5e26486250cb52d46189871896970dfc1c18b49898a0d0a5a2c58d0ae92d06254813a9657410c1c6903e95ff1ccc3b68b2c95f3128412d47c989a619723e0c38d069d1c66269865e83271c640c947b587b2096a3bdc42d06a11d5602280028e8b0b0c0914743830e05ec5a886e68e4b0f2c03747238832085c8ba4701871614dc53d91330f0d1bd621185968d5b133412d46758aba2fc2338c5db16d119be15587248203032423181008cdb125c029856f026228d431c466b81d604222eec2950b5e17c22d0c4cf061e177432d45918aae2efa2bcc2e90c8914f6156810c8a73088c06045358a7a14e2299c00d027513f60e58b7f0f922efa27ac50f0a121522277c07500de086c05f402d805a2e5a215c02d16550d0e01686f4867f00b4215433b805a45da196c02d22f10976016917e84b700b427e4115805a0d0a071c25d065e096a02fc483079100b601684f509de0cfc2c884530af216846b28d5d0aae038c8a087751ad2017c6ab85ed06760cb439185350a6606041c2827d022913d601685790b4235946ae85570b22038c8a087970eea35a402f8d570bda357c3918533070a2fa43e083f717822dea071c02d0b2235a42bc85a11aca017c6ab85ed0ce219bc39189dc80bf017c1a284f50d5a34da02fc66f0ce2017c0718549030200b46ae85570af216846b2833f1a4a28b43728ced02df07240b745df8cea0d422bcc02d0abe2fe219fc02d0abe038c02f8afe866b0d541e2409d879601de1f183c4805b00b46b680770ce219b419f8335065a35746af87010b3e169c6b282c31a4a18c415c89750ef62f3c2bc84710afe15f439191330bbe2ddc6ab81f507ee2ff46a2402d805a02746b680770cd60cfc19a832d1aba15ac3188d650b460b0c69282b903a62d02391cb451ab91c065e28d5e80830104341407780ee35722a7c0c702d6002a03bc0771abd07de1e58b5c80ef35b4071805f0ce219b419f8335065a153c3da80770a2e05ac0e982c311b625b42b5897280ef35b42a787b503ee182404e856b00ee0ef46b685550cd60cfc19a81d312022d2488d41f79ada153c3da85550cda0cfc196870103e207dc49383bd1706070c88d47019ada00b432585550ce219b40f3857f0e8a1c8c4f0805f0cde19ac68f87010bc20fdc22090d11a0d07de39181f68a9f0cfc1968b730a9e07c4337805f0cd6178c6b680e302d6145c5ab833503a61d0c3aa81c919c2079c0fb86310c162be22a7cd6d16e6038c02f816b0a2e2d5c32585550cde19b419f833519fe074c2a7874316922d2c318860b1b1206ec2df86f704822dba5a5c66d16b22d2a5abc66b067e0cd404e802d00ee074c2b58b5696e735b45b98335065a0b0c3bd82b91a491dee318866d12ea1dea5abc3bf16ad2dce6b2866f01c643e257cc0e300be05ac28b8335067e074c337866d0e86305c67c8af9046616fc5b98cfa982f1d546af4743877a0f043a14b1d963a0d4260ac3db0885304e1fb83c898230d1486f4c0f89860c048c04c0d86021942384c4c306021c22605d1410eea2cb2604c7dd0ca12e7e28985150c4e047c3144b55815600e25a9c68f0d952d162c68d5e80ef2e7c03b47438ce219b43a18b4516aa15a45a94743838619c43368c0b0e852ff6071867100be19bc5fe4c07839205c2600c26704592ff62a3838514f51c065e0870097f71a240df4b89a1b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1b267dc2d904ad1c260ad87088c2718c43094cf98eee1b7a661c55d23691ece31885b719861eca5e6c345179933de8da90fd150d33ce0b985e58bca29ea678d1b306a533b62ad8a2c99cb0ebc01d4cc5860604525cec3d719892b8619381568d5b0f2458e86ac94e32e7457080d914e13376340822e94eb337457480d714e9338614f810899bb037406d8a5099b33b348d78cd78aa6140266aceef04923c42669c215017d1dbe3b78eb3048e3bc2370c2db00e50d360e4834c8ae715cc3704cd186261972667c41b07f91dbe124824d1d550d4687e90e90ede05cc1a885310b69330e3728a868efb330c3be4567848e159a666c38d06a11df67638f011e06156c666877d1dfd33361268eac9993126425083c697772eec1a84c01868a33248a14b6b83120d146008cc9035606d45b54cc9945a437c37281a902e130060c48be322861bbc373868321fa06bc0b8477f874e0e02396c2491801159e133878c8acb1df42b383530e621cb4372877f0aca05d22b3c5670ac605d466485b68efb0d143be8a2d14fa1dfc37285b70ade05d2664c77f0dc1331e15c8c1a998b0f7412d4cc39d5a10b47814cbd8aba155c7874cbb8a52147a64dc5571db91ac6216824d068a1df45168a7d0d621b941e58c7b81a6464409681c300e931461c28b328e13198c3844b0382be2c0a530c55314c12cce1a28b328f0b198c3c2443388d210ca607c15f18a12d4e0228b5289fb010c27e4c0b82b6303a5f5c55318150a2e24a8bea839f199c0e74273851609ca3dac39d0f69315e20a8c9a879f083c1e74a73840631ea336c51d14e50406149810085ab0b543364b55801a2d5262ac52118ad068e2908c5480d3125c03441a183460cdc0d04bbf88de2efa335c29f0cd532e626284568b23072c2c84635892e18d23b3c2ab0ecd1d8e1858762991b0314646406b85ce01aa0ecc52303b12a6e18a8a9a972f0c545cb4cb7855a181229cc4270a7132ce156810896af0c245ab4579894e15e2367c4ab0d9d32b60058039018632ae1548108994b106c05e4ca185d2327e2518644993b0b6412f4c9b89e6105c1b283630a3a10ea635c329066e09ea1e7c413014a0f3c6354c9983da443c2a98589192f1de43754c8d8b4e09e411d4c8b88d614ac2f94c87842207ba642c15f0526458a63fc2030db131ee2c086d898ef084c5fec30b03dd1c4e19b833117f909ce17f846301b617440bb810304e61c4c35c4c7589921972219c0cb020a10cc8b486ba98df058c0b3800501e92d362ad8b4c956b431c8648a888e2b1c543ed46178c2e2ad2635c20f0b1d31a60b18165024d1b163ae86c480430ecc0104c5f82d2058c6274c5b89163166306847698af14642fb854698ab14642fb854898a30a642379188989f07740484c0d898630320edc04703b531362eb865e9893011c05442718de21c4c1384c3f8ed230ee3ad84469607035c1468b03029130e6199833d03a530de1ed801117ea0f1c19d83649863033c1a9463d893618f215ec0c7057a08f2617c3451c2130ae0e38170984b0d148324a89808a2a22611cc23187206246154c23830e06446864c2183d6156c2c347df89461f7a035c06b1681307e10d80c0983b10d412d4c1b8392103260bc381082e0e0a2b2c5650b6d0b86170825496a72c940e04b1d878e10541e44b15801e0d8a366c6cd01da0c9c0844b0b872206443e785370eea1b72554c3a107012a8e0ea88e2953f00148cd4a9b89ae196a54bc55b0a011f5600887d49523031c11e829b047d2a0e1ed83c294ff154c8da4a7d868a46da539c2e90946129c89b836894cb131c1e34a61a18e29763bc8b7a9483148c1cf851b0a9528be063919c944b00140374a0b83e202424ffc1cd02e1212e0b2816714c2032c54d47058086011462346cb82d2058c04946b382d2058c34cc3f70125177e0228c890086177c311c33906660cf41958b908bbf0ccc19e81d302d2058c0b280730776024a206c705045d0c762fb85be80f704bc0a291090d8900860b4816502ce305c0108a0b13fe01ec0658c23145d05e635e872e80f70ce40bc833306560cf4650800d1842008403d818719490b4e2618301028d01ee0b48339067a0674512406985ae18da010ccb1182e34d46758179001a30d40b381630c4629540b28a41182e05e42ef807b000a0ce4199812502461acc24880cf14e609541198a7705f20084169820702621b1436591090d1e051c26f80a48043059c0b1862314aa29cc0bc8339066609541198a7705f2001460b81651482177c03d832b14ca05d403486dd14fa1a642068021063a06040c8818709862a0c5ab8a9f1a1d1ace1a887290e621a64359802101a2082c167816d14ca01a453e8495081a04c45a980a48bbf058c0b28005024600140068a9102ce0594520884b14fe297406785de94bb0ce4199833d02ce29cc12a8233152e330c612819d02ce29740c38cc6952f059c53b8339066629cc12a884b0ce61a5c87e8a9703022a8c6148cdd031a09bc6788a9f19f92a8e33990fd02d2059459981750796070c0394a97804205cc6144a9182ce212c6188ce50ce61a5c01081871a0529fe0b3816514820ce40b1833301e6308c53f80cf17fa29ca311c62302f2003458a462382f205a40b28005001a188c54880c901960d4439886e502ea070c0398a97002e0d140b4816302ca) (ReplayFast.packedGroup 6 0x1a0c28085570eef419c28e909c83ef0d1c282877700861a0c00186e303ee015e679805683ef14640fb4777803e353c3bb86e31d2a2a1c72a4d658186031c7bd4d5f81863c6a66cc51f0a3633625bec3e316f935763c381890dce43f46a64d3f9d26146c7414bf99d3214747414057868e19cc874867b0d360d241b5800521220f340e68b330f82015c0b883851a7e2fe26abc5192139354e7a985191e99353e74c85191d25351e0638e7e9a3b06246154cbd849a416a610c1c723212ed60218bf696cf087c6524717806e1aa401e45658e2e1f622b0d1ab0fb5047639691030f0d007e08e851d0a36007c1a38561008a1a0c3718c2117691586282811d07b60f1c28e851b003e01141a386830e161b8c00281f70906045c39580750496070c11790d905723f920fbcfe116ce427208ec1f7023a147e063903c83ef04742b0906b20ce0d1c2ab85010a0e14147a390f50d060abc15c81ad20de120c31583c70c5e07da00fc36b0a3e007a1a6c0c71e7d047665e85650ac20dac08e80c7003e413c7dd8f3f1c0e0f2c126842d071a0d348254cd9818e412265ec5610aca2ed41a380450d061b8c610c0c71f763cfc8c881c920952ed6063904e8eef0e2c2829133235e3362395c3471a3e3d3a2b2c56106d6159400f83cb023a0d1c5da872b1fba155c39387768e5709241a3872b0e621b94386817521ee2f0e0d68002976b3f84711909d0f821cc43728b67950e3d4a5b1c1e523251a062ab81be8acb01e41138561068e10f40718b67176a10b412581f316c615947d481e71fbd15962b08b67068e2ed4216824b0aca030c5e18f8d008a1a043964bd9890618aa5e1cfa9008a43640e4901e976b3c8c124804521b207247a74b67868e3f847a98247008a43640e4909c960f2f0c6a645378b1a06345ec85368eef0dac00f811d07961f046f047558aa6437a395c3530f8210b46db4695885a09342b24561818e14642b08fc91fb63f747ef858d06d60d1c610801f07962ed22b0cd470ac240f48338cbd20d216347a381c906d62a1c61086df003e1ddc58345618ac21a541e58b670e561ddc3aa87310dca46bc1a38a9721362a1c7a84755a09a412c2ad8d1c8ac30dac3aa85609a9b091c0b94d478a320d1c8498f4d209242441238d0e9a8b0e2c5994d3f8302026401d4d158dfe06fa67cc045039243623aac3470a0a1d546794cf7808a437a03bc3cb00ee29ea679c38b0e721cc466cca7b013a2d9a043c69f010d30861a383e50eaa1e746104b19871e2c62663c55719ed32f62ab855b20e9326e1238cc6950f091c543478783121e1a3e7c0ab00d91e1e133817c8eeb03ec070473381863c72358c38b1bc51a5e0618f66803f1f3c28283c507c6007c28c851d0d2a3f2466c8e1120ca41a464d90668d2b14643588cd90a0a0f141f180050f0e0e3453d8733219a1a5c87e869503221dd234ac34721261a5484847879c3e388470e8787031237d22f2c5e502e11ac628c8505078a0f8c65e86b095ff3ef40c68fa28d633f7c6f08fdb1fba1634380818d1f51007e3e78505078a0f8c1a380c7023a007c3588cf91a2a33cc84a90a303220e3c53d8aff213933ce28283c507c60d1c69f824919e6424c68790909a7f41348258c9b2091345628d906b0a3640f483490670492343e2a98cf699f3007c28283c519f20f8c687808b1a29346e68d85530ab23fd268dcfef0aaa3fea68acfdf1fb634547ee4cf98a363f22358ce231bc2388435883471a3646d487e8e1d1b6e37d40c48bde8d63146c708401f8a0a0f141f18cf90d620e3453d8bbb0e661a5c87e801f1a7e14141e283e3071a29ec8998bbb068e408c21685010aa63cda69fd031085a3ce2358ce211a36388c00286b11b6d346e2a98e1e99f33f7c6f0838d0a0a0f141f18a7b0e6643a4866834719f21dec7f04cf98d2a3c9a66cc505197b02ac6874c9b871e064457f8a7a97e7155c8a0401f800a061c5888d1b003d1f3e2b08ef68eeb007c68d87ce8e5333e42ba4561997a147477980c7197a14145f98d3f0796336428c8ee91dfa0d1c1c58b670e521cc48d787750dca140464d82471d5e36740c8856099b3147466c8ec499e706441c78cf29a7f00141e383c51a1e106c08b84ee97e7047428e8ef3023a2fcc1e58347018e336469d8b670e6246bc37285011dd2326c1238eac993705cc0c48c9a9a77146477e4cd9868e14647658ec9071633641a74ccf8aae091c67b4bf38a0a0f141e384c7199e343a08ec505197a02ac687851f17e6059c08e83c907f22e7208ec3bb023a024a687c005078e045c0374cbd818e3b1c3b78d0f000a14143be83db078e120c08b8075038632f436d477d8efa3bca5f9c00517e51dee1c6877a8ac31f3c2b085369a5f02ac0028d2e9a6f0e3453d4d31885a4272697cb551a5b32ac01d4d2b8ab6437a602cc050e5534a60f3838d0f311ece216824d0f65325e2c38c9717c534960c481911be9348610a81149a3f155c86f4b0b8b1a07245854d1d8b1a07242ba4d1b83860264038451f87b6147a63dc005049a31ea68ac553068e450453090cd03ba29ec048838f015637823c3c58d0716141459687010f0e0f8c8d783c507962d9a688c21303e9343e1a38ef69a1b086c0e94d0b89d61152683c3330672097a681cb9d04b60fbc1e24d01843a088c0384cff87ea2e7267ec16502d2)) (q (ReplayFast.packedGroup 6 0x109c8ba51378b4e08fa89ac2910de144be11180bca2570c2c10b8114a2531264262825a9547267c55191218ad6266a88fc3070585446e110819ca21f2c748c783c8a20f0b0c1838124a2070b6412a5101926224d41b68938a1f305ac0714af986ce2be41b250f787b60d92879c1e503d64082876c91d11a615ac49250e983ce3bba872c3f700bd42de0338b40974f0d143bec2670efa2e9c85b4eaf8a423aba581c2f916051e1625d8784a1c70d1c3414433892210ca1b7c34706dd13f62ab84fc9817198c605431d8a320c723e1c5190f8529ce2028a728147003c051477f8a461dfa35bc00d0d6d43760f28ecca1b7079c2ad9196a1af0a9412b50d5855e04f409550d188fe0f223bed0df0efa06cc5d950cf84320ba40eb434186822d2a5c5c4231715431626685eaa1870fdc1bf431d8b3e0c7283ad075167143061348afc80ef44cc03b50b98ab6071c36d4b39a19a42ec53d8b3902f535f62af8d7c80bf157c02f50b784ce450486f90f3217606c40bf50b58a42456a78ec0c31ebd037e0ad815f01bd3b762678cd099f308842cd4c7b82aa024a3e1c59f0bee16f2309c5550c251c2e26786588acf33e42b38edd1e3a0d1463d82470f8608b4385870d0d0606bc5164c7b868a3f7c2ad8c7a974f06dc0da9104967306045d3484b90962ce2859c1e51e01425614e827c9b03156c6c04615807a00e410f819e8ab3156430a50758b16161a7b2c0c31ec9410e02191209f1709a488745678012034429285671b163d322b3ccf91e3a08e41a28fdd0ace407a66ec2b919b93d362ae855b214d3c7611c8f4e9e1f0aa40854ef188f60f1a6b6c2671ad9355e2928d569adb0ae46b647598eb211225e1c6e50e1a05d45e1822e99f3030c67c47a58aba1e9267cc2391f192dae0f390ca8f4b0ae43d24a978e1a1ca615c822e86a31ca40b8434d899e197211cc34d1aca33e41a28557192e08e429285231d8a2dac6c0909684730d3467c8c970392155c6b280d5068a3b140f390c7156a2d3454b8d81145a450c864872d008646bc372912d030e06ec5a583f70d66351c0ba817f055e14441bf824104c20e1411c834f20a2381c1e583509dbb099c13590249d8b031c8024ccf830e38822b9c5731a990d361a68cf9068a333a3c7c6e5150d0d361a68cf9068a155c0e48f510f1e3cca759c3f707051e3e0f390c7228246d486490bb21fa06ec3c7817e9ad335a42f04eaf8bee31542a68221165d3aae2de82e504a93a660618f6a89df12942774e5581863db26c4c59f1b1136762a286029b1b194c0a487e786321f9a6c5c55f22b536262fb85c286a31e1c00283509b0f17dc2f04d83973a096c23d83c29b03450413790bb16f135d61fb81d89aaf179c2f08d570705354e31586271a5f0c2432f4cf98aae33e2695c4a707c133e61a28c7b945a44b463d4c97818e413263dcd4f1fbe3ea40638fbb04ce2de2621c5c50b7a0a9c3014bef8abe35d25d9c26721c52dee0618f8481a32dec0688d6496f703446af80d103ee2dec12380d1068a343c55947c986261f225bdc0d11a9d2ace0618f8e94bb19742f547b19ae207b42a98a5d0dd51df61338c428e5b031c77446e38be62ecc1cc45b7a28a15d2068c5b701a21abc0228d7b1d8d1abe1a286af1a56426a357c557182119ce2a98b7a8b6f007c0688fd08a3f07240de40d1818e0342132c553192d034e82581c916210346068851f069a034c00f826520810d460558d2f00de0e946c040d3885a09341a286830ce6436489086e30d5e0f2c0698c7b00a6351a068c51f17de33e42d58349068a0344396870b0d0601143be40d18a3e2fbc67c80d104cb01146a940d18a3e09241a286830ce64364371870b0f621abc0b9822f045a2acc799820505920994216835101a216dc2da8665181d33e600f907e97df147c5f78cf91aa70d242d5877d9af61df267cccf91a77099c3dbc1c90f6d33e600f901297df09241a28cf89763329c191478788960fec1c1451f9b0e147c5d88f4f1aba412a28fc01f0a3e1e1c8208d7b1dd11e1e28f8d87003e36246c182471b0e099c1a4822d0e0e42ec3c38d7b1a761df228fcd87068a354c28f818917de41326a9c2671aa6091c1168707217635c43c390930a32428a6a9cb6b1aa536268418f490a32357483e4d87868a007c8098d7b1db2407c81080450ea9360e6bd8eac9b0304dc12d4cad995a00ea6bfc32903a535f624183c6980b120c3164353980a0d4a6bdc5050a062d2a6bbc0ab00dd35d66b9847d08f2340a6b9c3c919fe0f1a5a5cb8307ee1acc5a54d7184ce443a6b7c1e522091d3e3a783e69adb079c8824d698bce355e18787c88f7307343dc4b4b96960f2264bc58d192d353e0618f609a3f030c7c14cd981863e2a663d1b1020530c61a390ec9763355c8484057868e2ec200fc057003e30c40218e669863015c1a38d1f1fb92fe67dd80c51ec11cc60e586808e5710b4890469b9fc214747e4451fa09e146482441f781863e3202bc01f068e07dc02b8d4719e60934021872a80af0d1c0fb8057003e2fe466c80430d061b8c61581890a3e14748114057868e14146638043038e33cc00186830dc6015c1a3867b0d36000c3988519213a0f347a98c3100b1331e0fb801f1a8d07de1a381f7049233cc124801f068e331c74a4cf38086071c86c41f7803e0d1c0fb8bf90086) (ReplayFast.packedGroup 6 0x338205ac4e706420c6c271857d0db22cdc32840af8cd6009e012815f02ba05840ad8a3913e20c3401380df02ae2e5c27684cb09aa03c40578a3b00ca0f0a057c15f004a05740ad8a39004e0c3406f8b9702ae13b426a80f102c227c405a80af03ea28f2057c0af02be0574419815b1472069c51f811b001503c60ae815f148a29240b089f11a661c6c5238a3b0afa31c40e58d7881bf00940ae815f02b628e4057883301e2002a057c15d02be00340ea82771475009e0ae815f004a05844f88027147602ac13b402782ba057c012816113e202ac0ea4025804a043c21f8025061a057c0ac80df05360b8c08a8111035a086c08b8025061a037c1718159053604540d68223015e04e410d843f004e057c2998b41095615920d6c233087e0094171815f02c204441868159053604540d6867f0e9108ce21f802505c6044c0af8161140a0c340ac829b022a139418f831b0a661c4c12f8255095627f42d58227140e183431b87150575037e012830d01be1704088814b04651706342843f004e00940af81610b820cc416e8bfd0e92044c05e8ca508420f0a2e0c02501be1a1421f8027061a057c0ac8111022a045c2998b410956170409c82230acb09dc52f8a6714d6159453445c182be058413b89f6822f00a408b8215035b084c01b40df8d0a10fc013802502be05841308337065e0a8414e80df0e2e003c29984f3094a12ac05e85c081bf04440a5811301be022c0d64117822e002a0d6cb410785037e0af81610ffa27ec4fa89f713fa05b40d680de8e9327e44fb81a713f91a1601381d4887f19ac01242bd832a28ac3e3427798a633d40e38c6c846709ec3b28282804f00941868027053e03ac119825d82d609ea119c025021e2eaa013c00d004a057c0b0802701561fec087800a804f00941868159004e02d41198135022908ce012802702220184006815f021e00a4005917d022f20e40d3883c8053211c0054027801a0094186815f02b205843a4803713ee31dc4fc81a7022227f2012c15f0052056c0b089f3004a018452680ab001a20d48c18a0314a500960ad815f005220d41198baf149a314c012825d05ba0b8c5298a51034e293c013811712ba04ac063876284bb00a40ad815f04662ebc5268025106a460c014815b02be08cc5d78a4d18a605844f9815914a6069c527813905360a7452880279ac2292a012c15b02be05844f980251496003c578802705c629440b68ce8804f057c0ad816113e6009c52a853316820972119c16102b6057c01489f30662086c10a8a4d149e069c5298233001e009c2998af11682295412ec4a514ae0d2c52c423382b6057c0148835230504e61858d208053097451980290046097421f8139053e056c25281090276039c1738cc0827308cc21f8029006200bc011825d02b604e458a8b2306ce01ac5a085070a3a2aec5668ac9057a32dc65a853115a904e609c813b05ce09dc21083e0827312a409c868504ef056c5668acf17762b42119c43f0052097414f815902b60b8c5a0810904aa09dc119811517e2086c10a822315ae2b3c5638ad30acb15a4647443f805200c412e829f087e0b8c3498b41094a042458a815902b6095457882770466045410a8a12887f00a4018802f04ba10fc0ad8a1505ba283c5728ae915c6069c56c8b5915ce0df42b24a158052097414f813b1682129408480e715d9284e56d8add06962bba507c2dd18a6056c5078d61157d283e62981a71ac2056c5608abd158a2d641be8ac30acb0db463081c719cd00a612e829f02c2056c62e8a13144204e417382dd05d60b8c5088a17005204242b2800f087115960ad816110062572014c15b02c22854511880309ca0c7c50e85b30052045c50f860d18b2159431b4117822e002a014c15b02c228540148c531ac2283a62cc4e509c63162510c15b02c2056409d8b41225612ac50d8a21144615a46ac4c5d84ba05840ad8ce3195e28640158c5c995f04ec2528b41070a2c546574ce385ce0b7450881a7142d32be0ad8161027612946578a1c98bb0a7c08480e718b9097614f800d02c2056c12e880312ba042212ec29f1a26338c09a8159016a097408a830b02b6003414f810901ce174c4488d27834e2222671c15b110e338a689c29f02c2056c030880319c7174c0844c5d82c2056c401800a95db056c011803106c62bc45768c5d069622540054c5d9132002a576c89300152b6e57681a715b52bc662e81c719c52bbe57881a715bd2b7656e81a715dd314e0e481cb18a53306443800a9123224400540df81be3302647cd1303ca323a501c15f02b6280c0d38a4e940705840ad815f13e608545fe4749806e0a7433f45c18b821d245014cef89e604ea65accef196a091c69345f5a37a17d26b0c16d19e934ce213912e995f05840ad84a914362eee1a58d328e9334cc657842d1ac11ce617182548cff0b9c08a82190cfd1c06252843a8cff086c01b40df8cfe037a349c2e302750f460af815d02c2056c51c80231411012e0c4838b177a1c048aa8a7b17761ce4246912d02f60dbc025840b07a21d243d481e70d2545565de856d0e0119de0218676998b0a6c66245b78b6e06f2821c5a3047929d61e6904294e329d4538514f99921ab25d4c4191751453613c85eaa2971e5c326513da01a3ccc2169022a277031c091830d047d44d61639134a273))) (q (q (ReplayFast.packedGroup 6 0x8419d41698042463a0b3c02104b50456010811482cb0f541e2416380420df489483c8824309e489b40a382960fac07a829f02190086010816502d21b040b1816501460abc63481230906031c69182b91ad5028e05182bb068e1a0c37f8c6505761cc46ad40a382c6319409083cb004205a40b38d431ab6028c34c8c3504b2322404d87fd0f7233aa090c2831912319419c856509e20ccc19e831b08aa11c40eb8121057615443b1832b00fe1a14190432b8aa21d8c19580d902d205943a4433986d60484238831a865705a40b38a0113f227c218dcd7d06350c8650080510e290c6e0b1816506660cac4fd81268577059401081690d821c14141c16302d20cf41958a0a84b3154412c8cb084ff148c8a441219a8600840b4855102ce028c13f8c35024203f4658427f804205940b486c10c4504863598c89013604840b48167140a120c69186a1055e05940b381690ffa008436086b30e0a35ac2ae90ef13ee072c6ad4121804205940b486c10d66059c0518551044e1c6c61a8c8918ca32c404d80fd140a120c0908d6b057227f212cc0fd1869012640981771019008612c80c7009200842868339065609fc2928565050608ec291860302c605945178503066613dc68386450d2109fe273816302ca096406381250bbe34d41e5816902ce09fc506818104b2139c0b18165018e04941dd86cb0bbe350c6848c8903ca1a9213fc32b04b20cf4273816302ca031c09283bb0d9607d469a86a1055e177c1a284fb07660c6c15d855b16d5096602480210a1a096469a85510aca13c419c84fb06561c6c0028a0f1a86115419085210a6a09fc1d98c35071a1b62024c16b13e900862738d350796058c0b28049145e031c3508125055e177c1dd842b0f022ccc1c2837f1a860e340108c3d039230a2215c4e709f613dc1f0404984b2012438d83218642177c69a84e70796283c6a18d451aa90c8612c8d3509ce0f2c0b18165024a0f2450783e31a862ef46aa425989ce13ec27b855f077e0c841f040498e361594278842b08aa154419c816509ee0cac0b38d231a8632c421c804904fe1b0c6b3826b154a29e40658bb8809334d4002871718ca13dc21c8cb11a46139c61c83cb06720594199868d0aaa09646b1884b091210b40248aa08857139c0b18165141e04941dd837f070a139c0b18165024a177c2154a0f9a6a159c691442b885634d2506cc51007d28260f290eb151127e602989f693e305a40b28167140228ec02889f089cf35f4273476393f21d8a500c16502ce290c0b4816714ce013450049f982d2058c0b289f91526013450d49f982d2058c0b2805300a228223b1c16902c605945678a8f009e2842273c4e71a690a160e3828518551c560b281671476013c53344e78e2a139c3b18043068a27e486547638ec628340f581e71901283664981e51a311d8e273871502d2058c4fc8c4f0ec527e62ad855d1b091d8e02183452195139e1a2871509ce058c0b28763141a31e4623855d18be432c2ef89f8941b05a40b28333067a2832010c3210f021c5c2ef83450042284c1c68683141e3112509cd510d06283e2ae8d148ec71c540b4816506660cf43b18a0d83a601ca3b1c045068a31e42ae86830dfe1d8c0e0471589ce0abc350c16302ca031c0914555848e33aa273c33306560b0c19c833d0e2a139c6918b9118d2177c2aa81c31a6a159c6b58d430572157461845558d42350415c85548d4335ac15c8d5b079a072c59f45558aa231a42ef816302ce34e46a0855503961a8456580d714c5281e15782412085280e0f288d293f70b0c4fcc0c7024927d6004871a93e7026c4074781801a1c5a38dc16302ca1c6c09245518aca332a0a0c55102811d962d285e68a6b05a40b380390a6a00da010c04709f600440104745830e05ca395c17f224e0dc2352c34702f7434c0bd45658d4a058c0b285648d4b05a40b1833d0656282c19e832b0e5607bc06284f1067205a40b2833309ee059c3a28c6f0d4a114c3b280a3001a10e40e88d0919122e446588ceb03ca071c5988a5f01962a623b2c16902ca13dc3b286c10872342419e8339033a0cac0f78c35196233ac0c3878103ca32223c0c16502ce2c0452d80cb15291d966848c350e560cf419581ef02c6059c06280f304c20ce40b48333067a0cac6448b9103ca026c0bf880f00821bba3b1c1eb18e51d265068a2700a628c23a2c7810e5517062e091308e57030c38dc4830e291c5e61c8cfc8ae7091c2b9471582c60594199832b0e891a960b181670d491b660b181670db229dc52a80dd15011b6636c8bad01b22baa36cc0db01ae2bd2361c4451acd1a9613c80f28d0b03643df467f9512170685e8afc8acb030c09245338ab62c32273c16902ca2892272c1e517b512261a2872a887f08a40bf442b87962cca15dcd05185a0aec64043d183ca05ea190cc6909e2058c19984fb06560c821ccc55703790c8616180c708550aee1f2838d05750c6e27d84f107fa0d241d9816902c6352c6208c93071a2bcc15d8a290106286215dc16902c61b0a13bc5a7047508ce28d854c8437087c06041ad8946096a0acc4bf0cc6083c2be916482370a94084411788722d6c21d40f188d6006c29886a5014d02be2448b86804b02bc01240e786da0e6206fc30b03e1009e1b683ec804b056c0ae8025004e0f4442f800b01ce) (ReplayFast.packedGroup 6 0xd4e7df8ff104963c9a074c9770b06241a04fc6c301d2027c31e85150a1217141cd83df1e560d4c1ee8973090a1f540ea43dd87be18f428a85090b8a027c7f8863d0a2a14242e2809f07be0d4c0e58e6f0faa12121a9c09f0a2a18f428485c507be27041a98ff1039615bc1ee8e6e86a718f428a85090b8a027c1ef8ff111d612642c580e90c7a001c1cd85150a12171404f83df1e5621dc06488510fea3ec42ab81d50e722ad43ea832f1d9e3f2c086835301561c9224cc63d0a2a14242e2809f07be27044de849911d6127c2b481d507bb0f744c9449f813e145431e85090b8a0f7c7f844998ad63fc21efc39b07be11ec1ee84ac87bf0e6c24c83df01d2027c0b581d511d61b240e5824b1f7d1266074809f0b6621fc06781d50d9223ea1efc0e9013e05ac726824b1cc50e6e289849f09520f1a074c6c3013e18f428a80070a120e6c2e2893701d212a41b4848481d318f41cd89370a2a14242e2809f000e12641cd84ab0ac6181c31e8007001221a449b85150a1217144a1809f095a12141ef836703aa235c36480cb1082049404f863d02d619ac337892d050e0ab44a085ad08ce03a47d882691f851b2679381cb1c9919be04f863d021a00c4408804d1ccd158e31e89370a2a14242e28943013e158c49d82b5064a3f9431e86090db225122b1c09f000e142424c44ab8c7a001c1cd89370a2a14242e2809f0ec6126665184859f923f842168f228737126425287630c7a250c31e84a510d21284499809f000e19c446b80750ade014c735409f8a26332404f85630c7a072446b81d507360f74499439b8a12027c2b1863d0d86072446b81d5126e14542e28047128612ac2798485079615a449e821d22ea074c29482c505ce0b6c434892f057204c436487570e7a1f6403485ad12821d9c29f88b112620d2c23284090736061c398412f946a04ba2b1c4ab048e092431e85150a12259c25384a10b8a3d4a255c51309561ee433744ab813e18f425581c911ae0f740ea44ab813e18f42b184ab03aa072446b45638c7a24cc04f8515000e14240b589430ad215bc2b1893d11ae08740ea81d3065e0b9c16d886900de1d8c24c8ca30b8a24dc3f78f45109618c482947ef8c7a235c0ea87ef02d6032c420810d015600c4498834b20022ad477244ab800e12ac03a806f05d234324b9c8eb019e218a337c66f049a18f428a850902d6259c25085c5209d259e2898ef0909713ac289833d0d5b11e41e3466f82d63cfa04fc09f0a2a1294284863d095617140b58717013e12a428a84a50a12001c1b4863d0956171449b90671a623d3a04fc63d10961ab428a85090d8617144a1809f213a24dc00385090b5a250433783671e9e10b483347ad84321eb2425c16b0e2e1b0c31e85150a12144c66485c48ee71dcc123824d20ad1dce7ab82491e8117d614a87730b5e17d204fc513013e1ee624e84a7078d1ed61748739843a074a38bc717048e32f238bcf4304923d6204fc5131992027a338c00705b60754686806e856b00240b591068457001c0b580751d01027e31e816b04560ad404f893704923d0a04fc2b502d63d0c15a822b0c7a145428485c50e721214124894310d222c433282d70b5a060c0c2818712821c5c496867116d2176449c894508ba057431e8485025e027c3ab8841064619ac180888c8e2f06140c1815d05ae19941318716856b08ac31e85150a121714126894310d224dc2d680cb085a2504420853d196e2c24833422b8e7218f43da822b1162218406788be845718f40c181850f7208ac4a180cf138108ae0ae863d090a199416b863b0fb61ba40f1884b048e098c15a822a9097145428485c502d6416a3fec21103e11ee631e85150a1217140b58869048e416a3dac63d0a2a14242e28f588e7318f479b8739049a250c43487b50b5618f449b85ad01962504420853d196e2c2489e47b58c7a002425084990f7204a424c84a10c7a21a4004816b05b604943da911e8f73001c03a88d7038e39e23dac63d1266250c16b84850c0e0b5431a88d70fb207543ab804702611ce679b816b0e72091c80447398c7a12144a1886905ae18ec3ec87570262011c0e381d511ad1cc631e85150a1217140038369227918f628a85090a2605ac35686c321f216f415387390c7a1cc23c0c1e5030e22ba3b1c00902511cc600487310e72126c0948749801205ac3a4463da20618f23a4c2d9220d1ce635686c30e6211ec25647318a2a1b0c356850921f216f4153871b82d61ce238bc3230eae04ba38ac16b1d4a0ae4740470592e625c42d689668db313ac32e46c3893a129c36146cb806a0672361c513078d1ace026804f11c502be2598401015d1ab62898cc88d4305ac198833704a91a466fb8e2f04d23822012c529004a308c66d818d184d17ce14b852d0be51a1626381668c47049416e82c28bbf177c6ed8de9049636c22efc5df1c1a09346da45df8492091c6dd4565882a0ea41b24555899a0d9420a8550827307945a94021804204e22a8c02115f106b601081ac8a6b008489544fb8042453a27bc021221d13c601086ac89cf0084894448980423312215c0211b050d0e0108bee867f00846b9433d80422e7219dc02119fd0ce60108d028667008460e432b804230da190c021179d0c6e0108b48857700843da402d804200b2141c0210685096e010833e84b3)) (q (ReplayFast.packedGroup 6 0xc9c20e8167076e0e0c2ce81d310961344414880922fa200c334820d059a2034508c08316052836408816b03a220240b68aff0452205402f82c28d7f283c475833580c217e42fe816b05560a9c1508287065e0cd42dc86bf116622c445f8a0b019a36d235fc9970d7e282c508894f019a36e40c48db08d7f265c04f892d102224d45068937080e082c6ff8db308d209ac065810310d21afc09d868f18910cd628a8509066a171250ac41d07890cd604f8513066a10e2505ca1104d2282c6f54a119bb2091c6d9499782d6265a507c8eb00c217e42fe816b05560a9c1508a11129222dc4fc8df50d22283c0c48dda9423284400e8a1380322012508c16b1bea381c507ca0d1bc2282c12388b3031236e2506c92d11621a4413481891bd5282e12382691b791a460b58690940b06246f8838b1be528060c48db28d63377c3588ddc932f265c6ed49fd887217124fdc8bd116e0db446049f9802e007440c49f7857238024cbc16b132d27d6595838f072240ea4f8c16b1bb63ee41c78fbc933737ac1348dd8932f37bc0c48e08932322bc0b688d291d7027c28983b10842059c475897389960f224b3c26704d23c7a4a0c8b3003a2522475c06107621084193833710ef041405f44f7899213da425c09f067e059a3fac4c507911d1e4278845001205ac287838301ee214c1db884906da3f5c7af826b1f711c3e45980db11811aee473836d11d91aa6354895101ae226a354c0d901b6223a219cf811f0e0e446e4440190de21e41b6887487a7033406488768763144c1e2433f89a204160f8809680c317e42fe85ab013e002400382ab054e0a841568287065e0cdc00a8037007a10940b384af00c216e4082833f07620d241aa87ef01ee10cc35483d3139a216c46680db08c63dbc08181770d722494884917d011201e445282f902910f4e003803d006e0cbc19b82d10e1e1aec426884f0926100439087f50c760f4c3a387d68feb15a42b7859d03a629a2390c09f008e074409d883900a620ca387c09f065e0cdc4d4899509261004387863b0fae1d1c1e9804703a204ec476805310f11c3e19783370ad215bc2ce81d3169d1aee0af8015050e0cbc19b80db08c63dbc08186bd0d76124c24584971176265c438817717d2242c055917c8d7719943b4859d0d762644202899a8d77100420589ac8d5321144a5895912a225340af84930802199416884630e4246ec31d85690ade16740e98b3a8867144c5324369811a45f219fc09f0d8e10e2082c09f000e00f401b842502ce00542878287125a21044588943020a0ec4128890302ee0cfc1c1893909a609cc4a2433f9206250c28a8513099a131426789350c4e24ec4a285830c1240d2128c33703270c9c0f841058cca21040af892d095e00540048355074224cc3f7849301ee24e406d846302061af47b7876902ee10042058903126a1c8c49e4061855a001c15580370bf217f428a8509054e0a84143832f066e0c9c2e2833f06d202ac8be8193020a0182127c83702ee20f2082c007025a445a030c007007a00dc2d5800902d604144968903108222c4434817700c2235c0d3892f0586044430e80f3111a16744a280d7127a15fc7b94105800e00dc00a8251116620dc457886102be11a406682f700c2041445586bb23520b340fe870f0646093c6538269197d09461288845106620f40bb8061107205b47d4425182d6057c23480cd020a1aec8d4870f04a20b34354871102ee3cbc1228f2084a309440b686a903fe10cc388c8d900c221aa354c8d300c2219a219c17705ee2ec20c9c047000e00dc00a894f126e22fc42889931226057c0ff817705ee10cc43b806111d605b41668cdf032510ce16780c9092a04cc653915319090da62fe82ad000e0aac01e8037084a142415082a70bf20cfc1b483b10a260cdc5c186a8867f0024003809f007a00dc2128167002a16ac143832f066e0cfc35481d116821c441a483a10fea1fbc07b84331376253c49b88eb10a221dc06d80c902da3c5a219c00901ee212c219886b10c621a443c816d0c7a036c78b484b908220e431e816d1e451c46289850f16960ec219fc09f000e00f401b842502ce16ac143804700ca018c055917d067e0024003803d002a0d241d087f50fde03dc3888913129e24dc42889bb10ee05dc064884a8e23002407b871110ce21ac4348879106605dc31e884b81b63c62388c4910866210441c863d02da1c423fac8bf106e10cc43047ef89a203cc22c47e782d642523eac1450fce193a3dcc669041a1bc22f8c4bd0986273a2d8c5b1052a17c23b3c16b04a91d8e1818ba28c4700240b583050c45194e3f386528e730a7c187827c8e6325441b689488e4b00240b580f5174a03e236ccf6b000e070c0e380711cbd1a960c386a48d93071c5f046c3802a006400b8931116215140d0466f8342027c003802f0552067c0b38219082a01c2335c015030e0684458463d819e03344194563800e144c1eb83c5095b106c03744ab8a2a14240b580e3054a3aaa24fc50f07ea0dfa19fc41d067e0ec224cc5090a1e107420f8546876b0ed41ef849f1bba377c1c58498893f0f7c0c68fa5072212664c3852d13050f7e46288c90a5622da1eec0070072216442488370a62378c00d87fa873708640ce433f813e10740b385130a1e0fd419f831b0705027e2898cc9013d) (q (ReplayFast.packedGroup 6 0xaac419803d084a059c15085150a26143c3fa85ea906702bc15382ab11622096030871982d6177a384c2491c6d1afe15580af054e22c4030800702d60ab42fec0370bbd0bbe4028007006e22f441b88b3001203cc442809301ae01fc6cf42719b8237141248dd2815f0aac156883702be0a9c45882a111660184143832f066e0c9c2fe84e1117a1afc2e485fb0e12109420e8423100a22ec462820f0cd21c642eb88c10e1e118c05788b504520bbc1638270815f05ac16186250c0e02bc4614719918a201445e816b119e15f40f888af012a020466a8ecc8e1320dc27088bd09da057c45985150012001c284816b0a1e0dfc45b846d003220142138421118a22ec1b2866913ea08a445a82c30c0e02bc4618625023e17ac07984548d7f0aac15688370bfa138403085090a1e17fc35f854b116e109c50946bf8a2628522fec2a7055622c41568837054222cc030800902d617f435f80f70e1e01b47b786fb84d23dea35fc0610bfa17fc15582ad05420a9c45881db117a027c0b38837116600240b58337064e134426780f3110a233c06b86bf116e14fc462857d1f363df41348f728d7f0054284850f070a00642a58805020a1bea2fec2ad05420aac03082a71162076c04f8167002a20dc19b83270bf617f422584d1076e22dc00c8877100917f604f81670a2a144c28785eb0bf313241e441db813e059c28a850f02d2431441b88b3013e00240b5816702d2135426688cf01e61aa4460818f8ba201b67bf8f6b04923e7a030c09f00120aac15082ad0bf201b40c781db116620dc03084e102ce135426680f30d5223042e88f9289c3106c20b83fb900a0cd600c88b680c30aac15681db031e01b403085f9013e0a841fd816708360cd21fdc8371166002426a84cd01e61aa446085d11ba90cd60ed82ab00da01841978337083210540e9820b91762314402800700e222ac028856d1b35076e0c7806d00c217e42fe82ab054e0a841568287065e0cdc27083fb07fe106c20b8419066a27e441989f9132e204c4a48955041611b42978de302da091c46c81db2399138e13582671bfd0fee04f800902ce135426680f307f6211441a885301ba138a1fdc09f02ce133426a86a909c61a4400b894110260edc1fd80be8d231afc6e644e389c61a4435fcdc10312370a271c16b08d2138c7ad866b83223dc2271c1870e11138604f8009125a2104270816709aa13340798a71127217447bb8f6b0cd63752270c41b082e10644fc893109c224f20c7c06d00c217e42fe82ab05420ab4193818f09c6027c004816702d21354266885d12b603cc35486bf076e3dbc4c6801d132e09a46ea46bf89aa229c19b832707f607c405f8929105e05dc03e80171b45138e19382a1055617f42fc806100da063c276841b082e106419a89f90cbe26344f1895b09c314bc348433580da105420d82ad0d7e21320c7c719119d01b62fc809f0a2a142428782ab054e0c9c03684af02ce063c45e84bf097212cc46788c11186196c30d85c508a62c5c21c418f813e01b4257816709c6138426d85f90b56143c15382a1050e0c9c0c7892d126a12fc25c84b3128a24e449d865b16ae186c303892f12860bbc165863708a61f6c1bf86e9084a082c408418f864e0a1c15682a1054e0aac2d585fd0bf20184036818f013e12bc0b38825066a20cc4a643358bfa018415082ab0bf201b404f84af02ce0c9c14382ad054e16ac0c788251096109419a484b80da12e415082ab0bfa17e404f84af02ce0c9c14382ad054e16ac030818f104a143c1bf883308a62542412c16b003a005c2348747097e12cc4128425128226344c0822916ae257a412c813105e20941148b5710291d1e4bd8425103d1c260c682691fd511a657f81870322401a0c7c4e309c2136c2578009000e05ac4228841106e213c25f84b310ba215432d8b570c36181c014885b04520bbc16389970c6e2bfc3ed818f0dd101b6156832f066e11a403687088e43006c424406d855a11a447587fb0d7e21341558837054e2104150884500c217e42fe85150a12143c0b6806d0b8a32a41bf88490036266c4f8406d85560ab42348837054e21040b681c311d61fec35f884d0542211403085f90bfa001c1978337064e16e4428872100da1d1c419ca0b132d1d1e0b6884f108a0024003816b00362bfc4248229083a00a43a38111109620d403f8ec68f073c840c68f248e43027c09d88330c7a013472646bf855a0aac41b82a71082027c003832f066e0f2c35f85b910a21c840e9883900e205b409d863d1c991afe3fd832f066e216c35f870983a620e235fc3cb000e070c0b680510ade01c4735446991d601842fc85fd02d60aac15382a1050e0cbc19b8a0f0d7e22cc45888bd100a101c50681d111560b3410387091176014423485b9119a15bc73c8e8104d23a8a234c8b1013e22fc09d8469019a12344308c4b0f051c2604f850f083a059c1dc83b706aa0e0c45f831b09a2133c23488c3110a233c2438708941b0aac35f88bd11d60a9c45882a11166283c03085fd013e143c1978337064e283445d841d02ce0edc1c1859d03a6212c26888c5115645f4442866904120b3450888ae941b001c19783370796286235fc6bf141e23ac03085fd000e0a9c150832f066e0c9c00b88131022283450b8a1983a601c250bc81f1026027c287832f066e) (ReplayFast.packedGroup 6 0x106c10d401d85560a9c15082ad0a1e145403080af003a065426a84d3099a1fcc2f585ff00da063c42289410a7e07420c7c5150a1e17ac0c786a9106a0374429418f82d609cc1678017108221740c78852859f05ac4178823031e2042139c3691ede061c0bb8f6b125209c62e8891683a321144ad89550d52005c4098369120a15fc7b781871ecd01b60ca80610542007426985150a1e13342f585ff055a1fcc26a80af000e0aac15381d1006e00f41d683690a7e01b4422895b120a255435481db8afe3e3a036c5150a1e17ac0b5827302ee01b44818929122e1aa40c741d182d607440cb81db14e2370a0e8c16b108a24b43548270832b007404f82ab05420ab40ca884504a225040e84251882e059a0e8c2a70542065449682ad00c2001c0b582ab0d7d065600e80af00c2027c284850f05560a9c15681670836105c20c87090a9604cc38c893d032a14bc49841959bee09440bb8902826727e439087fa820b09ac79e404989c6265a00ec01d009211a40578061013e0aac15382a1055a0cdc2ff816722ea1fcc1978337064e0b3c0f88105108224d449e89030b0205dc7b980d701b622342688938820b07c40b58133020a07440bb81eb1da60924770410582d604147d18ec10ab608a402281eb03821fb43448cec820b144c0bb8105123a15f42fc8928826704cc7d78fc104ce3d9a099c133031242ac1249054826704cc818401d809211a4030816b054e0a8419b8327125a253400e824f12aa07c4482858120623ebc099c2492015007615682a1108a25341538049003a11a40578061013e001c1558287065e0cdc1938195006e17fc0b3824f12aa07c4482813303120b3c2c090dc859f0cdc19381f10a2a143c19f809709ae17aa127c33722e9065615082a7125a00744124049803a11a4030809f000e05ac15582a705420ab42fd81670fe60654024853f007a065c2ef892c832f05ac1278b5f1ba9012602482ad05420a9c1558061015e00740ca8529050e0cbc19b8327013e07c40368105026605dc48e820d080a0b3c0cb86f30f46164c32381d321d90b3e0bb890303a3074c4c84133925a2554482820d14e61ea43d587571456065c0b688d903a20194023871112960b3c064849502650656294801d015e0184003816b05560a9c15082ad050e0cdc19383a7125a25340ed803d0a7e255410681950de61e8c53981f112090e9e0248469013e059c2fd801d015e0184004800705560a841568337064e1c3c01e83ad074e1fbc21b4829921e26b42bf89b6886f07c404f8167086e1324139c09f04e510de28983c884e710dc89e88511386244c13989ba8fe7002407984d101ed1c3e004816b017e37bc2718dc302aa03ca024c469013e059c2fd801d015e0184003816b05560a9c15082ad006e01246f781db125a1c3c271917d18f6370a024c469013e059c289804912e6024a127c16b09c609bc7074049815e0a848be8049054202bc8be8105055a0aac0038037003a01840b582a7049e24b448280811b5e36841248da4849f05ac2ef870e820b25340bb890e80db093c422401d88d202bc030809f0a1e0aac15082ad002a059c082801d108a213c3fd801b10921b0c29f88570fe645f4127806c8fe70cdc19381f1012901b68be88550b02020476f401d88d2027c0b38105003a005405780610012143c15082ad002e27e4409881f0d8617ec29f882900da133c268833f105e03cc401917d0afa035c42a81771ee501b600b8813001205ac07b882301b601b42e8882f09ae024c7b7917d02ee2152361c5ff076e112c1c14105866e11a400a80bf064e04142898972803b005423480af00c2027c28782a705420ab419b88410d8600744088931017e059c3f9885b0a7e24f242dc935108224b40048337064e0cfc07b893901b607c448181770b023dca426c79f02910cfe19b8327067d1fce2ff8787076d11a605782a7055a1fcc23488410d860074408842512611fce28987f3106710841e247f3855a0a9c1558709104a0a8449680af066e0c9c0f8870f902224d4481809502ee02046d14709800e00dc212803c88d30ab415082ab015e1c3c030816b066e0c9c0f88709106611a4114884b0fe6213442d883d1092160400d8857084e1fea42dc01d13f22424213858113052136427801d12f51fce425855b02d611a42128423012a21540f5884d1d823b843f990fa90ab20f400b880c909b156c0f585811d823b843fb90fa909740a40c88fae90670aac2898a150a12144c287854b0feb107c1e2470f908a250400b842510251c261278177003a005c4848425101917f60f3890483b7076c6f74321829603ca0edcdfd04923762057c061013e001c0b582ab054e0ab419b8327116202bc2fe81db117a1c3c276832103e2197c45788cf0b06379c3848e0a8e1f0aac0ed85fd00c217fc05782ad106e0a9c45882a11166027c004851302d6059c3fa853f106603dc460870f00da17442fc88ce9067231445e8837116600240b584cf09a2233c07988850afa035c7be8f7304d201b23fac00702d61afe01e85de83b717f415382ab11620184284850f05420ab40ed84170832152c2ff45fd815e0a9c15588b1055a0184003816b05421afc0ed841b0bf91afe155809f0012001c0b582ad065e0c9c35f8833007a10940b387f50caa132426b919e8feb027c35f82ad000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5429485450a8220a412189bb0fc21f8c3f2873d1a921b5c0a4890f12f626b42078c7e8293052448b890908be100c0734149829229cc4b642438be2273c4db8929131a278c0418a00816b17c40ad816b04ae02d43fc8977136e2514467892903fe020c1219135221212c2121cc7d190632540b681b1169902d60ad816b0cc626ec3f287dd0dae02d41fd80830b0605247668edf1dde24bc45a82450306090c37843fb920622bc26f820d040a24743da88d28293020c25840b592c624d445e890f03fe44d2012c2d50c3e05ac287917104ae007428a85eb0b92181c12e80d5089200940ad85f1016a136c331830113761f943ee86d7029201e40f98a2109860bac08a81fb09be0fec4b191351179137e4839135115d136e4bb89451102233c17982c705d60a4426d87b50a6a120226dc9b702b6278c3dc9109029201e404181f3125102d601282d50a1e45c400e8607016a25dc44082eb022a0864109848191fe088e0d38928816b143c28a85eb003a097406a85c90fa900960b5850f22e20b5412b801d0a2a17ac2e48009000e181c448889b114e217c44b888d05ea12ec175864f022a1f7401288850432084c6938886804b07ec33182f5226a058401280b51006088c44f444985aa187c004812d02450b562879171003a14542f585c9013e144c30386290c4e0c0c12e80d505aa21542408119132e136c26f89ed1316273445289b308be0db422489ba89bf217c43c84db080221bc4dd845f0891136e26d84de93db120404f85130a2a189c16a88550b92181c24b899713da137e26f84bb097e28d44bf49ed8a1e45c428985150c52189c2f58303003a097416a809f10aa265c24b815d0902198c06a85c90c0e1f543acc89b112e1c7c44944818a1e144c28a862722e217ac00e86290606097416a80d50b92273c45389ed097a056c240471f88be0db4201871e8903199404f8855136e120408c828302ce22044c683ff092e117c1b6871f8eb21c7a16ac50f0a2a17ac8b8801d0a2618a4181825d01aa189c2e486071452046451c8a2b0faa23fc44082d513d928e644a89a30fab17c418087d48e2f15b42b789de86a705ac38b8352905320a45e585830b02278a51ac9a9112e26dc22f8c0a9463203403f890e945f05ac67d4a2b910e229416a885e945304643384a278cd2199c4ed46b1940a1ac2260c4c10dc1285e2c080811d6128061b683ec90f70c0c13e487582661a423c1ca01142e1e0a433c87b080221bc43388750b0214bc8444a2580fa3c22511c13d08821aa406e88449443220443383fb10e9164e24d84c502cd0826104840f0b25209e2a98b44817b246c41384210179186671f81cb1d95185e30c861680ef16341c286f5118e2faa02bc3450716015c03b85008b8309842e040df8426037a50fc47f150528765e490bd0f51147e022851e943707ac2998b710ce5285e0c381911e6911263f0875b0891284e06180f6926f0db403f8efa88670db42194495892a24dc2478491155924de24a8aab092e2f9a24ac48d0926125455844f782c21dc212bc2e504ad130e4a28935111a240c1fdc2fd0985032e27b816681930324065893685df03ec1fd82ee942308840cf4a0f910e2f044044a019b7228046d84a0d9b2236640c48d928bd3198c2f442ad855a180a155c2ab033d282e1c58dc693f327d44258dfa93eb061c0c48e2a93e3198c17a8c09226916ee30f8b7284af0a9c2dd825693770c04327499b85c642da4cbc47d05052606276845492cf0f540b34941871622da49ec5f70a0a142c62a911b0a9924ee0f68a6091d7179c2f183090699233620d83c48e271c4c24445c38a0a14442e148c3882e1094049444f8b3e17dc2f3844f02cd22fe1378ab690ef0fc41e2485d8a7a179a19cc513013e0ce23d7c41b0f5d17061208c18847b08ec11e82af04c2170242dca8516fa0faa036c383162e01b2191c205059a0c8a244c2d909112156263884d882a059a2a8c4cd0aa1209628d800f0efe2c2434581d9094213342b28166894717dc2cf8d89094616fa3f9c5211b0d1fbe095812505ba2d023d7c08d19a51eae12481c70f5d1ea60f38bd48f47087c05c479f84d22d823abc09b09f901860488061012d1c861d780388d7304941838128813b44cc8d78a7b013a0d3a2dacbe50b6900b6063823d152200b2234c4bb08d1039607282f3097a036435c910902891c66110829d02291ab62af86ac8e23104421b470f8062042a013c403004d0af629682bd0be5130e26180830b063632379c2a903391b86539808305fa213235fc405171d0fb6202858114e6451c1f641f5864a0cc40fa463b8d160e845ba40bd842a02f231ac39f16262bec26683ef0666059c1ec8360820b259c0828f188bf30b4c3cf8bc48bbf09a458345b182ba125c5ca86348a8708842a1453f8a7e180a2c7c5b90c09127624e861b0cb6315432045438a861672258c2f3028d11a62e5864e88cf16e4300443780fa0804053440b81ae0a3408143a788ce16c21b1c15b080e01fc1b14369896230fa1b1c4c102850a2e25e828a86970ab40854307860e055a19fc02b02150cb654f895c859f10740b342a185ba1b82139c40b0b1d009e25c80268437086c7e981cb1cc9086e0e481c71d1907461e5856f06960d8c7424195891618ea0c7c415065902be8798ed880db44642738a8280c3) (ReplayFast.packedGroup 6 0x1f6c0f386e9122e07ec0f8407b827e0512012c11503ea245a010c16b0042041403d80cd004a0a041038950804b009406689cf060217c401085150012144c30380d50e4a03e407a8917053e090c3148969034e051447686d70f6a1f944e4857f0ca1033603d8105004a17c4010816b01d20a04201836903fa08242e8822303be16ac080861f0b72254c4a7845d090e0a443a98431019a32cc42242918c0e1d74239410182d60a0420183690412174411181df0b56007428a85130c0e189c4ac81090232288c422886b00d2158408042238ba2100c1b4801d02d6440c496420982d60a044ad820784d209ac7b741fd820a00840b580e90502100c1b4807b0a2a144c314825703fa256c4bb8229128907f6082802102d603a4140840306d2144c28a862904ae00942e881df0b7232cc0b58281129e24b45118845019a3c6a0efc01d0c0103a608280250be2008428a80090a2605ac30380d50e4a03e407a829f048609f431482ed064a0ca40e981df055a088c0748257040e24ba074c22302b60904103890711b607f416680e9181a17a43f282910dae22d45e0819d005e2052074c90701d215fc4b18b2f12d9081e331852902b6051436a91090dae1a3c6a487e50ca20b541fd88d3033a1b2c0178541002a2424406891d0412081c20881cb01510b560d385830afe239c59788f2844712044bb41df8646077c2e5822312ed077e4b881a7124101ee010802502b617c408282ff00f60b54392800901ea03e4130829f048605ac13e83250652077c0e9832302d6412c0b581c91f750c8e47f85cb11ed077e28985150c520d1c0b5860704ae412c0e98fbb200a07242ab88ff11b6234c46b81e703be27c455b42d5888a0b5203dc2ff020a0094010809f0a1e01ec191838107060fd412844038b96173c4ad436993d217444ab432382d60a047bc83231446256c2e58cb312ad01ee01085150012144c0b5872501f203d414f824304fa18b4192832900f63ee41b4904503a60724469436982d6400c0f39046864705ac7bc826f20050bfe0128105004200240b582ff0e4a03e407a8917053e090c13e8969064a0ca40d381d311d90bfe4e7816b050225442e689cb003a0b4c06b82d582d63dea169c10910a504160b5810500424142082c02500420024201810502920abc2f8816b0c0e0a044ad89bb0fca1b5c1698d6f2049052616a80f8820b0094010800904c203e408289cf01ba3e4a082c6070faa035c06e826710a63ecc08d81051271009601088a7004a0522082c247020905260b58281029101ee04f850f182e1a141c14025804a2264453889b0976008428a80090a26181c06a872501f203d4444829f05fe090c31484671146172c230846918761f82012c8a700421454004851302d601ec012862d02920a0416acaaf0485052644d800902d603e444785d120a240941338f9280f7229c44d80210a2a00242898629114a01ec00e824301f2223c2e881490b5616cc517888c829310a428a850902d6052488185c4848705ac43d407b914a10a444d8515001214240b585bd114616b42e5807b02921d8c07c414982d6417c81b82811f3e099c447407b801205ac07a883505021aa47cf40258012226c4538021000e05ac303861f11220bd401288a30b9611a43f0916d074e223403d80f5106a0a043548f9280f710a42554025914e0024003861f1122226c010816b003a01ec2e88025111d01ee0b58257111a0024003861f1122008403d888f0452414203dc009000e187c448816b003a0084012c28104fa1c9419283291112074c0d388868043145400480070a1e181c2e485eb22e2007416a80250042226c45384bb0cc601ec44c845d0292187c44882f50c9e1f94263809f10aa059c44a83ff0836123427b88028293117445384bb0a2a144c303862d113a0c0c243825d08ea035461d876080f70b542879171013e090a010c5c90a1e14542f59171003a0b54012807b06160974010814901aa027c30387d506450086185825d01aa027c28a85130c0e0ffc0b384c70c5a0b7c01085350faa278c209882e8293143c28a85eb22e2007403d830b04ba03540ad82d50b92144c30381490c5a0b7c29a87d5139e275c4f1845d090e19a41b4414980f6009404f84c702ce02961f881f280f717c4012816b0a1e45c416a8257003a14542f585c9013e001c2898607014a0c9416282eb05be097431680d5098e094442a81170faa25dc4a2888113860bcc24880cf00f502962f882d50a1e45c400e85150bd6172400486070292100c30f830304ba045409280d503f61f544eb8929119e0bf438c821f028a278c41786d10daa01f4209875f0d1e029423b8047090e1f7c4e144038a2a144c60241498a1e00948b885150bd600740b5814901aa09ec1818403081f10546be4403813e144c28a86850c590c8e4e182438b7210ea0a4c50f22e20b5401281491afa17c40ad802502d6143c8b882d504ae17240048607077604943ea89451252278c14882fd0cd2051436b832300d623fa0a4c09f0832165c2fb8646804b144c01283c8816b061c76f40258a1e05ac8b882d504ae14542f585c90012001c303861f004a0bb4194830b012e02d4448889b114e225c44688890976193c2c187e31a92052444281ff13e232440f28d16829300740cf85290a8229cc44f40b5803a17c405a819d033e)) (q (ReplayFast.packedGroup 6 0x12406e8905125a074c46c816d1f6607947684049911e222402481771f6606448164103814a032c27681030041046e45980dd1109039605280cb09da0084072810384f60c4c13e40e583e6074405282090a1e032c60b802502d603941408f7f1ed63e247bb8ebf0516011448289071112248417c828f045212f423086a512060514369811b0d7a040c41e40e583a2029406580250042145428786570bce097414e828705360a7c05987090066221441b88b5116222bc3f481470366069c07282471eb62ad475a428b9eee079475f428988420d9213ec51502d6143c32f81f118d6179a13dc0910836025a0e8c0cb0a2600840b2c6251639029606580a50a262c720aec01b1419050e230845f130d04064338860814b008400480f902d60c3c07a829f04fa176406a820901960ffc01285130c0e186c3128165052a050c080812d078a02942b18419082e106c0ea8a2702ba22944cf828b11f505760968495000e057425e8899112a224c4018887009e07420aec15d09d216c418c90ed141e15bc8904143852a13b41ff8283082a107c21081df0522289c13d82cd02b60ac40a189bf051226c2166c8991006123c0b087588287056c1588143137a0a244d642b192fa24244bd8819091e0bf41b1414382b614ac0a18913121e0a26247871e8287056c17e86e1134e207c247807d028509ee45289e7131626cc4ef89250a561b82080c295001203e407a829f07fe040445289c110fe279c4cf815b097a123438d86670ed2250c8b683a682030a5400480f901ea0a7c13d8101097a0a44451885f112a106420b871b113e224c44685690a5617d2080c00901f203d414f80d507fe0024080827b0512056c18f88a3113222342ee85ad0f790a56230845d137d0a4625e84b9112d0a26332827b09d21da43b8831922da1f6414488a30bba2232144c145062e0bcc382863684f7123c249899282cb027c00385130872315c0b24209804200240b585c9041203e439c80f4841317240b582810a1e032c60b80250042088c104827b044605ac1408f85051225241b6894d16a2106c482809103ca3aea144c88f1186109420b82891d7509ee3f8850f0196305c012816b04f50a26409807f129909ee222877d208109161c688b684473dbc812844520250826134826f1ef5081e0f38f9a840b1bec7c941e983ce3af2065c021013e144c06541df83e207cc10a809281e3001c30a40338d2203c401940e994461aa441a407b80f627e4074869101e3061c33540e99846289c0b580df03fe079c0f480e901b2228c446889f0a5a401c1228c0e81d3289c0b5884110b2215c29685f3200e1f1c12286e881bf222406c883c80f700cc06f80d91146222403d889e81bf216442b883d00f714b47f381e71f5500ce3488f5b031a3d8a012c021013e00240b5807b01f203d4187829f04fa19540b38021001201ec07c80f5053e009444d830f02d609f42e485d91396037c48b82fd07fe199c0ad8033022a067416288c1052e03a434386e90d1e1f1c05981df139203c46458205118625fa0efd1390b3a208c4bf801b086d02ce284850f0a9a108c27a4033922e00cc0ef88c1016608142ca84f4840b07840f281eb109507860f0818d03223b02059c0b3012107f60f281eb2051078676481871db5077e19889171136001c38c821f043206844e48823012223b424c807d132a01c42b680511c8d00ce19889170a1e305c130889b0a12077c0c08719043e068441180910a8e01f41c28da30066369a0efc9170a1e305c44d80070a12230407885950dea106420f897f1352025c1b286b1010636aa078c8c11396142428789c90a9214b471581e71bed037e1ff826103ba07cc06f81f1042a085c03c88c3012623040fd8823139225fc1f1829701e211ac00d87c50579051e0a3816b03bd0096010800900f603e40b5830f020a245c012813f028e077e8748ed2828f05ac0f281eb2015009644d8021001201ec07c830f02d603d414f827d020a245c17e85d91396181c0a389690c3a189438989cd138e24e424582d10b5e12dc14a8024828f00541ff89cb0cce226c0ad816b055e0bcc15881a711da0b8449c8295028e04540fd80b70d0e208c3478436828f00241738122820b04140f8413f81620242082c0b7000e07cc10988c3007503362898bd880f701ec24180cc82031c6c09140e983fe07c448b40cd801204aa03dc0210c3a273403d810101d21aa44298105003a0a94066410580f6008430e89cd020203a435482d28203226c01083090c4a271c25b861d139a122c30381011396007412e895105f2041449c82d105120092082c2d90ecd040603d889b00420c2431289c7096e18744e6848b0c0e04044a886a905f20a3c4298105004a0b14168876712710096332815b0c6e1f443ed91090dd2051c0fd807903c20092082c66502b60a94154893911820b4431b87d10fb64424374814703fe081403c8917190e23b2080c61d139a1994184815b02d60a04635827b053a172424481f1050e0a7c4608939122e214c16882fd03fe461c5df40e982d60a0463585d9091203364e585af127101ee44d80210c4a271c30e89cd019a254417c84b70916181c03d40cd8c4a271c30e89cd09160c240ad85150a1205ac303828118d609ec2ec848903e20a1c4e589390b7e245c2d782d105fa3dd433286371f32) (ReplayFast.packedGroup 6 0x242a082c16b1d4639e474082690bf90336066816511c5040e28a85130226044431640b1882e001c20d803b041620da025c02f004202c4289860700962854010802f0a1e14542f080b1020a032c0ff81030c0e012c4148083062207c419b81f3000e00ec1f5810a811f071c50e404b8a1e14542f08105019607fc0818c1707c6105420b804b011e07ca025c5090a1e151c0038365019614542f0804b205a404480d838b131a260c2bf89088097001c28483650196143c28a85e104c6012c7e68fd70716079c48442638a12143c2a380cb0a2a17840b5905903ce24a448b8921123a241448484bb051e098c3dd8c8a809714242878547000e0d940c483df0552067c10c807104fa086c025907703963a1a13ec8ff11e615fc46941038a1e305c00385091ff2423c819827d02060f8c20a841706ca151c83c90ad0716012c0c485e484fb40cc7fc831103e61ff4041807909ea42b40c48805118a0f7c455841d027e22ea081c095020504160b5830d1745040e2878c170a263c4c847903303ca245c487836d0209032e1408369139502c62878515005e178460b8021000e142406584250842106c2a3836501621c2413e88290206233c46488c107be172c856427d86222c82081c9f9076a3f9a058c4ed001209f410f81a101ee067c0588ae08197143c28a802f0bc213b40108009000e040c13e80f7051600e41d780830196055c1938329033d0a2e27680830196055c193832903390a0620189cf0b9a254213ec30d0fcd020e18880828207144c0818709005e09f41408287850e276c2978986850f14b42988982850300bc384827d026613d470e427d89ea143c28a85e1119e232440288c1106e0f7c45b85cb003238ba13dcde713ea37ea065c0070a12143c04a84170a8e032a105c41509c2082a139c1f30f06201446288af142e22f211ac09f0275080e1ea820284131aec46f4203800e14241b2841707610596066816510c507fe2898421119907460e48e66819b033402681d0819b1ffc0288870805f144c01780cc83d3204c114881483a3059440d415d8302001c01d850f0a12152c0e880a50e7e057440d40a58e2e02920e8ce791cd6061c6cd41658d66014c40440cd8a26059428a80cc834f069c4048019107106ce43184010435012646088ab117a012445b41a5842e07c20bcc095172d056e20f83b0827f01442b683ce825f001c15480cb80720682052c8f30ad223ea034c8231012207c40c804986da086a017c61b1639009e01d810c804b01a424b812e804305ac2878021004a032c60b8209014a012400e80270502180c01780dd996603a2019c90501ba2222017cf89005e09ec75f828b111200cc20c8427146100ce7bb8f6b0a12143c01983e3082a105c20d8b390db2152c36e87ca8067243c1f28f9a805f13b4189865e804f012400e80a50a1e032c60b80250042195c2ec802701ca00cc207802e8107084c0f8402f83be09ec0418897121e26b43348203005e207c03e80e783d23ada017c94d121e0bdc0ad8099043e1d1c0ce811508be005401782c5109e102c14681788107077c13d83ff027e029c212821f033a067c08a8015005e14a416281a501062414484883d08be039c11a840a834b223c444889f106a0bdc101858102be0a348a840a7814e22240408802827f144c75c8eb71d7a0db40f38105942a2422053c08300fe2032019c0a50092032c012850f182e00842ec802701ca00cc65987088067001c284850f0696029c21284210836152c1b28033116e10cc45e40a78a26040c00385090a1e152c43a8837100a22dc0538019082a37346e483651415039628984190fe9029e177883680f7109c00e800700f606945084027804201242ec8657003a029428780cb182e0094074834b002a041409f80e5006a00bc01385411421009e01388891126200c44f80a7112e16041b680811df1029e10083ff0012001c2898607082a225458e861b0c4a229444884930ad20b2c31c87d70d1e352405381eb04e5009e1ff851302b612f406e890512aa2524409866908be01f438886a30d1e1d2c3b58027129a10544a58b1d0926186c4ac40278b02009a072c13f002a0ffc003811b00f6039406e890512aa050c01d89490836117c297894d01ce2cf453941438a26040a072c513111e22240bb80e50207105c50a40e5913e142428788930a9614bc0fe8eda80f7001c21384230075012605282090a1e032c60b80250042145407281030092195c2f381f304ba0a74143829b053e02cc06f870902860364231888500f610642138423112e04cc401889306da02046d341438e1202cc0038509106e2164230807b0832107c2138423109e0d9409983dd10920db45028e168093040c07280a50412143c0658c17004a00840b5828101d20124154810b002a00d4017814301ba252440981b3083224dc4a641b39292255c284850f0a8e25540cf852b042640b478581e51209050e0a1850902d6143c44788a311260a3c0d98547113e14ac0e8902c83670ffc20c8a11112e14a41b686e2809305ac14080b30236012400a81b3111e228c147846103e622240bb81ff057a40b444f85310846224a0e8c26720b106ce05980dd12ae11840d981f3120906ce14b801509da001c0ff865f06522dfc4aa852d057a0794785404982d60a0408d80b302160cdc19782a522fa))) (q (q (ReplayFast.packedGroup 6 0x5ca227c5fb04bd103e290840e8583001416087a71afa120c4cd8128889344c45458afc886f0d145e1443384c2448a201c4210b250ede457800a86f701945c0432b854a0432132c29d080505ee02281e502f508b602190de83ef072c1ee41559bc23b1c2c68e670176026c4158754823b37847d4818d0a5206847ef84ed0aa616342cb81f7023a08b40aa8fe283ef37847d4818d0a5206842768fd1076e2c620aac18d118e07dc7b0911108662d843cf8ec704c22fe40aa80f8845b063429282fd1d8e07b421986e70dd61db43bc8b2d0ce60e141f1837a83ef231c45f411d918e13342678b1f1652160c8a1406d803e00141ed9119060201b41e1868b073a0fdc1fa84ef02cd01b600f832b0a160f04036406b87f2059a00fc01f00d6353a00fc0c7003e01ac7dd40d1831a2f2200fc01f01a201ac7e840e388f6059a068c06b1fbe034403584490a3a146c6bd843701c60f8c08e8d7104ce1ec43768f251fd243c4536411d80d63ea2071c06b1d8d03467ee806b818e034400f806b20810346063806b209601ac224851b209207240358d7b086e0f8c39683cf192d01ae068822d00d607dc08e801f16f50346116806b03ee034421b83e301c6047439981e704c9038e28184490a361004116806b031207dc08e824901a2089c28e8d4d01c643f4559858d127e29fa116c06b0892146c66c81f71a7603420fbc2270892147428d801f0a0607dc815908b01863e5c7ab877304ce08b438385730d6a06040c38e2d15521b1c220877483ef01ac224851d03ee35747a941f781863e42068c0d100d61ddc227811d03ed113e224851b21211036179803a88031bd45bb837e836f163483e416f800228b40db81af081901ae224851d00d63cec124851b1e6a3cdc00f8f31044e038c2818f39089e29fc87e84011b660e841bf83e314c207ac85c816f1d52393c0c086b680d71124113851d01c6407c224851b203a091c035844f1a1e4082227c4490a3610dc5bb893f0b1a4082035c2470892146c00f85052032405c80a844f0aa61634516893f0b2e0f54035444f803e1e3c80b444988920344834444988b6118c234844f08ce11840688d1f08ea11cc224447581a21dda239c7b12019113e2d580d1018e347c2278cbb089111a61f1843688cf35ec231c0d1003e418a230c0d11de5117e0e483ce88b7031c227c0d120791126224826701a24032224c4490a32034422790670f6e41aa227c0d11f9111260689064886f140c21b837e8877011488e44378a0a140c1c183c906360f12219c18d17a10ac621882b11da910c60f281eb201d103e2fb831f0bce0c3c63a440384260672070c0e121c205fa200c19102e50fee264849c87bf010c36443dd8aae16da0acc16102b109ee13d82808163106405843d38a42113a1e7c0451435028e06180a282c70fdc0b143b58a323aba012c2d700490e9e2ab851e86d3169c8a643638a3618d219ac34719ad0c8e15f913a863f167c3f943198a32128a18bc0450a650c4e28d85648603004487b42ff85be16ea090c0c502410bf6292878685cb17dc2cf85190b7a0b946c442f78bce133c2f140f5818603d2179c1d504322d92177c34514e90a26002809701260b841448b9a85db17ac685898109a2059a170c8c317410b560e68b1085a70c4418580f2811b023401c42d18c32071c0e48e46859b131427842bd83d60af2165c3051a21040e1258102811b02340f942c583d6079c72041938426064c0ce4021804235f215ec1e51f5d0086010809f00be133442642b183ce3bd213dc147049209ea140c2811d9909ee13d8f10853710940b3429984d209ac7b942978a12143c0d0839b003a151a14ac1e71dad0a460f38da2851f07946d5406980d21ff2143c28707bd0a060f38ec084f7079c77041e1812607cc024828103c209ec6d081891b4509ce1398007007613d40488281051e22bc462858111790a3e143827a85170cdc08640a7814e225c40f807d121d0a0605381eb121d02d605a8dac84f707846d542738a1e14242a58007007609cc14389f91fcd09ce28785090a9602444428805115e0f7c512406380c60f1a131cf3f085a40f2112c5d708b508262a3812e82030754724820b140639ea064c101019221a20ffc31103e106ce284850f033a06841108546805f17bc14c8cc6804300bc04f802102cd04ce0b0815f0ff5032608080c910810086010851309aa25ca08ac133100a0cd441b4103848e3fda080c63d07a62142041c2670ae500be072802e80d710641e2404b82d6435a017c1ff005d01264fc827b1f5e06347f3402f9afa0084017804b003a012429486050a1e145430185eb061a09740758c17000e14240b58415083a03c40d08b9f04ae163c31f8367022a020c108806b012a040413980c910921fec41b801b0d61020e29481a1044a052c0f940499afa0f5c0244069864a35fa024cd7d083a1054010802f009600742878c170a2a001c28481d500d2082413183110106152c01d80490c0617ac081825d036603ac026813311fe23cc473857d1c55098e010850f182e00bc6be8415083a08240ea806904c6013408181b284c720a447f88ed11e6239c46f88d30976083c35d80810d7d08260ea8263010620a4747820b0411098e0ea80070a12143c2a5803b009239a46cc81871ced082e73681c91d4105962b689a30afe) (ReplayFast.packedGroup 6 0x1e4c34e868900b206fc0968b46823b0d1c83f907d104e4202060c0c108961022060c2cd07b6102426780c11d26426484890972126072c32581d512010306060859707b6013c07f81d5093103060af840909a20de41ba83d9059e0f6c1aa835716360f2c02782cd0d86180c19b832f03aa03043228699188607f42d18475023a072469288ac82bf0f6c0af82d4856f030c3f7415f856e0d741af855109420ba40b384d10796013c24a849f0b2e0c5c36382ad06fe126c2858e932122424c0ea84030396057a18bc5970aa20c5c05d828900150c5e027869903fa075407f88ad11c214bc47a42e9856e0d741af855116da0f6c16ac2b70942059c26784e7059a0d1c843907f1d16072c0ea88f11202182430788fd11ba0b7c32242cb83aa22b215bc36707b610242c984d10fdd0ace285837e841f27bc2be89b483a318242be89aa82e315f425840618ad223d2027c4c900c2013c036c06d00220ba4005404f859a0d1c0278e9d05aa3f92027c1d501fe05c4165818105720acc15b804f03a2351c50e8ec483a31fac005415f83e62354057c1e7015d03fe19c81cb03a1013e02784c91956018425d800f068a0d1c47a883b0cd20a140af88e907ee0dd45b388e11016104400c846d041e372c1ca8db701fe1cf439742cb809e132416690a71f1e426c74b82b90396325c3f5800b001e32ac7a883171c4105c60c082cd02e2428422d8fe4850b0b342be858112023b7446a41718302000427f828508b60d440c0845b059605c42388061009e13241a2800109fe06fc37e83770c261a6c1b18cb909ce149458b436380c2013c2648b1b03aa3d846f08cab1e460c5e07e883a859701840c0800109fe0fdc0ea828508b63f7c7338ec7039607ac46e82cb11a90a1674a82851fb905c61e180610992060416683cb07b20f5424a8cf90e1605c43d683170672116c1a8c1cb1ccd0ce674a81c71fb90c5e00084ff037e4514132c4ff11ea240447888e90c1215f42bb909a82e325ac4b7896512f215f4304909b1d2e25d40e5857911b901861a3907f03023f4422d83471fa2013c22c907f059a421c0c082af068e072415c817120821b742d380c7217608fc1308b84809f13240c082cd068e013c18b908720fe3f44030816b20820ae422d4061868e03545bd814b221a4494030821304ca1bcc0794317809e132422683f708122c4c31d81a0809f013c1a38fd1009e0d1c19c8e8b1dee41fc0c089ff039a1b7c8648347062e420219cc4c905d200444ae42e987b6144c284809f078a096c180404f89921134027833909d1013e16684c908a2113420484bb06c61c2c17484931d2e0b342648451089a102425d83630e160ba4249909b21260d4402784ef0d1614747ef84970bfe07240ea88f889df426c3d184ef103a15b42b4880b219e20b2249c3510976124c32584f6809f013c3d184f51056192c277cf01013638821a8c4bb1e0a0d443fb84e91d36013c2778e24809f013c4ce44f7a13216343fb899d09d23a7427a804f801e0e8431d8b1516ce045c252804f105513d674e8f071c4e13be3d1809b1055124e84f864b21410ba625d87f9134a27941748eff2122124c28e868b1c3e13a43d18e95013620c2274c06d2219124e84f849321390d8e22885230d560d8c57b42e98ada15a448089ef04320ba4321866d0c8913860f9892a89bf0b341a2906e89bb0d14834445b800213fc22d44db868e0d14831404f809e21f2264c345059a41bc8349067030200048068bc90dd643240f3848d098707247e444bb8442150c5978b6d0b3112c62c0892a8807304c201869889570d1c3a744a38c62026c416449d8392282224dc49b13ba262429788ca8937126c45c852b118d126e298852d1309126647a88f90a5a22b224bc351092e16342f6909c892f428c2f69092892b112c0b34351a13e42942c69096859b017c1668351099a0fbc0b34351859a0d141a885a50b52125423cd06d066b40f41a183451d06157c19a8ef320d2419c0e583170df242ec7c5900c86a3157c23c84fb0abe0b3423c84970c4e18ac2758309189a0cd41a883451afa0f6483583451de641a40f981eb122a248c2d68926892f129c356449587b21ab21d5c3ab02cd0d9e002801f06cd11a60f3846886a30d44166cd7d068e157c1a2906308120f64166435186a21314275855f09e107f68488efd1d2638740fe875686a30d146be83cb068610248348e83201a0d14833855f092a41942c68fc909fe07340c48350892b00842918b2688130f644b34393868a0d1c2048392892714a42f685ff13d50136249804d009e2392249c87300a22192248c961102e013c43640bd868a0f1c6098ef320d207ac05e448f92ba2a140498215178d0cd65c1849b182508de19a83e517a50316062814b161e048c11b82e317d112362ae81bc891315748a141a9a28646d40d487368903126c1f04467879a119a23bc23f05b208ea23acf8d21423bfc80f904b08e70ae45b1446984de2c1426e85d488cf2f742c844639b4a07946f742cf86fe0e0c22682ce85ab421c231909908ce41bc41282d488cf0d1481381c700862d348534463a04e071c0218d1d0dbe43248538f4d22250b5671390a108c61bdc87e82d488c7071c2ab8043214e444c81342d585aa409a230c24719e50ee60f390bf0f5100ae01583b888b7072433e417397ae)) (q (ReplayFast.packedGroup 6 0xc04597859907fe109c10d81d50a52150447c880b11ca23bc47488e108d6020425c83e900560e4a0aacb77078904c6032834503ce4032032c06509b9049e002801f06c90196032834721010196032801b018201fa050c68b0a062aa2032c0652126028400d804f024e1a2c1d086c70a3a32dc24d4127809e0194849806d213640847108fdf1d2e07340c682ca818305545c140a180ca006c03f8b830a16100203fd0f31e01019600d851b08860e7c1b0836500222c4c57d84cd059a013c5208539083206b419983f70182429a02cc64b125500ae39e874c8037016400d8345068e418c806906901420e140939067005607740328eb302be148c61285371c2202ac34c84cb067901960f9802b868a01641a390630056006c03283c90a160e0a032c065068a016401580a120d2403404a8ef303da2444407807f1116132c1414065868a0164093906720d2403403281e709862352093c0a1083a0d1402c834720c6006c0938ef30902057a093c34500b23a0c834900d00f207b483381f3039604760ea88d481430d1402c834720c600ac00d837c80b300ac00d805901420d541be40bb904220ac2be88308143006c01583db00b204741be83a106ae0d64093827f07aa0f2c05080ba824f3acc0af850b099604c205dc4af0b2e07f405d81f302c2062c0b884cb09ae049a0c5c0011dfe391476c858d03ce07da0b8c1710b1a387c80f8e9503ce27ca0b8c9af114201fc415416189fe426c74b8f011c4240840e5818d1411049e4ec89c513a226e44f28831090e1174203866902e2058425540a187aa016400d802b06fa0e841ed827f0b2e047409384cb0142057e60981558a163aca093c649003600ac02c837d06b20d5c1d0811d07b613641df812702630a241a04127803600ac02c837d07420f5413f859707b602861e580a103f9047615d837c80b3016423f840880b30f6c1a38e8b20fe00ac1e5800109fe072c02c805f0792421c8408511023a41040638323024a04a415781bf0dee1e2c2bb85750b160744093826513721cd40b8412789ae197208ec02b068e0f2428885052102017c843907f07b63a2c0e583cb000213fc15c81bf0dee1bf43c590f10aee209c117862f0c6241f41209083063a1714842835f17322dec08e4059868e3a2c0e5800109fe04b402c869d0dfe1e4434085910aee15d41a3805f210e42043068581135500ae09883db024e13541dd87ef00560d1c840813107b6049c1fc802b07c60f2c1a3907f1d163bdc0048005068e07ac0e584fd079e026404d907d1c2a0eb465641318056136a093c345068e00ac2049062823b0d1c005821b03aa1faa05ec08b007100ae015860707ee0fd41a283bd0776105400d83cb08120cec0b3906720d23bcc8068e83094e07b408e90650efe30bc05d809b017a203c4168cd10c1220c208ec60707c613fc29486730b1a2ddc3ca89d3123e1e2c66885710c122792060d09b1c42428c74b84a31e0100ae1fa8409005502860d080bb023a02ec0d080a11c3e3bfc80f80c11d29047671090211d2e3c04060c09b031a201a050c00102aa163469288c680570fd41a283bd077610540b384a720de00ac28685251aa500ae1a283bb077a0fd420a816709520fdc83784a7013e028401580d5172e049c35c8621003e145a015c649068a0fdc779906720d2027c1fa841507c6006c7c18381018241b46c5801f201a002c64c82610eca284c29d802a81830d147c185c90cbe0c2418787a1066902861a286270b52169423c401b8182137c060811d01420d140c581a307ea0eec26e83750036057c325906d092a04c419d84a703ae182431889d320d616341da906483af23f44f089d50afe183c493873512e9068e06084dd03160d1400d864902be030416681d70b16074c83785790b26068c10741d78036057c0eb858311d22e344d741d782be04741e5800107b9062e00d815f01820b341ff8415083a107c0eb85790316137a0ebc04f068e22b447a88e911c2074c25f81e283170f5c20f8415003619240af81d7041a074c0c5857d0afe182c4b28735122108361a280c120d1078e1f391470e39075e1eb841f082a0d1400d815f0182278447a89af0c1625bc39a891f0b0641a20e9c8f5050a23a20d1c60903a2274a0c5c20f13c104c620f8b8d0b26059c47884a70c1223f200dc01b099e0b340af80c1068a0d34668832506520cf4834900d03ae079c46a401b82be240400d8b8d13c9028606084da803703041a2834720c6013c46880c100360eec18d898f0a5e2db4612401b81420b340af89010af227bc332804f11a204740608345068e304c4ec837b091620c40b0841307920dd44c784fb003614bc4e2839708ca1cec2e391690ed610bc25b86311152384c366803e81430d1402788d1041a0b340af89010af227bc332811d01820d1c1de83bf137227642598405014205c4495900f20f634f41f3843107da078c319875103161ba2050c9d90af227bc050821111060754023813112f20b6c0e9413185ae122c62d86c50261057e1a280c1098604761a2906701830f540af840909a20c6c1ec825b01820e7c1d683db009e0b341e5834709fe41fc84380ff023a15dc2ba86310b16420c0d182b708b104761a38e151d161e4434e87d305c23bda060c15f06360f2c000834709fe03041ed840909a23a2c07f811d0f22) (ReplayFast.packedGroup 6 0x840b58029083201b40b880a11b8a375c6e187a51b3d05c604f808989aa059a036c0290832143c0af83810262068a014c007007a06b408a850f02be0e04010850902d6152c0c58171003a06dc04484150c060d940de81bf02620974186806d0052118c0c889f6837f145428785eb172e02820dec115000e00f443a8dc91282371a0dbc01d0a2a143c26981970c0604c42f540898a1e057c04441ad8a1e057c1c0802102d6106c05f832906620b0c0d1c3fd032f002426384d502550646000816b08c607943be8d9e82e300840b58dab1bee05c4704418b822a001c01e850f0a1215340108055050e36ac6fb81719c6211cc6e6415f813e13340b383ef08a902960528aa282ab242441e801910190506010816b1bee38247188dcd1ada38aa09bc16b032e04dc6f740bd817a2d545f64137832e138c6e1413181ee0c0c12e40d785f2035c0a0840a809f0684109804f025b00740ce40f7804205ac07b411d9a5a00e207bc327065e0b0a071c09f02cd037e04f806481b30aa436540c1838e0ee205dc8c5119e15f445e40b989a6196204cc51310ee0fc421080948053002400380990051028635480e910a502664b480d911210236014895f00322052044c38107f901fe057807e80ef1684079407580420ae47ce406d81be245a030c829014e36b202cc73112990156284850f0a8e001c0b5803903420a1c08a8e0880a707240e38e80809f001c284850f0a9a02340c9404d921e245c1b68908805b08e42b3904a8057000486f401b860a07c2000c059005a0d1c0268e8b000200ac519802d068e013474580010056013c00d907f00c22ea410b83c30b3633bc0fa8113012500ae00d805280030d1c016801b009e013410a8e8b068a418c83f908103960004221907d0b322ffa000c099000200b41a3804d1d16006c0278b59068a418c83f81cb0056164437f869d00aa04b41e18215173614e405c842500c2022409382ff0245016602681d4809f00b41a3907f005a0d1c0268e8b00563f440e6811c809b0d141a3802d20c600ac027908120fe01340368bf50a0a0c041d4842300b101b6026802d068e0d14831804f20fe4204008802b08320c4c02cc1b7123d01360168347068a418c027801100360134010855f17ea105c093800a809b00b41a3834520c6013c276907f2102421c668805906020ea4211842520fa0134360858d0d9e04644f089e50c1625ba02cc02d068e421c1a29063009e41fc84084f30a0a147428d8bf52106190483e8723146d013e026847f01c501360168347003635f4843834520c600ac27f8a83078e0f8c83f850522324204026890d1236013c37c87970b12161c098860f124e03dc050404f8056006c00084ff091a07040e1856f00ea1b3c0aa404d805a0d1c00d908120fe0d148318a8307c635f4843802b000213fc3e48ba9009a41f42c6867313ca274c3ce860f176d01361a28347005a418c541801b1afa1f241e385050602446484083e3210e0044015800109fe110c3d786c100e204dc38081c304b606f418f86f922964212016c01b00b203041fb83c3098a00b4215801b00b203041a2802d00da419c83483f71706142c1bf804f074a0e8c6178c2500ee06447e4402d8036016406082cd068a0fdc1e184c502be0254668869906222e0c285837f0a2205c41ce842320d241bc741811f022602ec0268491005a0ae481e417180b20fdc00d80c107861314071415f8036016406083f7078613145c1850b06fe11ec14d405983e601640ea815e80b300ac0f987ed09d201620b0c39d07de05820afc02b01fe235202cc34502e201640af8451089640340f98525068a3bcc8338f83005641bc239903d031609842d384ff018e08f411f830711d6222c15380d7021220fa0c5c34509fe130c33f415f868a41bc834802b0e1641b432584e080b30d140b8818b07ea3bcc80681f300b214940af4059868a41bc834802b20da196402c415f870200ac48c87ed068a41bc0c583f507c6000427f815f1f0611cc81e80c70b4e08f40058d57054e0cfc41f80d901b615ea0afc34520de00ac27f80c302be40f415c8b53086644120afc12102be0da20c5c01b0706142c1e24171803635f20afc3090cb9055601589d5124e183c3e489ee826300ac00d84ff0b0e16242b48609133103de16f8c9e8143006c4b0856d0ad22374650897480c3006c03080a10ad615bc4ce40a1803626842b689e080eb004403a406b882e05a2032c3f100d500ae015815e80c3006c47e806111c900ae098802b00ca006c0aa806d01ee2e0c1fb850b0c76028458b8c1f01fe074a0aac01b018203de0578064814307740328095015d014e026881d1002014c405402b8262006c0aa804f0056028457d81a08057006c09881550a86049c110804f068e00ac2cc83c5078e146c2218419098e0d84379819d06660a7415190831c2a3f447a480f7049a3e1407e884282ab05540afc34702be404a0aac1310316019400d815502c20fdc057416185660f120afc1e700c905560988155001e004429c815f165e01940ee8347012a05c20afc21d02620554007801102bd0556098801b02c20d94282851b02a90586098816103170e7c37a417183d60a520b0c1310036108c37a8b8b0b36110c680815f868e404c83f8e8b1c2a3f440e68187115900ae098801b0a8608841a385050b36)))) (q (q (q (ReplayFast.packedGroup 6 0x142036c09f004e00ec26681670836105400e8007046a01c4206810c80ab027c01d8513023213c201dc09f0076059c018c19700620b7401e403b80aa008404f8515000e142420c841508360d9401d806d0d9e0bcc03886930276029416e807d00a227f41a940519022235c028893280fb00840b58e6b1d021c5472c8247125d01b600c8055000e105420d806f007614241b28419004e008404f800903aa033403186450c820c9419882df0b720aac091812905ca052c07583fb03ea040408282c504fa059448e40638002075401080a51cb208ac7358ea51d0a091c2ae84371459015629e8026807b0064004814f098e0492019c13d029604e4723403180320084004816b029e065c07c8303058500a61588049005236b41c888b6805301247159071048a4222013c03100320f8c010809f0a2a001c284850f004e04f40a6814b029e059c20c841508360d9401980ed01d60e0432e85e7019600f415480190a12143c018809f004e053c0b384190a8e0f8c09e814b083600cc003841506ca03b41c0851501d6179c0a680210cba032c01e866f0052067c10c80cd1d463a7c7538e4b08be39c201ec5090a1e151c003828700763fac8169073211a38bc0c382448067142428785470042001c01c805503420a1c08a8df71c6236ac147855d05722d4a013c09f0012001c0138337065e03dc0cb81230256059c0c7841b143204ea013c031013e002400385090a1e009c0cb812302ce106420d8547005200ec086800700760a1c284850f0a8e045470e40298062027c0d9819f01e20cc4337813a804f00c400c8021013e0024284816b0a1e00a426681670832105420d8547006603cc013819f006b0ca419882c2804f001c01340338a12143c2a38021000e05ac077830300720b0c0d082dd05b60a841438115019a3662014c01900421454004850f005203e2018c019013e1454004850f04b6105c0b481670bc2053c0a48196805f00840b582d9058500a66b482428033027c00c80290262065c1284029813e006412d85150a1e00a403585ea805300a401e8019082e027c12d802102d2059c06584c709aa065c00e8623005e03a4019810b0062024403f402f813e006420b816904b600a4065801d0a7e059c0cb84d50042131c3118035007a00bc4aa895b03b62412017c19709aa008426386230ba224a40bb83f5044500a601e8019013e096c014825109aa03747c94029800200d400c8417013e096c010816b02ce131c26a81970c460abc01480a100c63ddc7bf8fa11ed620f4490855d031211bc87d8187005d00a604f8019082e00a201ac019082e027c12d806d1166023404480cb00fa059c26a8197014203dc01a810a8113105c04f816880db006420b809f011201b203ec06301b501b601e809f0032096c010806d00fa1f2405f80db014202f408d40db80423ddc7d0855d01b300048a1407d800200840048007076e00cc04689210b9e3ddc2448fa080db00f404f801904b60084004816b00da131c2698197024a0b74161832900fa018c05fc0cb0ba20234467407d8142036408d406d8032105c0714063840e3dda01ec019013e096c01e806b139d00f604f801904b62544010851502d6143c32485eb007a018c460806d01960074128853f09aa065c4e48623122e05dc2bf8f7304d6402a036c09f0032096c03188c1007a145428786490bd6254420b8021017e01b40b3819709aa03dc311889b0e1e245c411809102ee01f477140bf938e008400481290e920ad449c82db05be23b44e6816d0c123ffa031c03d0a2a027c00c825b0a1e19242f58063011a032c03680bd806a3c3a046c01d1b3901b64e385150a1e19242f58951004205ac03689690c1e418481c82671f4101b64e384b50a2a143c32485eb12a20bec01081110142188c44d8f77028a245c0f3865280c7105c04f80090112049201ec09f0032105c3424019803232ac00c81070032027c003803b083600a60b3819701ee042200cc06d0052006401e821f033a027c004808d098e135409282dd00c62d5409d4063811a13542638009024a00f4014851300c62d9a046c03d0836038a036c03d0836027c0cb8166809f008432e403d803200a4287815f00421454003816b00720674194833118d60b0c0cb8a5d003200a40038039033a0ca40b5802106620b0c0cb8c6b044207ec0d085290736013c0af865b007a1a8405e403d800e00e4004803d026e05540468007007204dc09982c7034e26344bf89830afe1e1201ec133120a2524422894712b6204c4aa841105260bc4163857f22a10066014815f00421454003816b0a1e0c9c00e829d01ee0a8c2f381970cb6032c03681a5007a00e40978529017a006409b8e0f1c7a0ae44a3401982aa02fc4a488450032204a05fc133017e214c3fd8859108e080406d40bf8a1e14542f380bf003208044bf898712be036e163918a817f05ac41181e901b63dfa05ec007007224b449888411022006409b403d805202f40af801d053a008419380f7032e143c28a85e70cb6032c151833702d6037c0cd80bf0116028478f8f7f1f423dac123803c81bf01b401480bd049d01b60af801d01ee065c01480bd0a1e0e042848547034201b41fe40bd803a1424287841908360822036c0f7065e027c0048007017900f615c892e8053037c0f98001000e00f40d6811502be) (ReplayFast.packedGroup 6 0x42da4029800219d2013c001169900861c88536803b432489684488033001c5d5401783d6000421d4009878e2c746954007805e009c00c85090a26143c0038055001228542a5400980aa001c0258529004e064c004842500c50026014891d002e009c276801900420134406809502ae197444480a7105217e44944007804e006428987f5034200a400b802709da00640108009000e05ac00e803500920edc40288bd118a07cc0198cd100f2024c0a888b5119e07fc3fe82f5066e31ac455810b116604fc164883711760a3420e8159022a0a647054035834200a401384ed003200840048007006a0edc66880ba806b00740d08017004e13b400c80210a2a05ac28781e1006a07fc668833718d6042c01e841d06fe04540a0828705da180a01ac017003205e44144029804e077404c81dd0052051c01c8059006a0144027804b002e009c276801900c2018c053804d02ad018e01385090a1e109c10f812d0a8d018601385090a1e152c213811480a3016401c8281016a014202cc0290072012c00c81dd004e005c276802103d6039c02a8829172e196432e832706520c3c0ce80a10bae02ca02ac01902b6009a025c017004e042c1a582a9016500e600c80270a261fd400e80290a12009c1d7850f0a9606042a3801903b2077400b84ed0042001c01c80fb00aa20a40f582950cb2197411285f7064a012c13d910080ab00640ee8027028e005c276802100a2029c09e830700b201d402a82b92069016600c89630102205202ac14704ce44fc0be4051828e005c01080e71dbe3c54133803b8572442c0be4029805200be00b8027000e00f420e8421023900a601380190a2628540ee802f0052068400b802709da006401e8421022a042c1a5832702ae09ca014c1a1002e009c27680210a2a002400385090a1e108c213841f022a0d94085834b064e03dc14f81570cba04ac2f18cb9005100be0b58463005e00d600b80211b5a37ec71d84731ba1005e00c8513004e1fd400b402f83d60a4200bc0270032144c4198016803b00642898833004d005e01d8035004e0064289866103e620a400b801d142a001c284850f00720a5c2a5401d83e600640048007009e00e40d08049022a201445e83b7010236b200bc0190cc207cc01d8829006a009c0108007002e00bc00e81a1007210740388101019a1b3c0528f0d1fde40bc8548031838e139200ec1f30042001c284816b0a1e013c01c85471b5a37ec7058e3b003a079415c819d0062241a027c143004d01360138007064e0ca40ce8721033d00ee01384ed0042197418a803a805f006433081f3105200bc0b58eef00423c547668f0d19363ac2017c0190cc207cc4148035005e0794028402f83e6009c0038155101a107404d80710201005e00c866103e600d401384ed0042001c0178115002e107403882d1014e053432e88290416071c04d82bd101900be01a80270e12006433081f3005e053401d8060805f07cc01384ed003200840b5865d105236b46fd8de71c1638ec15c81e5120e26440178902802f20e44048017115500ee01a8021001201dc07a4035809a006401a8027007a1084049850f013e0b3c20f841d01aa13b40f980a7067a075416888e7110e234c46f88f309820ac41c5803a809b080c013403d80320ec201dc2951df100a600c80a70126143c1c18009000e07841db89fb052a00a201ac035051600d428780ed01d6145442e814b01d603b401a86f3029a07bc0108a9b007600f4028403b807600f402681e5125209c4482404d9c721e047fc403d8032009c289804e807700640138513009e05ac6d68f131d9a3bbc0c38269116500d600c850f01da0e0c0a680eb0296009c28a850902d600d42f5803b03de00f406582ad00f60ebc414854b030201440268ef91dde09a402c404d8032143c1c1816b009a3f547a585df208d013600c81e500990146000802102d6402c79c8edf1f5e40d4022824719b900f600c80270a2600f4027c7f5105100f6000802102d600f201dc0010a2a143c2f58027003200840b580e503e620a401d82ad019600f681990b11e261e9482e403b804e02dc003819919c900d601384ed009d00ce0188019060a07fc0ef4031804205ac01a4027813e059c00c851321a1006604f8051007a059c02a80310076001c028802702d6006412b801d0042027c20a841b006600e406686410c8a16e419880c9033a04546c7401980320156028803d013e07540b3803380a2001c20a84ac80330064028803d01c5006602880310076009c00e801907c6008400480070832105420d807100720334052815d1d4a1c5473c80b10aba00cc0ce80f501e60ca42ed87e680a30154018803b000e027c02884cd004e059c20d8039082a106400e85090a1e0cc409a82e705d60674052854b006200ec003841b0072068408a80b11bf237940c48e2880ab00c401d8007013e0144266802702ce106c01c8415083214242aa801d004214540b5850f0276095403882970a96181421c8b6e80a300c401d8019013e144c07a814f02262c740b34031813e096c01882508077006401d80ed001201440928123013e13340b38415083619c417f80cd000e027c2668167082a106c03784190a1215540314051813e00ec26681670836105420c8515000e142402a806d026a0b9c17582e3014a045c2e2807d06a6)) (q (ReplayFast.packedGroup 6 0x287a090c5f711d5032629080c9191a04842fd85f7193904b6063806f025a3f7a07fc44501fd04b67338fa9008604b208cc1190b2101867d98ff903ce01840378e7080c3010c03086ff029d041e02190e2813709d40834085a26613e453d8085070a026c1808e68825f2e6c33040a99f523f447dd8fdf1fb604bc7e4838b026237840c680a8826304bc7e4838b018e006473381e7029104be06380cd1bc206341c780a981523f72095c09d00fd04a60288ee4822f19841c1809302a6115a068cff71fd203446f441139cd206346c840eba1fa03aa083c253047503fe325846881f32fec04640b98e1602e41c14073822601ca077c55d022903b61338028802f0ae400b40dd9ec63fb46b68fe680cb0d2403240c98b4e041a05ec3d502c102be1f98b1681532f243c48b2c813f318c6339162812339f400c8e02810f062407a406584c6413a012c05f0049018e0a580ec80bf061c00081b5035e1d0a027c43702dd009601580ef03561a92008c5210bee0c7c29385e28013018c032806300123b1c02781e500223f6c02f8d7d07c60f6c7ee8fc90aae009407b8fd0804b159c0128fde80230024763804503ca013c031855f00223f241a18fd100be35f41f183cb16863784050808680c700240318fdf03ce156c241804f1cce010c0648f6115720352043c0c91ec1018e0048146809f00240aa8fba8083156c0784025803200846f040098012019401240319d06050c8344025890635f400480250082030c01840479b2e050c71040418fde052c018c031009e3972018c04301f23c6c08b8f50804f010c031402580120554826806503ce156c06e8e7e80130024012802700be35f41f183cb07b63bfc779855700623bdc5a18da901420102018c5671e020064057812a804f00240128d7d07b6009c83381c903ca01141cc86f721fa2a1c7a340278012017c1f18025008e157c04f8031004e01140f280c901d2021c030809106de1efc0c186ef0d3e0e241c384bd218202a4042409f8ace006402f83e3090601140ab8ccf01d100c608e907e804f0e340c3809d0dde0f42012c02502aa3ba2012c155023a412a004c009004a009c7798031016201060278eba806339140218144804f0024012855f03ca009c74a83a70df21bdc85d90fd17c643045438e571a7e02f474d402780120104012c1550abe40f40188ee91cfe146c05e81c7209641442ab812f0cfe02c4137820480130d24004805f1afa120c1f183cb004a009c5de80ff1c8a3aec77e8267013e1eac78140ff83ca011406480411cb9009e01280ff05a2391402180271e0103fe02f848307c601140208e8b0ace055c74b4025869235f42418155079600c473f809f038e413c79f8263049a33c2004c3490abe181c02f8d7d0906030c1f18415026203fc0ea800907c212a40948125055e04f40ac8eff18363c040f98249048e02bc59a8025153105660f28045164a06e2098c1551dd239fc022904d0262412a06dd0451c0a411c0e4815880cf01d403380da82b3061c5888c031791055e0f280df21aa021a099c5570119027e2af8133013d055606381548163030c06640418086071c02081e50dde1bfc0bf81b9045202c2043c04503ca021c04841558582002a086c1cb021905462ab8fee829f16447f9401d81020074046414d83ce00cc54580de8293119c7ee41479d8e399c0f280410dfe16447ee40658abe01941e283c908fa0cf2032c3f900ca0cf435640a98152111c3ad86a68287079c0a140e787ca039a0a2c2d101de36a20a1c55b01b9004600883db17ea0f1c28d825906c903660f3855b01b105062ab802a824f03341d5812681f7155c07d40998aae026209fc1c7016900c68248e7f00623ba209dce9700623c0209cc013001504de2ad81e701c904d600c8e148267157c58e850d0a4200241f0862b0c4e13ac6974105820a05f2098c1cd004d04be8258e07030e1272096c0ff004d04ae0728da880c7156c0e3806302e904762ab81c90169046e12387288233018437f411783ce032208ac2b901a904460e4810d811a1a24340410b8b4e23ac11f4107824209e4475410183ce0402082c0610ddd04060c480d881f7022487e8c068133072404c4001800206a207cc00108c103de0008740800f001c27440f580021c0a078c001045903be0008b8881db001c24740eb8002330a074c00102f5039e000893a81cb000455340e380022fca06fc0012239037600083de81b7001c19640d58002432a066c0072249032e00086768083000402040c980022eca05fc001151902f600390b48177000467640b78002360205ac001156902ce00087548163000486c40a780022d72052c00114c1028600385d2813f001c593409980021e6a048c0010cf502360008a2c811300048da40818002431a03fc0010a0101f6000914080070004001407b80021b6a03bc0070d1901d6003895c80e3000487a406f800e4432005c007001501b63cb9074801f003c55483a10aaa0dfa02cc001145a1b940c3817300b1018e88a911280c3000434140498312012202cc187009101561c68bcc80a3000467b404f80021df2026c0070a42167c2fb868d127a08cc193829d05460bdc2f1831d0c2e1972025c5f7089d01260008ab6807b00040c39141236a42ec87e817d0b821d1201cc0010e4e1dea01ac0010f1900ce00090da805f) (ReplayFast.packedGroup 6 0x2b200ac015018e0d2421e807904c22fdc11f823b08ee010c00082bf04be2e4c0c08177066e0a9453e8bcd03e229bc1e583850712035c01f8adf023e022c1e1401f869204e2002ce45000a3c02008c04b0012388470e81e70bee01dc290810b127a09841c280110e560d3c1f18441079601ac1e1400581822f5c0134003800a00cc0948051006600147738eed000603ec5da80250312390c6d28c151dd5006e0c48173009100160198061003640f4825801f000a05040218d4707b604c488c80411aee12940934033818e006e00d8033015640ec01280f1012102ae05580cd01b502ae066806f01e200946ca4041a09a381c0c38bc90dce43f40694033803600cc7dc401b803602ac02040b18a420482057c32106563062055d06903ce050c741801901ca3842020c0ab0037018403780cd001202bc020801b0b4602c4853401b8082010c7108187003502c607580ac815f365c0c380fb1d29006e00d8a8b020902b68518f5118423a5a03ac0751cf902ae0198fc6814b060406c904c812700641fb80ab0126025408787ce805b00b400c4039a14600e47a8409b839e161201cd0810072388204bc0c7003102561fb8699012a0c443fe408583ce42ca03ac18701e901ae2cf840e8097167c04d4003809601ac0018fae80d7002403540719e063bfc34a8eac80d7346c02840698ede05d2033c0f11c8501362ae804c80c71574068404d85720442025c0031d9900de0018fde80471e3c099401b8086006a010c0ab001a00da00dc1c701f1004e0148f548007008c0aa80670006346c7d481e700c2008c2a780c700363d84009806b0055004e79183f71f92378400980fd1fba00847ed852316da3acc1d184410856038417e826f1fc5000e0018ec703d6008c063806f1cce01a47ee400380463f9403080c7019a01bc73380431f52079c0a68003019614342d3879d217602bc7f1864d160a0f8c05d8f6080370fdc063801b0109008e0568022801f003c00f80cc801f0e840078b1b017a02ca011c02300c63eea011c04d00c20fdc02580231f76025c7f24023818601d45428661042a008c16981f080973eec030804b0186159c038404b80c2012c1fb800b0026006c04bc0a51ec1012e1fb8fc51f9e3ed45d385671eda012c005406181523f42026c0a900c2030c0588097000e0132059c50b02c5025e7dc8fa71ada3c72030c0a9019a02c405983f7000e02f405d804d809a0ae404b8d6d1cc201847d640bb825e2a12059cfb91f4e0ae40f380df008601bc73240b19fb2001c739804301663fd2008c17f0022051437540a9815202b60048fa881533f7c01980c71f763f946a780a59ada3ea2038cf5d1f6e3f3c6b68fa480ab0e340954033806601540a88bf700860064736405580aa00ca035c0430032399a02ac01900d500ce0198fde8097006c0094033806601540528155044e156c1b58fc91bc23d847f2838d1f5202a40f380ff1fc6012c22080710a42169c03b85f701360c7c085893d061e197427683b2809714842d3872b04c209dc0858477009502967dd8fa91ec200246b68fe4812f156c7ad8e5b1eda079c021811480ab019c02a8155044e00cc1b580a9012e006c06483e307f23f2405282611bc234a47d440a588a60faa04bc0750066004a042c14b012e198410a81f1057e0c2c062405580aa019e2ad80511d8d015601980850036019c2ad805480cf0fc41f1808500ce052c2ad8fbb1f9237847f28fa901ee0e3415c81e71fb61e6487f82611fc603cc1e9832b0631006e03a814b012e198402d80ad0036048a042c01300e901c67f080391e4501562428fc900aa3782033cd7d0906019a030c55700c101ae2ad807f020e399a031cfe5002e3b1a026cfbf009a398a019c12d00663ebc7e080091a3600247fd82b9017e2ed4736869700dd0186021810c806700cc7d4404d808602ca019c03300123f92019c12d1f7635b415c803303ce01c428e8063220a0134134830122320ea421a8333143e096c035831f1d320182031c04301bd01360388d6d057200cc0f38e5b018602c48828269002e018471f8063009901a6021811880670dac054800900d23fb4004855b01b200cc5da818d04ce39cc6f680a11ed901a61b580a91ada0ae40f3855b00d23d9403780d51cd501a61b580a91ada079c004855b010a02ec05880dd014a2ed41f18e5b21ce0f6c03481f8817735b40f380e301ba02ec6e040e3818601bc07140d580860352071c1e701b203bc0218112810b0dac0548d6d05720024038851d010a02c406e80e71d6902160f380851d92368405dc38f0a6d02160f3855b07ca44c407386ff010a378a038c12d00e23ebc0818fc080e33ea405d812d01c600242ad813d00e23cb41258035176a099c7398e5500dd01c60f3855b057235b409280c30572156c03880ef008601bc726413d83ce00242ad8ffd057235b409280c301be010c0378e6e81c73efc0f3855b0a36038c866808d0d1216447318301070a0ea411b8a7b1d860f8c09e40bb86d602a405d8faf02073ca408180091a363fec068ca97011902ee7d4836b0152002405d8fe50ab60ae46b68125016203443c180d881a30ae42ad80708177156c7fe82b91ada02ec092912d01620342092cf1700e23da2031c3a900ee01d40a5806f06b6018c3e183c1146604920a2c6490cf104f6215813187f2))) (q (q (ReplayFast.packedGroup 5 0x44000403180220392017c011014d00b60088034805700440dd402780220232010c0430029007e0088088803b004403f40038022000a00dc01100f5005601580118aae156c7a68009205d003617e852507ee0dfc215833d084a230c1e1809500e5001e80f800580463cca001c007006e0014001904d026e050c703802d1cfd001e003803700a23c0409b8143018e36a400c8e44800f001c01b8005018e0064006800f830e04dc07d909a801b023434486e51b6e387c71081c90d2a079c0ba81bb140e388a003c003006e001400383f703b2003404381432125003601b8e9702023a4a003c0f11b2e061c6004005800a001c094800f0006006c0068092801f001400380371cfa071c00780b51dc9003e0028007000600dc73e8087207e003c6ba8e02801f00dc0028075000f000c00380150006003c01b8053011a1b940788b111b29001600180370036025c0188825001e0014008813f1df900160c4813b011e001200dc037003641a409b8e108037000c01b8007008e061c09b80f51d2d004674188251d2500160748e448007000c0029040800700140018061018e00446088001030e04d2008c00501e23a2a002c003000a02a400d801100a23ba2008cc1100020604008807f003a1adc01080a1070a32cc0848bcd013a0a9421485c2803b0094703401b81520014001801d003607240288eec803b004403f91af00ca2f3466683851c0e029435b401b811243f405a8068802b0144033401181e239fa002c0a9002a00442d180c7007a007400280c7003236a2002c5a30009004600a80030152168c03e90bb011243f403f91af018e00f400d801f018e00642d180111c4238940f38b79160a09840578dca803f03c4063808921fa168c00d80090b4616ac03e90bb01021f348648e931d3a3a5c0f380d916f206140c18261047e0abc05881bb1d3607240e2864b04da156404f86112376065200ac00301520054063801f004e144402a80191b52047470f4027818e0074038401f81e201447224005818e00740024015800602a403e90bb018e005400c801f0a22169c02a802700fe02741c380550012022487e80810ef2389c6db8c331c4600e4712869517be4644126842d005e079c325826d038a026a00fc015018e006403e90bb00b2007c013cb791c41007e0638059011243f400d8015003201fc8998261047e08ec23b82bf0482097c0ba8337054e07240f8885b003e38cc6e780b71c69007e004810b0a42387200ac0c7003e00cc00a850d0a22141c2d3802700ae02043bc807f226601f40f38143172629f41e583c507c60dcc2c4806d0ba23a7a019c07d21762de4013c08921fa) (ReplayFast.packedGroup 4 0xfc0278009046100460038003006e004c744811b1ca10036001803b0009002e15c80270002018c0148689001305b4015400780120012001c003000b00dc80f8007000a4032003c015008600e473a4005800e00148024007800e168c2d49023204e1ecc7994007800e39d40e4801d003237d48108b0b203a148c0199021008a3b64799800d0016439486183f7204a045c05c9027070a192c02d805d00222a74067801a803b00740038e75001e44cc8d78033008a3b640aa8f330032409c3d98df520460e3469b87c106e20f8c1e5902108820f0c585901d00d6028c1114007800e010c00f8046801f404c01a8061001e002470d80411c3100d601a8003202500d6809801900123f440108e91006a394a023d0230b4600ca020c1c900060ae4026802902660004344802b82ee00aa01fc0270d5e44b421b81b1087d00be0008014805b09a4016401f803e43f40e683cd05de05d42d9802e8027004c066403d9ada000a00cc013003100e6009806e8017004c005400d8086011473a800d1db1004e01f8003007a00fc01c82670012004a01ec039007e099c0168039007e002401e403f9f52031c003c007200900f60768fe48073030c01c402d848e00b201cc0391f2a00247b740399a9e357c6b28035848e018a019c0c7013100460088bcc8003)) (q (ReplayFast.packedGroup 2 0xdc0088db70046387a006c0070006004400680131c4e388400b8da8802700dc002800d010a00c2006c005006e149475984510026061c00680fb1f19003601b8003000a001c1338083001a3d52009c007000a00447138e21007a372a008c019006e00140178009800600dc0028021004e1a2438680150022) (q (ReplayFast.packedGroup 1 0x14003800100320022003c037000a001c006805f1b7d00360018037000e003401190af000600dc0168004801b00dc0028011001a009400740118006) (ReplayFast.packedGroup 0 0x15000600dc002800b006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30288 : (runProg 6 (evenMask 217) (s30288,get4 s30288 0) p30288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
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
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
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
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s30288 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3979,(R Z7578 u83 83),(R u1 Z14 1)⟩,⟨(R u32 Z1209 32),Z4742,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2032 48),Z5852,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3101 u108 108),(R Z6817 u83 83),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z310,Z4186,(R (R (R Z7778 u41 41) u105 105) u119 119),Z310⟩,⟨(R Z1410 u83 83),Z5015,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u77 Z2337 77),(R Z6118 u83 83),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3324,(R Z6987 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z588,Z4367,Z588,Z588⟩,⟨(R u32 Z1582 32),Z5333,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z6408 u83 83),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3525,(R (R (R Z7154 u41 41) u105 105) u119 119),Z3525,Z3525⟩⟩,⟨⟨Z989,Z4570,Z989,Z989⟩,⟨(R (R Z1815 u67 67) u97 97),Z5550,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2797,(R Z6688 u118 118),Z2797,Z2797⟩,⟨Z3774,Z7353,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4019,(R (R (R (R Z7614 u41 41) u83 83) u105 105) u119 119),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1245 96),Z4780,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2071 112),(R Z5962 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3144,(R (R (R Z6865 u41 41) u105 105) u119 119),Z3144,Z3144⟩⟩,⟨⟨Z359,Z4239,(R (R (R Z7826 u41 41) u105 105) u118 118),Z359⟩,⟨(R u96 Z1446 96),Z5120,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2385 112),(R (R Z6178 u74 74) u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3388,(R (R Z7027 u118 118) u119 119),Z3388,Z3388⟩⟩,⟨⟨(R u77 Z663 77),Z4410,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u32 Z1639 32),Z5404,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2603 113),(R Z6448 u83 83),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3618,(R (R (R Z7202 u74 74) u82 82) u83 83),Z3618,Z3618⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4615,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1848,Z5624,Z1848,Z1848⟩,⟨(R u113 Z2924 113),(R Z6734 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3827,Z7397,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4070,(R (R Z7698 u41 41) u105 105),(R u1 Z195 1)⟩,⟨Z1307,Z4911,Z1307,Z1307⟩,⟨Z2189,(R Z6014 u119 119),Z2189,Z2189⟩,⟨(R Z3205 u118 118),(R Z6888 u83 83),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z405,Z4290,Z405,Z405⟩,⟨(R u77 Z1511 77),Z5198,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2410 48),(R Z6237 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3437,(R (R Z7082 u82 82) u83 83),Z3437,Z3437⟩⟩,⟨⟨(R Z745 u13 13),Z4458,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u96 Z1657 96),Z5463,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2672,Z6566,Z2672,Z2672⟩,⟨Z3658,(R Z7242 u74 74),Z3658,Z3658⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z4666,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u101 Z1911 101),Z5704,(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨Z2995,(R Z6765 u82 82),Z2995,Z2995⟩,⟨Z3861,(R (R Z7518 u82 82) u119 119),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z287,Z4126,Z7732,Z287⟩,⟨Z1360,Z4953,Z1360,Z1360⟩,⟨(R u48 Z2248 48),Z6065,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3264,(R (R Z6946 u82 82) u83 83),Z3264,Z3264⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4331,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z5235,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2459 48),(R (R Z6352 u82 82) u83 83),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3493,(R Z7104 u83 83),Z3493,Z3493⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4519,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1759 u97 97),Z5513,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2738,(R (R Z6641 u41 41) u105 105),Z2738,Z2738⟩,⟨Z3737,(R (R (R Z7313 u41 41) u82 82) u105 105),Z3737,Z3737⟩⟩,⟨⟨(R u21 Z1151 21),Z4715,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z1976 u118 118),Z5785,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3046,(R (R (R Z6799 u41 41) u82 82) u105 105),Z3046,Z3046⟩,⟨Z3883,(R (R (R Z7549 u41 41) u82 82) u105 105),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3990,(R (R Z7583 u83 83) u118 118),(R u65 Z31 65)⟩,⟨(R u32 Z1216 32),Z4751,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2041 48),Z5862,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3108,Z6833,Z3108,Z3108⟩⟩,⟨⟨Z334,Z4198,(R Z7783 u119 119),Z334⟩,⟨(R u32 Z1414 32),Z5053,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2350 48),(R (R Z6142 u41 41) u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,Z7000,Z3328,Z3328⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4382,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u96 Z1602 96),Z5339,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2510 113),(R (R (R Z6422 u41 41) u83 83) u105 105),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3559,(R Z7159 u119 119),Z3559,Z3559⟩⟩,⟨⟨Z993,Z4579,Z993,Z993⟩,⟨Z1820,Z5564,Z1820,Z1820⟩,⟨(R Z2813 u51 51),Z6704,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3800,Z7368,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z181,Z4034,(R (R Z7619 u83 83) u119 119),Z181⟩,⟨Z1255,Z4816,Z1255,Z1255⟩,⟨Z2136,(R Z5974 u82 82),Z2136,Z2136⟩,⟨Z3153,(R Z6869 u118 118),Z3153,Z3153⟩⟩,⟨⟨Z379,Z4251,(R (R Z7833 u118 118) u119 119),Z379⟩,⟨(R u96 Z1456 96),Z5150,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2389 112),(R (R Z6184 u74 74) u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3395,(R (R Z7040 u74 74) u83 83),Z3395,Z3395⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4418,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u96 Z1645 96),Z5414,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2628,(R Z6516 u118 118),Z2628,Z2628⟩,⟨Z3633,(R (R (R Z7211 u74 74) u82 82) u119 119),Z3633,Z3633⟩⟩,⟨⟨(R u21 Z1045 21),Z4626,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1856,Z5659,Z1856,Z1856⟩,⟨(R u113 Z2937 113),(R (R Z6741 u41 41) u105 105),(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z3831,(R (R (R (R Z7494 u41 41) u82 82) u83 83) u105 105),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z255,Z4082,(R (R Z7712 u41 41) u105 105),Z255⟩,⟨Z1316,Z4920,Z1316,Z1316⟩,⟨Z2214,(R Z6034 u74 74),Z2214,Z2214⟩,⟨Z3211,(R Z6897 u119 119),Z3211,Z3211⟩⟩,⟨⟨Z471,Z4302,Z471,Z471⟩,⟨(R u32 Z1521 32),Z5209,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2430 112),(R Z6244 u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3454,(R Z7089 u82 82),Z3454,Z3454⟩⟩,⟨⟨Z749,Z4474,Z749,Z749⟩,⟨Z1712,Z5484,Z1712,Z1712⟩,⟨Z2676,(R Z6584 u118 118),Z2676,Z2676⟩,⟨Z3677,(R (R (R Z7258 u41 41) u74 74) u105 105),Z3677,Z3677⟩⟩,⟨⟨(R u21 Z1102 21),Z4678,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 (R (R Z1923 u69 69) u97 97) 101),Z5728,(R u101 (R (R Z1923 u69 69) u97 97) 101),(R u101 (R (R Z1923 u69 69) u97 97) 101)⟩,⟨Z2999,Z6770,Z2999,Z2999⟩,⟨Z3866,(R (R (R Z7524 u41 41) u82 82) u105 105),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z292,Z4138,(R (R (R Z7750 u41 41) u105 105) u119 119),Z292⟩,⟨Z1375,Z4962,Z1375,Z1375⟩,⟨(R u48 Z2255 48),(R (R Z6076 u41 41) u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6953 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z542,Z4339,Z542,Z542⟩,⟨(R u96 Z1560 96),Z5241,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2471 48),(R (R (R Z6373 u41 41) u82 82) u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3500,(R (R Z7121 u41 41) u105 105),Z3500,Z3500⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4530,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1763 u97 97),Z5528,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2748,(R (R Z6648 u41 41) u105 105),Z2748,Z2748⟩,⟨Z3758,(R Z7317 u82 82),Z3758,Z3758⟩⟩,⟨⟨(R u21 Z1163 21),Z4726,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z1999 u37 37),Z5807,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z3050,(R Z6803 u82 82),Z3050,Z3050⟩,⟨Z3911,(R Z7554 u82 82),Z3911,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3998,(R Z7595 u83 83),(R u65 Z68 65)⟩,⟨(R u96 Z1229 96),Z4769,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2048 48),Z5870,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3127 u57 57),(R (R Z6841 u41 41) u105 105),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4210,(R (R (R Z7818 u41 41) u105 105) u118 118),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1424 32),Z5063,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2361 48),(R Z6153 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3337,Z7008,Z3337,Z3337⟩⟩,⟨⟨(R u77 Z647 77),Z4391,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1606 96),Z5360,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2515 113),(R Z6428 u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3566,(R Z7167 u119 119),Z3566,Z3566⟩⟩,⟨⟨Z1005,Z4590,Z1005,Z1005⟩,⟨Z1834,Z5576,Z1834,Z1834⟩,⟨Z2865,(R Z6717 u82 82),Z2865,Z2865⟩,⟨Z3816,(R (R Z7380 u41 41) u105 105),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z185,Z4047,(R (R Z7627 u83 83) u119 119),Z185⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4870,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2159 u41 41),Z5990,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3163,Z6873,Z3163,Z3163⟩⟩,⟨⟨Z386,Z4262,(R Z7851 u119 119),Z386⟩,⟨(R u21 Z1471 21),Z5176,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2402 48),(R (R (R Z6206 u41 41) u74 74) u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3417,(R (R Z7049 u74 74) u119 119),Z3417,Z3417⟩⟩,⟨⟨(R Z695 u13 13),Z4430,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1649 96),Z5424,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2648,Z6532,Z2648,Z2648⟩,⟨Z3641,(R (R Z7218 u74 74) u83 83),Z3641,Z3641⟩⟩,⟨⟨(R u21 Z1056 21),Z4638,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R Z1865 u108 108),Z5669,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2962,(R (R Z6750 u74 74) u82 82),Z2962,Z2962⟩,⟨Z3848,(R (R Z7498 u82 82) u83 83),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z263,Z4094,(R (R Z7716 u41 41) u105 105),Z263⟩,⟨Z1333,Z4924,Z1333,Z1333⟩,⟨Z2235,Z6040,Z2235,Z2235⟩,⟨Z3235,(R Z6907 u74 74),Z3235,Z3235⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4311,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1532 32),Z5215,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2434 112),(R Z6276 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3462,(R Z7093 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u77 Z764 77),Z4490,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5498,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2680,Z6598,Z2680,Z2680⟩,⟨Z3688,(R (R (R (R Z7274 u41 41) u74 74) u105 105) u119 119),Z3688,Z3688⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4691,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z1948 u37 37),Z5749,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z3018,(R Z6775 u119 119),Z3018,Z3018⟩,⟨Z3873,(R (R (R Z7532 u41 41) u82 82) u105 105),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4154,(R Z7755 u119 119),(R Z296 u69 69)⟩,⟨Z1383,Z4979,Z1383,Z1383⟩,⟨Z2295,(R Z6085 u119 119),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6957 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z550,Z4351,Z550,Z550⟩,⟨(R u32 Z1574 32),Z5261,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2476 112),(R Z6378 u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3506,Z7125,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4542,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5537,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R Z2755 u50 50),(R Z6660 u119 119),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3762,(R Z7326 u83 83),Z3762,Z3762⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4733,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u101 Z2007 101),Z5816,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z3075,(R Z6808 u83 83),Z3075,Z3075⟩,⟨Z3927,(R (R Z7558 u82 82) u118 118),Z3927,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4010,(R (R Z7601 u83 83) u119 119),Z159⟩,⟨(R u96 Z1238 96),Z4774,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2064 112),Z5930,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3133,(R Z6851 u118 118),Z3133,Z3133⟩⟩,⟨⟨Z353,Z4226,(R (R Z7822 u41 41) u105 105),Z353⟩,⟨(R u32 Z1432 32),Z5088,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2375 112),Z6160,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3352,(R (R Z7019 u41 41) u105 105),Z3352,Z3352⟩⟩,⟨⟨(R u77 Z654 77),Z4399,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1629 32),Z5378,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2550 113),(R (R Z6434 u83 83) u119 119),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3614,(R (R Z7175 u74 74) u83 83),Z3614,Z3614⟩⟩,⟨⟨Z1034,Z4603,Z1034,Z1034⟩,⟨Z1843,Z5585,Z1843,Z1843⟩,⟨(R (R Z2888 u118 118) u119 119),Z6725,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3821,(R Z7392 u119 119),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4062,(R Z7632 u83 83),(R Z189 u67 67)⟩,⟨Z1302,Z4904,Z1302,Z1302⟩,⟨(R (R (R Z2184 u74 74) u105 105) u108 108),Z6005,(R (R (R Z2184 u74 74) u105 105) u108 108),(R (R (R Z2184 u74 74) u105 105) u108 108)⟩,⟨Z3182,(R Z6879 u119 119),Z3182,Z3182⟩⟩,⟨⟨Z400,Z4275,Z400,Z400⟩,⟨(R u21 Z1484 21),Z5192,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2406 48),(R (R Z6216 u74 74) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3432,Z7059,Z3432,Z3432⟩⟩,⟨⟨(R u77 Z707 77),Z4446,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1653 96),Z5436,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2664,(R Z6550 u118 118),Z2664,Z2664⟩,⟨Z3651,(R (R (R Z7223 u74 74) u83 83) u119 119),Z3651,Z3651⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4647,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z1870 u108 108),Z5687,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2984,(R Z6758 u74 74),Z2984,Z2984⟩,⟨Z3855,(R Z7513 u82 82),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4110,Z7721,(R Z272 u2 2)⟩,⟨(R Z1356 u74 74),Z4930,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R Z2239 u105 105) u108 108),(R Z6050 u83 83),(R (R Z2239 u105 105) u108 108),(R (R Z2239 u105 105) u108 108)⟩,⟨(R Z3258 u119 119),(R (R Z6912 u74 74) u118 118),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z519,Z4322,Z519,Z519⟩,⟨(R u96 Z1546 96),Z5222,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2453,Z6292,Z2453,Z2453⟩,⟨Z3467,(R (R (R Z7100 u41 41) u83 83) u105 105),Z3467,Z3467⟩⟩,⟨⟨Z777,Z4506,Z777,Z777⟩,⟨Z1751,Z5504,Z1751,Z1751⟩,⟨(R u49 Z2692 49),(R (R (R Z6633 u41 41) u105 105) u118 118),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3716,(R (R Z7284 u74 74) u118 118),Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4707,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u101 Z1955 101),Z5760,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z3032,(R (R Z6793 u82 82) u83 83),Z3032,Z3032⟩,⟨Z3878,(R Z7538 u82 82),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z300,Z4166,(R Z7764 u119 119),Z300⟩,⟨Z1402,Z4996,Z1402,Z1402⟩,⟨(R u101 Z2329 101),Z6098,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3320,(R (R Z6966 u83 83) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R Z564 u67 67),Z4359,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1578 32),Z5312,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2484 112),(R (R Z6388 u82 82) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3519,(R Z7141 u119 119),Z3519,Z3519⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4551,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1799,Z5541,Z1799,Z1799⟩,⟨Z2789,(R (R Z6673 u118 118) u119 119),Z2789,Z2789⟩,⟨Z3767,Z7344,Z3767,Z3767⟩⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4737,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u101 Z2018 101),Z5834,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z3082,(R (R Z6813 u83 83) u118 118),Z3082,Z3082⟩,⟨Z3971,(R (R Z7562 u82 82) u119 119),Z3971,Z3971⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3982,(R Z7579 u83 83),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1210 32),Z4744,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2035 48),Z5857,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3103 u108 108),Z6829,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z320,Z4187,(R (R Z7779 u41 41) u105 105),Z320⟩,⟨(R Z1411 u83 83),Z5020,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u101 (R u77 Z2341 77) 101),(R Z6119 u83 83),(R u101 (R u77 Z2341 77) 101),(R u101 (R u77 Z2341 77) 101)⟩,⟨Z3325,(R (R Z6994 u41 41) u105 105),Z3325,Z3325⟩⟩,⟨⟨Z590,Z4370,Z590,Z590⟩,⟨(R u96 Z1599 96),Z5334,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2506 113),(R Z6410 u83 83),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3528,(R (R Z7155 u41 41) u105 105),Z3528,Z3528⟩⟩,⟨⟨Z990,Z4574,Z990,Z990⟩,⟨(R (R Z1817 u67 67) u97 97),Z5557,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2807,(R Z6696 u119 119),Z2807,Z2807⟩,⟨Z3793,(R (R Z7355 u41 41) u105 105),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z178,Z4026,(R (R (R Z7615 u41 41) u83 83) u105 105),Z178⟩,⟨(R u96 Z1247 96),Z4782,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2073 112),(R Z5964 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3146,(R (R Z6866 u41 41) u105 105),Z3146,Z3146⟩⟩,⟨⟨Z366,Z4242,(R (R (R Z7827 u41 41) u105 105) u119 119),Z366⟩,⟨(R u96 Z1450 96),Z5128,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2386 112),(R (R Z6180 u74 74) u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3392,(R Z7029 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4411,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u32 Z1642 32),Z5405,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2604 113),(R (R Z6506 u41 41) u105 105),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,(R (R (R (R Z7208 u41 41) u74 74) u82 82) u105 105),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4618,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1850,Z5649,Z1850,Z1850⟩,⟨(R u113 Z2928 113),(R Z6735 u83 83),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3828,(R (R Z7490 u82 82) u83 83),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4071,Z7699,(R u21 (R u1 Z200 1) 21)⟩,⟨Z1309,Z4912,Z1309,Z1309⟩,⟨Z2208,Z6020,Z2208,Z2208⟩,⟨(R Z3206 u118 118),Z6890,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4294,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R Z1514 u85 85),Z5200,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2411 48),(R Z6238 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3439,(R Z7084 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R Z746 u13 13),Z4462,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1658 96),Z5464,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2673,(R (R Z6574 u41 41) u105 105),Z2673,Z2673⟩,⟨Z3660,(R (R Z7243 u74 74) u118 118),Z3660,Z3660⟩⟩,⟨⟨Z1095,Z4670,Z1095,Z1095⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z5706,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2996,(R Z6766 u83 83),Z2996,Z2996⟩,⟨Z3862,(R Z7519 u82 82),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z288,Z4130,(R (R Z7734 u41 41) u105 105),Z288⟩,⟨Z1371,Z4955,Z1371,Z1371⟩,⟨(R u48 Z2249 48),(R (R Z6073 u41 41) u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6948 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4334,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z5236,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2460 48),(R Z6361 u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3495,(R Z7105 u83 83),Z3495,Z3495⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4522,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1760 u97 97),Z5514,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2742,(R (R Z6642 u41 41) u105 105),Z2742,Z2742⟩,⟨Z3739,(R Z7314 u82 82),Z3739,Z3739⟩⟩,⟨⟨(R u21 Z1159 21),Z4718,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1977,Z5787,Z1977,Z1977⟩,⟨Z3047,(R Z6800 u82 82),Z3047,Z3047⟩,⟨Z3884,(R (R (R Z7550 u41 41) u82 82) u105 105),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3991,(R (R Z7584 u83 83) u119 119),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u32 Z1218 32),Z4758,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2044 48),Z5864,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3109,(R Z6835 u119 119),Z3109,Z3109⟩⟩,⟨⟨Z335,Z4199,Z7784,Z335⟩,⟨(R u32 Z1418 32),Z5055,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2351 48),(R (R Z6144 u41 41) u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3331,(R (R Z7002 u41 41) u105 105),Z3331,Z3331⟩⟩,⟨⟨(R Z616 u108 108),Z4386,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u96 Z1603 96),Z5342,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2511 113),(R (R (R Z6424 u41 41) u83 83) u105 105),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3560,Z7161,Z3560,Z3560⟩⟩,⟨⟨Z998,Z4582,Z998,Z998⟩,⟨Z1821,Z5565,Z1821,Z1821⟩,⟨Z2840,Z6708,Z2840,Z2840⟩,⟨Z3810,(R (R Z7377 u41 41) u105 105),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z182,Z4035,(R Z7620 u83 83),Z182⟩,⟨(R (R Z1275 u9 9) u17 17),Z4848,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2155,(R Z5977 u83 83),Z2155,Z2155⟩,⟨Z3156,(R Z6870 u119 119),Z3156,Z3156⟩⟩,⟨⟨Z380,Z4254,(R Z7837 u119 119),Z380⟩,⟨(R u96 Z1457 96),Z5158,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2390 112),(R Z6194 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3397,(R Z7042 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4419,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u96 Z1646 96),Z5416,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2645,(R Z6520 u119 119),Z2645,Z2645⟩,⟨Z3635,(R (R Z7212 u74 74) u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u21 Z1046 21),Z4631,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1857,Z5662,Z1857,Z1857⟩,⟨Z2946,Z6742,Z2946,Z2946⟩,⟨Z3832,(R (R Z7495 u82 82) u83 83),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z257,Z4083,(R (R (R Z7713 u41 41) u105 105) u118 118),Z257⟩,⟨Z1317,Z4921,Z1317,Z1317⟩,⟨Z2232,(R Z6035 u74 74),Z2232,Z2232⟩,⟨Z3222,Z6899,Z3222,Z3222⟩⟩,⟨⟨Z472,Z4303,Z472,Z472⟩,⟨(R u32 Z1523 32),Z5211,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2431 112),(R (R Z6266 u41 41) u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3455,(R (R Z7090 u82 82) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u77 Z761 77),Z4478,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1723,Z5486,Z1723,Z1723⟩,⟨Z2677,(R Z6586 u119 119),Z2677,Z2677⟩,⟨Z3680,(R (R Z7261 u74 74) u119 119),Z3680,Z3680⟩⟩,⟨⟨(R u21 Z1105 21),Z4682,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1924,Z5730,Z1924,Z1924⟩,⟨Z3005,(R (R Z6772 u41 41) u105 105),Z3005,Z3005⟩,⟨Z3868,(R Z7528 u82 82),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z293,Z4142,(R (R Z7751 u41 41) u105 105),Z293⟩,⟨Z1376,Z4964,Z1376,Z1376⟩,⟨(R u48 Z2259 48),Z6080,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6954 u82 82) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z544,Z4342,Z544,Z544⟩,⟨(R u96 Z1561 96),Z5248,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z6374 u41 41) u82 82) u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3501,Z7122,Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4535,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,Z5529,Z1765,Z1765⟩,⟨Z2749,(R (R Z6650 u41 41) u105 105),Z2749,Z2749⟩,⟨Z3759,(R Z7318 u82 82),Z3759,Z3759⟩⟩,⟨⟨(R u21 Z1164 21),Z4727,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2001 u37 37),Z5809,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z3051,(R Z6804 u82 82),Z3051,Z3051⟩,⟨Z3915,(R Z7555 u82 82),Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4002,(R (R (R Z7598 u41 41) u83 83) u105 105),(R (R Z87 u74 74) u82 82)⟩,⟨(R u96 Z1232 96),Z4770,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2050 48),Z5871,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3130 u57 57),Z6847,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4214,(R (R (R Z7819 u41 41) u105 105) u119 119),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1425 32),Z5064,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2362 48),(R Z6154 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3339,(R (R Z7016 u41 41) u105 105),Z3339,Z3339⟩⟩,⟨⟨(R u77 Z648 77),Z4394,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1607 96),Z5362,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2517 113),(R (R Z6429 u83 83) u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3572,(R Z7168 u119 119),Z3572,Z3572⟩⟩,⟨⟨Z1010,Z4594,Z1010,Z1010⟩,⟨Z1839,Z5581,Z1839,Z1839⟩,⟨Z2866,(R Z6718 u83 83),Z2866,Z2866⟩,⟨Z3817,(R (R Z7381 u41 41) u105 105),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z186,Z4050,(R (R Z7628 u83 83) u119 119),Z186⟩,⟨Z1281,Z4875,Z1281,Z1281⟩,⟨Z2162,(R (R Z6001 u41 41) u105 105),Z2162,Z2162⟩,⟨Z3167,(R (R Z6874 u118 118) u119 119),Z3167,Z3167⟩⟩,⟨⟨Z389,Z4266,Z389,Z389⟩,⟨(R u21 Z1475 21),Z5182,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u48 Z2403 48),(R (R (R Z6208 u41 41) u74 74) u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3420,(R Z7050 u74 74),Z3420,Z3420⟩⟩,⟨⟨Z697,Z4434,Z697,Z697⟩,⟨(R u96 Z1650 96),Z5427,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6541 u41 41) u105 105),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3642,(R (R (R (R Z7220 u41 41) u74 74) u83 83) u105 105),Z3642,Z3642⟩⟩,⟨⟨(R u21 Z1057 21),Z4642,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z1866 u108 108),Z5671,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2965,(R (R Z6751 u74 74) u83 83),Z2965,Z2965⟩,⟨Z3849,(R (R Z7499 u82 82) u83 83),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z267,Z4098,(R (R Z7717 u41 41) u105 105),Z267⟩,⟨Z1337,Z4926,Z1337,Z1337⟩,⟨(R (R Z2236 u105 105) u108 108),(R Z6045 u82 82),(R (R Z2236 u105 105) u108 108),(R (R Z2236 u105 105) u108 108)⟩,⟨Z3236,(R Z6908 u74 74),Z3236,Z3236⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4314,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1533 32),Z5218,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2435 112),(R Z6280 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3463,(R Z7096 u83 83),Z3463,Z3463⟩⟩,⟨⟨(R u77 Z765 77),Z4494,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5499,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u49 Z2682 49),Z6600,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3707,(R (R (R Z7275 u41 41) u74 74) u105 105),Z3707,Z3707⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4695,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1950,Z5752,Z1950,Z1950⟩,⟨(R (R Z3021 u51 51) u57 57),Z6776,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3874,(R (R Z7534 u82 82) u118 118),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4155,Z7757,(R Z297 u69 69)⟩,⟨Z1385,Z4981,Z1385,Z1385⟩,⟨(R (R Z2316 u37 37) u41 41),(R Z6086 u119 119),(R (R Z2316 u37 37) u41 41),(R (R Z2316 u37 37) u41 41)⟩,⟨Z3317,(R Z6958 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R Z559 u67 67),Z4354,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1575 32),Z5269,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2478 112),(R Z6380 u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3510,(R (R Z7130 u41 41) u105 105),Z3510,Z3510⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4546,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5538,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R Z2756 u50 50),Z6664,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3763,(R (R Z7328 u83 83) u119 119),Z3763,Z3763⟩⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4734,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z2010,Z5830,Z2010,Z2010⟩,⟨Z3077,(R Z6809 u83 83),Z3077,Z3077⟩,⟨Z3943,(R (R Z7559 u82 82) u118 118),Z3943,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4014,(R Z7603 u83 83),Z160⟩,⟨(R u96 Z1241 96),Z4775,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2065 112),Z5954,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3134,Z6855,Z3134,Z3134⟩⟩,⟨⟨Z354,Z4230,(R (R (R (R Z7823 u41 41) u105 105) u118 118) u119 119),Z354⟩,⟨(R u96 Z1440 96),Z5089,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2376 112),Z6164,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3375,(R (R Z7020 u41 41) u105 105),Z3375,Z3375⟩⟩,⟨⟨(R u77 Z656 77),Z4403,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u32 Z1630 32),Z5381,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2551 113),(R (R Z6436 u83 83) u119 119),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3615,(R (R (R Z7181 u41 41) u74 74) u105 105),Z3615,Z3615⟩⟩,⟨⟨Z1035,Z4606,Z1035,Z1035⟩,⟨Z1844,Z5586,Z1844,Z1844⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z6726 u118 118),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3823,(R Z7393 u119 119),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4063,Z7688,(R Z190 u67 67)⟩,⟨Z1304,Z4906,Z1304,Z1304⟩,⟨(R (R (R Z2185 u74 74) u105 105) u108 108),Z6008,(R (R (R Z2185 u74 74) u105 105) u108 108),(R (R (R Z2185 u74 74) u105 105) u108 108)⟩,⟨Z3184,(R Z6880 u119 119),Z3184,Z3184⟩⟩,⟨⟨Z401,Z4278,Z401,Z401⟩,⟨(R Z1489 u13 13),Z5193,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2407 48),(R (R Z6220 u74 74) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3433,(R (R Z7061 u41 41) u105 105),Z3433,Z3433⟩⟩,⟨⟨(R Z723 u74 74),Z4450,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1654 96),Z5450,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2668,(R Z6552 u118 118),Z2668,Z2668⟩,⟨Z3653,(R (R Z7224 u74 74) u83 83),Z3653,Z3653⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4650,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u101 Z1899 101),Z5692,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2985,(R Z6761 u74 74),Z2985,Z2985⟩,⟨Z3858,(R (R (R Z7515 u41 41) u82 82) u105 105),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z284,Z4114,(R Z7724 u118 118),Z284⟩,⟨(R (R Z1357 u74 74) u82 82),Z4938,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R Z2240 u108 108),Z6058,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3260,(R Z6918 u82 82),Z3260,Z3260⟩⟩,⟨⟨Z522,Z4326,Z522,Z522⟩,⟨(R u96 Z1547 96),Z5225,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2456 48),(R (R Z6349 u82 82) u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3488,(R Z7101 u83 83),Z3488,Z3488⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4510,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1753,Z5505,Z1753,Z1753⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R (R Z6634 u41 41) u105 105) u118 118),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3719,(R (R Z7307 u82 82) u83 83),Z3719,Z3719⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4710,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u101 Z1957 101),Z5775,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z3035,(R Z6795 u82 82),Z3035,Z3035⟩,⟨Z3879,(R (R (R Z7546 u41 41) u82 82) u105 105),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z302,Z4174,(R Z7765 u119 119),Z302⟩,⟨(R Z1407 u83 83),Z5001,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u101 (R u77 Z2330 77) 101),(R Z6104 u74 74),(R u101 (R u77 Z2330 77) 101),(R u101 (R u77 Z2330 77) 101)⟩,⟨Z3321,(R (R Z6967 u83 83) u119 119),Z3321,Z3321⟩⟩,⟨⟨Z565,Z4362,Z565,Z565⟩,⟨(R u32 Z1579 32),Z5329,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2485 112),(R Z6392 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3521,Z7143,Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4558,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1812 u97 97),Z5543,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2790,(R (R Z6676 u118 118) u119 119),Z2790,Z2790⟩,⟨Z3769,(R (R Z7346 u41 41) u105 105),Z3769,Z3769⟩⟩,⟨⟨Z1201,Z4738,Z1201,Z1201⟩,⟨Z2021,Z5837,Z2021,Z2021⟩,⟨Z3087,(R (R Z6814 u83 83) u119 119),Z3087,Z3087⟩,⟨Z3974,(R (R Z7563 u82 82) u119 119),Z3974,Z3974⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3986,(R (R (R Z7581 u41 41) u83 83) u105 105),(R u65 Z21 65)⟩,⟨(R u32 Z1212 32),Z4746,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2038 48),Z5859,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3104 u108 108),Z6830,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R Z323 u3 3),Z4190,(R (R Z7780 u41 41) u105 105),(R Z323 u3 3)⟩,⟨(R Z1412 u83 83),Z5028,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2348,(R Z6120 u83 83),Z2348,Z2348⟩,⟨Z3326,(R Z6996 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z591,Z4374,Z591,Z591⟩,⟨(R u96 Z1600 96),Z5336,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2507 113),(R Z6414 u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3553,(R (R Z7156 u41 41) u105 105),Z3553,Z3553⟩⟩,⟨⟨Z991,Z4575,Z991,Z991⟩,⟨Z1818,Z5562,Z1818,Z1818⟩,⟨(R Z2809 u51 51),(R Z6698 u119 119),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3794,(R (R Z7363 u41 41) u105 105),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z179,Z4030,(R (R (R Z7616 u41 41) u83 83) u105 105),Z179⟩,⟨Z1250,Z4789,Z1250,Z1250⟩,⟨(R u112 Z2074 112),Z5966,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3147,(R (R Z6867 u41 41) u105 105),Z3147,Z3147⟩⟩,⟨⟨Z377,Z4246,(R (R (R Z7828 u41 41) u105 105) u119 119),Z377⟩,⟨(R u96 Z1451 96),Z5132,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2387 112),(R (R Z6182 u74 74) u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3393,(R Z7030 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4414,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u96 Z1643 96),Z5407,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2615 113),(R (R Z6508 u41 41) u105 105),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3620,(R (R Z7209 u74 74) u82 82),Z3620,Z3620⟩⟩,⟨⟨(R Z1041 u82 82),Z4619,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1851,Z5652,Z1851,Z1851⟩,⟨(R u113 Z2930 113),Z6737,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3829,(R (R Z7491 u82 82) u83 83),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4074,(R Z7700 u118 118),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1312,Z4913,Z1312,Z1312⟩,⟨Z2209,Z6026,Z2209,Z2209⟩,⟨(R Z3208 u118 118),(R (R Z6894 u41 41) u105 105),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4298,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1519,Z5202,Z1519,Z1519⟩,⟨(R u112 Z2428 112),(R Z6240 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3451,(R Z7085 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R Z747 u13 13),Z4466,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5476,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2674,(R (R Z6576 u41 41) u105 105),Z2674,Z2674⟩,⟨Z3672,(R Z7245 u74 74),Z3672,Z3672⟩⟩,⟨⟨(R u21 Z1100 21),Z4671,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 (R (R Z1920 u69 69) u97 97) 101),Z5707,(R u101 (R (R Z1920 u69 69) u97 97) 101),(R u101 (R (R Z1920 u69 69) u97 97) 101)⟩,⟨Z2997,Z6768,Z2997,Z2997⟩,⟨Z3863,(R Z7521 u82 82),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z289,Z4131,(R (R Z7748 u41 41) u105 105),Z289⟩,⟨Z1372,Z4956,Z1372,Z1372⟩,⟨(R u48 Z2253 48),(R (R Z6074 u41 41) u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6950 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z539,Z4335,Z539,Z539⟩,⟨(R u96 Z1558 96),Z5237,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2464 48),(R Z6362 u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3496,Z7118,Z3496,Z3496⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4523,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1761 u97 97),Z5521,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2743,(R (R Z6644 u41 41) u105 105),Z2743,Z2743⟩,⟨Z3741,(R (R Z7315 u82 82) u118 118),Z3741,Z3741⟩⟩,⟨⟨(R u21 Z1160 21),Z4719,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1996,Z5788,Z1996,Z1996⟩,⟨Z3048,(R (R Z6801 u82 82) u118 118),Z3048,Z3048⟩,⟨Z3885,(R (R (R Z7551 u41 41) u82 82) u105 105),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3994,(R (R (R Z7590 u41 41) u83 83) u105 105),(R u65 Z62 65)⟩,⟨(R u32 Z1219 32),Z4762,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2045 48),Z5865,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3115,Z6836,Z3115,Z3115⟩⟩,⟨⟨Z336,Z4202,Z7785,Z336⟩,⟨(R u32 Z1419 32),Z5056,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2359 48),Z6148,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3333,(R Z7004 u118 118),Z3333,Z3333⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4387,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u96 Z1604 96),Z5353,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2512 113),(R Z6425 u83 83),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3561,(R (R Z7163 u118 118) u119 119),Z3561,Z3561⟩⟩,⟨⟨Z999,Z4586,Z999,Z999⟩,⟨Z1822,Z5573,Z1822,Z1822⟩,⟨Z2841,Z6712,Z2841,Z2841⟩,⟨Z3811,(R (R (R Z7378 u41 41) u105 105) u118 118),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z183,Z4043,(R Z7621 u83 83),Z183⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4860,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2156,(R Z5978 u83 83),Z2156,Z2156⟩,⟨Z3157,Z6871,Z3157,Z3157⟩⟩,⟨⟨Z382,Z4255,(R Z7838 u119 119),Z382⟩,⟨(R u96 Z1458 96),Z5163,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2399,(R Z6200 u74 74),Z2399,Z2399⟩,⟨Z3399,(R (R (R Z7046 u41 41) u74 74) u105 105),Z3399,Z3399⟩⟩,⟨⟨Z671,Z4422,Z671,Z671⟩,⟨(R u96 Z1647 96),Z5417,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2646,Z6524,Z2646,Z2646⟩,⟨Z3637,(R (R Z7214 u74 74) u82 82),Z3637,Z3637⟩⟩,⟨⟨(R u21 Z1050 21),Z4634,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1860,Z5666,Z1860,Z1860⟩,⟨Z2958,(R Z6744 u119 119),Z2958,Z2958⟩,⟨Z3842,(R (R (R Z7496 u82 82) u83 83) u118 118),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z261,Z4086,(R (R (R Z7714 u41 41) u105 105) u119 119),Z261⟩,⟨Z1327,Z4922,Z1327,Z1327⟩,⟨Z2233,(R Z6036 u74 74),Z2233,Z2233⟩,⟨Z3223,(R (R Z6903 u74 74) u82 82),Z3223,Z3223⟩⟩,⟨⟨Z475,Z4306,Z475,Z475⟩,⟨(R u32 Z1530 32),Z5212,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2432 112),(R (R Z6268 u41 41) u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3456,(R (R Z7091 u82 82) u119 119),Z3456,Z3456⟩⟩,⟨⟨(R u77 Z762 77),Z4482,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R Z1733 u50 50),Z5487,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨Z2678,(R Z6588 u119 119),Z2678,Z2678⟩,⟨Z3683,(R (R (R Z7272 u41 41) u74 74) u105 105),Z3683,Z3683⟩⟩,⟨⟨Z1114,Z4686,Z1114,Z1114⟩,⟨Z1943,Z5731,Z1943,Z1943⟩,⟨Z3006,Z6773,Z3006,Z3006⟩,⟨Z3869,(R Z7529 u82 82),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4147,(R (R Z7752 u41 41) u105 105),(R Z294 u69 69)⟩,⟨Z1378,Z4965,Z1378,Z1378⟩,⟨(R u48 Z2260 48),(R Z6081 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6955 u82 82) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z545,Z4346,Z545,Z545⟩,⟨Z1572,Z5258,Z1572,Z1572⟩,⟨(R u112 Z2474 112),(R (R (R Z6376 u41 41) u82 82) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3503,(R Z7123 u118 118),Z3503,Z3503⟩⟩,⟨⟨Z894,Z4538,Z894,Z894⟩,⟨Z1770,Z5533,Z1770,Z1770⟩,⟨Z2750,(R (R Z6652 u41 41) u105 105),Z2750,Z2750⟩,⟨Z3760,(R Z7319 u82 82),Z3760,Z3760⟩⟩,⟨⟨Z1167,Z4730,Z1167,Z1167⟩,⟨Z2002,Z5813,Z2002,Z2002⟩,⟨Z3054,(R Z6805 u82 82),Z3054,Z3054⟩,⟨Z3919,(R Z7556 u82 82),Z3919,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4006,(R Z7599 u83 83),Z141⟩,⟨(R u96 Z1235 96),Z4771,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2058 112),Z5872,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3131 u57 57),(R (R Z6849 u41 41) u105 105),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4218,(R (R Z7820 u41 41) u105 105),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1426 32),Z5074,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2363 48),(R Z6155 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3341,(R (R (R Z7017 u41 41) u105 105) u118 118),Z3341,Z3341⟩⟩,⟨⟨(R u77 Z650 77),Z4395,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u96 Z1608 96),Z5375,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2519 113),(R (R Z6432 u83 83) u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3596,(R Z7169 u119 119),Z3596,Z3596⟩⟩,⟨⟨Z1014,Z4598,Z1014,Z1014⟩,⟨Z1840,Z5582,Z1840,Z1840⟩,⟨Z2885,Z6720,Z2885,Z2885⟩,⟨Z3818,(R (R Z7382 u41 41) u105 105),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z187,Z4054,(R (R Z7629 u83 83) u119 119),Z187⟩,⟨Z1287,Z4900,Z1287,Z1287⟩,⟨Z2179,(R (R Z6002 u41 41) u105 105),Z2179,Z2179⟩,⟨Z3180,(R Z6876 u118 118),Z3180,Z3180⟩⟩,⟨⟨Z391,Z4270,Z391,Z391⟩,⟨(R u21 Z1477 21),Z5189,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2404 48),(R Z6209 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3424,(R Z7054 u82 82),Z3424,Z3424⟩⟩,⟨⟨(R u77 Z705 77),Z4438,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1651 96),Z5429,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6542 u41 41) u105 105),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3644,(R (R Z7221 u74 74) u83 83),Z3644,Z3644⟩⟩,⟨⟨(R u21 Z1058 21),Z4643,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R Z1868 u108 108),Z5679,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6753 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3852,(R (R Z7500 u82 82) u83 83),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4102,(R Z7719 u119 119),(R Z268 u2 2)⟩,⟨(R (R Z1354 u74 74) u82 82),Z4927,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R (R Z2237 u105 105) u108 108),(R Z6046 u82 82),(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,⟨Z3249,(R (R (R Z6910 u41 41) u74 74) u105 105),Z3249,Z3249⟩⟩,⟨⟨Z512,Z4315,Z512,Z512⟩,⟨(R u32 Z1534 32),Z5219,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2436 112),Z6284,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3464,(R Z7097 u83 83),Z3464,Z3464⟩⟩,⟨⟨Z768,Z4498,Z768,Z768⟩,⟨Z1749,Z5501,Z1749,Z1749⟩,⟨(R u49 Z2686 49),(R (R Z6630 u41 41) u105 105),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3708,(R (R (R Z7277 u41 41) u74 74) u105 105),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4703,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u101 Z1951 101),Z5757,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6777,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3875,(R (R Z7535 u82 82) u119 119),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4158,(R (R Z7759 u118 118) u119 119),(R Z298 u69 69)⟩,⟨Z1390,Z4985,Z1390,Z1390⟩,⟨(R (R Z2318 u13 13) u41 41),Z6092,(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨Z3318,(R (R (R Z6964 u41 41) u83 83) u105 105),Z3318,Z3318⟩⟩,⟨⟨(R Z560 u67 67),Z4355,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1576 32),Z5271,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2479 112),(R (R Z6381 u82 82) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3515,(R Z7133 u119 119),Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4547,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z5539,Z1796,Z1796⟩,⟨(R Z2757 u50 50),Z6668,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3764,(R Z7329 u83 83),Z3764,Z3764⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4735,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u101 Z2014 101),Z5831,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z3078,(R (R (R Z6811 u41 41) u83 83) u105 105),Z3078,Z3078⟩,⟨Z3947,(R (R Z7560 u82 82) u118 118),Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4015,(R (R (R Z7612 u41 41) u83 83) u105 105),Z161⟩,⟨(R u96 Z1242 96),Z4777,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2067 112),Z5956,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3135,(R (R Z6863 u41 41) u105 105),Z3135,Z3135⟩⟩,⟨⟨Z356,Z4234,(R (R (R Z7824 u41 41) u105 105) u118 118),Z356⟩,⟨(R u96 Z1444 96),Z5101,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2377 112),Z6168,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3378,(R (R Z7021 u41 41) u105 105),Z3378,Z3378⟩⟩,⟨⟨(R u77 Z657 77),Z4406,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u32 Z1633 32),Z5389,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2556 113),(R Z6440 u83 83),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3616,(R (R Z7184 u74 74) u119 119),Z3616,Z3616⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4607,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1845,Z5592,Z1845,Z1845⟩,⟨(R Z2892 u118 118),(R Z6731 u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3825,(R Z7394 u119 119),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4066,(R (R Z7690 u41 41) u105 105),(R Z191 u67 67)⟩,⟨Z1305,Z4907,Z1305,Z1305⟩,⟨(R (R (R Z2186 u74 74) u105 105) u108 108),(R Z6010 u118 118),(R (R (R Z2186 u74 74) u105 105) u108 108),(R (R (R Z2186 u74 74) u105 105) u108 108)⟩,⟨Z3190,Z6883,Z3190,Z3190⟩⟩,⟨⟨Z403,Z4282,Z403,Z403⟩,⟨(R u77 Z1498 77),Z5194,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u48 Z2408 48),(R Z6224 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3434,(R Z7064 u119 119),Z3434,Z3434⟩⟩,⟨⟨Z724,Z4454,Z724,Z724⟩,⟨(R u96 Z1655 96),Z5453,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2670,(R Z6553 u119 119),Z2670,Z2670⟩,⟨Z3654,(R (R Z7225 u74 74) u83 83),Z3654,Z3654⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z4658,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u101 Z1900 101),Z5701,(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨Z2993,(R Z6762 u74 74),Z2993,Z2993⟩,⟨Z3859,(R Z7516 u82 82),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z285,Z4118,(R Z7728 u119 119),Z285⟩,⟨(R (R Z1358 u74 74) u82 82),Z4942,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u48 Z2243 48),Z6061,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3261 u119 119),(R (R Z6925 u41 41) u105 105),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z531,Z4327,Z531,Z531⟩,⟨(R u96 Z1548 96),Z5226,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2457 48),(R (R Z6350 u82 82) u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3489,(R (R Z7102 u83 83) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4511,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1755,Z5507,Z1755,Z1755⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R (R Z6636 u41 41) u105 105) u118 118),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3733,(R Z7310 u82 82),Z3733,Z3733⟩⟩,⟨⟨Z1148,Z4711,Z1148,Z1148⟩,⟨(R u101 Z1959 101),Z5776,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z3044,(R Z6796 u82 82),Z3044,Z3044⟩,⟨Z3880,(R (R (R (R Z7547 u41 41) u82 82) u105 105) u118 118),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z308,Z4175,(R (R Z7776 u41 41) u105 105),Z308⟩,⟨(R Z1408 u83 83),Z5012,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u101 Z2335 101),(R Z6115 u82 82),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3322,Z6982,Z3322,Z3322⟩⟩,⟨⟨Z567,Z4363,Z567,Z567⟩,⟨(R u32 Z1580 32),Z5330,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 (R Z2487 u108 108) 112),(R Z6394 u82 82),(R u112 (R Z2487 u108 108) 112),(R u112 (R Z2487 u108 108) 112)⟩,⟨Z3522,(R (R Z7152 u41 41) u105 105),Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4562,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5547,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2795,(R Z6680 u118 118),Z2795,Z2795⟩,⟨Z3771,(R Z7349 u119 119),Z3771,Z3771⟩⟩,⟨⟨(R u32 Z1203 32),Z4740,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2028 u119 119),Z5842,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3093,(R Z6815 u83 83),Z3093,Z3093⟩,⟨Z3975,(R Z7565 u82 82),Z3975,Z3975⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3987,(R Z7582 u83 83),(R u65 Z22 65)⟩,⟨(R u32 Z1215 32),Z4749,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),Z5861,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3105,(R (R Z6832 u41 41) u105 105),Z3105,Z3105⟩⟩,⟨⟨(R Z326 u3 3),Z4194,(R (R Z7781 u41 41) u105 105),(R Z326 u3 3)⟩,⟨Z1413,Z5046,Z1413,Z1413⟩,⟨(R u48 Z2349 48),Z6128,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3327,Z6999,Z3327,Z3327⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4378,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u96 Z1601 96),Z5337,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2508 113),(R Z6416 u83 83),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3555,(R (R Z7157 u41 41) u105 105),Z3555,Z3555⟩⟩,⟨⟨Z992,Z4578,Z992,Z992⟩,⟨Z1819,Z5563,Z1819,Z1819⟩,⟨(R Z2810 u51 51),(R Z6700 u119 119),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3799,Z7364,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z180,Z4031,(R (R (R Z7617 u41 41) u83 83) u105 105),Z180⟩,⟨Z1254,Z4807,Z1254,Z1254⟩,⟨(R u112 Z2076 112),(R Z5973 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3152,(R (R Z6868 u41 41) u105 105),Z3152,Z3152⟩⟩,⟨⟨Z378,Z4250,(R (R (R Z7829 u41 41) u105 105) u119 119),Z378⟩,⟨(R u96 Z1452 96),Z5137,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2388 112),(R (R Z6183 u74 74) u83 83),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3394,(R Z7032 u119 119),Z3394,Z3394⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4415,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u96 Z1644 96),Z5412,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2626 u83 83) u119 119),Z6509,(R (R Z2626 u83 83) u119 119),(R (R Z2626 u83 83) u119 119)⟩,⟨Z3632,(R (R (R Z7210 u74 74) u82 82) u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u21 Z1044 21),Z4622,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1854,Z5655,Z1854,Z1854⟩,⟨(R u113 Z2934 113),Z6739,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3830,(R (R Z7492 u82 82) u83 83),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z247,Z4078,(R Z7701 u119 119),Z247⟩,⟨Z1315,Z4917,Z1315,Z1315⟩,⟨(R Z2212 u41 41),Z6030,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨(R Z3210 u118 118),(R Z6896 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4299,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨(R u32 Z1520 32),Z5208,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2429 112),(R Z6242 u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3452,(R (R (R Z7088 u41 41) u82 82) u105 105),Z3452,Z3452⟩⟩,⟨⟨(R Z748 u13 13),Z4470,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5480,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2675,Z6580,Z2675,Z2675⟩,⟨Z3675,(R (R (R Z7250 u41 41) u74 74) u105 105),Z3675,Z3675⟩⟩,⟨⟨(R u21 Z1101 21),Z4674,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 (R (R Z1922 u69 69) u97 97) 101),Z5727,(R u101 (R (R Z1922 u69 69) u97 97) 101),(R u101 (R (R Z1922 u69 69) u97 97) 101)⟩,⟨Z2998,Z6769,Z2998,Z2998⟩,⟨Z3864,(R Z7522 u82 82),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z291,Z4134,(R (R (R Z7749 u41 41) u105 105) u118 118),Z291⟩,⟨Z1374,Z4957,Z1374,Z1374⟩,⟨(R u48 Z2254 48),(R (R Z6075 u41 41) u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z6952 u41 41) u82 82) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z541,Z4338,Z541,Z541⟩,⟨(R u96 Z1559 96),Z5239,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2469 48),(R Z6365 u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3498,Z7119,Z3498,Z3498⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4526,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1762 u97 97),Z5526,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2744,(R (R Z6646 u41 41) u105 105),Z2744,Z2744⟩,⟨Z3756,(R (R Z7316 u82 82) u119 119),Z3756,Z3756⟩⟩,⟨⟨(R u21 Z1161 21),Z4722,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z1998 u37 37),Z5800,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z3049,(R (R Z6802 u82 82) u119 119),Z3049,Z3049⟩,⟨Z3886,(R (R Z7553 u82 82) u119 119),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3995,(R (R Z7593 u83 83) u119 119),(R u65 Z65 65)⟩,⟨(R u32 Z1221 32),Z4768,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2047 48),Z5868,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3121,Z6837,Z3121,Z3121⟩⟩,⟨⟨Z346,Z4206,(R Z7792 u119 119),Z346⟩,⟨(R u32 Z1420 32),Z5058,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2360 48),(R Z6149 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3335,(R Z7005 u119 119),Z3335,Z3335⟩⟩,⟨⟨(R u77 Z645 77),Z4390,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u96 Z1605 96),Z5359,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2514 113),(R Z6426 u83 83),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3564,(R Z7166 u118 118),Z3564,Z3564⟩⟩,⟨⟨Z1001,Z4587,Z1001,Z1001⟩,⟨Z1828,Z5574,Z1828,Z1828⟩,⟨Z2864,(R Z6714 u74 74),Z2864,Z2864⟩,⟨Z3813,(R (R (R Z7379 u41 41) u105 105) u119 119),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z184,Z4046,(R (R (R Z7623 u83 83) u118 118) u119 119),Z184⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4861,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2157 u41 41),Z5986,(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨Z3158,Z6872,Z3158,Z3158⟩⟩,⟨⟨Z385,Z4258,(R Z7848 u118 118),Z385⟩,⟨Z1466,Z5164,Z1466,Z1466⟩,⟨Z2401,(R (R (R Z6205 u41 41) u74 74) u105 105),Z2401,Z2401⟩,⟨Z3412,(R (R Z7048 u74 74) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R Z694 u13 13),Z4426,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1648 96),Z5423,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2647,Z6528,Z2647,Z2647⟩,⟨Z3639,(R (R Z7216 u74 74) u83 83),Z3639,Z3639⟩⟩,⟨⟨(R u21 Z1052 21),Z4635,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z1863,Z5668,Z1863,Z1863⟩,⟨Z2959,Z6745,Z2959,Z2959⟩,⟨Z3847,(R (R (R Z7497 u82 82) u83 83) u119 119),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z262,Z4090,(R (R Z7715 u41 41) u105 105),Z262⟩,⟨Z1330,Z4923,Z1330,Z1330⟩,⟨Z2234,Z6038,Z2234,Z2234⟩,⟨Z3234,(R (R Z6904 u74 74) u83 83),Z3234,Z3234⟩⟩,⟨⟨Z478,Z4310,Z478,Z478⟩,⟨(R u32 Z1531 32),Z5213,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2433 112),Z6272,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3460,(R Z7092 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u77 Z763 77),Z4486,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5495,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2679,Z6596,Z2679,Z2679⟩,⟨Z3684,(R (R (R (R Z7273 u41 41) u74 74) u105 105) u118 118),Z3684,Z3684⟩⟩,⟨⟨Z1121,Z4690,Z1121,Z1121⟩,⟨(R Z1946 u37 37),Z5748,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z3009,(R Z6774 u118 118),Z3009,Z3009⟩,⟨Z3870,(R Z7530 u82 82),Z3870,Z3870⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4150,(R (R Z7753 u41 41) u105 105),(R Z295 u69 69)⟩,⟨Z1380,Z4972,Z1380,Z1380⟩,⟨(R u48 Z2261 48),(R Z6084 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6956 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z548,Z4347,Z548,Z548⟩,⟨(R u32 Z1573 32),Z5259,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2475 112),(R Z6377 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3505,(R Z7124 u119 119),Z3505,Z3505⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4539,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5534,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2754,(R Z6656 u118 118),Z2754,Z2754⟩,⟨Z3761,(R (R (R Z7325 u41 41) u83 83) u105 105),Z3761,Z3761⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4731,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u101 Z2004 101),Z5815,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z3073,(R Z6807 u83 83),Z3073,Z3073⟩,⟨Z3923,(R (R (R Z7557 u82 82) u118 118) u119 119),Z3923,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4007,(R (R Z7600 u83 83) u118 118),Z158⟩,⟨(R u96 Z1236 96),Z4773,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2061 112),Z5874,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3132,Z6850,Z3132,Z3132⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4222,(R (R Z7821 u41 41) u105 105),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1431 32),Z5078,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2364 48),(R Z6156 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3351,(R (R (R Z7018 u41 41) u105 105) u119 119),Z3351,Z3351⟩⟩,⟨⟨(R u77 Z651 77),Z4398,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u32 Z1627 32),Z5376,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z6433 u83 83) u119 119),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3613,(R (R Z7174 u74 74) u82 82),Z3613,Z3613⟩⟩,⟨⟨Z1015,Z4602,Z1015,Z1015⟩,⟨Z1841,Z5583,Z1841,Z1841⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R Z6724 u41 41) u105 105),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3820,Z7385,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4058,(R Z7630 u83 83),(R Z188 u67 67)⟩,⟨Z1301,Z4903,Z1301,Z1301⟩,⟨(R (R Z2183 u105 105) u108 108),(R (R Z6004 u41 41) u105 105),(R (R Z2183 u105 105) u108 108),(R (R Z2183 u105 105) u108 108)⟩,⟨Z3181,(R Z6878 u119 119),Z3181,Z3181⟩⟩,⟨⟨Z398,Z4274,Z398,Z398⟩,⟨(R u21 Z1481 21),Z5191,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2405 48),(R Z6212 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3427,(R Z7055 u83 83),Z3427,Z3427⟩⟩,⟨⟨(R u77 Z706 77),Z4442,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1652 96),Z5430,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6544 u41 41) u105 105),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3649,(R (R (R Z7222 u74 74) u83 83) u118 118),Z3649,Z3649⟩⟩,⟨⟨(R u21 Z1062 21),Z4646,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R Z1869 u108 108),Z5686,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z6757 u41 41) u74 74) u105 105),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3854,(R Z7512 u82 82),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4106,Z7720,(R Z270 u2 2)⟩,⟨(R Z1355 u82 82),Z4928,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R (R Z2238 u105 105) u108 108),(R Z6048 u82 82),(R (R Z2238 u105 105) u108 108),(R (R Z2238 u105 105) u108 108)⟩,⟨Z3250,(R Z6911 u74 74),Z3250,Z3250⟩⟩,⟨⟨Z518,Z4318,Z518,Z518⟩,⟨(R u32 Z1535 32),Z5220,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2437 112),Z6288,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3465,(R Z7098 u83 83),Z3465,Z3465⟩⟩,⟨⟨Z775,Z4502,Z775,Z775⟩,⟨Z1750,Z5502,Z1750,Z1750⟩,⟨(R u49 (R u21 Z2688 21) 49),(R (R Z6632 u41 41) u105 105),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3710,(R Z7280 u74 74),Z3710,Z3710⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4706,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z1954 101),Z5759,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z3031,Z6778,Z3031,Z3031⟩,⟨Z3877,(R Z7537 u82 82),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z299,Z4162,(R Z7761 u118 118),Z299⟩,⟨Z1398,Z4992,Z1398,Z1398⟩,⟨(R (R Z2319 u13 13) u37 37),Z6094,(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,⟨Z3319,(R Z6965 u83 83),Z3319,Z3319⟩⟩,⟨⟨(R Z562 u67 67),Z4358,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1577 32),Z5309,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2480 112),(R (R Z6384 u82 82) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3517,(R (R Z7138 u41 41) u105 105),Z3517,Z3517⟩⟩,⟨⟨Z941,Z4550,Z941,Z941⟩,⟨Z1797,Z5540,Z1797,Z1797⟩,⟨(R Z2759 u50 50),Z6672,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3765,(R Z7330 u83 83),Z3765,Z3765⟩⟩,⟨⟨(R (R Z1199 u83 83) u119 119),Z4736,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R u101 Z2016 101),Z5833,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z3080,(R Z6812 u83 83),Z3080,Z3080⟩,⟨Z3959,(R (R Z7561 u82 82) u119 119),Z3959,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4018,(R (R (R (R Z7613 u41 41) u83 83) u105 105) u118 118),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1244 96),Z4779,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2070 112),Z5958,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3141,(R (R (R Z6864 u41 41) u105 105) u118 118),Z3141,Z3141⟩⟩,⟨⟨Z357,Z4238,(R (R (R Z7825 u41 41) u105 105) u118 118),Z357⟩,⟨(R u96 Z1445 96),Z5117,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2378 112),(R Z6172 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3385,Z7025,Z3385,Z3385⟩⟩,⟨⟨(R u77 Z660 77),Z4407,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1634 32),Z5393,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z6444 u83 83),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3617,(R Z7186 u74 74),Z3617,Z3617⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4614,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1847,Z5597,Z1847,Z1847⟩,⟨(R u113 Z2921 113),Z6732,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3826,Z7395,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4067,Z7691,(R Z192 u67 67)⟩,⟨Z1306,Z4910,Z1306,Z1306⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z6012 u118 118),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3191,(R Z6887 u82 82),Z3191,Z3191⟩⟩,⟨⟨Z404,Z4286,Z404,Z404⟩,⟨(R u77 Z1504 77),Z5197,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u48 Z2409 48),(R Z6227 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3436,Z7066,Z3436,Z3436⟩⟩,⟨⟨Z742,Z4455,Z742,Z742⟩,⟨(R u96 Z1656 96),Z5455,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2671,Z6560,Z2671,Z2671⟩,⟨Z3656,(R (R (R Z7241 u41 41) u74 74) u105 105),Z3656,Z3656⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z4662,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u101 Z1905 101),Z5702,(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨Z2994,(R Z6763 u74 74),Z2994,Z2994⟩,⟨Z3860,(R (R Z7517 u82 82) u118 118),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z286,Z4122,Z7730,Z286⟩,⟨(R (R Z1359 u74 74) u82 82),Z4952,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u48 Z2247 48),Z6062,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3262 u119 119),Z6930,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4330,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z5228,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2458 48),(R (R Z6351 u82 82) u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3491,(R (R Z7103 u83 83) u119 119),Z3491,Z3491⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4514,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1756,Z5508,Z1756,Z1756⟩,⟨(R u113 (R u101 Z2724 101) 113),(R (R (R Z6640 u41 41) u105 105) u119 119),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,⟨Z3735,(R Z7311 u82 82),Z3735,Z3735⟩⟩,⟨⟨(R u21 Z1149 21),Z4714,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1968,Z5778,Z1968,Z1968⟩,⟨Z3045,(R Z6797 u82 82),Z3045,Z3045⟩,⟨Z3881,(R (R (R (R Z7548 u41 41) u82 82) u105 105) u119 119),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z309,Z4182,(R (R (R Z7777 u41 41) u105 105) u118 118),Z309⟩,⟨Z1409,Z5014,Z1409,Z1409⟩,⟨(R u101 (R u77 Z2336 77) 101),(R Z6116 u82 82),(R u101 (R u77 Z2336 77) 101),(R u101 (R u77 Z2336 77) 101)⟩,⟨Z3323,(R (R Z6985 u41 41) u105 105),Z3323,Z3323⟩⟩,⟨⟨Z568,Z4366,Z568,Z568⟩,⟨(R u32 Z1581 32),Z5332,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u49 Z2500 49),(R Z6396 u82 82),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3524,(R (R (R Z7153 u41 41) u105 105) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4566,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5548,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2796,(R Z6684 u118 118),Z2796,Z2796⟩,⟨Z3773,Z7351,Z3773,Z3773⟩⟩,⟨⟨(R u32 Z1206 32),Z4741,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2030,Z5849,Z2030,Z2030⟩,⟨(R Z3099 u108 108),(R Z6816 u83 83),(R Z3099 u108 108),(R Z3099 u108 108)⟩,⟨Z3978,(R Z7566 u82 82),Z3978,Z3978⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30288 ok30288)
