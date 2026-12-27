import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s39565 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3375401) (lf 8560199055398266290190) (lf 286731)) (node (lf 100617059360903) (lf 9371765723749927010320) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125705) (lf 9371909855430677545006) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257863) (lf 1157552658589745188) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121270329483274) (lf 3440993) (lf 7748371183765775745046) (lf 9887797121270329483274)) (node (lf 130303739076749) (lf 9371657643955939688476) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465169) (lf 8855392028460266979400) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011328954544) (lf 1157559260491448428) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 7674638256168252833928) (lf 702640709056036880) (lf 9076707902657212792870) (lf 7674638256168252833928)) (node (lf 16577388695) (lf 9150368773764572102686) (lf 16577388695) (lf 16577388695)) (node (lf 118211661586583) (lf 2105377) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827377979499) (lf 127552476479496) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 85837127663781805736230924) (lf 1144026463994478627) (lf 137454523727976) (lf 85837127663781805736230924)) (node (lf 516153) (lf 9371783751342576058408) (lf 516153) (lf 516153)) (node (lf 14832853149) (lf 1157507577135939598) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 7748524300655548481548) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3506485) (lf 134149948997646) (lf 13355835527)) (node (lf 31338833174537) (lf 9372026932528314974224) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175328519692063703115) (lf 9372026952319524274228) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 136904835899561) (lf 1157554857747251238) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1171471) (lf 3178861) (lf 8707908120375079010326) (lf 1171471)) (node (lf 3288719401) (lf 6863008536317934354460) (lf 3288719401) (lf 3288719401)) (node (lf 16174948497) (lf 8855419052257054507084) (lf 16174948497) (lf 16174948497)) (node (lf 139104664461525) (lf 7748263089678137262088) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1252047979033067543) (lf 878288799225069596) (lf 134151559610406) (lf 1252047979033067543)) (node (lf 1548475) (lf 7600896314765679738910) (lf 1548475) (lf 1548475)) (node (lf 5973286937) (lf 1157533965012746248) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663316666) (lf 8559928838321111941132) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 855771900802154638) (lf 1144046255204073507) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 2105505) (lf 9150539916047970631720) (lf 2105505) (lf 2105505)) (node (lf 8523603999) (lf 1098966829294845966) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 115458116829196) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92918464454789) (lf 3260741) (lf 945847186716147732) (lf 92918464454789)) (node (lf 97318121808009) (lf 7379454317788934766616) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323595) (lf 9150548930943806783542) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930667) (lf 1157559257941311558) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 113811198713999) (lf 3252619) (lf 9224119724561060380708) (lf 113811198713999)) (node (lf 11879653521) (lf 7527172387765978988572) (lf 11879653521) (lf 11879653521)) (node (lf 7852499029) (lf 9372026966613175435342) (lf 7852499029) (lf 7852499029)) (node (lf 1684415537855774774) (lf 747672307484491784) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 48929945346069) (lf 963857187447529502) (lf 135253218738246) (lf 48929945346069)) (node (lf 8389107741) (lf 8855364983772758523934) (lf 8389107741) (lf 8389107741)) (node (lf 6376087635) (lf 141296639574028) (lf 6376087635) (lf 6376087635)) (node (lf 139105067245805) (lf 1107962482066096140) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1351717) (lf 7379400270195359711248) (lf 1351717) (lf 1351717)) (node (lf 179226167279687) (lf 9371765739143089799212) (lf 179226167279687) (lf 179226167279687)) (node (lf 1056857) (lf 141302814277652) (lf 1056857) (lf 1056857)) (node (lf 3277079) (lf 9224470992137856385036) (lf 3277079) (lf 3277079)))) (node (node (node (lf 106507) (lf 3457357) (lf 1062964968028782612) (lf 106507)) (node (lf 59926403915789) (lf 9372026936926361485336) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322848423588720590862) (lf 9298113878533520130106) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104127590573) (lf 1157562556744679498) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44533509398537) (lf 3375485) (lf 9076861023945032040484) (lf 44533509398537)) (node (lf 93091568025198314593222676) (lf 9298275991627431346204) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426781003847) (lf 9372062999808240975958) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 8707610875103090622472) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107144203) (lf 1116991671687872547) (lf 134153975529546) (lf 6107144203)) (node (lf 4228309023) (lf 9150368779262130241576) (lf 4228309023) (lf 4228309023)) (node (lf 1126020867820241098) (lf 1157552656979132428) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105473) (lf 7748371178268217606156) (lf 2105473) (lf 2105473))) (node (node (lf 810742502202318980) (lf 9297870661063897497616) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1646665) (lf 8043618181331607306286) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 1157540563022135318) (lf 2105553) (lf 2105553)) (node (lf 3473693) (lf 82472901722126) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3522857) (lf 9224281842053018107918) (lf 1597575)) (node (lf 819750800968704134) (lf 7600959357463881646096) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 972891882211819656) (lf 9372062977818008420398) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15503777959) (lf 17248321572) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787525) (lf 3539297) (lf 7453232285785140805654) (lf 112709673787525)) (node (lf 34637770711055) (lf 8043537106642709839900) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965257) (lf 9150548940839411433544) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 17248993398) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801187861) (lf 918813493921341456) (lf 115459861659686) (lf 46732801187861)) (node (lf 3825655849) (lf 7379508364282998194206) (lf 3825655849) (lf 3825655849)) (node (lf 8191327264458147414166) (lf 725156514947497992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732002875) (lf 9076861008551869251592) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 990895282853224588) (lf 981897974504865827) (lf 137455463252086) (lf 990895282853224588)) (node (lf 466993) (lf 8043681228427855724584) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 747675612126429198) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 9002902897670079692812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3391803) (lf 9224480000436622770190) (lf 1122313)) (node (lf 57727112224777) (lf 6862891440528599253016) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416455883) (lf 8855337975369133785142) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789159081) (lf 1157559255793827878) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43432789811215) (lf 3408241) (lf 9003074039953478221846) (lf 43432789811215)) (node (lf 3288702993) (lf 8043600157037493141532) (lf 3288702993) (lf 3288702993)) (node (lf 185823505580115) (lf 9372026965513663807564) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135043461982748852) (lf 9002641686692668473352) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 100615582834823) (lf 918841536836894748) (lf 9224480013630762303526) (lf 100615582834823)) (node (lf 16845889723) (lf 8855274911780210950174) (lf 16845889723) (lf 16845889723)) (node (lf 16711885015) (lf 1157552656710696968) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084845) (lf 9076437672385918910476) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8191210140627843072142) (lf 5829855753602429288464) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1728707) (lf 9150548923247225389096) (lf 1728707) (lf 1728707)) (node (lf 14967070879) (lf 141297310679060) (lf 14967070879) (lf 14967070879)) (node (lf 3244303) (lf 8707908114877520871436) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261111941) (lf 3211591) (lf 1107976775717404692) (lf 110512261111941)) (node (lf 792726454291169416) (lf 7379508360984463310872) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130305886871693) (lf 9150566945342316298294) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 945866983227408458) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198828687) (lf 3375481) (lf 7748542328248197529636) (lf 113811198828687)) (node (lf 12550856885) (lf 9150485866255372320796) (lf 12550856885) (lf 12550856885)) (node (lf 102762974726248130400632852) (lf 8855419056655101018196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775440055) (lf 9126969352) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 84626873552489231146975240) (lf 1134993975837745182) (lf 8560235117180634153034) (lf 84626873552489231146975240)) (node (lf 16980091067) (lf 8043744273325080887326) (lf 16980091067) (lf 16980091067)) (node (lf 6107586635) (lf 738678858970333196) (lf 6107586635) (lf 6107586635)) (node (lf 9445872513899808129212) (lf 7305586270103599759372) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1315075283132653602) (lf 6198817656675055681552) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 113812943986823) (lf 9150503889449974857772) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827037) (lf 1318932) (lf 1827037) (lf 1827037)) (node (lf 3408153) (lf 909805195020632078) (lf 3408153) (lf 3408153)))) (node (node (node (lf 614411) (lf 3162451) (lf 1099005860212703252) (lf 614411)) (node (lf 90673421238059478307602444) (lf 6420178592157042720796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609439695047) (lf 9298140900131284402234) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135039063399366828) (lf 17248698450) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 82209907429036952849055752) (lf 3473789) (lf 9224471005331995918372) (lf 82209907429036952849055752)) (node (lf 134153036538020) (lf 7379454321087469649950) (lf 134153036538020) (lf 134153036538020)) (node (lf 52232641372183) (lf 9372026973210245202010) (lf 52232641372183) (lf 52232641372183)) (node (lf 113643749955258445950812216) (lf 7748524298456525225992) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107389983) (lf 1144014369366392867) (lf 9224471026222716846154) (lf 6107389983)) (node (lf 8523341855) (lf 8855247895680004816936) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 17248124940) (lf 6241869901) (lf 6241869901)) (node (lf 1056881) (lf 9076536751577721241612) (lf 1056881) (lf 1056881))) (node (node (lf 1026919682631049348) (lf 9150341744470226436112) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4899528713) (lf 9150485876150976970798) (lf 4899528713) (lf 4899528713)) (node (lf 1892581) (lf 10805755926) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 90169483231246) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 11074117765) (lf 3522861) (lf 127552879132686) (lf 11074117765)) (node (lf 1035927981531652230) (lf 9371864802941729341456) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044953874766045320) (lf 8043618184630142189620) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 66528037642281) (lf 1125990077601628196) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552835717) (lf 3260771) (lf 108861718052886) (lf 112711552835717)) (node (lf 11879702695) (lf 8043555121041219354652) (lf 11879702695) (lf 11879702695)) (node (lf 14027448521) (lf 9150566955237920948296) (lf 14027448521) (lf 14027448521)) (node (lf 1675407239156768820) (lf 1157562559563251828) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1243039680132513813) (lf 981863889644052496) (lf 127554489745446) (lf 1243039680132513813)) (node (lf 3825639449) (lf 6863008537417445982238) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 1157503178686709768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827243499579) (lf 9224479997138087886856) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 6375596055) (lf 1144030862041055267) (lf 6375596055) (lf 6375596055)) (node (lf 1564849) (lf 9150503887250951602216) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 1044923633766301710) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 8560199054298754662412) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 3440961) (lf 10066509844) (lf 40134926082057)) (node (lf 89464347826477860678582280) (lf 6198817661073102192664) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1679437) (lf 9371864823832450269238) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 945864784204152902) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43433863667727) (lf 3506545) (lf 135249997512726) (lf 43433863667727)) (node (lf 7583703057) (lf 7600896313666168111132) (lf 7583703057) (lf 7583703057)) (node (lf 117661972979906) (lf 8043744299713359953998) (lf 117661972979906) (lf 117661972979906)) (node (lf 2023543) (lf 6051171642093026263048) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145159) (lf 1080949679992365084) (lf 9076707920249398837318) (lf 118209782145159)) (node (lf 4094124077) (lf 7600959365160463040542) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 17248092168) (lf 14564368537) (lf 14564368537)) (node (lf 68727732019261) (lf 747674506507747340) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270361) (lf 7895891089861657165840) (lf 270361) (lf 270361)) (node (lf 21743894600) (lf 9298140890235679752232) (lf 21743894600) (lf 21743894600)) (node (lf 17114587343) (lf 141298384551956) (lf 17114587343) (lf 17114587343)) (node (lf 3440913) (lf 9224416948942327840780) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110512261243017) (lf 3490121) (lf 13288128532) (lf 110512261243017)) (node (lf 1044931881915941000) (lf 8043618169236979400728) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8707854109071898132620) (lf 9372080996614564446262) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429788193594314407980) (lf 1062960573539254346) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 927837191354318991) (lf 3473785) (lf 115459727441956) (lf 927837191354318991)) (node (lf 1523892) (lf 8043708243428550230044) (lf 1523892) (lf 1523892)) (node (lf 120960776315090) (lf 9372026969911710318676) (lf 120960776315090) (lf 120960776315090)) (node (lf 140204310192311) (lf 8559964864919107715080) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 119307280507017) (lf 954857684640038947) (lf 8707908148962381332554) (lf 119307280507017)) (node (lf 12684992669) (lf 9371927861033094037534) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139091) (lf 891789696731193356) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711704186634616894) (lf 8707538819708075819020) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 95119098552453) (lf 6715326490739862650896) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023109831) (lf 9372026947921477763116) (lf 127008023109831) (lf 127008023109831)) (node (lf 1826977) (lf 141303753916436) (lf 1826977) (lf 1826977)) (node (lf 3522841) (lf 9529622542) (lf 3522841) (lf 3522841)))) (node (node (node (lf 42333143932939) (lf 3293523) (lf 1108015258624950292) (lf 42333143932939)) (node (lf 12684992677) (lf 7379409283991684235292) (lf 12684992677) (lf 12684992677)) (node (lf 999913480378728646) (lf 9372026955618059157562) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1974385) (lf 1157562557281550418) (lf 1974385) (lf 1974385))) (node (node (lf 97316511015049) (lf 3383707) (lf 8707755006783841157158) (lf 97316511015049)) (node (lf 65425170161703) (lf 6862963501421172195358) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804250415315) (lf 9372063014101892137072) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456473) (lf 111059801817096) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1270064576834273290) (lf 981891933633462330) (lf 9003056058540317540434) (lf 1270064576834273290)) (node (lf 17114325179) (lf 8855256902879259574312) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 1107974028415385612) (lf 8389369941) (lf 8389369941)) (node (lf 2105585) (lf 7748380185467472363532) (lf 2105585) (lf 2105585))) (node (node (lf 1324083581899038754) (lf 9150368766067990708240) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 7047094345) (lf 8043708253324154880046) (lf 7047094345) (lf 7047094345)) (node (lf 15906709733) (lf 1125988427595989014) (lf 15906709733) (lf 15906709733)) (node (lf 3260709) (lf 7453232281387094294542) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 11208302727) (lf 3457327) (lf 129751902421006) (lf 11208302727)) (node (lf 22542605918217) (lf 9150512881256066826256) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979623499) (lf 9371864822732938641460) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621357445551554600) (lf 945847192018108454) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 918828891648401540) (lf 3211625) (lf 9002920917566147346454) (lf 918828891648401540)) (node (lf 12819226767) (lf 8043564128240474112028) (lf 12819226767) (lf 12819226767)) (node (lf 16174948557) (lf 9372062992111659581512) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028021) (lf 6051162634893771505672) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47832447000599) (lf 711652306357305368) (lf 129753513033766) (lf 47832447000599)) (node (lf 8120639513) (lf 9150404802561591132190) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 738678858701897736) (lf 5973401625) (lf 5973401625)) (node (lf 139105067032763) (lf 6124958620587021942796) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 34636696838159) (lf 1117012562409111587) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548449) (lf 8043708250025619996712) (lf 1548449) (lf 1548449)) (node (lf 6376054863) (lf 9529729038) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 9076707888363561631756) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92918464454791) (lf 3547567) (lf 11006148628) (lf 92918464454791)) (node (lf 128104447402149) (lf 8043492068447412797464) (lf 128104447402149) (lf 128104447402149)) (node (lf 7315628109) (lf 9298086854736732602422) (lf 7315628109) (lf 7315628109)) (node (lf 8255283307) (lf 1157554859894734918) (lf 8255283307) (lf 8255283307))) (node (node (lf 9961593105864873598986) (lf 3309941) (lf 7748380198661611896868) (lf 9961593105864873598986)) (node (lf 16174686383) (lf 8855274910680699322396) (lf 16174686383) (lf 16174686383)) (node (lf 64327403610195) (lf 9371909873022863589454) (lf 64327403610195) (lf 64327403610195)) (node (lf 69826975031351) (lf 8707502788712033533960) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386017198214) (lf 837756396002107422) (lf 8707908146763358076998) (lf 963870386017198214)) (node (lf 4094074909) (lf 8043699237328807100446) (lf 4094074909) (lf 4094074909)) (node (lf 9150562459341049888920) (lf 1125988426656464904) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 114852675792889672658419772) (lf 1044912086343385100) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319065) (lf 6198808649475800924176) (lf 1319065) (lf 1319065)) (node (lf 47834058006599) (lf 9372026945722454507560) (lf 47834058006599) (lf 47834058006599)) (node (lf 778329) (lf 141300800765972) (lf 778329) (lf 778329)) (node (lf 3178773) (lf 134149814779916) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7379454317793297612932) (lf 3244363) (lf 1044946171204288532) (lf 7379454317793297612932)) (node (lf 1425580) (lf 9150485864056349065240) (lf 1425580) (lf 1425580)) (node (lf 44535523106831) (lf 8043699252721969889338) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104396091597) (lf 17248632906) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 26939175854093) (lf 3219847) (lf 127554355527716) (lf 26939175854093)) (node (lf 33538661720085) (lf 9150566931048665137180) (lf 33538661720085) (lf 33538661720085)) (node (lf 134155184308437) (lf 9150566962934502342742) (lf 134155184308437) (lf 134155184308437)) (node (lf 1144050661371592886) (lf 8560027915313891016712) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 118757994471560) (lf 927837185984806947) (lf 129755928952906) (lf 118757994471560)) (node (lf 4228341807) (lf 7379481348182792060968) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675210) (lf 945844441829752844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153061709118619838) (lf 9224047653772882788364) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 125905424130181) (lf 7895918111459421437968) (lf 125905424130181) (lf 125905424130181)) (node (lf 7896134315035445444742) (lf 7600878309163263246382) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1810593) (lf 738672810918182934) (lf 1810593) (lf 1810593)) (node (lf 3277083) (lf 6051207674188580175886) (lf 3277083) (lf 3277083)))) (node (node (node (lf 42334217707533) (lf 3539285) (lf 1126034055449444372) (lf 42334217707533)) (node (lf 15906349229) (lf 8043492070646436053020) (lf 15906349229) (lf 15906349229)) (node (lf 999913480378695822) (lf 9298077857433082495048) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 132507057856721) (lf 1157559260223012968) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114910844559497) (lf 3539327) (lf 8560199068592405823526) (lf 114910844559497)) (node (lf 12819292327) (lf 7379481342685233922078) (lf 12819292327) (lf 12819292327)) (node (lf 122609976631495) (lf 88519813898248) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410315284696) (lf 115457848393736) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 4093878293) (lf 981896874993221667) (lf 135254024044626) (lf 4093878293)) (node (lf 12819226783) (lf 8043618178033072422952) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 1157562552583929868) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 9002758782482003574796) (lf 3219847) (lf 3219847))) (node (node (lf 96218610196615) (lf 7600869285471334072336) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754527527676485877768) (lf 9371873826633658515502) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 909817295487451172) (lf 15906676901) (lf 15906676901)) (node (lf 3211559) (lf 8560181040999756775438) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 17314365450) (lf 3424553) (lf 8707773007988211138574) (lf 17314365450)) (node (lf 127005875364007) (lf 7379535378184181071888) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 9150666020136072118318) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1062939682818326564) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797121271134789642) (lf 3473761) (lf 90170020102166) (lf 9887797121271134789642)) (node (lf 8707709976289488437388) (lf 6641584557038233780252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448841) (lf 9150539933640156676168) (lf 5436448841) (lf 5436448841)) (node (lf 9445818463007429755056) (lf 1126029660020228204) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 29139004497941) (lf 711647908310794256) (lf 9224281855247157641254) (lf 29139004497941)) (node (lf 135801968320663) (lf 9297942726354516951070) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 134151224172660) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827377979483) (lf 9003056017858387312648) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 103364831715468) (lf 1144026468625399884) (lf 137454792163436) (lf 103364831715468)) (node (lf 516145) (lf 7600959370658021179432) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 738678859104550926) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 8560181039900245147660) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 135249460641806) (lf 11208417415)) (node (lf 57728185999399) (lf 9372080975723843518480) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328513094859710474) (lf 9372080995515052818484) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 128108474212521) (lf 11140382753) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 17043571204107) (lf 3244397) (lf 127553416003606) (lf 17043571204107)) (node (lf 3288719377) (lf 7379517370382741323804) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 9298140910026889052236) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 8559919828922833928200) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1252047979033116695) (lf 878304192388087836) (lf 137450094542886) (lf 1252047979033116695)) (node (lf 16845873339) (lf 7822257243650597011486) (lf 16845873339) (lf 16845873339)) (node (lf 8120901657) (lf 909815644542287880) (lf 8120901657) (lf 8120901657)) (node (lf 138555311210682) (lf 8707502790911056789516) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 999887088878010510) (lf 1144046259834699888) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1153025970829394080) (lf 9298113868637915480104) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 14967070935) (lf 1107974028549603342) (lf 14967070935) (lf 14967070935)) (node (lf 3326221) (lf 9002956940865608237068) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110510650499205) (lf 3293509) (lf 1062940778772611092) (lf 110510650499205)) (node (lf 128104984289445) (lf 8043537104443686584344) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724082829) (lf 9298122883533751631926) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792478797) (lf 1107994370789785670) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96217938911367) (lf 3277175) (lf 7453376408669798318116) (lf 96217938911367)) (node (lf 16174686377) (lf 7822320292945868685340) (lf 16174686377) (lf 16174686377)) (node (lf 6241820693) (lf 9372062995410194464846) (lf 6241820693) (lf 6241820693)) (node (lf 140204444672231) (lf 891787497707831304) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 31337759301641) (lf 981871586225446942) (lf 137452242026566) (lf 31337759301641)) (node (lf 12685107381) (lf 9150512888952648220702) (lf 12685107381) (lf 12685107381)) (node (lf 6376087627) (lf 725162012774154252) (lf 6376087627) (lf 6376087627)) (node (lf 139104664527069) (lf 1125976880844013580) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 29140078370853) (lf 7600761199080276983824) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167328839) (lf 8043618180232095678508) (lf 179226167328839) (lf 179226167328839)) (node (lf 729121) (lf 129753177489428) (lf 729121) (lf 729121)) (node (lf 3293463) (lf 9224479999337111142412) (lf 3293463) (lf 3293463)))) (node (node (node (lf 5033271307) (lf 3539277) (lf 14093533204) (lf 5033271307)) (node (lf 11068316686594672459788) (lf 9372080980121890029592) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858300615) (lf 8043744288718243676218) (lf 114912858300615) (lf 114912858300615)) (node (lf 130307497500845) (lf 1044950573076250706) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 82208726765350394861289480) (lf 3391869) (lf 134151425392676) (lf 82208726765350394861289480)) (node (lf 12685058213) (lf 9372080982320913285148) (lf 12685058213) (lf 12685058213)) (node (lf 47834326425623) (lf 9372081014206750490710) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393785) (lf 91268592222216) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6107389981) (lf 1135006070465789987) (lf 135253487173706) (lf 6107389981)) (node (lf 8523341879) (lf 9297942731852075089960) (lf 8523341879) (lf 8523341879)) (node (lf 1126021967331868874) (lf 1157554856002420748) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1056895) (lf 8560027917512914272268) (lf 1056895) (lf 1056895))) (node (node (lf 1026919682631073957) (lf 9371657637358869921808) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5436416071) (lf 7600959373956556062766) (lf 5436416071) (lf 5436416071)) (node (lf 1712289) (lf 1044923634303172630) (lf 1712289) (lf 1712289)) (node (lf 3490077) (lf 9224047654872394416142) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 13020217476) (lf 3391789) (lf 115458251046926) (lf 13020217476)) (node (lf 1035927981531660455) (lf 7822320286348798918672) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1044949476249747592) (lf 9372080992216517935150) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1108013067185733798) (lf 1157559255659610148) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 95118293082253) (lf 3162467) (lf 7748380190965030502422) (lf 95118293082253)) (node (lf 11142112670088899641358) (lf 9150341751067296202780) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436416017) (lf 9298122893429356281928) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 16778215457) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1243022086335823893) (lf 927820693310300176) (lf 9002956955159259398182) (lf 1243022086335823893)) (node (lf 3825655833) (lf 7600869293167915466782) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 630578723279699976) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727731871803) (lf 135249057988616) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1302559) (lf 981897981551394894) (lf 1302559) (lf 1302559)) (node (lf 1056825) (lf 9150485872852442087464) (lf 1056825) (lf 1056825)) (node (lf 14832738461) (lf 891801246435426318) (lf 14832738461) (lf 14832738461)) (node (lf 3416479) (lf 9076689873965052117004) (lf 3416479) (lf 3416479)))) (node (node (node (lf 22541666230281) (lf 3350935) (lf 738672804676943892) (lf 22541666230281)) (node (lf 89462576903014139050622984) (lf 7379400274593406222360) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 113263389532354) (lf 9150485880549023481910) (lf 113263389532354) (lf 113263389532354)) (node (lf 136904835670185) (lf 1107976778603741222) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 43433863553039) (lf 3441009) (lf 9076861016248450646038) (lf 43433863553039)) (node (lf 7583703085) (lf 9371765730346996776988) (lf 7583703085) (lf 7583703085)) (node (lf 185823505596499) (lf 9298276018015710412876) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135043461982617780) (lf 9076428662987640897544) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118207768879239) (lf 954848888546943004) (lf 7748542346939895201862) (lf 118207768879239)) (node (lf 2056379) (lf 9150422816960100646942) (lf 2056379) (lf 2056379)) (node (lf 14564384921) (lf 1062938031873163272) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084829) (lf 9224011624975863758860) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1318945) (lf 6862873421732043227152) (lf 1318945) (lf 1318945)) (node (lf 5704884297) (lf 9298122875837170237480) (lf 5704884297) (lf 5704884297)) (node (lf 14967038159) (lf 90170758299668) (lf 14967038159) (lf 14967038159)) (node (lf 3293455) (lf 127552744914956) (lf 3293455) (lf 3293455)))) (node (node (node (lf 92919001391241) (lf 3260743) (lf 1125991174495322132) (lf 92919001391241)) (node (lf 1044931881915957412) (lf 7379517368183718068248) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1062970472298815690) (lf 9150666024534118629430) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68727060930605) (lf 1157540566511796298) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 783713206245908614) (lf 3408249) (lf 111061680865316) (lf 783713206245908614)) (node (lf 12483739828) (lf 7896125283639350624284) (lf 12483739828) (lf 12483739828)) (node (lf 134704738771155) (lf 9150566961834990714964) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775308983) (lf 1107960283042840584) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84628054252200188107210772) (lf 1144001175226703902) (lf 8707809069770579001418) (lf 84628054252200188107210772)) (node (lf 12685058221) (lf 8855419026968287068190) (lf 12685058221) (lf 12685058221)) (node (lf 8255135827) (lf 1157515273583230988) (lf 8255135827) (lf 8255135827)) (node (lf 9445872510601273245884) (lf 7453160222693544607756) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1315079681179164706) (lf 6346391609265000529936) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 127008023060679) (lf 9371864818334892130348) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827033) (lf 2105364) (lf 1827033) (lf 1827033)) (node (lf 3424537) (lf 945833992576466958) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1155085) (lf 3195219) (lf 1126027458379579412) (lf 1155085)) (node (lf 11879686309) (lf 6641539521041959993372) (lf 11879686309) (lf 11879686309)) (node (lf 113813078204559) (lf 9371927876426256826426) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080994217999302828) (lf 1157559258746617938) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 79724190736521) (lf 3506557) (lf 9224480012531250675748) (lf 79724190736521)) (node (lf 1499191) (lf 8043537107742221467678) (lf 1499191) (lf 1499191)) (node (lf 65427317907479) (lf 9298276025712291807322) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955258445145505848) (lf 108860778528776) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107389963) (lf 1144021519950659638) (lf 9224480033421971603530) (lf 6107389963)) (node (lf 12819325111) (lf 7379517376979811090472) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 1098955282677243916) (lf 8389369947) (lf 8389369947)) (node (lf 2105599) (lf 9224110704167666089996) (lf 2105599) (lf 2105599))) (node (node (lf 1368103) (lf 7379472327789397770256) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 9371864819434403758126) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876163) (lf 17248206870) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 9002749776382260445198) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 90169349832837) (lf 3359023) (lf 9003056021156922195982) (lf 90169349832837)) (node (lf 1384489) (lf 7822347307946563190800) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 7822320306140008218676) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 1157562554194542628) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112711552966797) (lf 3309923) (lf 8560199059796312801302) (lf 112711552966797)) (node (lf 11879702671) (lf 9297933718055750565916) (lf 11879702671) (lf 11879702671)) (node (lf 16174948559) (lf 9298239987019668127816) (lf 16174948559) (lf 16174948559)) (node (lf 1675405039931916340) (lf 1157562559697469558) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1237015) (lf 1080943082922598416) (lf 9003056034351061729318) (lf 1237015)) (node (lf 8120639541) (lf 7379517371482252951582) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 88519813005320) (lf 5973401685) (lf 5973401685)) (node (lf 13946306041455445884986) (lf 639588114242846732) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 4228112399) (lf 981902372551442467) (lf 4228112399) (lf 4228112399)) (node (lf 1564833) (lf 9298077839840896450600) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 1157552657113350158) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 8707773006888699510796) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989886728896521) (lf 3473729) (lf 1125982378402168852) (lf 1188989886728896521)) (node (lf 89464347826477860678565896) (lf 6862900447727854010392) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7315497035) (lf 7822347328837284118582) (lf 7315497035) (lf 7315497035)) (node (lf 9150634525732254580904) (lf 1044943976006484038) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9961448981879765196810) (lf 3539313) (lf 137449020801046) (lf 9961448981879765196810)) (node (lf 11879702701) (lf 7822257242551085383708) (lf 11879702701) (lf 11879702701)) (node (lf 119860996235458) (lf 8855401038958056620110) (lf 119860996235458) (lf 119860996235458)) (node (lf 69827109511255) (lf 7453124191697502322696) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 819742003801809030) (lf 1134992876326117404) (lf 9224281872839343685702) (lf 819742003801809030)) (node (lf 4094124061) (lf 7896107270340352737310) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 1098966828892192776) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366109) (lf 891789696731086860) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270353) (lf 8043465042451602014224) (lf 270353) (lf 270353)) (node (lf 21743960136) (lf 9371927866530652176424) (lf 21743960136) (lf 21743960136)) (node (lf 14966972575) (lf 108862456250388) (lf 14966972575) (lf 14966972575)) (node (lf 3457297) (lf 129751768203276) (lf 3457297) (lf 3457297)))) (node (node (node (lf 6198790635083801870468) (lf 3539273) (lf 1098987168514752532) (lf 6198790635083801870468)) (node (lf 12550791341) (lf 7822320290746845429784) (lf 12550791341) (lf 12550791341)) (node (lf 1062970472097464460) (lf 8043681238323460374586) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13429788191944845393964) (lf 13556596769) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 927837191354310790) (lf 3506553) (lf 9076743930354720194596) (lf 927837191354310790)) (node (lf 1523894) (lf 8043735265026314502172) (lf 1523894) (lf 1523894)) (node (lf 1098999269854716114) (lf 9298276022413756923988) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 135805189939383) (lf 9224047651573859532808) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 87971199107208) (lf 981879282806915107) (lf 127556905664586) (lf 87971199107208)) (node (lf 16980091053) (lf 9372026940224896368670) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 891801246301208588) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093889002893577273406) (lf 82472767504396) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 125905692598437) (lf 6862900443329807499280) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393151111) (lf 9372080991117006307372) (lf 118211393151111) (lf 118211393151111)) (node (lf 1810649) (lf 137449758998548) (lf 1810649) (lf 1810649)) (node (lf 3162395) (lf 1098956382188765198) (lf 3162395) (lf 3162395)))) (node (node (node (lf 42334217674763) (lf 3342675) (lf 16375513108) (lf 42334217674763)) (node (lf 11611185293) (lf 7526983236581629083676) (lf 11611185293) (lf 11611185293)) (node (lf 8191291231262545068174) (lf 9298276008120105762874) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132188794928) (lf 1157554862176436328) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 114908697059465) (lf 3408255) (lf 108862791794726) (lf 114908697059465)) (node (lf 65424633159703) (lf 7527046288075924013086) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 9372081028500401651824) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641238745) (lf 9002920909869565952008) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1270064576834289674) (lf 981894675969933347) (lf 129756465823826) (lf 1270064576834289674)) (node (lf 12819292335) (lf 9150404808059149271080) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 1107962482805096460) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 8560036924712169029644) (lf 3162371) (lf 3162371))) (node (node (lf 1324087979945549858) (lf 9297942718657935556624) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 7047159881) (lf 8855364992568851546158) (lf 7047159881) (lf 7047159881)) (node (lf 16443580645) (lf 747687708901818404) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 91268994875406) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 13355786375) (lf 3506479) (lf 9003074035555431710734) (lf 13355786375)) (node (lf 57727112241189) (lf 9298086833846011674640) (lf 57727112241189) (lf 57727112241189)) (node (lf 50032947060747) (lf 8855392017465150701620) (lf 50032947060747) (lf 50032947060747)) (node (lf 1621361843598065704) (lf 1044926383820439590) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 918828892453732493) (lf 3260777) (lf 9076707893861119770646) (lf 918828892453732493)) (node (lf 855780697969049742) (lf 6862999529118679597084) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432081) (lf 9372081006510169096264) (lf 14027432081) (lf 14027432081)) (node (lf 136905641205973) (lf 6124949611188743929864) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 47832447049751) (lf 954846689523687448) (lf 9003074048749571244070) (lf 47832447049751)) (node (lf 1531963) (lf 9371765731446508404766) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 747686057956655112) (lf 8120901717) (lf 8120901717)) (node (lf 140204578660539) (lf 7305550241306580729868) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52228882882575) (lf 1135026961187029027) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105533) (lf 8855364989270316662824) (lf 2105533) (lf 2105533)) (node (lf 8523604055) (lf 10805690382) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 9224281840953506480140) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110510650499207) (lf 3178821) (lf 1125990074983677972) (lf 110510650499207)) (node (lf 97318121824393) (lf 6641584554839210524696) (lf 97318121824393) (lf 97318121824393)) (node (lf 6241755149) (lf 9371873831031705026614) (lf 6241755149) (lf 6241755149)) (node (lf 7315742795) (lf 13288874054) (lf 7315742795) (lf 7315742795))) (node (node (lf 87420906365063) (lf 3342709) (lf 8707610890496253411364) (lf 87420906365063)) (node (lf 11879686313) (lf 9150422815860589019164) (lf 11879686313) (lf 11879686313)) (node (lf 7852433491) (lf 9150566958536455831630) (lf 7852433491) (lf 7852433491)) (node (lf 1684415537923154006) (lf 78074452492296) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 963870386419851398) (lf 878304192522305566) (lf 9003056051943247773766) (lf 963870386419851398)) (node (lf 8389107765) (lf 9371864810638310735902) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 725157614727577612) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 1062926485121302540) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319057) (lf 6420169578360718196752) (lf 1319057) (lf 1319057)) (node (lf 1468220762757857351) (lf 9298275998224501112872) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761945) (lf 115459526115348) (lf 761945) (lf 761945)) (node (lf 3277077) (lf 135249326424076) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7379454317793767399558) (lf 3293515) (lf 13556596756) (lf 7379454317793767399558)) (node (lf 1523884) (lf 8043699234030272217112) (lf 1523884) (lf 1523884)) (node (lf 43435743043599) (lf 8043708259921224646714) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091565) (lf 1157559258209747018) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 26939175854089) (lf 3244411) (lf 9003056033251550101540) (lf 26939175854089)) (node (lf 64324987297813) (lf 9298140883638609985564) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 9150666042126304673878) (lf 1761367) (lf 1761367)) (node (lf 1117028512710705334) (lf 90169080578056) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 2080612363) (lf 963865983540641827) (lf 9003074068540780544074) (lf 2080612363)) (node (lf 4228341791) (lf 7600842277067709333544) (lf 4228341791) (lf 4228341791)) (node (lf 999920078253867210) (lf 945832896219463692) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 9445881521099733975230) (lf 6125057699778824273932) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413499013) (lf 8043492064049366286352) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 7896026214343152943150) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1777873) (lf 1157515274254319638) (lf 1777873) (lf 1777873)) (node (lf 3293467) (lf 7453160223793056235534) (lf 3293467) (lf 3293467)))) (node (node (node (lf 42334217805837) (lf 3318163) (lf 6125057705276382412822) (lf 42334217805837)) (node (lf 15906218125) (lf 8855148809891132719132) (lf 15906218125) (lf 15906218125)) (node (lf 999912930287337614) (lf 9371864833728054919240) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 132507057856689) (lf 1157560359734657128) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6493974569610265067656) (lf 107212852977692) (lf 8707773021182350671910) (lf 6493974569610265067656)) (node (lf 16577454263) (lf 7895990176750040891422) (lf 16577454263) (lf 16577454263)) (node (lf 135804653068499) (lf 88520082333708) (lf 135804653068499) (lf 135804653068499)) (node (lf 1153058410315186392) (lf 9002956938666584981512) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 6241361941) (lf 1080976068271767587) (lf 137453047332946) (lf 6241361941)) (node (lf 17114325167) (lf 8855274917277769089064) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 88520215658510) (lf 14832853205) (lf 14832853205)) (node (lf 3227907) (lf 9076545758776975998988) (lf 3227907) (lf 3227907))) (node (node (lf 127005338443943) (lf 7379517363785671557136) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035271) (lf 9371900848231422787630) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 1157536165915082788) (lf 16443547813) (lf 16443547813)) (node (lf 3260711) (lf 108861181181966) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 1106053) (lf 3457321) (lf 111060204470286) (lf 1106053)) (node (lf 127005338427527) (lf 8043618164838932889616) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107132035209) (lf 9372026949020989390894) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781959) (lf 1157554857613033508) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720901) (lf 3490145) (lf 9002749780780306956310) (lf 86321394720901)) (node (lf 1433647) (lf 6862945485923151052828) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 8043744296414825070664) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 17248977012) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 774698303698001936) (lf 8560235097389424853030) (lf 46731190542357)) (node (lf 1107989974220062870) (lf 9371729702649489375262) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804116066455) (lf 137449759055994) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827377979451) (lf 129751499767816) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120958896832669) (lf 954876376337989667) (lf 9224471044914414518380) (lf 120958896832669)) (node (lf 499769) (lf 7822320299542938452008) (lf 499769) (lf 499769)) (node (lf 16980353237) (lf 1157515273717448718) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 8707754992490189996044) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 137448483930126) (lf 13355901063)) (node (lf 57727112241161) (lf 5829873772398985314328) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328519691929477130) (lf 8043618185729653817398) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 136905372803273) (lf 11141390374) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 25839664226315) (lf 3285391) (lf 9003056025554968707094) (lf 25839664226315)) (node (lf 7583703087) (lf 7527091322972686172188) (lf 7583703087) (lf 7583703087)) (node (lf 1522266157846528083) (lf 9150666036628746534988) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 134705544077493) (lf 8707493781512778776584) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615985504407) (lf 900805692213190684) (lf 9076897053841562697766) (lf 100615985504407)) (node (lf 1564859) (lf 7896044219945569435678) (lf 1564859) (lf 1564859)) (node (lf 14564384981) (lf 945844441561317384) (lf 14564384981) (lf 14564384981)) (node (lf 139654822838458) (lf 78074720927756) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 999903581619609750) (lf 1144052856904466556) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1630403) (lf 8043744278822639026216) (lf 1630403) (lf 1630403)) (node (lf 14967070927) (lf 1125988427059118094) (lf 14967070927) (lf 14967070927)) (node (lf 3162383) (lf 9076743917160580661260) (lf 3162383) (lf 3162383)))) (node (node (node (lf 92919001325701) (lf 3342661) (lf 11140382740) (lf 92919001325701)) (node (lf 128104447385737) (lf 7379481339386699038744) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306960629963) (lf 9371909859828724056118) (lf 130306960629963) (lf 130306960629963)) (node (lf 68726792478765) (lf 1126008769299300422) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 113810124955783) (lf 3309943) (lf 7748524313849688014884) (lf 113810124955783)) (node (lf 16174686353) (lf 7896107269240841109532) (lf 16174686353) (lf 16174686353)) (node (lf 64327672045589) (lf 9372081009808703979598) (lf 64327672045589) (lf 64327672045589)) (node (lf 140204444672215) (lf 945830694041583624) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 31337759285257) (lf 981891931754414110) (lf 9224471024023693590598) (lf 31337759285257)) (node (lf 12685107373) (lf 9371873817837565493278) (lf 12685107373) (lf 12685107373)) (node (lf 8255168603) (lf 1157507577001721868) (lf 8255168603) (lf 8255168603)) (node (lf 9445872513900345131196) (lf 6051207673089068548108) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10773132750418941878306) (lf 8043483056850111528976) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 118211393167559) (lf 7527172396562072010796) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056849) (lf 141303082745876) (lf 1056849) (lf 1056849)) (node (lf 3326231) (lf 675618010907705358) (lf 3326231) (lf 3326231)))) (node (node (node (lf 122891) (lf 3359055) (lf 1062977062656868372) (lf 122891)) (node (lf 11068532865974057410596) (lf 6198817663272125448220) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 114912858300559) (lf 8855419042361449857082) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127393965) (lf 1157552661676752978) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 82209907429036952849072140) (lf 3416479) (lf 135250937036836) (lf 82209907429036952849072140)) (node (lf 16443220149) (lf 6715371534432717832222) (lf 16443220149) (lf 16443220149)) (node (lf 65426781003799) (lf 9150666044325327929434) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440295513) (lf 9076545756577952743432) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3959676939) (lf 954863182198259747) (lf 137452510462026) (lf 3959676939)) (node (lf 4228243487) (lf 7379508369780556333096) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 10805673996) (lf 1810525) (lf 1810525)) (node (lf 1056893) (lf 8707601870102859120652) (lf 1056893) (lf 1056893))) (node (node (lf 1026915284316102788) (lf 7379454313390888255504) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5973286983) (lf 7896107279136445759534) (lf 5973286983) (lf 5973286983)) (node (lf 9445732885817342951584) (lf 1157552657650221078) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359007) (lf 6125057700878335901710) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 9463472261) (lf 3457325) (lf 9002956941965119864846) (lf 9463472261)) (node (lf 1035923583082487942) (lf 7896107262643771342864) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1044953874296258696) (lf 7822239241346715402292) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1908841) (lf 1107975679092113444) (lf 1908841) (lf 1908841))) (node (node (lf 112710479126669) (lf 3195235) (lf 8560036930209727168534) (lf 112710479126669)) (node (lf 1360121175547961382) (lf 6862963500321660567580) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 7583965201) (lf 9371909869724328706120) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 16778535034) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1243039678521868309) (lf 954842291477176336) (lf 9224317884044176670758) (lf 1243039678521868309)) (node (lf 8120639543) (lf 7822230222052832739358) (lf 8120639543) (lf 8120639543)) (node (lf 9076770979996205891734) (lf 1157502079175065608) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827243630683) (lf 137448081276936) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 2080563215) (lf 981901273039798307) (lf 2080563215) (lf 2080563215)) (node (lf 96718788214909369626001440) (lf 9298059825442386935848) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 909815644944941070) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 9224263826554996965388) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133852274697) (lf 3375425) (lf 747680004065902612) (lf 40133852274697)) (node (lf 89464347826477860678582308) (lf 7526974227183351070744) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 119860459299010) (lf 9371846809433940754486) (lf 119860459299010) (lf 119860459299010)) (node (lf 9150666052579048063176) (lf 1157562554328760358) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 25840603750411) (lf 3457393) (lf 9224434968838395494422) (lf 25840603750411)) (node (lf 3288670225) (lf 7379535384781250838556) (lf 3288670225) (lf 3288670225)) (node (lf 120410953392339) (lf 9372062994310682837068) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117027413064843444) (lf 9224002615577585745928) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 118209782161559) (lf 981870486713819164) (lf 111063962566726) (lf 118209782161559)) (node (lf 1548349) (lf 9297996769550045495326) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 1157554855733985288) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084797) (lf 675616911396077580) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270367) (lf 7379382255796850196496) (lf 270367) (lf 270367)) (node (lf 178126521466952) (lf 8855419032465845207080) (lf 178126521466952) (lf 178126521466952)) (node (lf 17114587351) (lf 141298250317844) (lf 17114587351) (lf 17114587351)) (node (lf 3375377) (lf 9003056020057410568204) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110511187435657) (lf 3293511) (lf 909835981346619412) (lf 110511187435657)) (node (lf 1044928033423917192) (lf 9371765728147973521432) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 990906280989769868) (lf 9372026953419035902006) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129722466349) (lf 1044946175029739594) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927828394321764486) (lf 3424633) (lf 9076707901557701165092) (lf 927828394321764486)) (node (lf 12483739828) (lf 8043699236229295472668) (lf 12483739828) (lf 12483739828)) (node (lf 134705007206611) (lf 9150666041026793046100) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204310323415) (lf 1125974681820758024) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 84628054252200188107210760) (lf 981877083783626787) (lf 115462277578826) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 9150566932148176764958) (lf 12685058205) (lf 12685058205)) (node (lf 8255135819) (lf 747686058225090572) (lf 8255135819) (lf 8255135819)) (node (lf 2089087) (lf 7748308127873434304524) (lf 2089087) (lf 2089087))) (node (node (lf 1315079681447600162) (lf 6420178585559972954128) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 118210990497927) (lf 9150539918246993887276) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827025) (lf 134151224066068) (lf 1827025) (lf 1827025)) (node (lf 3473689) (lf 1044913185855012878) (lf 3473689) (lf 3473689)))) (node (node (node (lf 15944059559947) (lf 3227987) (lf 15838576660) (lf 15944059559947)) (node (lf 11879686285) (lf 6715326497336932417564) (lf 11879686285) (lf 11879686285)) (node (lf 122609439694991) (lf 9150666026733141884986) (lf 122609439694991) (lf 122609439694991)) (node (lf 1135039063399170220) (lf 1157560358258262098) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 97316511015053) (lf 3539325) (lf 7453376409769309945894) (lf 97316511015053)) (node (lf 65424767508519) (lf 8855193846986918133790) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 9372063002007264231514) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955257345633878072) (lf 7748542312855034740744) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1270046982769180682) (lf 954865381221548067) (lf 8707908153360427843666) (lf 1270046982769180682)) (node (lf 12819325103) (lf 7896026211044618059816) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 1098966829160628236) (lf 6241869853) (lf 6241869853)) (node (lf 2105597) (lf 7305658327697637818380) (lf 2105597) (lf 2105597))) (node (node (lf 30239724216359) (lf 7379481334988652527632) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964745) (lf 7822347324439237607470) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892547) (lf 1107974029086474262) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 9076536752677232869390) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 9597689991) (lf 3408175) (lf 9076842997451894620174) (lf 9597689991)) (node (lf 26940786663461) (lf 7896134284241535614992) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 8855355988668131672116) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500509225) (lf 891803996489564198) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 774704907479523460) (lf 3342691) (lf 8707773012386257649686) (lf 774704907479523460)) (node (lf 12819226791) (lf 6862972507520915324956) (lf 12819226791) (lf 12819226791)) (node (lf 14027448465) (lf 9372026963314640552008) (lf 14027448465) (lf 14027448465)) (node (lf 1675407238955171892) (lf 630578715964833800) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 30238650343447) (lf 1134986279256350736) (lf 9076843010646034153510) (lf 30238650343447)) (node (lf 3825541145) (lf 7896026205547059920926) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 141296371138568) (lf 5973401673) (lf 5973401673)) (node (lf 13946297033705294348346) (lf 5534662810227242549260) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 6375596047) (lf 981902379597906006) (lf 6375596047) (lf 6375596047)) (node (lf 2105535) (lf 9371864816135868874792) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 1062938032275816462) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 111060070252556) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188989886728962057) (lf 3506497) (lf 747687700647411732) (lf 1188989886728962057)) (node (lf 97318121824421) (lf 7379409281792660979736) (lf 97318121824421) (lf 97318121824421)) (node (lf 5167996941) (lf 7896134305132256542774) (lf 5167996941) (lf 5167996941)) (node (lf 9150666052579047833768) (lf 1157552660871446598) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9961593097067841052682) (lf 3178869) (lf 9224470997635414523926) (lf 9961593097067841052682)) (node (lf 11879702697) (lf 7896044218846057807900) (lf 11879702697) (lf 11879702697)) (node (lf 119861130453186) (lf 9150548944137946316878) (lf 119861130453186) (lf 119861130453186)) (node (lf 69827109511223) (lf 7748272096877392019464) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963857191877664902) (lf 783713199668355102) (lf 115462009143366) (lf 963857191877664902)) (node (lf 8389107771) (lf 8043681222930297585694) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 1157559253780561928) (lf 14564270233) (lf 14564270233)) (node (lf 68727329235005) (lf 909804095509004300) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319071) (lf 9371630615761105649680) (lf 1319071) (lf 1319071)) (node (lf 21743960140) (lf 9150666016837537234984) (lf 21743960140) (lf 21743960140)) (node (lf 17114587295) (lf 141300532297748) (lf 17114587295) (lf 17114587295)) (node (lf 3490065) (lf 9003074034455920082956) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7379382255801213173892) (lf 3162443) (lf 1107994367903711252) (lf 7379382255801213173892)) (node (lf 12483674284) (lf 7896107267041817853976) (lf 12483674284) (lf 12483674284)) (node (lf 1062970472298815628) (lf 8855337977568157040698) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104396091621) (lf 13557309514) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1187857) (lf 3539321) (lf 9224317882944665042980) (lf 1187857)) (node (lf 1482805) (lf 8043744272225569259548) (lf 1482805) (lf 1482805)) (node (lf 134154915848402) (lf 9372062998708729348180) (lf 134154915848402) (lf 134154915848402)) (node (lf 1144050661371723990) (lf 6125057697579801018376) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 118757994471574) (lf 1080958476085461027) (lf 9003056054142271029322) (lf 118757994471574)) (node (lf 16980091037) (lf 9372080983420424912926) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356819) (lf 891789700690919436) (lf 138003676356819) (lf 138003676356819)) (node (lf 14093889002893308837950) (lf 9002686724887965515788) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 99517145063557) (lf 7379409277394614468624) (lf 99517145063557) (lf 99517145063557)) (node (lf 127007486173319) (lf 7379508373079091216430) (lf 127007486173319) (lf 127007486173319)) (node (lf 1810641) (lf 141304022384660) (lf 1810641) (lf 1810641)) (node (lf 3195163) (lf 1107963581577723918) (lf 3195163) (lf 3195163)))) (node (node (node (lf 24740957921293) (lf 3391829) (lf 16509747220) (lf 24740957921293)) (node (lf 15906218149) (lf 7822131141761518780444) (lf 15906218149) (lf 15906218149)) (node (lf 936862535504150670) (lf 9372062984415078187066) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13577380161131920359472) (lf 17248878696) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 97316510998665) (lf 3473791) (lf 9224263840848648126502) (lf 97316510998665)) (node (lf 11437260579666835849238) (lf 8043555122140730982430) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 135804250415303) (lf 9372081032898448162936) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360920) (lf 9076707886164538376200) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1286173) (lf 981894683016511560) (lf 9003074072938827055186) (lf 1286173)) (node (lf 12819292319) (lf 9371765736944066543656) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 1157560353560641548) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 8707610877302113878028) (lf 3187075) (lf 3187075))) (node (node (lf 1324087980348203042) (lf 9371729694952907980816) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 7047028745) (lf 9150512897748741242926) (lf 7047028745) (lf 7047028745)) (node (lf 15638241445) (lf 891802896977936420) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 7453376396575170412558) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 10134610055) (lf 3391797) (lf 9076861011850404134926) (lf 10134610055)) (node (lf 26940786663433) (lf 9371873810140984098832) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829040082955) (lf 9150539922645040398388) (lf 58829040082955) (lf 58829040082955)) (node (lf 132506789404841) (lf 1157552658723962918) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918828892453707908) (lf 3309929) (lf 9224281846451064619030) (lf 918828892453707908)) (node (lf 1450033) (lf 7379508363183486566428) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 9371873843126332932172) (lf 16174948553) (lf 16174948553)) (node (lf 136905641205941) (lf 7305541231908302716936) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1252030385236410391) (lf 981868287690563608) (lf 9076861025044543668262) (lf 1252030385236410391)) (node (lf 8254906427) (lf 7379535385880762466334) (lf 8254906427) (lf 8254906427)) (node (lf 5973385241) (lf 1157516372826439688) (lf 5973385241) (lf 5973385241)) (node (lf 139654890217690) (lf 7453124193896525578252) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 52231030431767) (lf 1144034160575987747) (lf 52231030431767) (lf 52231030431767)) (node (lf 1450145) (lf 9150512894450206359592) (lf 1450145) (lf 1450145)) (node (lf 6376054815) (lf 9530515470) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 8560235083095773691916) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92919001325703) (lf 3195205) (lf 891803990382395412) (lf 92919001325703)) (node (lf 128104984289447) (lf 6715371531134182948888) (lf 128104984289447) (lf 128104984289447)) (node (lf 7315496973) (lf 9371900852629469298742) (lf 7315496973) (lf 7315496973)) (node (lf 8255266891) (lf 17248600134) (lf 8255266891) (lf 8255266891))) (node (node (lf 96216999387271) (lf 3162487) (lf 91270471270436) (lf 96216999387271)) (node (lf 11879686289) (lf 9297996768450533867548) (lf 11879686289) (lf 11879686289)) (node (lf 5704933397) (lf 9371927887421373104206) (lf 5704933397) (lf 5704933397)) (node (lf 1684415537923153974) (lf 9076437670186895654920) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1253401) (lf 927828389891694622) (lf 129755660517446) (lf 1253401)) (node (lf 4094009373) (lf 7822347315643144585246) (lf 4094009373) (lf 4094009373)) (node (lf 8255152219) (lf 1157503178955145228) (lf 8255152219) (lf 8255152219)) (node (lf 114852675792889672121417788) (lf 9395404812) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 303139) (lf 6641530507245635469328) (lf 303139) (lf 303139)) (node (lf 1468220762757857351) (lf 9372062974519473537064) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761937) (lf 141301337702420) (lf 761937) (lf 761937)) (node (lf 3326229) (lf 137448349712396) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7379454317793767399556) (lf 3342667) (lf 1107996566926999572) (lf 7379454317793767399556)) (node (lf 1523886) (lf 9371864807339775852568) (lf 1523886) (lf 1523886)) (node (lf 52232104501263) (lf 8043735281518988918842) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057627309) (lf 1157560357721391178) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 26939175837705) (lf 3277179) (lf 129753378816036) (lf 26939175837705)) (node (lf 11363716799950966136868) (lf 9371927859933582409756) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65426915254343) (lf 9372026971011221946454) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050110474928310) (lf 7453232278088559411208) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 3959676957) (lf 981880382318559267) (lf 9076861044835752968266) (lf 3959676957)) (node (lf 8523341883) (lf 7895990182247599030312) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967399051474) (lf 1157540562351046668) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1153061709118423230) (lf 7305649320498383061004) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 125906229502117) (lf 8855148803294062952464) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 9150404811357684154414) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105561) (lf 747686058896179222) (lf 2105561) (lf 2105561)) (node (lf 3391773) (lf 8559964868217642598414) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9887652997286160605194) (lf 3375457) (lf 7305649325995941199894) (lf 9887652997286160605194)) (node (lf 97318390243469) (lf 9150296715071022415900) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465229) (lf 8855365006862502707272) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011597586640) (lf 1157562558757945448) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7674638256168252850316) (lf 107212987195422) (lf 111061815083046) (lf 7674638256168252850316)) (node (lf 12282290327) (lf 8043564129339985739806) (lf 12282290327) (lf 12282290327)) (node (lf 122609976631447) (lf 10805583892) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153058410180968664) (lf 9076743914961557405704) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 4093878285) (lf 1117004865827602467) (lf 9003074085033454960744) (lf 4093878285)) (node (lf 17114325151) (lf 9150422822457658785832) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 141296773791758) (lf 14832853197) (lf 14832853197)) (node (lf 3252619) (lf 9224119711366920847372) (lf 3252619) (lf 3252619))) (node (node (lf 127005875314855) (lf 7896026197850478526480) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614601) (lf 8855401021365870575662) (lf 114912455614601) (lf 114912455614601)) (node (lf 1099008067021611172) (lf 945846092506480676) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3309863) (lf 9224263827654508593166) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 1597573) (lf 3506473) (lf 9076707889463073259534) (lf 1597573)) (node (lf 127005875298439) (lf 7527172381168909221904) (lf 127005875298439) (lf 127005875298439)) (node (lf 1044953874766045382) (lf 9298276001523035996206) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16577781927) (lf 11007172644) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 3514795) (lf 9224110709665224228886) (lf 95117487743109)) (node (lf 26941189316623) (lf 7379454319987958022172) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448785) (lf 8855401035659521736776) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867093) (lf 16510099574) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801155093) (lf 783705503086960656) (lf 8707809049979369701414) (lf 46732801155093)) (node (lf 3825655861) (lf 6862999530218191224862) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 630578716837249032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732002907) (lf 9003074032256896827400) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 990895282853224588) (lf 963883575726948387) (lf 137455329034356) (lf 990895282853224588)) (node (lf 499761) (lf 7896107275837910876200) (lf 499761) (lf 499761)) (node (lf 14832803997) (lf 747686058359308302) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 108861046964236) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 9076897040647423164430) (lf 13356032135)) (node (lf 26940786647049) (lf 6198808653873847435288) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175328519692063694858) (lf 7896107283534492270646) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136905372803241) (lf 17248337958) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 25840603766799) (lf 3375473) (lf 129752439291926) (lf 25840603766799)) (node (lf 3288703017) (lf 7896026204447548293148) (lf 3288703017) (lf 3288703017)) (node (lf 185823237144659) (lf 9298239989218691383372) (lf 185823237144659) (lf 185823237144659)) (node (lf 1135043461982748884) (lf 76974940848136) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 118208171548823) (lf 918820090991108124) (lf 9224471006431507546150) (lf 118208171548823)) (node (lf 16845889723) (lf 8043618172535514284062) (lf 16845889723) (lf 16845889723)) (node (lf 14564384969) (lf 1044923633363648520) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 9002650696090946486284) (lf 2072701) (lf 2072701))) (node (node (lf 999903581619609742) (lf 5756068777307456864272) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1663171) (lf 8855401018067335692328) (lf 1663171) (lf 1663171)) (node (lf 17114587355) (lf 88520752545812) (lf 17114587355) (lf 17114587355)) (node (lf 3211535) (lf 9224317869750525509644) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110511187370117) (lf 3162439) (lf 1098969576328445972) (lf 110511187370117)) (node (lf 128104984289417) (lf 7600842268271616311320) (lf 128104984289417) (lf 128104984289417)) (node (lf 121509793849485) (lf 8855419040162426601526) (lf 121509793849485) (lf 121509793849485)) (node (lf 59930564993069) (lf 1157562556476244038) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 113811198697607) (lf 3342711) (lf 108862657576996) (lf 113811198697607)) (node (lf 8855234388183685070992) (lf 8043681221830785957916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7852433429) (lf 9150548947436481200212) (lf 7852433429) (lf 7852433429)) (node (lf 140204444672183) (lf 1044909887320129544) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 48929945329673) (lf 1116979577059827742) (lf 9224480031222948347974) (lf 48929945329673)) (node (lf 12685107357) (lf 8043735266125826129950) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 738667307118895116) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345000124) (lf 6124994649384040972300) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10773132750418941878306) (lf 9371648630159615164432) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 127007486189767) (lf 8043699245025388494892) (lf 127007486189767) (lf 127007486189767)) (node (lf 106390194915959185433296928) (lf 270356) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375385) (lf 738668406630416398) (lf 3375385) (lf 3375385)))) (node (node (node (lf 5033287691) (lf 3490127) (lf 15570108436) (lf 5033287691)) (node (lf 11068532865974057410572) (lf 6346391615862070296604) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114912858267791) (lf 9150566947541339553850) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135039063399366860) (lf 14094180434) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 82209907429036952849072136) (lf 3441021) (lf 137449960325156) (lf 82209907429036952849072136)) (node (lf 16443154597) (lf 6862945487022662680606) (lf 16443154597) (lf 16443154597)) (node (lf 65427317907527) (lf 9298239996915272777818) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528440295481) (lf 7453376393276635529224) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6107160587) (lf 981884780365135907) (lf 9076897073632771997770) (lf 6107160587)) (node (lf 8523341871) (lf 7822230227550390878248) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 9396297740) (lf 6241869909) (lf 6241869909)) (node (lf 1056889) (lf 90169349013516) (lf 1056889) (lf 1056889))) (node (node (lf 1026919682362613892) (lf 8043537100045640073232) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7047028807) (lf 8855337970971087274030) (lf 7047028807) (lf 7047028807)) (node (lf 23757406242) (lf 1157554856673509398) (lf 23757406242) (lf 23757406242)) (node (lf 3408159) (lf 7748371179367729233934) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 11074084997) (lf 3506477) (lf 8707908115977032499214) (lf 11074084997)) (node (lf 1035927981128999046) (lf 8043681215233716191248) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443769480) (lf 9371765743541136310324) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642313) (lf 1157560355171254308) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552868493) (lf 3228003) (lf 91269531746326) (lf 112711552868493)) (node (lf 1360121175547961358) (lf 7379472334386467536924) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14027448525) (lf 8855419050058031251528) (lf 14027448525) (lf 14027448525)) (node (lf 1675407239156768852) (lf 17249026170) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1243039680132481045) (lf 963849490866135056) (lf 8707908129171172032550) (lf 1243039680132481045)) (node (lf 3825639465) (lf 8043591150937750011934) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061472918) (lf 725157614459142152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243630651) (lf 9224470989938833129480) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 4228112407) (lf 1135023662652096547) (lf 4228112407) (lf 4228112407)) (node (lf 1564861) (lf 9371846801737359360040) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 945844441963970574) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 7748542315054057996300) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926016521) (lf 3408193) (lf 909809593067159572) (lf 40134926016521)) (node (lf 89464347790445215167578120) (lf 8043483061248158040088) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 119860593516738) (lf 7896125297933001785398) (lf 119860593516738) (lf 119860593516738)) (node (lf 9150666052579048063144) (lf 909835987185123398) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 43433863536651) (lf 3482023) (lf 134150485868566) (lf 43433863536651)) (node (lf 7583703081) (lf 7527109337371195686940) (lf 7583703081) (lf 7583703081)) (node (lf 981902380739748034) (lf 9372081008709192351820) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1135041811574325428) (lf 639585915219591176) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118209782210711) (lf 981891931620196380) (lf 9002920943954426413126) (lf 118209782210711)) (node (lf 4094124085) (lf 9371783745845017919518) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 10805641224) (lf 16711885013) (lf 16711885013)) (node (lf 68727732019293) (lf 738667307118788620) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270365) (lf 7600743184681767469072) (lf 270365) (lf 270365)) (node (lf 178126521466952) (lf 9150566937645734903848) (lf 178126521466952) (lf 178126521466952)) (node (lf 14967038111) (lf 91270269943828) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 9076842996352382992396) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110512261177481) (lf 3342663) (lf 1044943972181000212) (lf 110512261177481)) (node (lf 1044931881915957384) (lf 7379535382582227583000) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1062963875027697804) (lf 9372062982216054931510) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 68726792233005) (lf 1157552661139882058) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927837190414786694) (lf 3449251) (lf 9224281854147646013476) (lf 927837190414786694)) (node (lf 1491124) (lf 9371864809538799108124) (lf 1491124) (lf 1491124)) (node (lf 1098999269854716114) (lf 9298239993616737894484) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310323383) (lf 7453160220494521352200) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 84628054252200188107194376) (lf 918828887084204067) (lf 9224317903835385970762) (lf 84628054252200188107194376)) (node (lf 16980091061) (lf 9298140884738121613342) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439179) (lf 1157516373094875148) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889002893577470014) (lf 8559964867118130970636) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 99517413531813) (lf 6641539514444890226704) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007083520135) (lf 9298140892434703007788) (lf 127007083520135) (lf 127007083520135)) (node (lf 2105567) (lf 141303619682324) (lf 2105567) (lf 2105567)) (node (lf 3490073) (lf 1062927584632930318) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42332338626571) (lf 3277139) (lf 1099008059235991572) (lf 42332338626571)) (node (lf 15906250925) (lf 6862900449926877265948) (lf 15906250925) (lf 15906250925)) (node (lf 122609439662223) (lf 9298239979323086733370) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135037413527748780) (lf 1126015366369067090) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 114908697059469) (lf 3359103) (lf 7748524314949199642662) (lf 114908697059469)) (node (lf 34638307581975) (lf 9150341752166807830558) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 9298276037806919712880) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554793) (lf 8560199052099731406856) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1270064574955225098) (lf 981886979388424227) (lf 127557442535506) (lf 1270064574955225098)) (node (lf 12819325087) (lf 8043600163634562908200) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 1107962482066202636) (lf 6241820749) (lf 6241820749)) (node (lf 2105593) (lf 7453232280287582666764) (lf 2105593) (lf 2105593))) (node (node (lf 10846928735012546469922) (lf 7895990169053459496976) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 57729259986953) (lf 7896134300734210031662) (lf 57729259986953) (lf 57729259986953)) (node (lf 15436906690) (lf 1157560354231730198) (lf 15436906690) (lf 15436906690)) (node (lf 3227941) (lf 9224110705267177717774) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 10134560903) (lf 3440943) (lf 9224416950041839468558) (lf 10134560903)) (node (lf 31338833174565) (lf 8855364976076177129488) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829174317131) (lf 9150503893848021368884) (lf 58829174317131) (lf 58829174317131)) (node (lf 1621361844068098088) (lf 909818394999078950) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 918820095555379332) (lf 3178857) (lf 111060741341206) (lf 918820095555379332)) (node (lf 11745419407) (lf 7379481341585722294300) (lf 11745419407) (lf 11745419407)) (node (lf 14027432137) (lf 9298276015816687157320) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028053) (lf 5534653800828964536328) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47830836387863) (lf 702645107102547992) (lf 9224416963235979001894) (lf 47830836387863)) (node (lf 8120639529) (lf 8043600158137004769310) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 725162012505718792) (lf 8120901719) (lf 8120901719)) (node (lf 13946306040904549089338) (lf 6051171644292049518604) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 6375858207) (lf 1080983764853276707) (lf 6375858207) (lf 6375858207)) (node (lf 1548465) (lf 7896134297435675148328) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 1157554856136638478) (lf 6376087583) (lf 6376087583)) (node (lf 3178761) (lf 9002920912068589207564) (lf 3178761) (lf 3178761)))) (node (node (node (lf 84122371432583) (lf 3522881) (lf 909817289648668692) (lf 84122371432583)) (node (lf 92919941079177) (lf 7600770210677578252312) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710733) (lf 9150512902146787754038) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052578913616040) (lf 1062958374515998790) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9961593105863934074890) (lf 3277173) (lf 7453232293481722200100) (lf 9961593105863934074890)) (node (lf 11879702673) (lf 8043618171436002656284) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 9298122896727891165262) (lf 1744981) (lf 1744981)) (node (lf 66528440148023) (lf 8559928836122088685576) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386419859607) (lf 819741997224189982) (lf 9224317901636362715206) (lf 963870386419859607)) (node (lf 4094074925) (lf 9150485867354883948574) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 1107974028146950152) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658419804) (lf 945832893064839180) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319069) (lf 5829873768000938803216) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 9298239969427482083368) (lf 1630279) (lf 1630279)) (node (lf 778333) (lf 111061479538708) (lf 778333) (lf 778333)) (node (lf 3522833) (lf 9076861010750892507148) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7379454313395251101828) (lf 3195211) (lf 1126008766681628692) (lf 7379454313395251101828)) (node (lf 12483674284) (lf 8043681219631762702360) (lf 12483674284) (lf 12483674284)) (node (lf 1695823) (lf 9150485882748046737466) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 13557047370) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9346855575561) (lf 3187075) (lf 8707908128071660404772) (lf 9346855575561)) (node (lf 64325255864357) (lf 8855419025868775440412) (lf 64325255864357) (lf 64325255864357)) (node (lf 134155184283858) (lf 9372081013107238862932) (lf 134155184283858) (lf 134155184283858)) (node (lf 1144050661371723958) (lf 7305649318299359805448) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 972865490711134344) (lf 1135001672419213347) (lf 9076843030437243453514) (lf 972865490711134344)) (node (lf 4228341815) (lf 6641611585233067819048) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855819) (lf 945832893064945676) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153061709118619870) (lf 9076473701182937939980) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 125906229469349) (lf 7526983229984559317008) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489772093634) (lf 7600869301964008489006) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2105565) (lf 738678859641421846) (lf 2105565) (lf 2105565)) (node (lf 3244315) (lf 1125977980355641358) (lf 3244315) (lf 3244315)))) (node (node (node (lf 42333143965709) (lf 3424597) (lf 16778215444) (lf 42333143965709)) (node (lf 12684992653) (lf 7895918118056491204636) (lf 12684992653) (lf 12684992653)) (node (lf 999913480378728590) (lf 8855355999663247949896) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 111225898279994892218925104) (lf 1099005863232700520) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 114908697043081) (lf 3506559) (lf 7748542329347709157414) (lf 114908697043081)) (node (lf 11437512784544570728486) (lf 6862972508620426952734) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 119311441649815) (lf 141296371245064) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315284712) (lf 9224281838754483224584) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1946329101) (lf 1117002666804314147) (lf 134154512400466) (lf 1946329101)) (node (lf 17114325175) (lf 7379535391378320605224) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 1125988426924900364) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 91268860657676) (lf 3195139) (lf 3195139))) (node (node (lf 100617059377319) (lf 7379508356586416799760) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874249) (lf 9298086850338686091310) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 1157533966891794468) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 7748524301755060109326) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 11208351879) (lf 3424565) (lf 9224434964440348983310) (lf 11208351879)) (node (lf 57727649128487) (lf 8043744265628499492880) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979607051) (lf 9298113875234985246772) (lf 58829979607051) (lf 58829979607051)) (node (lf 128108608430249) (lf 1062940782329954342) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7527046286980976582788) (lf 3342697) (lf 115458787917846) (lf 7527046286980976582788)) (node (lf 3288719405) (lf 8043591149838238384156) (lf 3288719405) (lf 3288719405)) (node (lf 14027399313) (lf 9371900864724097204300) (lf 14027399313) (lf 14027399313)) (node (lf 136905641074869) (lf 7453115184498247565320) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1252047977422454807) (lf 711654505380560924) (lf 9224434977634488516646) (lf 1252047977422454807)) (node (lf 1414197357364871227) (lf 7527109338470707314718) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 8120901705) (lf 891801246032773128) (lf 8120901705) (lf 8120901705)) (node (lf 139654890217658) (lf 7748272099076415275020) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 86441664369572614550765582) (lf 1135039055815114787) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105521) (lf 9371873823335123632168) (lf 2105521) (lf 2105521)) (node (lf 8523604047) (lf 17248141326) (lf 8523604047) (lf 8523604047)) (node (lf 3178765) (lf 8707809035685718540300) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110512261111943) (lf 3227973) (lf 909818389160312852) (lf 110512261111943)) (node (lf 128104447402121) (lf 6862945483724127797272) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 8855401025763917086774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1098987171535028294) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431687) (lf 3211639) (lf 9076545771971115532324) (lf 113809185431687)) (node (lf 16174686381) (lf 9371783744745506291740) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158293) (lf 9150666037728258162766) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684412239320891446) (lf 9224011622776840503304) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 13745439023113) (lf 954849988058570782) (lf 9003074066341757288518) (lf 13745439023113)) (node (lf 8389107757) (lf 7896134291938117009438) (lf 8389107757) (lf 8389107757)) (node (lf 52232909905995) (lf 88520081440780) (lf 52232909905995) (lf 52232909905995)) (node (lf 114852675792886373586534460) (lf 1098955282677137420) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 319523) (lf 6862891436130552741904) (lf 319523) (lf 319523)) (node (lf 179225630408775) (lf 9372080988917983051816) (lf 179225630408775) (lf 179225630408775)) (node (lf 729169) (lf 127554154201108) (lf 729169) (lf 729169)) (node (lf 3211543) (lf 9076897039547911536652) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1006739467) (lf 3391821) (lf 1126010965704917012) (lf 1006739467)) (node (lf 1417261) (lf 8043735262827291246616) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 9150539925943575281722) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590605) (lf 1126010968322555978) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361882121) (lf 3309947) (lf 9003074047650059616292) (lf 44531361882121)) (node (lf 11363716799950966136852) (lf 9372026939125384740892) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 65426915254295) (lf 9298276023513268551766) (lf 65426915254295) (lf 65426915254295)) (node (lf 2039929) (lf 8560036922513145774088) (lf 2039929) (lf 2039929))) (node (node (lf 6107160605) (lf 981883680853491747) (lf 9224434997425697816650) (lf 6107160605)) (node (lf 4228309039) (lf 8855220874082240544808) (lf 4228309039) (lf 4228309039)) (node (lf 1126021967399051466) (lf 1044923633632083980) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1153061708849987774) (lf 7453223273088327909388) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 125906229436549) (lf 9150296708473952649232) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 7600896323561772761134) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1777825) (lf 891801246972297238) (lf 1777825) (lf 1777825)) (node (lf 3440925) (lf 8707538820807587446798) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9887797112474236461066) (lf 3408225) (lf 7453223278585886048278) (lf 9887797112474236461066)) (node (lf 103915460010125) (lf 9297870667660967264284) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965263) (lf 9150512912042392404040) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011597390000) (lf 17248911468) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7674638256168252850312) (lf 119859854393379) (lf 9002920926362240368678) (lf 7674638256168252850312)) (node (lf 16577388711) (lf 8855220868584682405918) (lf 16577388711) (lf 16577388711)) (node (lf 135804116164807) (lf 141303082745889) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 8707908112678497615880) (lf 2056315) (lf 2056315))) (node (node (lf 6241361933) (lf 1135019264605519907) (lf 9224435013918372233320) (lf 6241361933)) (node (lf 516157) (lf 9297996775047603634216) (lf 516157) (lf 516157)) (node (lf 16980353243) (lf 725162012908371982) (lf 16980353243) (lf 16980353243)) (node (lf 3260675) (lf 7453376395475658784780) (lf 3260675) (lf 3260675))) (node (node (lf 127004935774343) (lf 9150404794865009737744) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668906183) (lf 9150548926545760272430) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577798375) (lf 1044925284308811812) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 7748542316153569624078) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p39565 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30ec500845501d611e2968c2af05622dd40278a00a59f17741d08158a59b07143b5876f189e1dc4626876d18a21d842f085dd0bae0e841cd84d9030a1a1455586ed258a05dc466864b0c921e345e08c310f6211540478a0105624abe24680e8838b1dac3b78c4f0eda31442ee85d7255e07142f885f71cf21a1c26c8c3ca597153472552c98562123433b52c786761cfa962c3410af21bb439f92c391964a7647288e2838b1dc43b686670cd24abc31f876b0ede313c6268c510ec2175c1d0839b038a2dd418b82af25864b1437688cb119a1e2c3c688e3115619dc2de848d0e7e28041a0808f25394b163b5876f189e25ac2ee83a10a3e148c6168a4d02b24a8c023800aa5871db43b5876f189e31441cd86850d12303c8ef82e8a5834af4500802b257f056452652bd8bc20e841cf808f02014aee2648875119525a64b483b4a56b0eb44b4c845112207320e2c7710eda199c218866904be1dac4b4876f04264ad435386a9096e0b540e781c51c111e163c28843076907163c481c4a5731fcc95bc87b10854ad63b587710eda19a41cd92b50feb4ac460747898fea1e241da52b58ed61dbc627876d18a21a2474252af8ed61dbc6278771189a25ac3b685e10bba1834308860f16ea30b4957876b0ee231343b78c4f0c1e30b43088b750c1a25ac1cd82cf256a17e417452b58ee21db41cf8669039e094401f92aca563073c1744e6ba56239aa959c7930fa14ac625e8dcea55f17dc33484070ede1db41cf85ef0d5218240e7824aa55b01240054dd19ba21b846e052ab87624aa62f3883b254f235c44552a58bf219a2951c5dd07420554950c01702b14a7e2eb83a10736062294ec18915554a6e033842290df17ec8e3477f800621bc452877ea53317842ee800d08214a5e3fb879791ae1e5a94acc6103e94a4e3ff9201a4020f02948c50125094a3e16d81cca51b1dc43b68666a517189c37e52898576073c93752878576073c1244a93a50e0cd41988a92a50f2a3419f8abca50b0e941ef5283892e1022933d26703014a062e78478a4ff0e542e781a6a4fb171c3a8925f10f949ee1a69279836e061293bc1b7068e0dac1d152758962156a341c7710d0536b66d68dab074511ce2148472a4e720bc1c65271a4e202ac0548af8a4e32cc40538be2a4df0924128860304214986930838ca4db0e941e4800aa4d71e4c44452698f1a2332933c5c70fba239443f526591ca202a931c1b70b16024c0c3487591ca21d2442c791110a171a930c82d24bf23c4477525d8faa496e46c87bea4b343542a490cea4af239440e5255849e009c20752538a661bea928c17310db21b4927c8c10fad4936193924b85f20b4a6a5c62b0df935266a58d490745384e7088e13074549260dc92390bba0e8a923c18105c21f7c40fc8cf103d491630185eea48717c42f7524186960aec1d1523f8bf2112a0a9c1b902a506860da81a09b6336bc6d883a2a47b16243a5523b836a06e45184535837214d40ab52398372055a91bc1b506de068291ac85910d948ce46087a8a4630e9c217482791e2209a917c32b04b90f5e1d283d6a45b1d8c2cf8754a4571d8c3aa52298eca15e41c68181105e489e47287dca44b1da433a9223871a22b44578832a4432394454521f90da236e46088daa43b09cc04a521b8bf617ba450c8d71141486663081f0a42f22342f352158ff6484e45287c0a42317842eb80170016483e0068454a3ef152c8fb4b8d83d61db43b5839f0382086c1258b8f0e022e325bec5e107420e7c04780fc96f71dc43b78b7d16ee183c5bd520d90f62132905c015019948268e687f6a40f1dec3eb4cdb8ee21dbc66d47898f122112902c7890ffd480e3ff83c324031e2442747798ef221241e151ff831a05cc05c87d50f4f23643d351fd8a02009409d51fb8efe000a8fcc18b0275312e3b8876f0c2618546254cdb8c26185466d51f789c247d61e191f3895647c642488d910d521664608858a3df01848f6c3b50eeb20ec3ba87738ee6000a448c7890fe91e0610d876f0eda179c44588910eea1e043f5886f039612a416a84b70d5547ae8dc8868a3d301848d451df8ee21db48ef51ad800646b40e647b991ae1ee28f3c06102ee05c28f2c017001521c643d8870a3c7179c254889123c3229443751df84ea19a28eec29b04b931862f387f911b2223262fc76f0eda317c3448c60a3b71db43b5832b0e3d476610d81f2a3af041c6e751d58bd21dc43b785e10bba18042048636a3a717742eb84d8a3a305dc08851cf9122179a8e6c8d70fd51e7e46b879ea32b465442c477b91821dea8e5c03b01fd47262ff8e8898131ae46044cc38d6e330a8e3c76f0eda0b9c354519ba336109a42dc87b10b547162198424a387008400551c19c16086c73c51bf8ff207ba3bec42510b21df48dec77b0005466e8cd8858a37721548dcc8d7107546de3b7876b09fe1b528dac04702b146ce2f388930f071e143c18002a363007400551af800646b63f588d70ee546ae0348261086e46a60bb8082a34f005400551a58786468e42487790eef1ddc00151a1911a467e46c8848a33b39642a48e68a3371df4447c88f0bcd46663b7876d17ae2fd43448bf6a32f1b541808508a32b2304447519391b21fe28c8c1bf03e9463e3b7876d0ed61b6436a82c90bd21aa28c6c6070dad462e1cf81f70495) (ReplayFast.packedGroup 6 0xe7c0808029009a08cc52e88050a461e3c46886eca59b1dac9668c19257e25a43b68caf0ee232a42f083a1073e073c0ea82451796040404f8a10a5bf17d43b8876f0c0608e431752cd90de1dac3b68caf0ede32b4189833b0d1207043b082dd103a1e2c46586ed0a36474c64f52bf92d21dac3b68caf1ce621bc73c872923b639f28cac88b0bcd26062f39195084525a695792cd05aa1db43b8866d04be1dac4c0876f195a32bc65485e10bba175c95f8687193e4b7c94685e90be2133c4b486e10c1e31ec20391b7256a383a4b4c9691c014b7e3b6877104ea19b296bca1125a700ac62752bfa59a1db43b8866d0ed626043b78cad19524afc0ee8666a59b1db43b8866d0ed626043b78cad195e32a460c92af0d1209d495fc76d0ee219b412f8e0b251a17c473c860f0c220ec495c81c8a55f1dc43b685f70ccd49ee3b7876b195a1db4657839b0d0a1a2471cc2e9183134863ee88e50f9132765f580ab193931463c788ac989f056452e4c4d873630f634282e89877007c07f4c3187360ba2616c39f0736002c0ed8175801a0a0a04fc17504be192c03a809f1ac5303e3b8876f1cf2382c12286378c6e17a431a4bc19a420f9c6944b758022002a555c039001529361cf824b049e280600791a692d7070417447f58bc2175c22a41c58f262022049c09323a61fd20cec24503c9024e3b58771189a1dbc627819d185a183c244876d18a21d842eb8685012617cc35481c517820aac325833f0cee22a43c588e30e7e15e493d8aaa838b024c2f9876f0eda1dc40ce862d0d52180c31b8685038a1dac4b5839f07364a1c0e78029050600345008b1b14992806035876b0ee231343b78c4f033a30b4307851f09121d8418c86ed119a1e345ba81b10f622aac0458a01056203a25bac06b0ed61dc4626876f189e0674616860f0a3e1db46288761258a30ec3248a01011e30c258dd2a30015024e3b58771189a1db462881c50ede313c0ce8c2d0c1e39cc3248c310c962f04342851f12d617741d08b1b00d6023c0498a01155630ec18c92e096371dac3b88c4d0ede313c0ce8c2d0c1e37042eb83a1073635840c4817715551fd63b6876b18a21dbc6278c3d0d0e1dc4626819d185a183c0e285e10bae0e6c1d58c3108aa01ac58d92bf1d02192c5e0808f012628045558e39062e0c4c3fa8b749637175c2f081c50ed61db46288771189a067461683ab18621154035876f189e183c4b5839f1ce6192c5e0808f0122024c5008aab1c720c5c18c831316ea293460781cf04a200f4005419d838a1dac3b78c4f0ee231343b68c510bc217740ce8029255e30c43248b1b187a1a1c74092d508214b0613980989637067401485dd0bc2102458d876b0ee231343b68c51255e30c432481c50bae0e846e2815909a2293409f8de7188b140409c4b1b8ed61dc4626876d18a24abc6188649033a00a40e285cf07420e7c1cd8395004200941e681a92492379c6228b1b022e2932957c19d00521dc43b785e10bba175c95792c10822475431785f309b14b063b58771189a4abc5ba819d00521db462885dd07424b3432592c117814b46012800aa59b1db43b58c510ede313c61e86870ee231349578b750c2207147398e81257f17cc95f52af833a00a42f085dd255e183420852bf8ede1db435352af838a4abc73986230c3e1dac4b585eea55f067401481c50ed61dc4626876d18a217842ee85d70c964b7c5e092bd14021154208806b012618345558e39187a4abc9698c3aa55f0674014876b0ede313c2ee83a10a464afa61dc76d0ed631442bc8771189a123415881b30ede313c3b083a1187538e63b6876b18a215e43b88c4d091a0ac40d9876f189e1d841d086870a3630ee37688cd0f1a1ec444080e50b8e0654050927f163506762f085dd18761834208876b0ee231343b78c4f187618445ba876d18a21d849688051009e293450081b1091a067461886491c7201ac07487b50f2222c43394e398ed61dc4626876d18a219240e28d6300ee38e20cec76b0ee231343b78c4f187618445ba804f1402014452692d725a207142f085d7033a115271cd29f155506763b58771189a12343b78c4f0a4606c43b68c5100d603a43d787b10f661e2c3c6878f10161f2c4198883029a067455580931782192c19f8266833b044c3b6876b18a21d842e783a1072a15e41a085c7071a06740d28b1a987707143b5876f189e1dc4626876d18a225ac2f085dd0bae0e8461d864b0c922f0461892df255e1154035808f0126280455581b3056215e41a08e390f5e1e2c3ee8181259a148c970ca4d259e48440aa52df8ed61dbc62785dd07420c6496b92bea55f1dac3b78c4f187a1db46288687255e34a469a92d58be61a9a957c76b0ede313c61e851b0eda314434387610dda23343c687b10ee2313461d86491862192c5e081c50bc2175c96884551c7301ac0478a0103664aba61dc1c50ed61dbc6278771189a1db462887611a5a39cc20192d1187622ac3c688cd25ae38e461e86870a361bb271cc76b0ede313c0e28d2d25ae39cc2018e3907c212dc96a851725bb0f0496dc3b325b346e442352d7862e0c645ba805114994b560e28d2d1ce6100c3b58771189a4b4461d88ab0f1a23343b78c4f0ec217742eb86ed25a71a1426c4c3b838a1dac3b88c4d0ec217842eb85cf0cee121423f848d1862)) (q (ReplayFast.packedGroup 6 0x25a65e083f512d1027e3b8876d0ed6027c5088cf2979718545dc4b958bf6079a134cbbf0c1e09a25c7c611171d2b3e3b6876b0ede33d43b88cf30bc217742088c9b0c1e00b46944a5d8eda1dac2e78395074206a45aa876f19ea1d842f085dd080e364c71a8de51936066c1f285c70dda49a44404a118c9a2f4a4c1c76d0ed61dbc67a877119e617842ee83a1073e30ec07f8bbf0042184420486371ce9027e3b8876b013d25a61f48e348e6b1dc43b786370ed633c45308bb9192a1854134c0311a51027e324864f17a102163b8876f0bc217741cf82490812180c316403d807a306434287b700d6027c30682690ede1dac656877119521d842f085cf073e25a49518a5d0362148c37688cd0f1a1ec40428c3b14220ac424680e901ca00a40508249004e07e423c8c9c810b25a404f8c190be61dc43b6839f0ede0e5431786030bfe1aa40428305059200748ee4085873630643b7809f0eda1dc43b58ca9172a0abc656860d0d0a00f43b089692546297429186ed119a1e3441881b1195e1cd43258bcb0bae0e8404982d304a62fac0c2835f159e0d041c6403d8ed602144c1876f195a0c5c5ca803d001533de34491d6983309a43b5876d195e0e6c042809f0c1a260c3b78cad0ec2175c1d0800b25460ba452e8c190a460c6467b818502062b3a61dc5e107420e7c01c8c3b049133de344833b05be04a6376881d11ca232a01ec76f0ed632b42ee8319061a2974049803d025248e259dc3b52572072a39ac73512d302143b5898300151cd670e89690046007c39a496992d234b41348e050ed60e7c67b4735813e18343b8876b195217841cf83a101fe28441588761091a19dc456878f110620cc455878d119a25a46cb8cff0ede32b43b68caf0b9e0e6c1ca8de7249206a452e8b3b0a460c640cd81990dda171c39a838c9c3b25a43b585cf07420e5400b80151bce365c0d4924699ef0924710821917291ede3b5929f159e25a43b88ca90eda32bc1cd839f04d20a0c5e5864b1ac605dc6e24085813e09a44b4876b0eda32bc3b88ca90ede175c1d0839f073602143db82831796192c6b18d2d03122b3c03a8a1118f7010402186368f6f021404f860d04d225a43b7876b195a1db4657877119521d842ee83a100d6003493d8d2d19ee05643258a5d1796148c18c80870dda284446a82b1091a03a43c9c7930f6d021604f860d04d225a43b7876b195a1db4657877119521d842ee83a1073600a4739815914ba148c18c8c7b1422021c0428bcb159e192c6e292c502061a1471c4c7b8ed60e8401485dd02b2297404f839f04d238745ca82490c0600b463d86230ed6260c2f74e7380520e7c134876b12d21db46578771195217842eb83a107360a0c0808bcb257e284270ec0290ed617842ee83a1073e387408092d69c3b1dbc3b58cad062e084c014809f0c1a09a43b68caf0ee232a43b085dd07420e6c0ac91d514ba18bc291802b0be628441748087010a30645e58acf0d12192c962409f84d225a43b7876b195a1dc4654839f0736027c1418e73172a184470e9299001a021c63d8d29005e284270ec76b1306002c134876f0ed632b43b88ca91ce62e543088e010b9e0e841ca92cd1c3a08646948017002a495a966c76f0ed632b43b88ca91ce62e5430885cf07420e54011801f24af37940d28d93248f063459d51a1805634a2739c26912d2027c1cd839f05061dac4c182510496327e00c8c4f801a002a1ddc18d1b25027e13489690ed61dbc656876d195e1dc4654839f1796192c739860f0c2231ec5ca8251009e0124508809f159e026494f426992d21dac3b78cad0eda32bc3b88ca9193e00441348b950c220eec5e581e50c9617d473943bb84e6327a16ec3bb2342179a134cc9f00d607043b5876f195a1db4657877119521d846278c7b0a3e122430782691796073c60c868906760c4c37688cb0f16207416e52218ede1db435442698556192c19f82690cee48844054c4f8ed6313c02792571421313e64f801112d21dac4c1876f195a1db46578771195217842ee83a1073e313c3448c19039e2f2c3258d2d02b2371452e813f0132002c6f3801d01fd313e64f801100d607043b7876b195a1db465785dd07424b04567809d0af20d040e78c190626491c0818c4ea48f06bc92352c18742175c1cd8184a4af035464f80112581327e0e0876f0ed632b43b68caf0ee232a42ee85d707420e6c64f860f0c2231ec5ca92cd14224b4c0d992e1039e306419d8189159e495c0ac8a5d0206372a92bc3130052014452e85230206053c17092570f9149562f085dd073e00fc92a52e3804e093a970c76b0ede32b43b88ca9193e183c63d8611172a4b3450889690eda32bc2eb83a107362f2c95fc64b1ac601d495f52d38ed61dbc65687711952327c3078c7b0c222e549668a1112d21db465785d707420e6c3448c19039e07545e5809f257d4b362f083a1073e013c0804c9f8ed6175c1d0839b193e4b3495fc189159d327e970876b0ede32b43b68caf0bba175c95f868709b2327a95fd2bf0ee21dbc3b58cad172a0c5c31b81c125a54b8695f876b03821dbc65687710bae0e841cd868503122b3c9668b950c6e0c5c969c76b074217749708a1125c600a496952e38ee21dac654848d055e1d8411988030f1a22ac33a52e18ee21dac65482af0ede32b43b085e10742) (q (ReplayFast.packedGroup 6 0x1dbc3b88cf106261db467986890ec2232c37687c9178229842ee83a102b231146024cf78d6e024a622c047008a2e3a602d2a3248d2f0618981af0a46040c0a540bb836215e40818cfe810b1dac3b880850176475a411cdd11b9d20163b7876b0c0e0bfc36b47b3915e20123c8c1b117811e3e1c6814d106204a646787ca810b1dac3b7877119e2495c530801101861a1418c85230ec20e7c006879104a2183437688cd0f1a20c44648795104617cc910808516a604a40f587b3012604541b082f481871db43b5877119e61dbc67885dd0bae0e6c061408581761dac3b889a30016004492b8a610eda33cc3b78cf10bba175c1cd80c30f1e21bc34280bb0ed61dbc3b88cf124ae298418c85230eda1d842ee85d70b9e0e841cf8395001a1e44128860d0be61bb43538085119a13443c688310f6631140d247b382521dac3b7877119e2495c530831903621db46798761059207dc6388c05066a0d641c682a3053e28840438bd08f23003492b87710ede17842ee87352532102430085f30c5d1e3e43780bb24ae1dc43b589a30ede1db41cf86a90be6002c006929904a21cd21e6c831071904a63b587710176268c005876b0ee2495c530876d19e61dbc67885e10bba175c1cf839b00220034124873525321024300862f0be6030e26c82e919a233dc61040bb818604a400e8deb0ed61dc4061925714c204a405d8b530042005400f92cd0c1a00743b78cf10632148c0d8806b0eda33cc3b085d707420e6c96381150d62024c37588cb0f161f740c28adf0af2057467f8c7102060eee1648c2082531dac3b7877119e217842e783a1073e0e5407f8017007600e40d48b8f0c6e2d4c062c3bb1bc9030e3b58771073e0e545108791018600a400a80170036006401f8c9509160314306812905363012094c76b0ee2173c1ca83a103522d4c3b78cf124ae298418c8523036201ac3b082a3014e03a46c087b1258e1e3435888cd0dd503163b5877114421e44061803f192a122c00c8029073e092c0e0876b0ee2495c53081b100d61db4679827317a20cfc154826301d2202c47287ae81871dac3b88a2124ae29840618c95005a34c2061c79102521dac3b88a2124ae29842eb83a107364954306927b0142007400f80c5198212043d98c0501862d4c1e682a917a24a1c610810325c10f363b5876f0ee233c492b8a610632148c0d8806b0ec20e5407287b10f1e1e341b083cc8f671dac3b7877119e2495c53083190a4606c40358761072a0a8c07287b10f1e1e341af83cd919a024c37586b10609031693d801f01421e4492a860d0ed61dc492b8a6114420f340d8806b0bba03140638b53180a0d94151878f01ca121c941803c8f1f1dac3b7877119e20c6429181b10eda33cc3b087b10f661e343c788cd10661bb41c68689067e30849438bd0a4f71dac3b8925714c228843c883cd0bc24a043c8876b0ee22884660927b180a4b9e0558d9ea4f70e7c1ca926d83f20a6a1e6c0050ee21dac3b785cf07420e7c1ca80250042009c0d4824f04922d4c30085f5079a18b466e926d022e33040548d808f231dac3b88a21000a495c53081b100d62ee401582ad0f221cd4972878d0f6203a4071848101423304936927aa5cb0ab4015876b0ede1dc467883190a4606c43b085e10bba1f2c40188cd029a044c972840f0c1a08c437581eb0d624b1a972c0050ee21dac2e783a1072a49b40108cc11a2206a40548b528f231dac3b88a2117720ab492b8a61005600143b78cf10632148c0d8806b0ec217842ee8015002e006c00c805d0f2203a43d8878d0f962334973814c8f231dac3b885e10b9e120423c8cc082531dac3b88a21000a1dbc678925714c20c6429181b10ec217842ee812925ca12042458cc1192a49b49748bb90056053c68a87cf002e00643c88da911a64b9e96392e7080d4ba6002926d0bc2177401f840882531dac3b7877119e2495c53083190a4606c43b0839f05460ab41548c0517722f440fc8129029e34543e7801700361e446d488d304e64b1c12592e78d62183437552e58ed61dc4510876f19e2495c53083190a4601ac3b68cf30bba175c1cf92d7005200b40158c951772495430692e7049204a45e892e50d0a1a1c26c8cd0a5cb1db43b5877119e60cfc0e0876f19e2495c53083190a4601ac3b086ed11961e2c4058262825300a41cf876b0ee200ac5dc92e7049207040168c9524aa18343b78cf10632148c3b68cf30ec24b949438c210d1204a417052e78ee21dac2e783a1072a007c01181f91afa06a460280a716a54b963b6876b0ee233cc2eb83a107360d04970c18515bd4b5e0d8814f01d24b4e3e588cf0f614b362f085dd073e093c2078734a58f1dc43b585dd0b9e0e54287830519ba046404943cd8ee21dac2f083a1073e0f4c00d83cd198203fc64a8a21005a02a468852bf8bea18b293dc76b0ee217841cf83a101fe28842ee848b0812325292bd2a31ce6491e3b8876b23af268c00551a191e2208a739c5dd074200340ac4e39874217740aa4e1d91a6379e44387ce9b2f15e42e34d2d803e002a67fc341030132b634492c697970c4c3764b8f8ee21dac5c7860f17952e3e3b8876b171e3252654c611234132762f083a1073e02fc07e4c3b8b8e30663e588cf11012fae3c787b28fcb23c43f24bc1829e34840c048bf91b222fa508c5fb0d51) (ReplayFast.packedGroup 6 0x17cc2fd876d0ed6130c00d88771306288a261c76d0ed61dbc67a92a314c60c640d885f30d0a02142f085dd080e326c4b484890c1e005c00a8dc1098629724d1c76d0ed626864d2800a91c717cc22f48cb8c3e17ba43bc76d0ed61dbc67a8085074217741cf8027004a006c1258157177e32a4531482f8af233fc417873e813f140409a403d8ee21db404f803c8fcf17842eb87e690cb06c418c852302963874376482f91d61f8e44387e287bf0e942f085dd07be0f6440ec6010821202e3b8876f0c0218ba3f3c73508a91f763db85ee81b7036c56e8abf02d22a0206dc0db165e057c63547b7873e0e6c2fd85f705051e56304829a8f1b010c080478b874a11ac21747358ee21db42fb86688777184418b8127a44619da06ec0850ede1dac63a86111701036e0b1815d16a1030e1cf839b255e0a0a042c7710ed6175c1d0839b010a030c0c48ade813f19b404f8d6281871dac3b880c319a2036c08987710ed617742e783a1072a06945a9815d02be31c406e8ce88187030c06d81130eda1dac3b88cf3068215e43b78cf10ec217742eb85cf07420e54343851b034a2d4c0af8ce90abe156c37f84a30e76239c3c68877099204141dd40c381b6044c3b8876b0b9e0e841ca81a516a6030c0af8ce881871dac3b889a30186049a06ec0dd077705545304127824e002a06ec76b0ee20e542e780db02260e840d28b530eda33cc3b78cf10ec217742eb85230632045c08a8cdd012612b4285855d0d621bfc06e8689077503761a085790e764b0c37440c38ed61dc41ca85cf01b6044c1d081a516a60574638818f0eda1dbc2ee80dd0e6a055453081150186024c16486aa8e6b1dac3b883950b9e044c1d081a516a617742eb815514c2045c66e84ad061b0cac2ae40dd81b6044c3b8876b0bba175c1d0800f02aa298408b8cdd01ba3344095c4ad09a103763b5876f0ee233c41d080db022617740aa8a61063217841cf8085020228843b68cf3068206bc3b0830d02561e2c6a08d15105e03741c641278ed61dc41ca85cf01b6044c1d081a516a6063404289a3073e0e6c39a8127007a10ac64e8a2100ee34f400a801f2492343412487b714c1049e20987710ed610a40938cc08e6b036c0c680850e6a34f40bb8d7c8e6b044c3b8876b13460e7c1cd8395002a008400f924914c24b3496385178bea117e2ff85ee824f1dac3b883950b9e036c08983a1034a2d4c0ad8191031a02142f0839f0736049c47088e311ce1e543c5878d10ca21fc22f8015003e04049248249144229845dc92e50e69117e3b6876b0ee233cc2bc81af010a26843b78cf10ec217841d0839f01fa288424080030b8e117c3c385170a3e4802093c0850bc2175c093863f08a9049e3b6876b0ee21f9a06dc76d0ed61dc467983410af21dbc67887610736036c3c588e3024e1f7431f8cad0e7e30f461047dd8fba02143fa47e799e60d042bc876f19e21d84656873f189a30823eec127010a1dc43b5839f073600f43ee828317a2027c03d8d628fbb049c06d878b11c61db43b5877119e615e43b78cf10ec20e6c31f92af195a0ba461041278ee21dac3b68cf30ede33c41a080db0f16238c2bc8761024e18fc39f868719a21a148e94127810a17842eb84550fba049c007803d0fce049c007876b0ee202144d191e51a891f9e3b8876b134601dc510803b00151f76093800f0ed61dc44d187dd10161f9c610810316362982405c0850ee21dac3b78cf1171e18dc6b047e7824e070406d878b10161dac3b881cf046e09145e887e70ee21dac4d18a4c8fcf1db43b5877119e60d0404285e107420e7c07e8a2100ea0aa413147dd824e17841cf83a1010a1dac3b8876d19e615e40d780db0f161f7467f876f19e20d0440e81c1119630843f38a2101fa1dac3b88127002a003c8eb47e78ee21dac06a80750fce2f42465c68906260b823f3c00f039e015c951805c824f1dc43b580db0f160c340938cd08f6f00ac5dc430d8ed61dc42f0839f074202140808a2111c61f743b68cf3068215e40d7876f19e21d842eb86870e7e18fc0958cff00ee11543db412b8ee21dac2ee83a1020a056453041278bba175c43784d881b71dac3b881af010a1dbc67887610bc217742eb83a1073e1f2446580db14c2148c18c814d029600a4082810119a228840168c9508221364342860d0dd9036e2ee83a102aa1dac3b7877119e2036c18b812b1771036e3b5877101b630840938cdd0ed61dc43b088cb0ede33c428b85dd07420e6c0ac8c05001e311417486850dd904ae1d085dd02b24a8c3b5877113462f02093c76b0ee220bc3b68cf3068206bc3b78cf10ec2049c096812b16a6024c1868361071a1dac3b880850ede33c42ee83a102b21f9c6c08a210096374431b92479b8235860bb8d609b031dc43b589a3055a2ee45e0c04500151f9e3b8876b009a014451082ad1771036e41787e70f921db43b5877119e60d040d780850ede33c43b085e107420e7c1898bc114c236042dc85170a3e337464a8e39024e04b45a9809306c20e340cf80a101fa288406d87710ed617741c182ad01b22ee40cf805116a6049c91c40db8ed61dc43b78cf11b02147c64a851719ba16e43e48bc114c20c4c41787e70eda33cc1a081af010a1d846a28127025a2d4c0498361071a067c15680db177201446864dd1809601345c74d818ed6)))) (q (q (ReplayFast.packedGroup 6 0x2dd40cd42318ed61db41d085dd02b2298c01e802d1a6a131468a419b8ed61db41d085dd02b2298c01e85d7073606240cd898315c5066e6a08d1501ae35f2026c76d0ed64b0457185e1073e0e8402680ff14461dac3b683a10bba0564531803d0bc2175c20484d91936335c01681051a2901363b6876b0ede33d404285e10bba0134306860f080e326a062c03d0eda1dac3b78cf5100a208a046c03d0eda1dac1d085d7073606241748ae30206308a026c76d0ed61dbc67a80c5098603143e888810b7e1dac3b6804d144600a40cd88b31072202445688af11a21dbc67a8761011a2efc028824514c6148c26086ec833702143b08674811b08c40f5819a809b03143e88029007a1db43b5876f19ea0e842f0839f01fa013c026806b177e298c18b81b10a4602345308cd715022f4c0458ae3020a29740a783390f9e308c4438c31100e07041194a818ed61db4657803d010a1dc412f864d0cda3a042628dc494c300f48e9408d8eda1dac3b78cf50a4601ac01e85dd0bae023c0468bd315c60cf45308a5d820a15cc3c845bf805200f43b6876b0ede33d404283a10bc217742eb839f0b7e16f42468485144632bc07e804f009a023c046806b177e298c5e98ae3062e0cf43c88983820a2982440c7e70189214e6e082e905b6308a3e8c0850eda1dac15782b1177e013c51140c5807a031473c8dc1098b00f43b6876b0bba175c2638a60818b1dac3b680c514c61dbc3b88637047e012c511819b8bc2173c1cf83951305031606281130eda1dac3b78cf51936147c01487710ec206c418c814d0f9e221c46986ed033618dc12284c1807a1db43b5876f19ea17742eb839b05d213641e4cc230d16335a0cdc76d0ed61dbc67a87610632326c28f8029018a044c0d8814d010a12243e8883910a60fe444485e10b9e364c0cd85c708ba22020cdc76d0ed6326c014876f19ea147c08981b1063205343b087cf110e234c376803d0bba175c2608a60818b1db43b58c9b005200f41d085cf072a06a45aa8e3914c6066c73c8d93018a37920cdc76b0eda38e45318c9b00521dc43b78637048a0f243b6876b007a17742eb839b05d2308c0cd8dcf020e29821e4c76b0eda38e453185cf072a0e840d48b55193600a401e8c0f1bb603146c2419b8eda1dac2e78395074206a45aa82db1b5235f4062c19b098900de01e876d0ed61dbc67a8085074217842e78395018a326c30783c90052006c00b81a916aa297473c8d931bca066c2628a63006e288c054888188f23312262c1ad0eda1dac3b78cf50a3e02143078489007a1d842ee85d70b9e0c6408b8ce30a1e1ac437588cd11a6233c44388810f9e171c0a784c514c3136466b4a5d8eda1dac2e783950792006400d85e1073e2884511898388f229821e4c76d0ed6031464d83a10bc217742e7839f072a03fc51183c9004e00940ab81a914c62d540168d11014e0a6c60543c987921dac3b685e1073e0e8407f8a23018a1dc43b785cf072a18dc23c926d14b90f263b5876d018a25a464d40c587921dac3b680c514460e7c1ca89830046298614d8a5d8eda1dac66292e71815260e3b6876b198a031451183a10b9e0e540d48b550152367a43bc8b10f6b221c3da40c5874217841cf91ca807b1db43b5876f19ea02143b08685018a183401e92a314c60c6429186ed119a233c45589831442288c1588876879317842e783c908f128863b8876f074217841cf80ff007600e431b4983930601ac3b6876b0ede33d4342803d2546298c18c80c50c1a1d8429186ed119a233c45587b10362021405089a1144602f405f8c0b198a0a9423f867493430ac424680e4930702143b5876d007a09a451182b10ec21dbc67a86852546298c18c80c50c1a148c37688cd119e22ac43bc48d0ce909a61d085e1073e040400a80fc807b1db43b589a104d200a4062860d007a1a143b6876b0ede33d44d280850ee21d841d085d707360034910818915c606bc43b8c9b0c6e122428f80450082298c511831905621bb446688cf0f6222ac07492c900ea18fc6168bd290ef1db43b5839b0bae0e84006818915c606bc0078029018a1834342876f19ea02143b0839f008e010c5318a230632148c158848d0dda233446787b1115603a496480750c7e0a0c5e94269818a09a4300876b0eda00f44d285ee84d309a42ee85e108111ede3b7876b0bfe1b52134c76f018a00f43b8839f0c6e18b430191c7049103161d085d7073606143db876d0ed61dbc67a8269010a0e842e783950036005c00a81a916aa1f9c64d860f01891f9e2f085dd080d1ede3b5876d04d24a8c531876d0ed60e842f085dd073e10445678c9b144625a401080fe84d31dac3b6826918461dbc67a89a5010a0e842f085dd073e1edc0ac841114c6326c3078d2900622efc12881d500151ede3b5876d0ede33d44d280850f6e183c3088c9b255a2efa3dbc76d0ed62694627876d0ed6491c57144c3862e0c645df805114c509a601e876f0eda0b54354403d8eda1dac4d285fb0be600f413484c30d4a308c9608ae300161db43b5876f19ea02142f085dd2546298c0818dc10c1e184464d8bbf007e1042261c5fb0be600f4134876d0ed6335c26189a2807b1db43b583a10bae0e6c3db87e703122f4c657803d00f62b8a134c76d0ed61dbc67a8085073e4a64739800d1936298c12882688987) (ReplayFast.packedGroup 6 0x182c26d8c051c4e007460085ed0bd21dc43b68c0b04a619a43fa8bc7085623362eb85cf0abe1dc43b68e7f1cb2268c51188cc978f0a140df85ed003a002c22b80c90786213443d87fd03ea07c41758213178e04ca605c5ed001617a43b8876d0bc2175c12c8c090cce10c45f484b3096e113491884570786211c41dc8d710760ed25f4c5d70b9e157c2148be898130e7c1cd828303a2003c8ea4c05803a30042f6800b09b617a43b8876d073e0e6c12d825d05a60b4414282eb025e076c14186671c4e1dc43b781bf03ea1ff443d884d07860f0422b83e1019a18dc02092bc980317b4005839f001a004412491d497d309642f687710ede10ac0678c7b25792f9e109863697c7393c5eec63d00d215342134bad8ee21dbc6478ce50c2a2eb25afc7710ede2d7a5dec1bf25292dee2f6876f149a1f9c5bd8bbd0c26184462b4bdb978e2f4e0228158978f1dc43b783a10bba46d431b4b6d9d1213b46f543bb81261dc43b7876d0ec2310c61a8bdb188230fc58a8aa7185e2db423f8367054a06b41a0864907752e9e5e38ba697a330d45e7c6b519692f2e2ee85d709a61dbc73a8e3d1cd2372c7428bc7097e1b846634bc789c213b46f04b8f8ee22e3a5dcc5ed001617a43b7876d0bba175c1cd82cf041207545dc4bc185fa04ea5dfc5ed003e002c1d085cf073e0e5406980cf034a0bf4167820903aa01049374bbd96aa1dc43b78a630e0a2dec636861518a9298e3b8876f0eda298a5d3ce6d09c637ba5c7cba719b6321a5aac76f0ed602145c78b550c2632625dcc4d10d4e0ba25aec7710ede2d725dbc6110c262fa25d5c13f14812d7e6018b5f0c2a2f9a5cec4290ccd210e42183b096bb2ffc5ae861117f91e362f683a10bc2175c2e7839f072a11ac010842f0856033c069855d034a140400583d901121e325b9cc7b02011c26384870f006d2dc63b8876f16e2312c614861118552dc63b8876f16e22dcc3078b6a973731840f94b83801e47925c0cb9b173a183c5c14b558ede1dac5c78bbc96a70e842ee821b044a38246988015001e055402c440d8ede1dac2064ae38ee21dbc5fa8bf30c1e2f8a56ec76d1756336c645440d881a2b7435a86b317b52b763b5876f081a024c35b8c00959f183c5d44abf912a179a540c00f0015298e6778bb70c2a324a530c7110e1600da511cd69086e39fa4d2cbc30e0a2f3a4d1c54d1d1d260e0df9218919b328c650864b178d1ea69388a088ef7063405c80030ef61ea202ec5d70bba13641cd82e90ede36e47278e5d1bf6396c16d84c70dc2307202dc05d000a016a456c1af020a0c540a748ab805a0aa403a92d691031a842f74853857a03f2428c5a70ebd10365ee8c0917fd102e20585db0819208e1aa874888e7123c2394809892e15f42f248078ed219d23e8c2a50ce51f2e3b686990df106260db8188898b04ec950813689870d0439e44c1825a00f2244c01d01950fe60d980770aee06021e4c1af067a01d40c04157835e1d946cb408d8006481c0b6404d8632148c2e38c19029500f62958154806f0e6c2eb85dd07421dac3b689a5007a02340268a6309b20fe401b8cd703122b8c0848c2305d2003c58d404d809a00de01b808d002a00f43b6876b134a373c005800f0981013601e876d0ed60e842ee85d7073613641fc804c811b00f43b6876b0ede33d41d085e10bba175c1cf839b07f2040451181b3011a044c9678a630632148c24488cf0f96052c26c804d83120132046c76b0eda17841cf83a107f2040451181b30ede33d43b085dd02ae298c18c8523159e183424488cf119a1f2c376808d193600b4262814e811b1dac3b683a10bba055c5318489119e1f2c2f0839f07f204045118acf0ede33d4291831903661dc4204860107922efc317802b0bea02340a743c98ed61db42f0839f07420fe40808a230bba055c5318acf081200dc010876f19ea1d8429183190c1a122446788cd0dda269426183c90015130e01085e1073e0e8408085cf072a092414b81a501950f2601e876d0ed61dbc67a81d523a60f22244c76b0eda17841cf83a107f204045118acf0c1a02140d9803701421d843d888ab1342130c96443f987f200dc3b6876b134a469c3b6876b007a17742eb84d919ae0fe401b89a5074217840ac8a6325822b8c082800b1a2a00842048db507d2326a1fcc00d00220fe2118d29303e5031614b825c809b335c0828ae2806f00dc0268231018a100c1fcc03d0eda1dac1d085dd0bae0e6c1748159098213646118a6307f2373a062c231006e00f43b6876b0ede33d404285dd0bae0e7c1cd82e90912308c3088bbf04a2092c02880c509b2298c1fcc10719ad08c611883f8891300f473c8e010eda1dac1cd885287f302143b6876b193612243b78cf50a3e01341db860f07f2214444388d3006e00f43b0839b05d213045e58c2284631db43b58c9b074217841cf802901fe08c451147cf8bf2477a261c06b0eda1dac2f085d70c7e4a7c22a8ae300ee32ba0cdc317046500de0e0804d007a1db43b5876f19ea02143b883a10bc20e7c01b8a2301fe066c64d860f181e130c30092be833700f43b6876b0ede33d40428403009e130c5df86111cf100de0cd800f006e268a261c76d0ed61dbc67a803d0bba175c26c8cd7098a130a2dfc605236d130e6e78823097618148db8dbc833700dc3b6876b134a)) (q (ReplayFast.packedGroup 6 0x2d5c65d8cbd0d663a22511ca231d1d2d7673a8b598ede2d625adc7710ede2e0258ace47176a3a4a57dc76f16f52b76112821b1a622e0c70449ef8b9e178404580a108f217b43b6876b085e2d4c5fc8bf717e246643818e9084d302843b8876f074217841cf8bef17fa2ffc57d80a91cea27bc5ae860f01fe013c5f24185811602841ca839f04d20a6c2e785e108f217fc2ee85d723b615749188b53030a1b4c2848b1515ba2d6a0c2c08b04d2173c2f080a108f2175c8ed855d24621dbc3b586d916be0c040c28e3c96a72d4c71e4b5b8b9e175c2ae87710ede2fcc5fa8bf116b62d5c3088e7c95bb173c2eb855d1c4e173c2f080a108f238f473a919d1cb22b7422d81ed17312d7e3b7876b0db20c041d080a124fe46746f5818d16912d665af8bb716c2183c5ac426984d23a225bdcbad175e183c5c44a238bae173c2ae8a22962b17b41cf824b1706093a567c76f159e2dea4fec9fd014e2c52134c08b01420e7c1ca829b04d12ed62708e70971f173c2f080a108f23a3c71e8e5916d2116c5114b699c7a13847344acf8ede2e3c66d8ace84d3173c2eb922f0aba022c05085e108f23a3c71e923104d22d4e22d8e588f1b38d473e91f71cc9022e6cf878d0116181c30485ed0bd21dbc3b685e10bba173c14b801f04b209745df847116a610a49468b6905fa0b2428786a91767474c2584ba5810e0a0a5bdcb8f191218445c34b698bda0b3c1048c2d25112d4e2f0808b0b9e182414b8bbf08e217b43c6801f0016096430385dd0bae12d4259842d0a1e12dc218809105fa115416782090f9e0b541098b3a8fd707342f392a70fd52cee70487f5837a2cea3c6cd9f0116181c2f4876f0eda0a5c00f825d17720b243548e8917720bf430386090bba173c28386031795022e8ed808b16a62dbc30286010bda175c2e783951b3e389c73a8021037e002c2af846b0f1a10ac14284310fea0bac182850107b20f841ef83b1001e20f470488d9043646fa3fac5ed0116367c010800b0c0217a43b8876d05a6094c3348b7b16d24a643fa4b7b8bda0e842ee8501027248440ac4b6f8bae173c2ae4b5396a6022c2f684b5079614045b4c08b0c0a0e5418286010bda367c7138e891cea37ac52682f316e12d4e0458b5324622d8e2358d9e96af152c9654b5381163a3c7138e591cd218f42a38781837e39a43008e750c0a032443787811c112b763b8876f1892311c3088b6e8eab1dbc3b5808519da18445d944d38c263242228c7710eda0214673870518c903262ee85d709a61dbc744919d1cea372c7348e85097e1b84665408ba3b638f47478d9f011617fc06487e70bda29342f487710eda0e842e783951c4e39d40df875509b61b4c28182d3059e069416a8b5308a20a1412981f10cd21ffc73f882b0c722afa228c25904be23bc1e183c108ae1142477c8471092235c46c87eb111a071c2f38e090c721f3c73f47559b3e022c2ff87e70bda293473a8b551c4e06fc2f487710ede1db43b586d905d62b742cd8755050a07d43ff882b112a23bc1298669174923be5bd87090bcd1d563b5876f0db217fc73a86b10eda0974164918f1d0a1cac5af8bb716c62d5c3448b608e572d543b8876f0ec20d9c3aa88ef11ea23c445788e110320a3c15282a114c62da45da87290e5632b256ecb55037e2b7438085e7111a236442487f90782336c0f94ba59cfe18e42f340c99c7a173c2eb855d01163a3c2f685e90ee21db42ee85cf174a136c369850905a60b3c00e800b17d2094c33480c9181f389c734919d1cb206fc25580690efd03262f6801d07421774918842d01923026908815902652fa62f6825903b62fa4918842d0122115c7138d69037e01848d24be98bd21dc43b685e10bae173c1cf839b08e2033c0438be905052e962ff87e70bda29343b7876b0db20c045d24c01a40646425d2c185030e39d456e8b5519b61c0c5d24a238eda1dac65b8cb90e0632c2228c0d3002a25a20c3c76d0ed6323464287031915061673484e31bd5022e71e81871d1e022c5118e88817b0ba4167408b8116175c30585e90ee21db41d0839b1812094c33484511802001405e8185012911462f085d708a22332604c5ed0bd21dc43b685e10bae0e5412d82d3060a00740058c0118122fa62268666811738f40c385cf0bae157412c8e8f011648c422b8ba784d23a22511c5cf0bae1574918845704d10eee46b87eb039109a68fb8e688117182c2ee85cf0a0e0e842f0839508e23a24511801d002a0c140d28ba7059e0344943826901164af41dd8e2716e70bcc6f54a238bda1dc43b783a10bc20e7c0058c0116e6033a3c2cbad1922184c5d741878bda175c2e78a23096212d45f4878504a6157c71e85e90ee2182c2f6876f0bba175c1cf8187002a031c21592830c6e09248e384d8830f17a43b8876d0cd217b40058c0117b6303c1ca83050bae0e6c1d081871c4e3a246f58b6d1b9635a41798177154d303e60085ed0fea04d4064842a97b70e842ee8bda8f0b2fa414285ed1446182c25884b70bd21dc43b6839504b60b4c1758305003a002c6008c090cce10c43c291911c4d1e163c287fc9817464c41e4be98bda288c25a860b181609642f685e9001630045f4928d1811302e12c860b072a007400a8305059e4a1c8ea4c059b96479c6b44a23944638f25e3c0d50199288e2e785dd0a1e) (q (ReplayFast.packedGroup 6 0x73c7428689139d0c4e35886b50c16274430682c9244a0c4c4e740c98742022c0508395073e0a6c93f82590b9e178423c80370bda1dc43b780c91d1217fc125824f04e6074407e800b0e5a00fc73a83df014e28243078a1687bf2d043078b3081930e8404580a1072a0e7c14d825d24fe09648ed85cf0bc211e406480370bda1dbc3b6876b0ec2175c1cd86b10c16183430f83df0abe10ac5be92630dc60c14164872d0ef61acc50a84ad026204b4005809108aa18fc3c080a7141226bc50d89c313f2284c28f83110d1a4b123c0ca3716162cf40838dca8ef72d140538a1c8e5b2d0c0538a188dc7022c0508395073e0a6c12c85ed0b9e178423c91db0bae1ac41ef855f08562df41d0927f006e177416792870dc6143c00b91e5008b011409946e381261dbc3b589fd179e32e21efc60b011602841ca839f0536097406485ed0bd21dbc3b685dd0bae173c25a84b30a1e1cb41d0808b01420e541cf829b24fe096401b85ed059e4a1c00b91e517b604ca176c0650ef5024e3b7876b05da330c04942ed8d661ae461b41858b9e178404580a108f21dbc5fa80c90bd21db43b083950d620bb43718185060a0f7c5f78113059204b435489ef23322f5c52384ad10ca041c5f643df8eda1dac5fc8bf717be06143828e2d1802391a102c76f0eda325c3818c90806f00dc3038e89006e180c73a803707be18242e785e10116028423c86070bda17a43b8876d074217745aa826916a610ac93f8781040608141698b7104a61ae43348acf1812143a3c0c3a1011602842f680370c12173c2f0847904d22d4c93f842b0ee209645ac8b7d015602c44ee89d50c2627221efc6090c061f9a01bc08b01420e7c1ca829b006d0f2e37086be84d31dc45ad82690c2a184463e42698ee21dbc65f861318fd00de01b82690c0a3a22134c269006e47243f38b5c84d3389c01b91c90192097404591db063602842f685e10bae173c134860b08f20c0436980651bd612d4258818d0a76157c25b817308561f5c21888c1107e0ed2134c3a10116028493f80c904b2097c3b8876f0ed60b3c16a860b1cea1b6426d85031bd606341348b7103da2bbc576860f15d109a671e91db1d1e06fc1f083c1109622943e088ef03da048a01bc269006e0f2c3588395060a0324280802504ba022c05085ed074249fc3c083de8797180420683cb16b91e0606485ed0bd21dbc3b685dd0bae0f44258840d0e5b0b243c040379c4e476c04581bf04d2096412f825d014217b42f487710ede1db42f085d70b9e27fc306863708f20f8401b82eb059207d435487fd0ff227bc43d88d90abe21343f6842b0e5a136c1e783c11bee39049478db48e5b03242f68bb285e3136425842ed8dc62f6201bc40d09b6173c2f0808b014211e406491db037e17b42f4876f0eda1dac6808e3d1d1e0f04424884d11b221ec42b87fd163207d40f8842f05e20bb425686a71d0a1b8c22c872d0d6a00dc3438bfa8e5b1dc43b7876d1806301c157872c8dc71dbc3b58bf90d6a2fd2134ce270742022c050825d24fe03248ed876f0ee209a431b83e10c02173c2f084790c1a1ac418d82590bda17a43b685dd037e340471e8e8f162a136c28783c1109223643ea8857163210ac2178b7d0a7612b43538e850dc604c4005809118091b8e14382890ee21dbc3b687850dc62c6c05580b108b227844ee872d8e5a489258dc76d0ed62c6c61c868718652c6e0f686b5173d2c660328e8f16a639644d1863d084d2c5604580a10192476c1f085cf0bc211e412f85ed0bd21dbc3b685dd0bae12d4258855f096e10ac21883cf1c124ad416a87818d5213621e7c5e10bae1f3c139845484d3389c1d0808b014249fc06489ff0d6209642f683951cea0f3c1348305004a14041efc13500160f6402383de84d3096406483a10116028493f8e75079e476c2f6876f0bae173c3c084b504d2157c2158b7d0f0a1acc67b478181920f2c2808b7316e109a61d0808b014249fc06491db0bda175c2e784b504d210ac2af43cf811602842f6876f078e0f5458a8b5500161acc1e78781044a086c698800f1c1127fe358860a93d31db43b585570e39230e45288c2839b06f40e648dd914a23723c2c78103da2c6405389fe8f032bbc05389e8879f0e842f0839f010e03f20c2c76f0ed62fe43598bf481930f3c0c286010c120e7c127801b01910f3e0c28785079e03260c287810c0a3a2473484e51bd62c6c04580a10c120e541cf829b04ba136c30085e90ede1db41d08b6f24fe48c409d80c905921aa258dc08b014206143048395073e0a6c12c8601074217841e383d50f0a092c127827303a203f458d80548f0b06143c086050c021dbc7448e691cea2d5435991db16de3a3c2a587848f032da422b878096df476c5b74781830a39a43048e270b9e175c8ed8e8f0aba48c42a58e590c7a1e025b4c1850c120e7c30085ed16d22e06125824f001e006c0054b1b8bda2c6a5bdd1db1d1d2da60c286050c0217742e78b1516d20f2c28586090c0217b47138e7515ba2d6a5b4c7710ede2e5c6598cb50c2239d258ac601078e0f4458a42698116028412c826916fa288c50acb3f014e28525b0cbd119712d7e5b48e88962b2b3c73a4a23815602c44ec4185a3b6173c0c286070bc2022c05084790bae15749188b530b9e175c2ae85dd0a0e1dbc3b58a23162a) (ReplayFast.packedGroup 6 0xe342e3926b106d0eee2f383bb11150c4e416838c85e30e3441c8836846303ac04c40c3837e4762049c47b0b9a11d201fd1db1c7a024c402803f006e030c04983a9046217bc2f885f511c61dbc3b586d70f6e17842e7839f072a0c4c17891a708f20a6c217825d095a0b24206c76d1d1e382473f8e851b961ca426382db183d0bc601b83a90bde17c42fa85e10bae0e7c1cd800d0506115412c842b050a115c28f8e268127476c06185cf01260ea401f80370bba175c2f785f3081a0bf428782f0881b00fc01b80c3075217bc2f9809325be0e6c05e4093812638f21d0c5f50be20a0a049c23101860ea401f8037074217842ee85cf073e0e542f785f50be217cc189859f23ca002c2878305034a005423c829b14423a246cf8b6d0126288c206459f875217842ee85d7073e0e6c00684d905d20a0c22a84b1059e096421584db05d60a1422b8c011c4d0a3e14788a7075b23c4409423181860ea401f80370bba175c2e785ef0be6157c26c84b28187476c0618e3c83bf06fc11840c38186173c2f081df08f2175c1d685d70b9e15642ee85071d122e3c6cf43ad874e167a0efc1df074e173c2eb83ad0b3f157421743ad88ae2e9c74741df806e17842e784710ef6061404583a10b9e0e540ef403f807e38f2134c31b04be096a0efc2fd0349022e14b801f01a500fe01f808b100a389a061c0370ede1dac2ee85cf018500fe01f8b7a8127024c3b7876b16c103260118bc0808b09ec12d403f819200fc01b83a90bde022c71383a10bba173c1cf839504d2143c01182fd0016061410782cf03be069c022825084d300dc1d485ef0116389c1d085cf072a12c41348b6d00460bf40c281a7027509a63f384b71cea022c71385e10b9e2b3c1348479085610c41f383ad25b20f02134c0370742173c1cf8395052e007c0c2825900160bf40e981a504a20104065403f8192022c71386ff075200dc1d085dd0bae173c1ca855f096a143c01182fd030a083c0d3803e83eb0a0c048800a830b0a5c00f8210819317742e785070ee21db42f08e751d122d7c0c286e11d0a21bc70481bd019217dc31a8e7f080e179c1f388931916321c43d86491085032601b80c9030f0e9c2f741858dfe1dbc3b6876b0bae173c66f8ce10e06157466c40c99cd21bfc01b85d70b9e156472c8547132a17ba045cb7b1c7a09a437185eb03d600dc3b7876b073e0e6c1ca808b0dae1b5417584db01920b4412d825d03ba0a1414d851f2322115c3fe842b10f6198c4268283078202448d38968819339d43b786e3006e1dac04586d70592177436a85cf0602142426d82eb0d6209a40df876d1bd61f9c0c380c9095a1aac74285e7111a236442487bf0ff21cb41e1812303ea07cc042859f031a084c39540c98bd648c421684b308ae10c425b81850785022e0648e750116136c3f381bf030e1eae2f3888d0f1b2364424878187ce0f020c3c6350f9e38241f38b8c811707ac371808b030e17ac25887e7159e2d542f5876f1d121acc3c083b915ba2e2a3c0c4b707ce134e96d83be811717ac1cf808b0495032637181eb072a0c1416787e7019239d42e785dd0a1e2db456741878bba173c28382690dfe1b8c2eb855d2462115c3f3878116be0f0c0c3884f240a134a3c0c78d1cf5134e0f581bf073e336c56781f104960a140e9825884d338f4371876f0ed600dc26986d50b9e136c2f084710dfe17ac0f587e704d1134e2f085cf08e21bfc37185eb03d6175c2af8781096a1f9c26d826984d22d4c73a85d70b9e157c3b78e591346367c5268afb175a1844269426983d606fc1e18849109a236443d88570ffa2f8c1348213019207cc3c2c2eb059d1e060f5877b96be303a371c6e3006e1dbc3b585dd0b9e1b5c36a83010a121d861d485ee8e5b06fc42487f90782184c0f946e38dc60ea433a46e38bc2177433a840723b638f42eb85cf074e15642f084710bba141c7478b5712ea262c1dc89948ceb00dc2f746358c7239fa30fc2e905a1147e01b876f0ed61b5c36a82eb09b630021efc87b0f550c4e01b87710ede17842ee839f0492102431a41ff837a1faa0c2c3e7108e46e41d6415789da0f0a064c39f03ae092a061d1970dad022e12781d923c900fe0998bd3001500de3b785e90eda0e6c01b85ed007e07fc00581fd059e07541cf860304a20ba435384b7001a0b540fd821304b2030c2188b3a807f00dc2f6839f007e18045c0403f8b9e178404580a108f20e541cf829b0bda0e841cd91db04b249fc064803f16a610ac5be926302ae472404580a1072a0e7c14d82590bda173c2f08479007e2d4c2158037079e092a0abc08b01420e541cf829b1c4e06fc01b821303e21ffc41588950eda1dac358860b0c1a187c0ab80a913ea27cc74787010bcd055e3b781850ee21db43b58761139a2c1457f8b0315f229a424682b10b3e147c0ab867518a2220a0c2cb01015227c201fc0c9011602841ca839f053609642e785e108f206148e4808b01420e541cf829b006e17b42f4824b049e471c0e781d12332002c73c803f15c5061606491db011602841ca839f05361ac40c2860d0c1503261d0808b01420e541cf829b04ba49fc12c85cf0bc211e401b85ed0bd21dc43b7876d0ed60e6c0648b531c4e02ac058842b05120a1c6808e3d16fa498c22c89e1136e27744f189df06820c4c8e4824b238e))))) (q (q (q (ReplayFast.packedGroup 6 0x198c29d83b104b620fc18d924f1809306602180cc981f11ac5e04c0398063a12604c25f0391301e1cf83950042009c14d4c038bee2ffe1d3867497fb10c41d84bfb90161dc43b6876b0cda094c38f4bf98eda1dac38e471791ba1c5a5e8c0650f052b3e43892b70976129456783b2894b12ec252480b97a200fc1d280370bde0964331842d04be09745fb87cf1c12202c0e487f30fb614ec18d8c0497a300fc1d280370ee21db42f085d70f9e17bc2fb8bf7089a19b412f8d691cb238247428435101607243f992b717a20ed25fbc27b04b12fd695483b297e717e42f7480b807e084c5e5880a97e3076c1684befa53a200a5f6cacf0c352fa62a384aa97cb39ac25d84c71b79020602f80809157017c4554be3804e0922405c80b1ce92f7e0e48bdb8fda2f668c981f297af09ec2264bd3846e2efa5e5c03717952f462638dca979f1c747474bcb843608a41098e27177e34c25e0c44908552efe00c820c97730f9c4fcc3bf13f2211a5dbc3e725552ed67048d310432389a5d9c00d00ad2eb61cf8251001a03ac9608096974f070410991c11c5200dc013820d03821dc43b684310cda0e6c129861e973f0e94005480b8be2202a5ccc57b0abd2e5e15c867e971f009c1084b8d86f2069a5c1c52d0a4a0f5a5c0c0d3019a2df615b810091830a144604059827a01625b9cde51bc60e8a5b8c73b16df4a749394b6d89ca129a50ac43314292da625b853b09652b8e2fa824508062b8c0f283db057e27ca5b0c2f303e52d7e26d8b5d896e12c25adc2eb23212d662d981a696af06940694b5386960acc1d146918e4e1a425a0cd5d1ab20e8a59ec4bb0d291a463708690967712ec8234b318a62055258dc2bf0cfd2c6646187fa9607180c5814b1585d607ca4efc4e513bd2c2e27083c0960b124c1ed4b0384720832580d2610ea52bfe42c842495f70b9c1674af9896e2bbe29d84a895db126c3eb4ae38bea0914201863095bb129c567c3e109b60f72534c2db1e612976280877b07ba12441ee84b507fe1552526d1bd13ea21644464a47896612c42778554946f1c8c38f83770ff1288e392871d06921d2a510c567076928761d892b90391286e1f383b089bb0f9426e83c094330a148c84a15884a14ec50a4a1789b60f0250ac4b3096e0ed2509c22503e522361f0888c8aab15442aa85e494131c8c3a5838f0eb127fe450919493fb47344e849f9a3720ec24fac775076127ce249867e93e31be431b49ef897e129a4f0c5f30bdd277e179812293bb1e8c42249d1843207224e7c2f3232127363f4838c930310cc4c049af8a521be24d1c53b0955268635f86bb0ec60d8c4cac8950ea5262e1f783c092eb1b84349488b9116179a4b4d1f1094d23c609f88ef8242484c8fd408181ae0202472c45b234923661f483c091af1384272907c911b22341ed48cf897a0ed2460c2eb042122de10981c8916b15241ed83dd08ae136c213923510fd22be43887f2915b12f444448ab81ae46f43d08080914b0bf416948a3a3760ec244cc8bf0d7d225e25d84a6912b221447b489388660ed2446c4570845222e43884a69113129c443d1eb0769220e00d805490ff1524255487d88b60f0a43dc67310df3144409474d8d8212ac3a6853b0e49219e0d7926690cb122c45547dd806e1f72026c1b1009920be0d7882e90c31d94962485f835e48a242bc51d14b9214e28e88ac8fa31da43e844c38eca130a428c767195921360d78cfe90931dbc94548398ede352a376c7670dd91bae3b386ea830306bc0c047518ec61d423a9c7630ea51d3e3b1874e81c706cc07146e98ece1ba239cc7650e7107260de81c8839706f40e541c7837a071a074c1b301d103960d980e48cef1da433b414f8362053a0a5c1b1029505260d88148829b06c40a6473b8eca1cea39fc7650e7d1cde3b287368e7b1d9439e46738ed219ca408c839102120ae44388668fd3221c3f440039056000a3e2c82b0f891ef641587bc8f4720ac3d1479d90561e723edc87b0fb51f0e43d87c28f3721ec3cd4843915e218240cc8af10312036457880c904b233c412483791ca217a414c8e5105120d645288b68fb322943ec47bb914a1eea419c8c111451e8646087a09063236444c479991b21e62416c8d71169208e46b88968bcf224c2f345c79112171a409c8830b8d200e43f85c68fff21f42e3438d906a0e323c3c8330719000e3c3800281cf06cc07341f3837e07ca0f7c1bf03dd07c60df81f0833f06b40cf44738b4a11ca3fcc76b10a11fae3b792528fcf1db441147d78376214a01ec1b900791f060d989a08f7f1da496447b7837a4a3a3bdc02525211d7e29692828ebb004490e475b8eda48f2080c1bb020103ee0dd80fa81ff06ec07f40fd837603f20c1c1b7030510ae1d3842a835306d40d441a5836a0692340c7710d0119fe3b8867e8cfb1dc433e44b1875212c2257c3a9095d0f761d283dc87b30e941ec43db874a0f6a259c3a9096512d61d484b482b306e40ac415583720552216c3a708591d2e3b6874a8dfb1dbc37e47598ed61d7a37dc76f0df51be63b786f88def1dbc37b46f58ede1bd20d1c1b50345069e0da81a68eaf1dac3ae47498ed61d6a3a3c76b0eb11d163b587568e5b1db43a4472b8eda1d1a371c76d0e8913060dc84c08b3f0d44931451f871a20c423dc8cf100511d63938722885f) (ReplayFast.packedGroup 6 0x17cc31b8e8507c22e9a06ec1f51c1206f402e91db1d1e39fc31c9195239e47348f08e7503ea382441d87d323b63a3c31a825f00ba1dbc3b685fd039207345e582d504a61aac57c80dc83eb20ec8ed8e8f00ba39fc3e981f50bba175c2fd85f5099e1f724f4c39f00362f8a41dc63503a638240de805d0426476c7478e7f0c720eee12f83ba8fbb1dc43b7876d1d0a39d425d8729199e334c3088ba28c6b07d42eb85cf23b618d4218883a8c6b1f4c8ed8e8f00ba18d40fa80370ede1dac2ee85d71b9613443ee84bd115a0ed426d92b70daa3a2435989910bcd1f7602e8e7f0ede17742eb8dcb09a212f43ee8bcc9077157421647dd8ee21dbc3b68cd30c9633323e9c1f51cd116fe18d853b0e2910361428258872b0634032817324ba048a0fac1f5072a10321efc01900150e561ef85bf03ea0e5429d845717f227a402e8e7f1bd63a3c31c80650faa0634142817304b21f4c3ed825f04e6473446f8e090e2a1ca474285f31cea2f2c0e443df8b7e07d422b8bf90636096c12e825f04e637ac7048065031a0b4416a81cd050a02e41ef87f28fab01948ff45bf8b7e07d41ca853b08ae2fe44f485eb00ba39fc6f58e8f0c7201940c6883b063605cc3ea87db0f4e237c05c8715050a1ca412c87dd1d0920ee02e839f0736096c14187a583ba0b422dfc1f5081b2d8c01f4395885a00fc5fc81f5085210c422b846b1bd6367c0c68065072a096414284b3017212dc41d87a4879f1c0c597439583ea10a42f5805d073e0e6c1e78283096a02441e9800a83eb2fe44f484a30bd601742e7839f07360e540d281f5007e48c42df842b081a094c1e78283011e02446f58be501a2002c6cf801b004e06341828249176a389c1798ae4881b00fc2f5805d006e17842eb839b04b2301c942800b07b612b422a9299002217cc174840c83eb00fc12d825d08560f3c60385eb00ba0e7c1cd825b03ea10aa5fcc03717f21dec01f4bf997f2140401f4bf98bd600dc5fc800b0bc217742e78395183e17cc01f846b07ba069c208804702692fe6012803e97cb3a242df8e689767136c1de4b7b8ee21db463b864b18f12d5625b83b285bb1acc16e49ff804e0f723e7c2730022079239ac6b10ea119d62f085cf052e11da2acc00f17f1129601b839f07b6006c971442389b612aa102c03f074a19d2042c9ff0ca501763b8876d0bc2175c2528735084612948ed8e6117ca393c102876f0eda1dac2ee85d70bee396c02e8e4b099e12ec2ac80850c1e334c3818cd4810b1dc43b680850e06333a2acc423094a17dc72d805d1c9612ec2eb85dd099e476c2e7855917ca393c10287710ede332c3078cc880bb00fc252842317ca1f3c2fb85bf00b9108e211880b8c7a2dea211c7cf1c12202c01f85e1180212942e78477052e2f94602820507ea1f3c1cf824b14c60f845aa84570ee21db40de888f157e21649028bb30846109c21884350e0619b45fd827b1af12ece405803f180e178460084a50b9e11dc14b8be5180a1f3c1cf824b018208141f0828500c630246a78bb31a39302610d81f0980b2f9473a4a6387c21dbc3b68a630c26183c5dd4c01840a0f844058037180e0f6a5fcc23703c92f9610283e1006e1dc43b785f10c59268e16d81ca840b12943b8876d0bc2175c10285f10e6b19a45eb8666840b39d4252880b006e1dbc3b5860d040a00fc3e785bf17fe2fe439a804513461b5436b84db231603747308e711af212ec21a83b123d6129a4d1c735008a12941028bff17f21f3c2f085d7089a183440580370ede1dac9578e910dae462c06e4735840a00fc2df87cf0c1a202c01b876f0ed617742eb82530e6a1b5c267918b13462f943b8876f19062e143088c8097ff00fc2df85d70b9e156a5d8c45718012e9e25d8bf496ff48240f84a61a40a227a102c20516f51d562fb85ee8c3f0bac228c2d5059d037622880dc840b081430684a50bc2175c1cd87cf1346011422692af0c3d037606e8a610ea9268e01f83a5094a202c3b8876d0bc217742eb82530cda104422689778036313a228c7710ede1db42288a610e0631bc639861116fd11463b6845112ee18445d8870516f125de3b7876d19d61c1463342059346129440587710ede1db43b582051cba1b844bb8c9719321c143808c570bce094c95b8bfd0cd9081631e89a30dfe12943b7876b0bae173c5d386e11932157c1024ba78f9e1dc43b68e0f037a179c95b83b1086210d4336827b1ae9268e01f860d094a2ffc72d863d134606f455f9195112246e43b8876d076210c45d38c03981219b25ffc03f074a17dc33a49a38f9e382a252c4a5007d20164b483c28e13268c91846bb8dc21aea252c80b180e300c01b8c050e120f6c942842b24620f8426d84310a760ec442091e1094a39a2384c5d70bba300c3428c05099e2ffc2fc880b180e201412f866304a62fec216853b006e1c246108acf1cd11c2601b8e6909762b3c3f98e090f6e073462f87091ba920161cf8395101611ac14d85d70bba300c3428c05099e2ffc2f887710ede1db4336842917f2201473484bb1cea3a2474786e10a96332a610c5e7037a3822602cbff0bf2202c6038c03050a30846024c23831a02e2610c46b08ae00dc7048c21037a0f742808deb05da367a610c685078a307e2ee85d709b212c2602cbff1016301c01b8bc107b610ac91883e10862)) (q (ReplayFast.packedGroup 6 0x31ac48c8c73857a0e8a638c3e7076531be30189e098db155c25a4c6b84ba0d1412c4c618b621d5a1a8c35104b5317e0de81bf00560c5428fc51f0455315e11f8bbe9137230c44d4c558a4e2022626c7550df9312e191825a98932524382894a988f09ec022809b188b0d1c93c4c438c12009c106825d18830dac61ecc3d04b906a61ba812f0b5e06a261fc29504a930f612c8c3985760d141d14c35898e0eca619c6030c6524c6498807512a92466104836b04b9245e13582589203007c61548fd837606e400c8c3291f706ec0db81bf11fa1d7461a8919122e30dc4808c391a36249400788fb001530e60dd81b903ae30cc68b4c379a9a075c6a14901837606dc0df80d7120224940eb81771b4d24960bb8dae922f23f40db81bb0eba30d448c85df036a178c0dc81bf187236bc6a68ddd1b0e30dc0bb8135019a00a448b8901005a24941e28408987330c448fc1d71afd24660db81bb0eba06d40dc81bf123236bc6a68177122e247c09f818d186d24660db81bb0eba06e461889191867003c6194c37836e06fc6d78d871a3605dc00788fb234d30d60dd81b5036e06e40df8c351b5e35340bb89171202247c61b8ddd027e063468d80151b0d30de0048005003a47946c380d71a3530d60dd81b7003e008c00c89191afe369c6a18d1702ee035c4804919836e06e448c8d3b1a1e35ec0bb813f122d24660da81b7031a247c48c8d09185f05dc6894919836a06e40c68919185e04fc69f48fd836a06e40de81bf1be636ac47e801f004600646c18dd71a32063409f891891fb30d40de81bf1be606d40058c3103ae23f46c1818d1bad30d60de8dab037e37cc0da81b707320e741c981b9000a30c46c181d71bae063448f891902ee04fc6a4800d1a31075e0da81b903ad30ce11b8052986306ec0da8c2a985f06ec0da818d01ae240a616cc23076930ae14b80ca921301d44844c2988620ed2611d1eb095130861f0805a93fb08640f889fd0fed307e334866b069e16243954c1789260ae43404c1587ce18641df8c07a41a2272602c60907b530062f4866f093319a424c868097ff16bc0d14bfb82460f0c3e2884e97f314945f2c5ab0bc92f8e002919f0f32464c1e0803503e6136c09e82eb02712f3e1b785a903492e9615e8ba48d6f464c8cf83c10d6e07ca5e6c2e705992f2e075800d007e025c5e4c35124f12ed60808bad856e09625d3c6f90dfa1b249214ba38d961be25cdc5290df52e4e29284ad0a152dc61a5834505a1170e2dd85c10b861c141ae8b7096f7140c2584b67a4ca099a5b1c12502a92a3e12e8259068a0af41414a6186a6199439649eb94c201dc03d89ea94c32a3c03c89c09197089430d8a6103e514de29b81548c47188c4654b539a42052a541c5370df928ee51d8b67020a2a0a597c5f503c52be62ab842c95eb09641b6825a95e315f42c184b2806f00dc5a94a5d806e2972523c037148d155601b8554901300dc4044ae5806e49024f4c03724ed179601b85e4874700dc1d1467d8d0219f415c897d84de0962466c7750765228e218888988ae10aa42dc31b04b9202e29d92308fdf03745a7477182be2af23b7c05f0f051db6008809c8ed71a542548871117119d61d98635a572072a2f0c25f04b117762d0836924f9175e25d88888b9f16841b4842e87370e6c1da44a5959a2ce40ae8c588843299c57a816315e10eee0758054873f106c8d9439b837a4aa2118c1bf1735081611281f0806f00dc10241dd8866228c21241d9a35e274206ecc6902ba2b6a02ec0651845013e28084b48093157c2594037a3b600dc4be81dd009207642ee86230bc2104402781d30132037402e88cc809300dc0ee839f0c46094402492551075075e17e8132806f037401b8e58807f0034118403783ae17d406e81dd006e17842e7803f13d20f6c23b839b04b20a1414b81dd1016084c4c18e268737075c2fa81dd007e27a401b83db08ae0e6c2f9880b04261db43b5825f1d0a38240e484330fe61fbc42d88330842194c29d8729179d0e6e0eb85f510160774109805d1c0a06f41dd81dd03ae17d402e85e101ba202c10980370b9e00fc4f483db08ee09641428297130638820ebc0dd03ba01742f085d7073e075c2fd844b049619d40ee80dd0bc2173c1cd803f08ee12921cdc05d07360e7c5d6828283af39d40ee8ae503ae178406e85d7247e074c02e8e851cfe10cc3b8876f0c1e18d23b7c76f0eda32ac3258bc88ee31dc43b7876d194e32943448c1495cb01742fe467583ba037401f84a50cea0962531c549095125f606e805d0bc2175c225483b8bd6002a3eec3e107651f4e25d83b28c27009c10741f5a56e0eca0eec0dd00ba1db43b585e10bae396473f81f51cea077474487d30bf648fc74284330fba1ca43098e8e8fbb1dc43b7876d194e2e4c3088caa8c272ffc38e41dd83ea39d402e8e7f01ba396431d87710ede1db42f085d7089610cc3e985fb1d0a1b844be8cab172232948ca864b0c2646e45e483af03ba1a3460b47d381ba396402e8e7f086617842eb844b03ea39d431d87710ede1db470485fd037a46548e691b911260ec425b8a630d560b540ff81cb0c961854652463596f62f120fac7710ede18dc1f085f51c12037472c805d1cfe10cc1d892b7037a18ec2f340dd83ea38240de883b0fa6476c747805d1cfe18e43b8876f01ba) (q (ReplayFast.packedGroup 6 0x345a48fc9b111f606d40db839d037233dc6798a71150e09241288603123e07dc0998aa3022a1dcc05181851afd247e0db81b514e206ec0658a97014e343c09f891e936306ec0da81b7073a06e468c813f0056375c09989b114e22a1c12481f70196280c54b49b1837206d468c813f1bae04cc01581bb073a040c4d88b65161209240fb80cb17aa280e0538d82936306e40da8133073a075c164824916ee057457441d5837606d40db8399073a0e4c61b89b113aa29c46448ae91a7e040c67b8b0903aa35224d8cc3711f606ec0db8399073a0e4c69f89b102ba27046788c891a1205940078ced0ee526c669f8c37037606dc5c289c1140626c408189fb059227da5c2cd3f186e0e641ce8393182632246758d4d170a33bc67882eb1a1207bc00787f719db33cc6a44ceb986e322469f81bb07320e741c981b919d6342447e805b1a9233dc67681f719dd33ae0f58d3f19d630da679d1b9239a0ecc08381ca991306ec0dc82130056016c6844c37837206dc5158b85136206e452581bb135a06d451a8c13148a080c68081eb000a17440eb8c3705fe35c46798b93191133ce0dc8a5507ba13b46a94c89837606e45c289b1149626b40da8a35182629140fb805b14a634fc26381091a1a004a4d8cb85000a177c2e881bb036a06e417581331a863224109805b041e342430386091ae2143c6a984ed136200ac52a4c89800a06e40da82eb0266350c6798b8519ea08dc0ea8d091a7e04fc01a8a490f3204246444cf5800a06e40da82eb0266350c5c288fb03760e641ce83931a9234fc67b89ad146a340408d8a550256294c08481cb0fe61e0c0518cf51a7533de08281030ce933d60028c3099e706d40dc8ae9022a29025c2cb851a7d304e00281bb036a33d25c2c1bb0372304c02d8d091a9a177c2ec8393002633dc67f8b85148208946af85f51a220c142ff86330dde33ca688cb851a02304c0dd81b900b6004c00281b5026a04ac52984c7021234366b682e7149104ae2ef85d9025534060dc81b5146a295e0af8a56970b304c0dd81b900b634246a6801319ee00142ef81b50bb20414081813f1a8604d426d8d0100562e140ef84d10a02354a680c5df0376176450589f705ce136267fc1bb03722dac525802b13f533de00285df036a17640dc82eb0266350c09f82cf05ce33ce26c8d6d098e294a609cd4d000e00140da8399073a06e469f8c1305d604cc6a182f31ae20b3c0ea824b11c60ba2609c213000a06ec0da81b9182626b451a8cf319eb0a1405380cb1a7533ce1cc839d072633cc684800f1a9207bc3fe87f7256e47341d98109039533ce01a929703dd304e10980050bbe06d41cc85d9073a0e4c0dc8105020619d46a4800f03aa3424609813f09a2350c09a84db0a02077c6a94cf1805206ec0db839d03722704515802b150e33b41428cef05d607dc1248d4d03aa07bc69f8a9d0ffa041c0fa4cef837206dc51581b514e200140998aa3022a350a676c1b7036a29c40dd89c1000a032c54b80a71a7533ae002813f186d01c6543815b15d101be0dd81b700de01c44e04ce987ea0f9c68f4ce7889219b438c842c994f12546534cc587ea1b841d98cc50c3533962a584aa99c716040c44ce18806006c1ed49d9831a3f1a4d8c9d9022a26c266fc2b1091a201a288c3190a46053496980e68a1b14442e5850c99bb029c1b2819e99b70ad40fb824e99b30c643744cd7802e04ea27eccd905a648dc1b781a709fa335a66cc3750352069c66bc5a9096933562a584a899a7084410782cf05a60db415a82e507453346296852507b9333e30480270ac2157c2d284f9250913d636e86d709ea1bf2666c5c90baa11da13fc5810ab909f613e827f0745332e2538cc9a3d60eca663c3770b5a1b443ac4cc5a56e2272582c46b0855127624e8b050d01330e3048027180a4a14293841099830ae460b849d180932fe3018630997b0acc1d14cbb8a521bd265cc4e3094d32de3de8844996b10b4659c4951963169423c4caf8c06083a656c58d24f132ae0088449050202624fcc237001e00642fa86031606079c2ac8959841e0dcc01b493d88220f7249ac37d0b6a069a485c57f0e59241e1f489f89207241c49e89351205241e4ac89070162242a4acc0a7126a2562597c29104a62cba64ac25b04ba09c4135829507452cbe11c825904b62cbc14a8c94995309cc6544ae38c0217d400782450036079413a8ae29953096412d8af51919329e15b80c101f9329625d8c2c99471c14388899a994309cc13a845498f30dec63c4c9d885648c41ed928518ab168c62a4c9b84ea17e43374c998b5e2e3249ac0ab015224d264bcaf50535323600882730f9e32340f44c9586860e8a649cbef0e75323e002825b04b207940f48343191d32361a18c8c9923096c12c8c8f86da323615a83a29917162c0c44c89907a0eca48ac3f50761244e2d781a6920b241448a864b122530160138c04893b12743404c81801e08dc6404c87815205ba642c7291907255c4998075122932060f2834b03cd31fe282813898fb08e430181e5000a083a63dc0272509267e138825a92f70d0c12d44538ab208dc2f4820e889f114c2ea844e92ab25544bd894f0c9625fa4aac9550c9a19244ab495592aa193c4cf479d8f3a211263cc5b10eb12e3e3048b8e98ef04fc01a4c758c5609420fec1fd04b2) (ReplayFast.packedGroup 6 0x2904515842b086200040db89fb16a601c43ae89ad04be33a41d8883d233e0f042718ddd044e294a038c2ef145606ec0da80cd1482295c00f807096a727ec17781bb036a033400f8a41145610ac2188a571c2a01c45158d1f037606dc3ae89ad1bea097c67489f696130b9c5ca49fb85de06ec0da80cd14ae007c70d8a411a4e28ac719842b086206dc038875d135a37fc12f89fa954f12f46df485b850a216a54ec05b00aa003c1254a978bc6177c035800d0822343c1fa80a280db01b40514a57874e000425185df0ba214ec54b8a57153a2c242858b5316e6180c6f484e5095621ac92d84e5036e389417989df02b62a9a5b9c3a713c2295a5a9c5f3072649141824b0980022a5c52b83a70946177c2e881b50bb20e741c981b90aba278430186010a0e04d400e829b245d2a7654e80651b452b2626d8134958b04cc09b80250a0d2a7625185df0ba206ec0da85e3072606e45158a41019a141c2048e431a6e007c00e8a9d07d20c146f68c271666045452a4ac3803a0332551c06100ca34ea54ec4e109c637b252bc42b0862295a54bc42b08620e9c4718a57800214ec52b8dcd097a30b252bc0010a763292529ca1d1bad293e2f185d90bde17c422a4a41837606d4905400180022912037ca41022e2ba2036c1bb036e01bc503806d158129262ef81bb0bc606e4203805a80e301846a68d531abe177c0da81b70bc60e74684824f081e08941f78070948b01846b24a2b837606d4505c02108d60332000c00105df01946cd4001923e0bbc0dd81b70eba0e9c0da8143135a0a1414b825f1416155c52284310852024406691a70042000470a8a2b1a3d000612f8d2f1c4a0fa400089f71c06384431c92aa948b06ec0db806b0bbe178c04b8b05001a10240518d2f07d23854515c9fd1be9282e0dd81b700d6177c2f18a0b012e2c1400684091c6223346924a0b837606dc3ae8dfd02860a5c70c89ad04be0e9c0da84310852024406691a70042349471889fb87d227de10c8a1c935b06ec0da81b7012a026c00284290199247e0348e54919b0fa405142279a2e08646eb409f836a06e404f41d58e5202120ccce171a4627446fc4143837606d40db80cb01a200142148096825712f46c740ad87320e741c984bd1681028e2ef81bb036a06dc2ec81b9000a0754008800d014627044d689d5015a04140818a0b13ee136434f86a5033204ac0a14199837606d44ea81b9135a06dc4e08399073a0e4c09a8a0d022e375c68b8cf7042608a410c8b7318663772056c1bb014606e44d681b7138207540068011000a0e641ce83931a2633f46d688cd033204ac0568a0b0ae6147448f81bb036a27540dc89ad036e27040d5815b14562b0c18a82270672052c4f2c1290799247e1bf838116a606020ccc1bb036a27540db89c10287057c50740ad800a07541cc8393073a00446d6800d1a26028c05682191b62089c0dd81b513aa06e44d68143119a33f40db89c1035604ac5058573123e2b0c19c81810fc60e340cc8a48923f06dc0da81bb014627540ad89c0815b06ec0da89d5037226b408a89fb07320e741c98dad13ca28ac12481f7019627b40568d7a919b06ec0da89d5037226b409a8a0d022e369a051c00503aa004400680a3123e2914689802b036a06dc1ce81b914e22a1c12488cd03ee04cc55181151b4d23360db81b514e206ec06588cd152d29160ea800d0146344c48f802b073200441ce83931b5a00140da8a4515d2092451581bb036a0194524cc2b1af529161cc839d072636b40ad8a2b91f606ec0db877313ea47342188a9d0391247e0ea80a3037206dc51581b5146a056c0ae8a4f000a247c47d81bb04a6026c21889f4923f06e40da8a350376032c52288cd814e35ea177c1bb0bb21124623414186821cea051c1b9036a028c51a81b7145607540ad81b9036a28d40db8a2b05de0014008800d037206d451a81b71456001c52b81b9036e28ac47d891f02820424466414187320e740dc8a4905d20b240a08dd71a2e294c1248c6f04a1294e1cc839d072606e4520822904322dcc6578ddc828306e452581b5146a23ec08d8a550ee61e5c8e68a5304262b0c68c8ac51be608941798dff02823832562c9b1041d2b0e47d8773239a06ec0db89f5039a10c454ec25f0135294e01a81cb1a3126c62ef85d10c0e1824287491f837206dc51581b5026a04cc0958a5302120b2452442ef82ba293a051c00503aa004400689b1036a06e448f802b014604141d9883d23260bbc68b813305d62ddc54e8ac32322346a177c1d5000a004400689b1123e00ac1778d1b16ee2b0e0dd81b500ca2e12177c0a3000a0754008800d1362040c08283b3108a22440e6833d107a464c48f82ad00560c545bb8a9d00ca33e40d580e30f6a0e341779190953b06ec0da8285014a032c6874141873217fc16782e90be61bbc31940a3800a0754008800d123e0ab40158315136206d40db839314e22c2454e8d1717aa045c0a08d1b060a2ddc562821b0d621b2c0518ac901c61bac93487b0953b2c242ef81b5036e17640dc813509b6304c1648a9d020e2b0c1d984d1107a14048cf83c11a3d304e0da81b714e22ab40b28b7697ab06dc0da8a7103762ddc0518b859856343a5bbc8fb037606dc001877313ea21148e684310766026c083825f03992c260db81b514e206e40998aa3022a)))) (q (q (ReplayFast.packedGroup 6 0x146c1ab8b170d8e2d34308873325ae03a408187b1161e49a423d86ed033623de342896a8e670c54156802b036a06dc1cc839d00d601d40bb8421029e0a0c3e681c10f66066a28dc315055a00ac1c687330f6a146a413c895062a06ec0da815d13b60ab401583330356178c1ce876306ba1ccc1c681770f6a03a42468ada85c306d40fd815d0376276c44a86b3035606dc1cc85d905c2209c1c0830b06320c4458b8b4d161e34c45a5848d0d8e036c66f86b10d962d242cd875111ee22144d28d438d321d2a66fc1b502ba06ec4ed83330bbe1f2c37d86f9134a2d3c30686850e7623a46288cde8d8f17441c986c70eb1209e0fd815d036a25140db882706b20d5c1ae8afd162e036c63acc7519fb17441c98b1a98eb07dc2e883990bb20e741c9874b11e6092c3ac86cf24352c6e3918756904f07ec0ae81bb036a276c2f1839d104e0ac456dc67f16952b6639d8b4e904f07ec0ae81ab05c20ccc189882715b10fe608283f913e92b660fd83330d660c7a4f2c5e3073a18a434148d1805a122c40fc14f0a3705dc07442e1836a1da43b38b4b1a622d320fdc895037606d40d581b7073217641ce8a79138a0d6c28d8adb0e961a140fd86990d2e2a7c569832f0622041c28e8cfd0e662a246988ad705620f34094881f029e0b84014802d038231d4563473380560ab44f2814e83f717641cc81b70a362b6c3a58685036a29e41ad81bb138a24bc44a85e3073a2b6418c852316361a0c56b82b1091a350c3998331065e2a4454f86a30bde07ec544802b0c221bb446882e717d60a0c03580e883f70e740e7824b03f60972399c1b703762714158852306321d9c34285d103560e4c17888d50e65350e0db851b15b617641cc8d418e4a1cb258dc1b70bb20e64396874b125e1c94479c5d10726238c3ac451b836a06dc53c835b112a0cd44798ad90632148c23a851a8e67336435887588a371d940db81bb138a06d453c86b30ba206ac2f1839d07263a0c28d874901b61684399860d0d062b5c1588b008e6706d40db8a790b421d940dd89c503561d3c56b82b1091a0bc421788d50e661bb23a7c5e3073a19fa28dc765036e06ec4e281ab0bc61ac428d860d0dd6235417882a905622a4458d8ad68a371ac43598765036e06ec4e285df036a06ac2f185d9073a1a0c56b82b105e223e446a874f0dd2146c06d868515a6133c16986d1096923ce19a87650e4e06d40db8a7906b606ec4e288950d66177c0d585e3073a350439080db1a861a0c37d86fd15ae1ac434282b10e9e23cc47c929d05e21cec1888571153e351634f8ad29a871acc74181b7037627140da8a791a862b5c324864b094a2a446a28d39005a00ac563862b151135160dd85e30bb206e46a281750c56483c029417583760e641ce81b900b6015412281749a8b005400b8da5031a37c26a1c1b7037627140dc8d310c4a2a2402d802b1a71350639385d10726350439187489a831c9c0da81b714f2225435981b90d8e1b145548137022a1c8c6f846b38ba20e4c37f87570d6534f60dd81b513a60ac45944d35836a06dc595815f15751dc60da81b70ee128a60da81b7037228a40af8a3298c71f040bb814a94732b640ae8b4c934b05742bc8b4e912b06d40db81b91472057451746b38bb20e6437f872d037606d40db85e301b634a46908a050d660aa415889a516363192359c1b7156e17641cc86ff0e5a31a42bc8341036a2c9c2d08369037229440dd8a050ec606ac2f1839d112a0e3417888f911aa48ac3588d3518ca1a0c30686b318ce1894629848b0a4210ba359c1b7156e17641cc86ff0e5a31a42bc8701036a2c9c2d081b914a206ec502876311f606ac359852318c62214376848b09021ca462982dd18b60f1471b4d3583560bc445981b914a206ec50285df091a337c217860d0a461bec6334895836a2c9c2d08369037229440dd8a050ec6177c0d5831506160c641888b79184a319c6088d3118ca123469a86fb19da1ac43658c5d2456318c28988949a6b1834315880718a622c429088849a63178c1ce86270d05273608a830b139a067a694c1b5036e1c4438287ee9a4306d40db87030ee31dc45964d1d89c227ba68acca5109e0efa688c37b0536181c3ac4d0d85660a0a680c58124f127664ec902a979316045e4477f8efe12a267bc32104b524f6647893c99eb493c0b74cf18a620562677c2970419146e28d86870dd104be09785af034933b634f86fc99d70af40804caf80ca000a652c1bf0005323e1ee8491250932260de87b705b6179c322c6450d2930de672854b24a130ce216848f246130ae3a0872298271cac1a4899e97f3124c340442790ba109a2dac5b50e912f5614c8293074520762e585cd250a20741ec4b958636096a5c2c5f9191d2dde1b581e918722e525b9c48f15e212d45fc84b296a70ec420b83be94af12f42544a538f761fc24d6c00d234d1de631e8547044f12a490f871480db1d04391871f06f61fe2000c06d0bb2174400084a30ab501c63bc886a80db089c0388429000214ec4d6806100d927ee0e69209232101b622b81bb036a06dc0dc91f509b6138c03680971a86007409a406d876e177c0da85e30372001409a8d43001a102468b83e900d926b62f185d100e2089c1db847885df06ec0da8900844f38ec0388429160a0bba038c2ef037606d4066801d003e) (q (ReplayFast.packedGroup 6 0x17641d3844a879f102405141d58ba20e4c3ab419b8be61bbc31741978c7207520a0c1410e161c145a84141879e2c9a06ec1b5036e03740a0816902c606e451285d10726065c1fc87590d9a1b3c09b8a7714da04646f441978d660e642ec81970e96066c2ec83990e9633f22b9c1b7036a06e451285190a4629dc3628a7c832f065c0db80dd028205a40dd81b502c626dc3a78a7b091a0ac43b481b9144a1acc0d586850ae629fc2b583350e7623ac442851d0a32148c53a8a7714fa1a7c3628a6b01b60c442e14573836e03740a08169036a058c49085730d4617ba2b9c0dd028205a40b181b7036a29ac49081b9144a220453a81071b91065e06e814102d206dc0da8163124217441cc85d9072616442ca8a7701b61d643ab86d10d9a17bc391874b0d460b320a0c1bb036a178c1ce819713a60504246867f165105060a083f98d660e642ec8d410335050606e8a29028234d429183190ae606d40db819714de05842b686b311f617440d583990bc617641ce839307f2221446988eb0cfe1d6459486b10dd21a143a58771098619048d945dda5661e4c40f43f981ba050469a81b5036e065c537856d145216442a08b250a4606d40db8a6f127617441cc85d907261d643ab86b10d9a1c8c2f7874b0d461a143508b0719b22c8c08192ba83f717442f1847109fe39220a0c573036a065c06e81b707f207ec0a085910b2a2c9436280da8ae706d40cb893b036e0e642f185d9073a1da43b187651652036c596868311e61d2a0fdc1b5032e06dc53780dd1452177c28e85190a422c8c5928b1d0d8a036c0fd8d3d0ae6177437d86fd19da1b2c34b8b0716221dc419d810306220d8c42f45dd83f634f40da8b2907f206ec4e9860d0c562b9c01580e90f6a22c44034573836a06ec4e981b714de178c2ec806b00ee115458f41fb8bc60e740fd43f9836a06ec4e985e3073a12342458b29163a07ee3128682828303740da81b7032e29bc2b681bb13a628a40d585e3073a221440185c711d6489c3c992b302822ca43418d310c4a2b9c58e82ad062a23420a0c0dd036a06dc0cb8a6f02c215b40dd89d314521acc1cc85e30bb20ac40a086850e961dc426186490c962c7c21081fb160e02ec035845483f706d40dd89d3073207ec03580e900560ba40e78ae683f7178c2ec8454828306d40dd89d3036e29bc47d83990bb20504596874b0d2e1a645918b0706220ce446883f8832f065c2ec83991a82065c359819b8e423a320cbc1b701ba057c2f1839d032e19fc55c419781ba057c0db8197152a06ec4df8597145217441cc85d907261d643ab81fb0d6234d429185730ad62af43a586850336336436686cf11922ad455087e5023633720cbc19701ba165c0af8a290ba206dc1cc85d9073a0e4c3ac87570d6207ec69a85230ae615ac55e874b0d0a066c66c86cd1a221b3c4648ab501422a843f2811b033d15ce06e8a290a460c640dd81b702be26fc24687690b2e06ac1cc85d9110a234c37486850e961c8a0fdc1b702be28a40da81b90d8e1b145508137022a37a20cdc1b712460e642ec856b0ace2af455988810e95065e0dd81b701ba057c4df8923145206d41c183690326063c1b2836101b62a54550874f0d8e2ae469a848d0a2200ac63a8a8481bb066c2f1839d13ca06e40cd8a5103f6319c291831915b625c40db8ab7037628140da8b2703560e642ec839d0562123402680dd0e96065c0bf8339067a05e40be8c1117864b5c351802900562de40e79287248a09420cbc971037229440dd8a05036a2c9c0db83690326063c1b2836101b614445f08c2511e600a40158cdb16f105fe0cb848d056210bc1c6817b02fe1ed46f387c1031a052a0cbc2b1032d0136158852306320d040268197832e06540c8838d0f6a379c631404d868215e424682b10a460c6421785c70326063c3c987c102ee01320fdcadb033606e452881b7156e06ec50281b5164e1acc2ef81ab073217645a681fb062a0c2c1888b79184a304469886c718ca036c24685a10ae61d2c37c883901ba1ac462985790a4217722b9c1b914a206dc55b81b5164e06ac342869f0d32317406e85730a3a324a56dc19b0bc60e743b489e58cfe31920fdc19b1a862d340fd81b914a206dc55b81bb140a06d459386b30bbe06ac1cc85d9073a0e3493983cd0f6a379c56c929d08f6314c56d8b790056214c62e89e50e961bf406e860d0c4a15e4261823318ca0704246864b01d22f0c035828295b7066c6a18b4d03f606ec50286b31a622b6c2468c649a8706d459381b706d20d8406d86c718492d360db819b156e06d459383990bb20ce41a08c111a86037256dc1b914a206dc55b81bb140a06d459385df03560e349398de7253a2b64629883913ca31742b9851d020a10bc0c8814a95b3379c3da852111a12796342869701ba15e439d41fb8376281415682b116f234c4632419b8d6606ec0da81ab036e22540fd815d0666276c0cd85b90b8216ec28e85190a42148c5a38b49166a2d3439986c501b6209c4b582f1055a0ac457589e5169525ae2ef81b5062a0c445758b0f0d3e20e2413c5df036a23e447687510d621be4342869715b11b162e883930d8a1d62399c1b5036e0d5c1ae8b1705c31b1c06d419b836a07ec0ae81bb13b60ccc44a81ab036e0e641708aeb00560ab418a882701b61d3c5a58769091a) (ReplayFast.packedGroup 6 0xd6457e8357162e06ec4ed833301ba18fc22f8abd0aee108433081b5128a17441c985b98eb21b3c2f74577891a01d4133880f24ca1ed445480e90cee00a4015860d19b62baa22fc1b5128a17442f1839d07261954340845f0eb1146e0dd81b5009a05744ed80dd036e1da43b28abd169e196432d8b39013601dc67d4141837606d4026815d13b603742e881b707260aa41588421157a196c58d81bb036a01340ae89db05622af406e81b70552108432e8b3900ee196c3f78721028201146bb40bb836a01340ae8333112a06ac0db83990bb202ec2dc85bb0a321474291852116922d1c43d8b350d8a25ac06d82f1104e1bfc69486970e5502ee0da804d02ba225406e863f036e02ec185831906222c5c43d8b0f0d8e036c19c87ef134a34a426188eb11c2497c28d859b16921b2c5078cdf1579146e0dd81b5009a05744ed81ab110a12343a88abd0d62283a19cc3990bb21a640bfc7250e5502ee0dd81b5009a05744ed8333112a06ac3c39273071a314456c80bb0a3601340ae81b515d62cd406e863f0bc60e743398abd02fb18a434040bb837606d4026815d13b60ccc06e863f036e121c24684a5157a1974210807516cd01360dc8a51067221ec2918767017605f40dd8a05036a2c9c4b881ab009a3194158848d02fe064c0c7836506c214445f0885f005200ac0168b7918a6188c66d404d836a2c9c4b880dd0ba206dc2f1839d072601341b480db0d020e2e3ac85ff248501360dc8a51067221ec29180bb009a05f40dd8a0501ba06ac2f1839d07160f26306868087171d9c31f88610dda31a446a865b05e20aa45e14339817601340be81bb140a06e452880dd0c7e177c0d58d430672340c37e860d024e3194424862516f2016c0158d328673350c05d804d02fa06ec50281b914a206d459380dd0c7e06ac0db8c2b03aa036c3b18a3918ca0ac40bf82f10b7614744768c5d0e7e1a5c63440bb809a05f40dd8a05037229440da8b2701ba18fc0d581b707160c2c18c831110be21ec60886c701b6168405d86990d3e1fbc62e85790a3a041439f882f11d601d403b888517861294246865d18c902ee0dc8a51063221ec185885f12e203742ef8ba6809b06e4528897101ba177c342804d06160c6442f8ba710f501362ec8685037229442ef804d020a02ea026c1bb140a01345e182a902fa06e452881ab067217042dd8523079221ec3f18d4307190ce60dd8a05009a2f0c03a82a9037229444b885df0bc6219462983390b7a4b5c014802b16f2188c2084339837628140dc8a51009a2f0c4328c5300ea0aa4342817d036a2c9c2ef81ab07921e443ef87e3005604a45bc814b1072063c43d8767071906062ef85d909b102ee26c8c5c809b1a140dd8a050bbe0e640c087ef009a0ab41588b7918ca212443d868925623042026c1810fde15e40dd8a05036a2c9c06e863f0ba2178c0268c650cba3164243807701762fac42180e5087e02840548338817706ec50280dd03021fbc0268c650cba316403b81b914a20e643f080bb0e763042026c5790eca05f40dd8a05037229440da8b2701ba18fc2ef81ab036e0134246887b0dfa350c30687bf116222cc62887b505e22a841858b7910be20e43638c5301b614842d08812830305f40dd8a050372294406e865b0cca319462c80770aee248c3f0818113ca040c60849e581ba0e6439d49238376281424682b101ba18fc62886728673104c23b8c5a82fb03741c28387067a05f419c817906822f0c6088c690cb6319449181bb140a12340dc8a5101ba18fc2ef80e925ae1ed428e85231162317443d86770c1a33b2491cbc3182206ec50281b914a225c41ce8029005600b45bc8c5311a3073c311825090f31cfc2438bee824f0ac4246812690eb06dc0dd89c5156e037415482b11522196c55e486f8cb2348241bc48d10de1efa39bc48700ee200c41b843e81bf06d40db80dd185629d4264815f1276234406d85950ec606ec4e9856d14521a140d586970d322c8c583851d020a0c4406f44c994ea28a406e8c2b0d0a18fc0dd81b5035606dc49189bf14de23442cb80db0ec61cdc34b869915662a6c2b3851d0622041c06fcdd30a9a152c6db84c90b8621e443a8d3f2566200c06f814e8e6f06d40db8a6f06d2165c0dd89bf1452177c0dc87711a4215ac39b88e111d2497c62887510d621bec30687bf1572189c31289e5150929d606e8c2b0d0a18fc2ef81bb036a06dc0dc816302d226dc4908a2511a2036c388859506ba29d453f83350e722384474925f18a21d4435886fb0c1a1efc53d86270c4a27945324a75836a06e40db8a250d2e1a6453a8a6b15af041c6e94abd836a06dc56b815d1695283e2ef86fb112a06ec0dc86270c4a016c55a8d2f005600c45074ab5836a06dc544815d15d528e64798a38954300ac18a80e902fa0bc251cc5df0df606ec50281b914a2189c3128b7913cb016c0158d2e91e7178c1ce86ef0d0123462e883930e921b0c3aa487b90f6319a3f7c1b5036e1fba464c35d0ea122068e887b90ee521ee0da81b71471217e0da81b7184a2c440af8aa0903f20b434a474f836a06e400281348cbf197c2f7473b84ea0ba2385c45723351ba613a825a8d670e4c1ce91dc8d4313fc25a468385fe0b4a324c2b10ce51906158848d10f518be1d482d30bde12d417e89b08b87112421643f98bc6))) (q (ReplayFast.packedGroup 6 0x50437e80e302d628a44df8149038a12342458ab90c4a2ab20e2c1bb036e26fc542802b055a0c740734149837606dc4df8a8500560ab418a81b514de177c37e860d0c7e06ac1cc80a1031a029c0548193152a2ac41998ab90ed21efc09388b11166379c0e281490466070416c82e915350cce2ff85d10376178c1ce83930372189402d829b08f2345c28289fe863b06ec0db89bf150a00ac15681b514de165c2ef86fd0c1a06ac2ec81b90f6a1e4c45886771572189402d8aad19f214842e3856709b22aca0b5c5df009a132437e860d02821ac40dd81b5036e06e40b489b7144a0c74532802b02d629ec312805b1a5d05ae0da81b9036e01340b48a25037626dc01582ad062a05ac06e863f11f606ac3b4848d0f7e229c45888b324be1ed40e280e9046647ec8de87bb0f420ccc2b980db0e222322199cde7062a22140a785690ace47440e1808281c701340b285df09921bf430680dd0c7e038c41c833311f606ec0da81ab036e28a44df8a6f15722ab40b385970ed212343df8521116222142b4856723d90cce2ef804d09921bf430680dd0c7e23ec0dd81b5035606dc0dc816b02d226dc5128a7b14e21da424687bf0a4231440018845063a204c2b48a20863b01340da81b70b2a164406d86c514ed05960da81b71a6a05a453e4141809a177c26486f881c701342ef81b701c62aec264884881c701342ef81b5036e05a453e8a75109101362ef81bb036e013455b89c502820ab41588a89157a038c43d88490c4e23cc37d40e381ba01340a081b7156e06ec4e282b1157a05941548a910cae0ab454482a315320e240da8a79037228bc49783930a46038c0a68113022a045c5548ad503ee0c1436985ee81c701340a088750fde06dc0dd89c505522a4406e8ab705622af432e8acd0aea0e1c31f87c9253a038c39e4311831a06540becc3b029905960db81bb138a0ab454481b9145e178c1ce802d02fa2b1a0a0c1b5036e013453c81b9145e06ec4e28ab7125e03741ce831d066602840c680a701522a64568845f06220e14198832f15222a7c19c887b0a4605040a68029005600b454488d1158d050606e81b7009a24bc18e8333014206d453c81bb138a029c54c80a915a2117c55b8311065e2a7c19c887b06622a4432d8abd01b605940ca814106b618fc3e387cd24be31441c686770c222ad2188c1b5036e0374026892f063a0ccc0508a79037627140538a9901522b4422f80db0ec605940ca818d156e0d6c0dc8a2f0bbe06ac1ac84a510f60c4418983cd24be04a43a8814d0d62147437c869715a5129629183190f1d117e2e885e3073a344423b840f8cbe10b21acc165036e01340da8a790376271419980a715320654050831d156e0d6c0dc8a2f125e03742e881ab073a00a4015802d15122b1c1ac887b0ece0c64189925f071a036c688862317e609421c6c1b7073a0e4c3a886b5155207dc14d4165836e01340da8a79156e059447d838c866706dc0268ab7036a29e40b288fb06660e3637f81d501b61c3c8d94333837206dc0268a2f03762714199802b151200b45638029125e03742ef85e3073a188c207824f04a218245f94359837206dc0268a2f01ba177c41c8c2b0d321a5c54f8ad715a50cce18e8141036e013455b81b514f20d6c0dd89c501ba177c0d580e70f6a0ccc1ac887b0df20c443e58c2b153e3414197838c86b306dc0dd804d138a050407387b5063a2adc0da8a7906b606e451780dd0bbe17440d583930ece0c64288838d0226045408b833115522b5454883050a1619843174333836e06ec02689c50282039c3d6925f0f6a2adc0da8a7906b606e451786b1066621ec2888115022e06445548ad50ea21b4406d4333863a06dc0268ab7036a29e41ad892f01ba06ac1888359071a0cc41978a91153e1984199833886b306dc0268ab7125e03740da87690ec62af406d865506671b0c2f74311837206dc0268a2f06160c445548a9f0d8e0ce218ec141036e013455b81b514f205941ad81bb138a1fbc18e85b70aea038c67e80db0666117c07387ad06b2497c39a445f837206dc51781bb138a23ec01689f486b3038c0db804d156e1fbc19a8765036a29e41ad81b9145e037431f85df03561ebc3da929d071a1ce418c86850df221ea199ccfd0e4206d40db831d01c601343f7857115a629e40dd89c50bbe17442f185d9014206340548df115a211e4012809f09a10c763f7831d01c71bfc2e88393036a06dc3f7804d01c62ada18ec1b7009a2adc19a8765028206d453c835b037228bc06e863f0bbe06ac39e88e111d623b492f82f106160c641888aa910f62a7c36380db0b421d4444286b10a3a351437c4141836e013455b81b514f20d6c0dc8a2f0376271406e863f03560e742e285bd090e123424084a5157a2b4432e86590fde2a4c0a0873d11da0bc418a8319151221ec3138bf8828317440da81b707261bfc071c70501771d5c06d404d81ba18fc47d81bb036a013444a815d13b6050428d80bb07020c741ac873310f6148c19987ef134a130c47388e911da04a45f5845f029e17740a6817709020bb4071445f809a05740da81bb13b622540a0851b01760e0406e863f063a0ccc4d287ef098623ac56c8b3511d231441ac8afd06ae2c5c014802b15d6336c30686290f7e2af2199c04d112a05740a0851b017606d40db835d01b6) (q (ReplayFast.packedGroup 6 0x1cf447588ed110a0bc4243848d055229cc53d865d0841038e05d835d009a165438880df02c606d40dc81b702d2289418c81bb136e1d9c06e81ab01c615a453986590cca29ec21082b106622c02071c0dd009a02ec0b1816901c20d742ca871101be06d40dc81b7144a148c3b381ab132903860db81bb036a26dc243848d14e6196453d40bb81be1d9c02680dd0c7e06ec0da81ab036e28a4291831901761a1461580e102be15b44e981d501b61654071802d091607ec0a08885070e0aa4475873f0842196c3b840e3809a06d40db80dd017617dc61580e102be24ec0ea80db0b2a06ec4e9856d0d0a037c51485230ece18fc47d81ab163a038c2438737110a153420a841911a62c8466c82dd0bde0f1c72240e3809a03840af81b5036e037405d8c2b03aa036c2ca856d0d0a037c51483190a461d9c31f85e3073a2c7c07181410cb21dc41e48860828306d40dd89d303562ca469e848d02c9038e0da8b1d0376274c29187670bbe178c014802b15ce071420840e1809a28a447d81bb036a06dc4df8a6f02ce050401680e10ad227d2070c04d036a06dc53788fb037626fc514814102ce1e0c016802b01ba02ec61581d501b60da42cb868501be0c6429187670c7e06ac07080e311a6235444282f1090e12345578ab90cba196454940e3913a0c64291876703561bb4320861881c306dc0dd89bf009a28a40a0802d155a00ac54281b514de037405d8c2b03aa036c1b4859701be148c3b381ab05620a8c0708ab9152a1ffc31491a101c505060da81b701ba02ec61581d501b601345378597037626fc34280df14520c6429187670c7e06ac0a0814d157205241c382a9151a197432d8aaf10f21dc20a4c1b7035628a40dd89bf036a29bc2cb814d15720da40bf8487029221bc557414d856212340bf4141836e0374026856b0ad21dc455781298cca096a05dc04d017605040af81b70ace060455940bb837606dc026814102be26fc05d8ab90b2e037c51485230ece037431f81ab0c81038e02680df14520c641ce8029049e336c0f5885f022a0bd205dc1b7009a05040af859701be28a4291876701ba17440da81ab07260b640948a8501c6171c442879311d60b845468233155e19640a680bb0ee10b8616c81b70c7e0e6432d877110a24ac454d4233837606dc4df85df0bc60aa403c80e9005200b455686290821053616c863f036e197432c8a930e7a1dc2071c04d0282057c0db8129150a06ec4df848b155a18a4071412981ba01340af82d9037606dc4df859701be28a418c85230ece17440da81ab072608cc2438aaf0cb21dc409480bb8dfe1c0c05d412982be06dc0dd89bf035628a42cb82d90466121c55786590ee21974549802b055a18fc0a4873d031e239c094814c85b306dc2b585690ee21964557423380560ab40bfc3110b8e1e4c0734149837606dc4df863f035616f42438aaf0cba1964549877105e223b439e414181be0134514831901ba177c0dd81b5036e17644e98a6f02822b9c015823302fe121c2468b1f16521974210833d00ea215c0a44233836a050457381bb13a6037c02680dd0ba20e4c1198487091a2c7c59487570cb21c8a119ca29036a06ec4e9802b055a06dc537893b0632148c31f85d107261774459816b16520e2c071416b8c221efa0a0c1b5127603742f1839d028234f40b58680828301340da81b714de15b40dd89d301be28a418c85230ece037431f81ab0282036c2ca81fb163a0714119817f090e12342408b1f16522c8432e8659182e10843b88af7067a1cf41b38b6e82ff01340da81b701b608cc2ca8a6f0ada037c51485230ece037431f81ab0732176444288eb098605fc3b842338732176437f872b1a4107160da81bb13a606ac3068629038907ee016848b02cb17742e34141809a06d40db8a6f0ada24ec0dd89d301be28a418c85230ece037431f81ab02820594306816b038b20dc594416b8c3a490a0b2c1b5127606dc53781bb13a6178c1ce81650d022ca20b2c5d103560e741c9848d0b8e17743ac8029049e09443038bf2828306d449d804d01ba17441c985430a82164c2c88b21164a1d643ab81fb0d9a103c39140e38bc60e7434040df809a037431f85df037606d40d581b70372038c0af856d02c6274c5198b2b02ca037c41c86fd10922c743068141165234f429087690f7e22c456c888506161654170885e81bf059402680e302be06d40b18b2b0bc60e7406f8d3d0c4e1a0206fc68501c601340b1815f036a2cac06f8771068215b406e863f0e7e23a462888e124be06dc61581d501b634842ca81650376274c2ef816b07021d4435886fb0c1a189c0a08677165105ae34280e3009a058c0af81b51656037c3b883410ada037431f873f11da23ac0db8c2b03aa036c3b1816503560bc40b5836310bd05ae0da893b037228cc0dd89d30bbe2b6458e862b0df61b246264165809a038c0af81b502c62cac0dc8a330376274c2b680dd0c7e06dc573802b02ca1a1461581d501be036c3b88d2106821cfc473812910a62c8c34f8b070206374a0b2c04d01c6058c0dc81b502be28cc0dd89d300560ab4595893b0bbe1be437e85ff02820594074806b00ee293c58f4165836a06ec4e985df037228cc01585d90f6204a4429814989b22c8a0a0c48d09162ca43128b1c81c7013406e863f0bbe06ec0db81650992) (ReplayFast.packedGroup 6 0x15ae17f82ce8a830bf416742d789920b5a28ac1bd09d301a48d944c9a042131c7e8439f837a2afc448839e8907086401a439f84322744206898285af0b5c7f48ff3200a0e7c31e864920490e7e81081bd073e17c4808821b157e2244241439f8b76406216bc39f1fd20b5c26486c3203218e481285570ad513267f982d7037a17a46cd90210bce0e6c55f92b7086222441d9842d08560f842a7855308c6179427783dd00363aec10c848393463f4216bc2d70906409431c86972031120e2a08557246230cc2d8847888730c6c16842d7837a36746cc90211ff6473c2f3839b106a483495b84c908620ecc28a83b915f2120c1f483e7204a3aec80886430be23f8480c815709d216d421c8729110a0b5c34788d30dd514761f483b2873f14747f4900b200a0e7c31e863b204a18bc80c470389c2222a378c39f1116138c7fa46ed804a0ffc27b83dc8d9b1fcc0e5451d9fe63fa428e900a8d8717c45e084630b861124022827b17ee19f457a829b0cda339c1cb81268b232d6c166451d8a3a17c42e190110a7612a44358bf72326164228ed021037e14742fe90190d8618e4812856b8ad610b43ad832b0e451b0e2f890190a7612a443491b9076a17147e8469788922f042e185a508f2175424a8c468d1315ec2c1842c8d03086c32d46778cbe21cc43f465f80d2000a317c32b008916562ca862e8cb70bcc0f98b190795150e6d084c71af514462a185112019150e25d85428b2b22b416d85948b7316e47e446598b46143a32bc13d006919561e1864f88ae1c222e7c5cf2001192619582d08c8f0964322c28503e1190e2f58641801a4792317d0030b9f06f42e784a68c5708644e881f1081b097c2064629837a1472313c55715f218965b992308993483495b84c88c3b15ec2f2460f962a0b3a1cfc1bd07360e7c8f145dd8a92478a2e7c8692372165c1da45c78036100c1ee44d78a9201a43be441b876a106c25444d589ae174c26a45c585b6473441687b70c9e2cf22e0c28517ed16f60e5868b0c3516ee31d8433073516e631d8fce8b6f16d42db83b5108a210444888350c8a07322dbc6470c8607342c9c5930d2916d60de91cf157e0e6c41a88910d2a193c0e64597883210743bf45958c8e190c0e68b3d0b2720d43f84591850a30222bcc3e717e915de2bb863d0c72400a2bbd0090c76407a2b9c5470c7a478a2b8c6f10c6d15b629d92b7185210b22b5c2771895111e22385e48ac71574026456198aa48c22a1c4c71f9515062ab8af90b86111c5114523885648c4218853b185914864398cd48a3b478c1cd851b8a7610c42164511897612f47e944f589c6129c4358869233e46e4264c3b511460f0a261c7630b9d06c60d889cc83fb06ec0fe44a580d222d222fc1b30c81114e30284f48843019c47244158366317a207c63b13010f363008a5c85b317e416c43c98bf62dda1ddc36d19190e360de878282c70ac40b1438b852a24621c4cceb17690e1e6218b8e870b0a4448b4383801a0eea0cdc5ff03350e0600f8cee86ff09d45c2437d8b462e4a1b1c01908a50d762fa8c7c86b315e442640e38bf2038a06ec37101b904be1ba812e86af14bc676409f804a027a19cc60918f50cd63008ce086670df42da432f8c1227fa18ec8fd13f10c462948ba28617162453042f18b1a1f9a170c4bb161613844b442dd8a76136c25a42d984ea078c0f4800f04b2336c16742a587ea0eca151c32105c60b32140c5850e5908ce1d286090bdd07ee17e81d5859e0716169818186860ba20bfc32117a905ae1b982b507460c841688ae504b505962b7843e82c7123407288770c9105362b185c90ac1052625f91e2828313b41e0412986020b3a093c57f0e55038e008828103c90386152880681bf124421540dd8e36036e2d387568177490c3a5404d8ba206d40db839301c6036c58d81b5036e038c06d804d017605a40b180dd01c2037c2c88a77024e24842f7866104b5049e2e883930d9a1d62070c6ff03a9037e0da81b701c6036c2e883931636037406f8767009a02ec0b18169036a06e40db8a250a46049c1bf80e301b60d5c536814101c220441c181bb136e248431f85d1072604a45398149084219842dc414980f2099a0a0c1b5036e24842b5856914fe29cc2e883930eb21b3c32f4127836a06dc07180db01be013405d8163037205a451283190a4606ec4db89210ece037431f85df0ba206ac2f1839302820524210833101c215ac2b48a7f14e6196453d81270c1a183c53887590cbe181420340e191da18fc0da81ab036e171c39e80e114fd05260db81bb036a26dc0d581490b8e121c2468a730cba29ea0a4c1b5036e05320a0c0df009a02ec0b181b5037206dc0b48a25063206ec4db876701ba06ac0a48421028205362b5856914fe19945394141836e06d402680bb02d206ac06f876702c606ec4db81b9144a0c640a4842101c6036c291892101ba18fc2e8839d0726050453f80e11026314432d866114f60ac441b816b085e1834532832f0eb229ac0e785ef0c0e092a0a4c33105520bc20a0c0df009a02ec0b181b5037206dc0b48a250632148c0dd89b70ece037431f81ab066a1cf417888eb05620aa44428a7b0842121c32e8a7281c7037c02680bb02c606d40dc81b702d2289418c8523037626dc3b380dd0c7e06ac388859506ba038c53f856b066a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27741da4a7d8ffa07ca53dc43d00be47b22ddc5bb0b8d29e63ec81728ac328ac2b04a7788d628ac64e4a7590e62114538cadd076529be272888a94db48c4536842a82cf059c2554a6d8852301462a83388ac32c142358c050ac20ce2535c0690a9218ec8e24a65897a2352531c4bf0951109e034845b195e109a530c36f0349175e27185d69027136c43e47679086204a30bc7690ece185a52ec45b05d9294652885f90bee17c486d4a39947217dc2f890a494a729742fb85f1222529465298a50947328e48504a5da21e17cc88d4a538bea17ec8be4a51a1be17cc86b49ff93fe17dc2f8917093ff27fc8b64a398be642a246ac8d50bee17c483448d591aa41ba519d1a30fdd28be51785f10be6456a517d1510bee4552241c3e9027e120a41bc837019d25160c68944945332944914a25898e1c224eec9dd010528862fb85f11f59248649088f2941f16cc0d24a058be617dc8bf49ff8be645d24fccfa30be63e72440c4c7110127963d089db887a098404141d383a621e24e9c4bb1971220603081bd05b622024e6c43d23dd26fe030800286a3060c1a3c34706a126960c68122932b12f425d906e930717ec2fb8f64930312f425d8f3e92f747b4001843110e62bbc21649718bf617cc7b1496b897631c24b4c0610f0524861f3920d256e24824a2c4ed024516de26382db0b6d24ee5ed81ca925f01948d94889886222241df492387ce213c4228921877e228c50d47f1899612ba34ac7f10fed11d629d84750d29246610d81ca91e7086c3f987fd11db07242068c0891d703ac04a48e985aa072a473c84f10e61952472c4e323e61fba470cc310bd20a5c0c283811882031246ac5f320c9234e1f38ed8905f20bc81c48d184a20832464d0dd0c72439a2dec2290b79165625d8594916b014c1f08213143922c616d84bf11611b361c686cc915f22bc4d148b3827e0b6c25f82291163043c52989a2915b0fa461a48a99122268a453c4bd076519de2718676912b0fa4442c4bb0ffd21ee1f484bd0ffd21e6195825a90ef0fa41df477f8a9201a43bf487589c615248fa486f85b6131c0878cb7076921961f484d290c318e48b9485f8db61b5417d8c6090af18e489e485385fe0612428c4bd109b08a409f83f5054a1e7401a484985fe1b6a41cc4e3078501c6271807119711dd63ba82a4906f03341bc81a4905f12f4291482795fe20fa403c3e70fff0ecc96c87ee8fe30f9c8e691b91046072450d864d0c311fbe27183c08fcf0c941d147e384ee33da3efc0950132162c93c47b18b4a2e622ddc027066a08fc5df820f062216ea02cc7b100b11f2e10d82191d6d1f2616b85e508c610aa3e3c30102711efe2f589768f631cdc17447af864a0b4c1b9825c8f5b48c421585a30afa15723c9c3f5045219d23c8c1b70376025227ac3e709e91e3e1a182d2813b0d341a5809d072e0d341a580ff01291dc629284d88ea310ac2d2855c8e7f1c248ca473b85fe082a39cc21303951cde1a5897a89ab0c9426a44c3835a130a264c7290e29016626480588e6b12743364611909e0f02223c3e913e9027604e849b01290b5e221844683f711a427c881c80b30b5c0fd861100b11cce1b587328e4317a4390473386da2e3a308c5f1004e09ec0228af50c21173e38c85ce8c2317ac005861109a91c862778cd10961184654b8d908b9f0d24395405983f6016416b85fd0c22173c28086c28b9f0b5c02c81fb0bfa184401385eb05a20b3c361832500160bac26a800d11f6173a38dc22919891c469188c3317c907ee02c81fb05ad1c3e2e485cb09b11bae2ea85db09b1196600c820e8b7316a40d141fb83f60b4416786c306d6177c26a41fb83f6177c16882cf06d613520fdc1fb0ad619642dc45bb878a16ec37546f1856e03fa375c3c513e618da361c4b1096a15ec26c45cf8bb2178c2e7461189de0ffc19745cf89b613e427784d90bca12cc6bf8d0f1af6000447845c586f61d5a2ddc2b90c6d16e625a84b30a4a13642e4850e89ab0c8426a85b185220e8a27ac3e91d6d1356190825904da0e8a02cc2d709ea402c8108fe909aa009c0de85e900b217f42e785bb108a210495b889123c220d42f381cb094e12a434a86930426136c29d87270e0e08341078339182e0bfc60d8c790c221c7480b405983f617c42d880590b7116c62f881fb0b8a211442092b71122478441a8fd105b632242538fdf0b62139480e45c58b8a173e16d8fd08b77009c2f483b5076610c41f0832f07b6136c2dd8869094d16ee2f491cd105a072c0e686950426097c393820d182e19b202cc5f10bd2173c16d8059108a21043de91e1021e129c09f84db09ca16c42e38ebc80b30b6c01383b507660f8419784db094e21a43dc85bb021e003411f80588b9f3f247e788931082478453145c58be2009c2f483b5076610c41f0842d085614ec2318acf0fe622e40e5869304261b7c1068b970c6d16ee3dc82db021e171409f8eb889eb13d4805459598460eca27ad02105ae3fa427a8ffb0b2a16ec0fd8fdb0a921baa2ddc1bd09c632e437886c30b9d16562f8859503f616e67ed85bb1fbd16560de85b9037a138c2ca86f08b7316e43784709a39a46e441681cb0766185434946eb9f8a3f7452b86c387ce332227ac4f51ff516d61da851b095113d616b84f503f63f822d8c2ff059a303491b811b1619) (ReplayFast.packedGroup 6 0x39e4a981bd0312162c2c6899b12aa0cfc13240e5812a25741cb829d037e039c4a682bb0586254c4cb80e51286029c1b2828b10361ed43e0806b00ea01e44968c8b12f1039e1c880e9034203a418a8213012a257414e81bd037e250c05383650516206c40b87b508f606cc7f28eb101ce08bc1158bbf0916183418b860712e61fac4cc4315805614d448e41b3812a25740df829d1286029c1b2828b075a06cc1cb826b12a60e146c4833112ce0c2418a83128663254c04a895d037e0a744a180a706ca0a2c1d681b31b120cc4164895f066e0c3c1894331812a0952074c213012a25741cb829d037a06fc0cf83311fca09ac4a980e5128636240744331812a257405380e51285067e01182fd041103a618a80e881cb02544ae839109fa24d40d3899d0b1e16cc2d784611312264c072892c81d3044c0d981bf014e0d9414580e910360eb448e87e90626067c184859d12ce04b44c9409587220acc04a8331133a21e43ab43318722025415982b712220ad44a682b9132e1da40d3894306d2254c24681130a3e247408a841512ce0cdc198848112bd147e15982b712220ad44a682b9132e1da40d98953072e0a7418a85350a3e0c5c29b89988a3f06f40df851e8a6b00a4017853512e512362d08369122206cc4a98397053a06f40df8315091a257c18783130f0e1f943d9880d033e08ac06b8262891b0e5c4a9829d12220da4074891d062a123449692790306174c3ef800d02b112361b481b3037a01d4131926524e60c240ae896709030b244b74315867e0cf44cd8cad125903a60de81bf00560c5420a822b066e0cc4400895f12de468416482f512cd02562e585c9056e244415c8997091a0ad44a682b305220e5c0749279122206f40df875d012a00342408ed481d3172c2e48953129a0e5c14e81bd031224b403a833d04c6203c3da80e9005212060158159123911862e4839724f10396240829d037a06fc0558367051a206c40c87b5105623d40728461245a01d4270895304d63f9a5f0c391034d2f6e16280fc97a7001417382cf07930f241684bc38f2e08646798034976b0dcc15c83a2974f14cc37a4579837a15e2312c62508591c462928710884b018c21a84248c6b18d41d84ba38a9609fa5cec4bd20712e5e0df8cae972741d44719072970b181490d4b798c0a1d521b0c90b0d5d081e1f4821903bd06c61b081b083fb081c0fe41918032064222fc76908bd10561568414879b00941e645bb8c1216ea568c01915a12a5e3068a968d8317d43604383802a0e0a376c6010dd9171e30085c683af008c0eb4b77801a03ac00a8056942b18ec50a4b73874e002a43ac45b10e92dbe1d291c291a301044684ac78bee08ca55ecc0b0549214e303885294ef086c5ef49df897644824acc011158d18ce201863291c3007c47048fd91460ec23a9c7530be6180c2dd85f10ea7180c19a85c7080608fc2d586330a52142a3a0c02715791966301823f0cb11ce62fa85ee848b091400781e68d83001c00489588c17008453b45b58e8219ba2acd20d11110e2e4398845097616d20c8cc8111fa08dc2ac826b0715063e16a8738829f182c2f7412189c60bcc4ef86c10d7e04840c8818f029e1d4a5b3c6df0c652d6e29286da96a3151c5a8438b87160e8a5aac633058619fa5a8cc2311252d3e16a8110969b211443985b492b3180c4ac44c98c7213225a5c5ff030d2d1e2a58549226525ee25e897a966b152c8994b2da2862cae31e912c965313846724acf959e1d045ce498d931a1e0a593c1bf037a42f220cc4bd10e6211455f8a5708320ed2592d1cd11d12c8e24a82c101fd2c862d68744963f09641498c00963b131c4ba498d89ca1f0c438898c963709ec224866a90db21b48f34acf8e822b3c6154887897a11ac5829231086214ec443431988020f620a7c319029d221e4438a56963304fc090487f886a3dd2385c5e710e221fc2a480690e152c5e03480651ffd2c460c68172961f456431e9182961b01947934b0b8c7a416a538c4bb14e12c1e92781708e17136c3859284960712ec8f145958a96165257fc54922052bf6859863d212d2bde3ac871c95df16b43ab488d8c76223253cc4bd0b692236422885d111926360b389de91f301940c68aef23f509fe032818d14f247ea0a7c14f256623e20b4c93f12da05a40ae898d04fe24aa577d21302452b4647e8ad095d701840328f2495cf1bbc3564add827e0b540874adb897a29d23cec3f5044a0a943ce8c768ca7097c3294ad98c72459256bc27303d12b5637786d495a715342124ad199022f4c11b8559041e0acc1b983a2911b10cc034888c92b32c0c11c81e712b20792567c71d159b0dc43ac4ac7995209cc3c84abd98620a5c1c345638bb217442b1492f837e24ba55dc689095d2ae612f8254956f05dc4ed45058bd2141436d4ab5837e46ca559c6fd0db52ac61fa89f4955f0f845aa4aad850a0bac5c74aa99f4617dc7cf473f898e0b6c0de873e95433e142f88f82953f0fd463b4a9b9536403c2f9901a953717dc2f89012953317942aa84cd095d2a5607587de95272a4c2fb85f122752a4e89c85f3227d2a4623784670bc9223644683b088374adc438841a904f209c1da4a8d837a46ca476c21b11d92a2616d8708950b01847ca4a7f80c23c722c8c783235a1ff416a859093bb0984030843d02ee)) (q (ReplayFast.packedGroup 6 0x448c2a690fc81170a8c14e9279008206fc3b682a9223e440c7be8955086e1284045429d808214ec0df82af09662bc42c3876d05523df414e911e855315340df90fb1ede1ca415442af855e44342a690f6855f152c57f42a3808214ec47d81bf085a30cc12d8259064a0e8c15b82b9054611542c5868909660abc2a5911f1efa241464184bb1262192c4a842af837e441c8868c851ee10ab6020853b11f606fc893854b0a9a442c31290fe81cf039c192832111f60e8c1358c9104c90aa6499897f00f6255a14ec43d124e05dc825408b929e2424493404181ce0c9419088fb07460a74073808b070a09ac020832b064206fc15a82b9056e099409392a50546338c8919119224232147bb42a380221f7a14ec9170115099617385fb03c5054e5bd85030602335c6788136829b054c0a6408b837e06f404590bc83630c9447d817f1879022e04580e7064a010447d81b1179e069c17e829701ca09645728540836309940738325064223ec0d8829712020a740fe83a305820e0214ec2650362240414b80e7064a0c8447d80e505820e8a132c0e701ba01020d8c0e7064a0c8447d85b111f609941c381b084cb039c192832111f60ab40cf41b184ca06c404580e7064a0c8447d850f05fe15ac303820b15ca3242132c08b01ce0cac02081bd0ba6176c2af8479085609647f48265120506c604588fb037a032415081b1046a1254248832f053a0a360de894112b6243c0538fe8851706f414e4235870e11e20d8c2a1019206f419c828c8117039c19583250642010447d81bd0b9216942d385a90b4606c42a982350516022c66780c905420e8c148828d851a0a7684190e509da431a145c0e7008216942d485a303622c9c11ac5cb046a0b9c36142358b960c9419088fb037e0a2c14e83a3056a0b040688903046a3fca14ec1e30bf61b0a145c325064223ec13583a28363039c1958041029a1694215828b05520a8c2d185a90b96163c2e48325064223ec0df83a3053a09ac12c84d1056e0b3c1739279098a0684093815512a224fc495898f123624344b28985067a1d9405481b085530c9419088fb05920aa4156cc3919210aa62e685c9055217e4650845500220782154c5cd0b9232840f142a3864a0c8447d838507450a2e02085a30b4e2c9c14582a185fe181c36e428b80822c9c2d288fb01ce0cac0a68a6d037a43440de90e5008216a42d180c90b4a022c0de828b11ae0a360de8941130e256c0588fe88517039c192832111f616c2132c08f0fad05a625f816884c70c14169422f806e21e2073c0e704b908b67f5818d210908ae39b82d083a3312449c41b386a633da084c1bd129224cc4c78963021227620d4c1a90d1a1a1c4b041a992da1c144c841a183422cec82041a1898e12f488540e791f60b44169837301cd054e2ae857d085502561ba82d28083054c12e8041012a054c4cf88fb17a906260658a0f019d054e1928321012a010447d8bd5122e0e8a04ac095164d039e01b825a812b010414b825d00820a5c00f809505fa0be442988fb037a0c841d1908321ca039c09780cb058207f41c040e7837a12d44c984e521a1025604a82d3008223ec0bf4095812a010407388fb04ba0c9461e40e792ce25741af80a1037a06fc4a682a106120a2c40b847b104a08ac17a80e5022600a40de81bf02a640d409f891c81cb007c104409592ce010405088fb037a06fc16782e305ce2f544ae922f06be0394145881708f62094073894d061208ac11682f505ee00a430681130d62054c37b891d1332045404a40e7808223ec1718bd5039e0962072c2a1053e25340e78952812b250c35a83331339010602080e505460394169809511f61f9a072c04101ce025447d837307460366190899e808306f40df80411fca036407281a905fa0bfc25a89931fb23fb42728fe681b3036404a88fb0746250c190896f02ba0d1c496404181b2025447d83a30e6e025406c88fb031203941d180e703ee253417f82fd0082257c18781a1064225bc19681bd128606b41ad81b324e620a40ae831f125a1bfc1aa8747194626720d9c18d1bb1039607282d283130364073809505350366073804b864a0dcc169404181ce02540de81bf0082244415882a9132e254c025818906f20a544a18fe501b202a47ad898904f627ca0c4c04112220ab44a680e70552254c129804b012a23ec0de81bf15ca0e8c13b82cb03ee3f9406c8f5a81f7161c93c404b808224441548953055a25340e7827101ce094c158899711f62ed4166404181ce025447f88fb037e06cc4cb82ab055e254c4a6804104e2073c0e8827312be03f407d85d50b9a012c8f28237123a068c1d1818912860dcc496896702060454816404181ce094c47d804103ee0a5457282cc8083025412481bd037e3f9407388ff0082479483d818d12860de40d041b3812a128407e80e5008a19fa074c5ad1599039e12e80e5812a23ec19087e6812b23fc0de81bf07220a741cb809512ba039448882c5057a0b044a680e9128606845f08935033e16cc4ce923113120d9c87e8ff3217a388c146845b01ce43cc00892d081d3254c4ae81bd037e06b41b2828d102a039c932806b17ee098c43c833f067a266c178892c81cf265c3b48953037a20541d6926501ce24b419e831304c60994187831700f618fc325895f133225e44cd86990eb5) (q (ReplayFast.packedGroup 6 0xe9c00580010a7614d4011858904ba0c6c223858b9b16377c13fc04104fd1626020800104be094c7038537a35a0b5416845359c2a14361f4848a87a7178c2ec8bd70895066e2f185d91942097c0cd809104f610c41d3800b0a1a48c4026831b0a6a00941e9832b096a37a47338d9b098a3a3229ac5d10bc611e2286d23108ae0e9c02685df037606d42f1839d072628ac480801d0812092469785350a62143447183050a6e0fa46fa8ddf1c8608641798bde8a6f27dc67f8dd705e63832298c9071c29143628689071be9143602089f707d238dc71f8197065639121eac32b1a71066e020923108ae06d42f185d91942097c21885df03760e641ce82830cc6197428683d51456240400e8409049214dc6848d171a3e14c403091a50c6212040cd84ed1a6d14de020839d0492178c2ef840908ae17441c985350c6212040cd8acf060a143c16784b505aa14dc0e691ad0fe64adc1d883e900c2354a29bc399073a0e4c6fa8e0d1c2647dc6fe4535873a09242f185df081206d40db844f0a6a147c5748a8702be2e2229acdff13ee386a28fc229044a37ca1eac50d2462115c218818707aa135428f85310a4a36445dc8d8a8a63349c5dc8d1e8a4b0104455451f9abe2ee46a9450d80262dca26ac5d10bc6180423c44c580822e8a240c5df0bc61202250c431091510de0dd81b5086d123630285ee891701044fa44818c0217fc20489f088f70e9c8d3447180821e0a230c04123d9113e6748d2707d238ca21bd271086e27b405889d4886f06ec0da87a8882b11c406644058a760c6c02643c9804a31fa122c5f504890eb61f7861b180e0f021bcc6070db50d9617385fb0d590d6e1f392dc86ab10d4413409586de02521a3c2f702a90cf6653805a86670bfc3c7856a8663169c25a432d8c0e1cea18fc50f0d850c5e37d8b9b062b14bc2584313872e0ba2187c20f056a0842185c6e3121606f439643098eb21fe42d684b485ef14ac29884b085eb463415082f18a521bf2162c2c1020106762fa819c856314942c285e483470dd409c81a2855b005c09942ab85562cd489542ab8a92153489b42a98bd2199a151c6610e950a761b58304851b12845ed428b81ea026213bc27304a9099e135824103c9091e3b78a7c845f0b9c1e441bd899a12ca039c21b037a0f9c5dc8c15045e0efc2698847233e15bc8e681cb066e34540398247083a485a123c485055608d621f88631022099a117cbb90c9a3052116c5ed0012334a101c3030046083a100ca13044a4a5c54f41fd8c0217ba0e8c4c70f3906fe47891fb05d61eec56e82ce836715ec2d385e4836308645bf81ca81f303e4123840500b5022e0328b10808306c404580410a760cac39288fb03660b341bb825b197a09720d9c08b245e022c020853b06561c9447d837b045d06c604580410a7606a619581b30e45039692c854d0a964322045c0e5011601040de810882d30be417e81a48213439c2a690ca81cb06fc020853b246208ac0848297018a11b4635825902d224040d282fd01c905a647d8c728213010429d9231037e08ac0848c610c12181c30181b11866022c23c85cb0b6603240b486fb040105a60d881bf008214ec91881090c1230cc23c85b30192181c045820303fa0a2c1464109836206fc11580410a7648c40d4810916b20322084c1bf035205a408441a9874e23842f74169837e08ac020853b18c248c2084c1bf045623ec020853b246230cc0e8822d074606fc020853b246230cc0e881b1054208ac0d284b5085a022c190873704b606a42cf830b04ee09e422a858302d20422116c29104690746020853b037e08ac619842d11f617240e8832107461354148825904de1152100c53b096a06f414e41d1837e09740e8820105a50746020853b085a096c0df825d052217241158c33074e23ec0058091074609e422a41a998660e9c23c832f0a661bec4f086f882d306f435581a921aa43a40b4903a83531aac0de81d1035208b20d8c1bf045606c214ec2a30a964204869829d1fcd0a8e0de90eb210e3fbc14ec18d054508ae192924a836306fc0d8822b11f6010429d842d053a48c42d583a305220e1c12e8c3d0592067c1548508836308ac47d80410a7610b414e82cf0a820bfc0d8422b864208aa154c52b0a5223ec020853b085a0a7491885ab037e0b3c1698737064a31848c680e5034e0aa40d8c50d0b620e1a072c29703620392154c02302650a8e49b89470d6a252a0dfc08b008214ec47d81bd037e43042a6854b216e189485c429d89662bc438840e7a1f610f47b7408b91f6022c0738321064a0e8c1358385053a1cb439582e704ca090c16c429d808214ec0df85890b0a10b415140e781160a7407342a389660aba073c99f0dd21b8a045c2a3011623ec64a408b8546039c04585cd0b92010429d81bf05520abc2168ca104b50aa6073808b008214ec25a85ab246206fc15442a381ce022c02088fb037e0c8419283a3070a0a8c15780410a761c3c25942a381ce0c9447d832107460e14156826b0546096415c92a4853b097417382d1053a23ec190825307460ad4132429d864a0dcc5e6408b91f6022c13582710f5e0e8a045c0d911f60a7404592a504b20ae457a83a2853b23ec1c283a3064a30fa045c0410a7623ec0df82ad05460abc25a84b3053a14942f2808b093649e43ae844e8553) (ReplayFast.packedGroup 6 0x1e4413d83f9001647940128d1e815702c40da81b901560bac09b84db11e1077e0dd81b71a7e1d746d540b1836a06e405582eb0266007400282ad1a1e075c6c3813709b60f0442391cd059e0b540dd81b70fd21d743c888631b0502ae0eb8e25086e1d340da81b903be136c3a78137026a00740558d8f096a00042cf9193142646440f98d91050a084c10c8d830bea079c164825c8157077c21b88ef172e213c1df8dc908b216640dc81b50ba206ec0d583930d321ff48c881f3050a0a1c14480b10156088491787c113521d240bd81790a32278c3b1842e83bf10dc0ef82190782213c3c381bb036e23c46c1875d1546329221bc74d11de0edc2398437076e23bc3a6847303ae06d40dc85071a1e346c400c01d15921e1a283c3a903ae06d40dc8017026a136c283800d1c4a1fa63c38aa30c21141e0dc81b5002e04d426d81d7234e20046c344738bbe17440da81b90a0e1fa46924437836a06e447884db0e9e12d409a84b1002e344c0eb8d1b00ca0edc21b8d0908e205dc3fe8d15232202ac14287c0886f075c05081bb036e0e741c9809708e61d7c21b48f187821a244274787836a06e400e878705d604ca3a6c8ef0e9a1384743474d837206d42ef83b70ba223bc2518507026a007456282eb03ae0f04425884f23c2230c90288f1065648bc3a68285232238aa477c1b502a623bc427860f003a23d43448d8e91eb06d40dc8301026e136c169832b11de212c8f0884f0c1e0074478486384be218a478cce50d123692477c1b5060206e450b8136881b115c5d940b7816e103403e48d7911607c2466c1bb036e003404b41ef911607ba45bc2191021223e6d981771aa5147e447851f1c3522ae42588c30795223e10c82251bfd222e23887fc90c708640e3483fa3c216223c3c01d037606d42448787019920ae8cf82ec904b177c2f183b7104920a640784aa904f479c9278590904b10244664663837606e4331477f837606dc4f58ac1140e01d45e243bd8efe0ef240dc4db0841206618d84c8902f0864366481583760e740dc8017153910de14d843690232f642cf480f800621ca406c1bb036e035c0bb89bc900306ec0dc805300aa084c1f081de8fd3005c09a4611800618423f3c5d10bb2156c02647e5886a1df2307c1b50372183a3e0c1bb036a06dc4dd80b1136d1ed668483e91aa504660da81b90232292c51a811b14a9046608c8c27022e2c4a08cc119022a2cca3d9cd23027e36da3d5cd7f0f56343a105c2390c06082a3d5c5a71af5183e1808132839f084c0e7860e8f530f2c3c7c8c30b111e261c982628f0f0a145d84783877e1dfe001884e8cc7005c02a43d387320ba40db81b907ea34646998d1307a60b6c60e861514750f4e2638d1304520fd45b2868b171502ce23887f281030f4c1d385e30bb2328412f84310ba206ec0da8399073a06e404080b3009a48c4129877f002e04d42448b73001a0a0c331847907a217ba3bfc31b037606d43bf8005001a032c551824715460e641ce83931b06375c6d58d49031a05dc046477f8ba2178c00591a7003611e23bec4c708c11dde6bd8da10f6e131c3c440b38102097c21880010166091e0dd81b9091616741f091cd116e016a020c041048d1dbe020876e837f01040df470380821c0a2eec0410bb91dd6020897a8ee701044df476d808226323b2c04112d11c2e020870a8833010420c4573808215ca274c04109d11d6e0208ab08eb30104537473b80822c0a395c04111f11c4602089cc8e0b010453d44278082109a37fc041176d1bde02091ac8dc7010452e469980822f42344c041195d1a1e0208a328cef01043ba44d78082135a333c0410efd197e020865e8ccb010433b465d80821eaa0a4c0410291065e02081968b2f01042cb408580820212326c0412365108602084208c9701048f146318082466a2f3c041111516ce020877c8b630104526440f8082103a2d6c04111dd169e02088f08b3f01043bb459d80821dca2c8c0412379163e02091fa8b1b010455f45898082473a29bc041232914d6020888e888f01042f342ed8082485a001c0410005076602082ec833701048d2408d80820232059c5e30bb232847034091837606d448085d10bc608cc23c408187a60e9c2f185d91942097c21881bb036a0e641ce819b01220a0c331844703b2240405981bb036a24042f782330c06113c50e83b1045220fc3d08080816701041cc839d072602cc6a441d99c0e0004712804104be0762040cd5f01023642223c3d3033600042148091088d12060dd81b51585111e2f185d919420e641ce82830cc60f4c1d385ef1a1219743328431088e010468c825f037606d41ce82491a36120468780d1050a094c2c8448180821dbc8d691ed11e60b5425b8d270d5e1202223c0410862178c2238d27198633a44fa4447874e180c52740b39156360a048c3d303360e9c2f185d91942097c21880910016111c0138021004a01041ce8249000214ec29a85371b06375c13f818d063627d48de825d24660a14059802d005e48ea29bc041037606d40dc89f50ee647344e881c91b0e37740178031031a26a229ac041000214ec68c8d0f1a2e09fc18d8536888f0104000825f037606d42c489010286094c22385371a31111e02084470a6916262c480410002097c6978447888e01040ec4447888e37d22c4cd2f0082)))) (q (q (ReplayFast.packedGroup 6 0xe641748648823310cc2d840d7805628ac01081bb036a240401885df0ba217641958789009a18142ad84ff127902ee23888f2805700c46f480d71a5e0fa4015406f874e002403e402b826e051c69781bb036a24041cc85d9073a02ec127815b02320cac43c804d013e00ac037851f17e209d4584874b0e3e1b3c3d285ee80df06d40dc806e805706ec0dc8a0d14aa00ac5c3415b8062177c2e883990bb214241d481030da61b4419588790c9217bc38f86610d461d2a05dc1470176046409b80310ba2177c28483a90a2e238c1ce81bb036a240412485ff2486136c0a380d70bc6176433f83c10c6e213c3628a230002000a05dc1370bfe051c0dd81b512020e642f185d9073a0cac026809f0a2e238c9218249017619fc38f86c70c6d051e2ef85e3081104de0dd81b512020e4c0188131860a040e19582d281af34bc0188ddf037606d44808e15065648bc02682850002027c23887fd03e2273c11282191c8638cc28b8df480fb17440dd81b50bc61052036c63b161d00c601885d1036a17640dc806d0602054c30783c9026e0ab41698d25003a347c26d832b1a1e157469c854b23ea115c22d810280db035c195804d00da01f404fc5d10bb20e9c1d4855a80fb075c917839d0726002c00e829a80db027c01880d700da0cac16982eb05a20b5443c922f04be076c14289fb1a3101b619582d100fa0f840eb8399002e198c40a800f10f248bc174806d02e9035e018807d07c206d40dc80d70e9e04dc09a866305d6007469c8d0f028e04c4689414780fa0f843a78663006206e40da8135003a343c0128d1f1a6e06ec25a84730a9647dc2708b490152287a098c03100fa0f843318065013e14ec23887fd23220a1412c825d063604c44138d08826306ec0db8081012d035e01881bb036e136c06b8005004a007400b81311a3e343c69c82cf05a6019416a831b1a26051c684875d0f22346412f86f6828f343c0328827033614ec2a68457020748c469140d7836a06e409982eb013e00c403e83e1037606e4697866300b600341098d65014207ca04fc1d71c4900c603e81d701ae040c04f8030820701f41ce81d70052056c12481ab01ae37cc6d78147005a040c14386cc828f01f40d581d70ba206d42ec81b91462057c0ae8a43147e0cac2ae809f813e051a0adc1d701ae00a403e81bb036e1d746a689250356056c0a3c3e91c29035e014807d036a06e406b809f004a04cc175803102b606ac0b0802d028e28c20d5c1bb036e06e44dc802d144d056e1d281d7073a056a0b0c0d7013e00c40da81b9004a04cc17583a50052075c0dd839d028e27240adc249049e180439c414782b62042018c07d0ba206ec0da81b70bb206e40178031134e26a40af815d13660c344d540d780fa17440dd81b5036e17640dc816101ae00bc1108031043a269c4d4815f02ba26cc4d5832b0aba054c56689b50b420da40a38df50eba223a0a3c76300fa06ac1f683eb1b9205ec0bc842e81af01f41f48147073a075c0148289049206ec0db875d036a354c03080d708e2362c3fe801d0c8a032a0a3c39d03ae00a41448249037606dc3ae807d054e051c6d98d5300c211c42ce87fd0f3e1ee403f81f305d60b3c1d58b4e828f00a40eb839d0512051c12442a7873a075c0148289049206ec0db875d028e223a0e7c32b0d65051e0dd81b70eba051c551888b039e191a144c1610512381c0dd81b7137201f43ae83e9111d0a2603e81bb036a06dc0dc802d144e28c40ad82890eba223c0ad88d7028e029c69d81771af50a266fa88d7028e280a0b0c02900fa075c0db839d0372070410c8249038e0004143802d144e05845214287800206ec0db89b902c2279a0e3c219028b11c40a24147836a06e440041458fe61ff4058c1f303e20bac142825904be11440e340a18eca1ff203ec1d7036a06e40588289013e009409a84db00fa02845518d8f1b0e3294439882919ca14ec6d280ab86560132050c289004a0e940588287001501f605880a1154606e40da8289004a04d426d809f00fa36ec414853b0a9601341958dd280fb02c40508aa3036a06e4144802502660bac09a84db013e075c1cc839d072601f45a08d4d08e220a43fe91910a960a149178d7680fb02ac0da81b9004a04cc09a860f013e17440dd81b70bb2035c0bb89b7134e27042ce8145028e0f143cb879f138600cc03e807f08fa0a9c218842b0ab601344e28acd059215a44e3880d066e130a058c0ab005202c41fc83cf80d6177c2f183ce87f306ec0db809703cf02043c841df80ca10da058c1b9036a009409a806b074a002c05183c5090204cc17584db013e06ec0db875d0156075c1cc839d072602c46bd8db103be019445b40b1816237f46c184bd094e019440740b1816204ac25e80651c322f0c2ce40b18766211442091e1094e38645cb8d8e815702ac0f380b10e9e003426d8d1f1a26027c1ea8d2483cf079c144c0ab1c75079e2e881b5073217641ce81b9013e0094307813509b6079c1438aa30512003c1fc804d04b6157412e828305a201b417443f98ba21764195855d07f235642458431086a10b472443f987f210de2a5882887f3374c1eac4bd19950a2669288290a76152c1ea804c850f06d40dc8025026a027c0dd85e30bb2120424483c5014628ac3f38253089a1dfa0f3c025173d02c60dd81b7012e) (ReplayFast.packedGroup 6 0x5742ef85d10abe020c25984b709b217dc2f7809f009a10c40348460813f013404085d90bc611343c881bb036e1d7403d806b02b636dc6918df9104a213471786011c99020e2e885d90abe01ec0ad85df037213440418e5f1b6e39243d9854b097a297a041c04d086201a432f885d010639bc31e8ad28107197c026843109ae18f420c8dd280f7178c2ec804d02ea113203cc4a1009901d631c844680df056c2c787d900f50136037804d0ba2178c215802b026211e2026c06f02b600c40da81b7072606e402680610b22493c0158083086a01e403a8d7b02ee1df44948a73145a368408b811524362b2c55289b1050501d621a815b0ee6211442e8061036a06dc0c6807514e607dc0bb82751b8629ac50a8dba810701840ad8db71b1a05dc03dc18d02da10140eb407980c216743cf8773108a01e46c18d7b1b1a46ac1da81771b2a150c041825f013d01e6030815b036a06dc0c6807514e614940bb8d13048e36aa03ac1bb036a06dc03c8a7300ea275a03cc1bb036a06dc03d8079136d027e2fb85b4809b06ec0db80c700de00ac04f815b009a02ac69d404d80de00ac04f81bb036e026c13d83f904be001c026811b1b1a360c6ca8a970866364463787768237056c03780ab84fe14ec055404d8656013204fc06f0636027c026c04d000216748e68003108a21742e885d90ab606ec0db811b1aca026c13d825f119a050c50a8198828734ac70189d11c3d046e0dd81b7018d027e0dd81b7013e031e3ae8d64813f0c6c015804d000206ec0db82d105a60b5417582ff013e026c12f86f71c0d027e0ad80010b3e496c0018845013e17442ec8d3b1ae21cac4a284db1aa649d4557832e80ef2244474406f8ba206ec0da81b70bb2031c03780770abe01346b2809b04f60fe40ba8253000a032c2e885d90abe056c08d814300ca0634143859f096a12cc92d84db096e047c23087b30866153474141439b1a15346d2411b82b609fc6c68d950aee01a421985b280ef01dc037815b0856115c21680010a76031c0dd81b5037209fc69d8a2b1202354c6a6819b1a2a0f9c27684db07c21ed46af8d7100b617fc5a5862110bd01de037815b085a14ec21580c7037606dc04d875d07f205d413f81d3000a097c00086f70b3a0b548e682d10392094c10981431a1e2a5c4e88d911b0e1354106406f80c2046c063824f037606d4480806f0ba217642af815b037201dc14481e7054e39bc2a482a2854f18f41194289818e046c2e885d90abe093c03781bb036a240403b8e5f054e39242598289096e1c4472842a782b606d40dc854b054720a459c811714b501de0ad81bb037210d421e8e5f1ca2164492782891c92152c414817102e601dc08b89b2851316743dc80310bbe17641c984b5096612dc6db84d923a217dc16a85ef059e0a0e3698304849f056c12784351b1a063404681771b6d093e1278283050f056c1438e49044239ba143c15b04fe13142a48e5e850736346d28d8f0c7a135a127c5d10bb2157c0f342338a9a16ca110c54d04fd079e25984b708c1046e0f382ef018e01842c8924f085a14ec0b889250856115c0308591249e1d943fe8773109e079c216806b018e046c50c81bb036a032c00a815b14560e641ce853b02e2223c0ab83bf07d2113c12c8d3707422d2a08dc06102b6164492781e71456031c216853b02e6046c0cd8e3a83cf056c0358aa3018e10b429d827f03cd0876272882883ef06ec0da81b715e6299c03b89ca83cf209c6bd41d39b06346451588251be9031e2e885d9063601342b1855f05a20ea40188399073a0e4c215825b04ba079c13181f70536031c0058bf105d2238c1258a4903a6004a0fbc39d072628ac14d41e784ba06d401882d305d60b44026800102b6177c2e881bb0bc606e448081f708f2079c26d83c500b61cac3d541e789621b0c352823283b7115c0ab41d7831a33d42c841d3889e0f3a0e7c4e3105106ae3ed91e682eb00340f388cc82c30f84245415f8bc617642f785f7089505760038790819b06ec0da80cd000a1e42037c3a500dd051e6f3814a826f06dc0dd875c826300ac1ce8393245e1e54917802b073a0e4c14d83a50bde21e419583990bb204c416982ff054628da098c3a50bde04dc43c80d70bbe0e642f1839d158e17ec14184110102233206bc02b0062177c2e885e301ae0cbc602832b009a11dc2ab86830a15035e01581ce80fb06ec1ce81b9049e092c00d800f00a900ae0dd81b5073a06e4480802b002a290406b807d02620f1c54e4131837606d4015801501960e7406b82851482115c48081b91492084c125800f00aa0f8471281f10ffa48341df8e3a80fb035c0158015037606d448081b70bc617641ce8147075204c4524807d04962be43ae8bf308a904c60a38761036a035c0158a41037624042ef839d037204c4007824b00b60f1425886c30d4a19220adc0311bd1051e06b802b002a06ec0da89010bbe178c1ce81b9028e2924125800f080e01520a3ca2b06561f9a098c0d7005600540dd81b512020e740dc805303a6092a06bc02b002a0e641ce813700de04c40a385172486035c006828310f1051e09b806f026200c41c981bb036a240418289e10bde17d40a34131837606d44808031072617fc0984147873202f206bc1bb037201543118052805700ac06b8137874a18044f085ef0bea)) (q (ReplayFast.packedGroup 6 0x10267db85f11f5d101e2f485030db5101626d8b5d07650fe6430917a87db0fd4114863487d7483495b83d391fa0efa0faca1311961ff434581f4879f31443e640798a0601e45bd43bb8a020eea1e6c82d0a6d01f603e84b4878f18f432e43bb896a009403e43a38aae12ca0a9c4fd02a50e86165809104b503fe17e8b8e8077127c01d80fe864f0c9c392837705a503f615b80fc873b169423b439980d2018479a439386d6046a1c3c349010100060008afa86ff018c2304329865202021b4c40908de2072197c583092e020a186c4fb09690bbe1a1836d010106de2f981b70bdd0b5e38b85888563444411490bc8547234c76b428987d22f0a143c1cd25720eca0d1c1a3034d0a0e2198f5e84fb0dcc01b42518b4a2072127c6090672323c2d28082849733c409a40c78c021dec28080c7045d09262d485af0969091e11d8080845f12c43d884b4845b0ea492140578806006c02b41f78a8e18c20f3c3e7075d079616982cf0e660d0c04041d3844a33120ddc0650c990006000822e837300045e941b7800208b20dac001056106ce0008624833b00040d9419980021b020bfc001153105d60008a9082db0004313416b80020b5a0b0c0010f91057e000816a82bb00040bf415b800209f20a1c00106fd04de0008bd482630004597412b800230f2090c0011921046e0008c38822f00041dd410b80023272066c001070d00de0008036818f00041e640ad8002291a055c0010aa9027e000880881230004572408380021792040c001074501f600085e9250a169464784b10e42187203cc5e900460c0c10786db0c4201be34d852f0df901ae17584db0795015618082d2809b0ed4018d1b90a6d00be07e87d7175900b600188e6805720ac41c400180560e9c0268031005a11240008601149d0006015804d005a11240188a2b000200bc6af8d9100de05dc6df402f805601340168449006228ac00084310eb600bc1f0805500d606ec0dc888280ab013421880010eb600ac0168449006228ac02a806b9a12343c617806e80ab00bc1f0815b006206ec0dc805b001e084c03e8c05065e115c26d805503b22ab43954055809a00ac214802d006228ac2188d7b1b0601543f992b7076a12dc259812a80ab268c6d085f7012100be0268001094100b601585d90bc6013422a8081006228ac000843109160f842cf925b0b2248cc2308791000a056c02a875b00d636fc6bd8601031a0f6c0178457005a02d2035c3e102b604fc017818d00d500be1f0815b037606d40dc811f1352136c01783dd065e48ec300807c80d712dc0158a2b009a04ac6c884b30c0210a41ed4055809a10c4000802b0bc6176422a8175006228ac23084b70b3e496c0ad8d131a1e12f40c6806f1a4a041408f84db096100c6000802b074e013404084310062177c2e885e30bb2015422a806b02ea1e4409b83cf089e01e441284611a2612dc25e84c71a4a020c699407980560e9c02684310062177c2e88db31a3e37d404f8461096e12f40418e3080ab056c000802b009a02042248079018e17e402a81e503c6003c16a8d1f1b66223c09f858f01171eec0854055818e00ac026844900f2354c00084310426015468f875b1c6602ac11c808b1c85015602680810bbe06ec2f181b9015a003c2038055002a362c447806e818f01e4000839d1bea033408b80ab018e092a08bc117000201e4066804d086206ec0dc805b1a3e1d6c0558e32822f000402680d788620582066c02b009a112421881bb0372390c0668213018e385424582191842347a066cd530116031e015804d010200c42e881bb036a178c12d89010636162c23c880a8117056c70a807b8eca0bcc53e4079800206ec0dc807b0006211404580790156031c1f0805b047e06ec0dc815b0002000c4278845018e0f8402d82130b3e464c066815708ae29045b08d87124a01ba066c04d0102191c71540c797fa0132056c00f033901e6015800100f60e9c05688e30bbe000c422804d086200c42e8850f00f20fa41f28d37076a12dc0ad800309da167c92d88c710e600ac1d384b113c2349430184bd19ca048468d40ad8bbe056c000804d086200c42e88461096e02b4287807907d234cc2eb84b11a4902b6000807b015700ac051c5f11695022e015804d089201ec0018845074e10c401885df0ba234fc3be83b51ada12dc056808391c6143c258407b809a10c400188451436122c2c8924f009a10c42278461096e01ec5538e6280f700ac026808102b612cc29d8429148236445ca808a800301946cd806100ca00ac5228175009a02043c8813703a6112403d843102b600c42ef81bb036a178c1ce8393037228ac0668409079e115c227867f1202092431b80010dde0c146978083027e14c4179821914790006000804d0862056c2ef85d909b212cc04f8d1f1a66175c692409f809a10c40ad813f104a21bc71f40839a6e2094721407b80ca0184015804d010234fc6bd81750f2228ac68988251b6500ae48f85df0bb200ac34284d900f6178c026844d00d6020421885d10f22122c3be846107c2344c25d88251b7636cc25980d70abd00ae03d804d010217642f1844d02ba01ac22585df037606dc1ce875d0f22020c015924302be104412886fd1cee13641e980a2805700ac5fb839d072604c41e7844f0c060a6a041c5d90bc60134226844b0102) (q (ReplayFast.packedGroup 6 0x28bc05c89ff01ab12f433340b9811a28bc03e83bb09b628e40348a51043216742d391cd0bbd02de22881ca81531d7c053c3e9011a28bc427884516a61632046c7910eee17a43bd80a71526182c00d87bf1536042c3b188d508ae05dc2ce859f0f3e1e9c05b808d03b228e41dd877e814f1dec3c88777108a213c2f580a7153626b400a876311aa05dc2c7859d0fb21e7c05484570786136c05a85070a7610b425a8431119e27fa054d231085614ec218816f00fe062c5e340a7814e02a446a40b5863609f2054c777108a213c1e983e10ef61e443ca859d0b3e1e7c3d3919301520f0c26d80b51472005c321876302ee02dc046919101720bac8fc40b58b3e1e9c2c79213042606340ec80b503da035408e813d00b502a63c8859d0f3e163c3ec92130ef61ddc4228457077248c4215853b08620ed405487630c8628e40c681d7020a047a054c1770151029e3bd87910bd6294c1ef88d5001a1d8c2c7859d02ee1f643cf80a708ae48c4215853b086202a60b780a900fd029e3c8877b0bd6294c46a859f0f4e16743cf83df001a1d8c0bb80b7011a07643b08a38811b0a14053825d063602323bdc777108a1dac3d58a530f0a27fc3bd878f15251dee470877b15351e164708a9b0f221ddc422884f0f0a0fa428683b3081b10c425b842b081a12c23d5c76b14a21e440e347a58fe61ff431547958f22051452847918eee211442785eb0bd201940308a9b0ec6182c4d68a930ed60fa41d888a310ed1e3e1f48a6507651e2629d85068f0f00345b9478595261dee46a80270eee17a43bd877f95b627fa3bdc3bb00fa28e426d83528eef294444892050eee294c3bd862b0ed51dee3448a9b0bd626b43b987628eef1a244708a9a8ed71dac2f985f71dfd1dae78185f11e0d1d8e5108fb50be63ea23b0c02305fa1d323afd20511222944470862b14a51d6e25e854918590c5e25882cf0d561b2c18b43afa41a4adc44483ae8e9f164400188590d23211450a441985aa1a4420c474d8bd21552035c5e9004e0794035807c870f0db41c3408f811e2bb20fac2d50f0a07d238fc3910e3d1d2e1238bbe8e93095c04882d08e7317a417f81e4861f1b843c786bc83cb009c18781e48e671c8c168834f010111b6236808286a70634032813f06a511d619584748e3f0b040c4471980d23fc238bc63d0c991466810902520321ca42a585188dfb018437e447588ea12a2381c065017516ee2f885f30b751bfe4578a628dfb098437b436f86de032a378c06908e11b7603384708db3152c3ea462d8a8e12aa244cb550c590dde2a7808281b71bbc24486db06ee036a36bc609004e16c2354c6a90ac61aba369c6e117da0f2a0cec52d033916062c08c4485670acc15b87de86d30cbc3af802106d1093e2bd8cd1049d1b4603184350eb5079e1f381e716be0f0234ec22903950bc634e82f086d317341b441d780ca075a158c1c10561077631d81dc854f01a415342f585fe0bd2367c06915a50c462fb8310849f009c1274613874e184a0a1c14316e501b6209806c84cf003c13345b5869216d2261c57d09850cbe296832e8b9f15fc2e746c78c06315a362c6ef0be61a9c1a78ae68d830a444be46b39982176232ec4e30cb91ab61938af68d4714a4041469b856e325a255c83f095519ce91186728d0712f438141a78b520dbc0d3466386da00da330c67b0101191e30284ff07ad156e18080550a0603742ad45258ad60bfc30385248ab70b3c25a84b10ab61b742ff83568c8b168c28785d30abd18d60128c8e8c4f0b940404625801a2dba297c60509fe31b442f844b0a9e2aea225c46908c6020c297844a8c474adc4388a708c3b152c4368cd48ab30f9c37f8559088d184e00880e3155632aa0adc08102b6090612081e0822f17e4022811717ed183e30783a921160e9c33390888c1f0ea484584bd2059179600a80eb0311178e4228891107a464c05845df8c3e072a2ecc0270c1208322e8c7631601166e3b183670b3610ba158c5d105623b8a2e8c21904363c022dac719121516ce01185af85fa15522d2ca1b25b21e022d0c0630b65162e16d8975043622a445d457780c619322b4c3e718690f561f383d48ac714bc37d455b85a6037436c4555859e149629282d28a87154c0d943158df60d92188c5f10bd617a41888315189914c636d86d706e22bba292c30f05de084228fc501004a092e12584b0879b0f344ba4519897e0b6c3b540998a9a18c204bc09717920262285c5e90d59142617f82d301ba0bd2214c3e7080a1e021bdc465085507de31e81f686f3125421443538b3e496c08f41238796048c3e288c6859b0bfc1bc4253859a0dec129860706561d1a129c25306f60d4c3ab8aef0e8e172c17f884906ba2bec37e435386560b361bd82d105c60e14040425386f60acc040835304a600dc16682ff0ff21c8c3a3450780c2209a278c0050c0a13fc26bc4b509ab12c4268d285191e16942bd8cd10105131627f86c2898716942478082833317d40cc924483fb0e940fe44a18e021a3a24bc52f16b512262ff8ad48903203c25344738c72162446e84c888df0cac13ec2d104fa0b4a227cbf71636305c5e0444b896612c42a784f1010510de032818d09c630da214c0c10de109f612e827d04b510661648a36882b182430941e98bd6096c12c81e9056a0bba09dcb8d0275) (ReplayFast.packedGroup 6 0x3f021d6c3bb03d60c3622882d5053b0b3c131c29d05a1050625b808d09b601c41dd8fb30bee15bc0a0821b031607d47aa8ea9157a2d820fac56f0d02074c74b4141896e01c41dd856f02823d5c755884d1e81050603883bb096e3ecc2fb856f028215bc03881db00d6231445e92b7105a25d416d82a51d29023603883bb1f6617dc2b7860d00fa12c4013801b096e158c0468f791ef6076e38d8e9a811b01c400d8fb30bee15bc046818b9f7e3aac0b2c3f503ea1e4a046c56f0c1a07040388027003609347d985f7011a05067aa8ea9109a3cfa046c56f04361b845d486e10436074c6858d071d2e0bcc5b084eb09be1ff43fb87fb23264adc46182ed076a023435e40fd88c6171205cc5e114ed02de798884d1d3502ce1688263071e0ba2054c301079101e625d84e5090101c60e080b700f202e40548aa100ba12ec05985f1031601c427185d708ae179c2cb85231f2102ce02e84bb0ec21a140f585fd1ea2274c44a886b10e63a948cf80030cb202cc17f8f930812076c29140b981fa01e405b873d01723e8c3b08f551302201a05cc0fd017201e405b81411ab6355c7d282ff0e9a0b3c00c82d51d421a748e6889102ca14da0a0c3e70c1a12ec44287611eae0bfc3a682cf00320b5425640fd817201e405b8f851f163e042fb82ff1f121d3416784bb00320b543c98e9c817301e405b80b91f0a3e042fb87611f123d2437084bb09ca2db44358869117e473435f82eb075902e603c80b70e7a0f9c05c82e10ec23d3437083e7110a13b40a082a110963a844618019061a1afa05cc3e71f461d842708f550b4a197434388e50862107429d842d1f2d01e605b85e900f21cf405c805d1f6a3e247df83e70ec23d5427685090b4a4b743f9889d086212dc25884b30b46143c2ed82f70a4e101c1098229077203f45df44078396072430c82d504be19c416885cf0cd902e603c80b701723e2c7db85f11f5e0f9c2848d731ade111c0b288e10d123ca205cc0b70172101a284d20d256e10141e044078ec23d4a05cc0b90be23eac05b86e1080e13b41f3878125ba211c42584c71046230c30d83cb05d61dfa203c6e1016e35546a88407151a000c23888c70b3a1fcc1d682eb07961af426d84eb09be12c425b8461011b46e4416868f076615d438083f110064a74046440780ca238478d43ad8e9a0b3c00c82d50d3a3a72186c2eb0e9902e639e80b703d607047c285fd0ec218347a884ed061a3a9446c884f0d1202e2186c7611ea213b439e81c10bfa18340f5865905d61cac05c40fd80b6238407e42a184520eb203cc0b705fe0ccc169807905420c340818406895b3d3c3c98e96880f02dc39e82ff05a617a43d787570a620bd4310808105220cb2150c4ad01bb03741504079816e0bfc169831b0a4a007c03c84b3080e14ec7a8827f1e45101e05b85f1021f12cc39e8508816f166405b856f1eea17dc7bc810f1ee2101c7b645c5888210aa203c3e71ef217a479884c70ad20b6c41e8841050e467c41a825f163a1a4c7bd86df0f02136c25886d50e1e096423785c4827b0c04203410f9eda0f9c25d896b0ffe21144208f470f7a478434580171e620b6c68e89ef021e3dec26d813d0f8d1a2e7b683e709761ffc7a3860d03823a6c126840b045233145b583011ef516662b780b70b323e1434580c28d6f0c844be80808d1717dc7c4821b0fee47344d18f328b3302dc2b780c30fee208c8e687fd256e481410d873d07ce072c1d986190c361da43458d6b02ca16322b7cfb30be23eaa05bc0b705d6017416782d3068623da05bc0b71eed144e034863d151902de175821b1f0e11f43f680b688fb20c48cf85e907ce1e0430d84db0dbe1adc36d8fba877f01f40d684db0f523da20b2c845109e0f9c1df83c114362d4c1d9859908fa05942b785130ecd158601383bb00fa15847aa84db0f231cac793478f9f6617dc7dc47858bee17c47bd8f4707923db23bfc5e9042608a410780191d291dee2b48f2e8eef000c30888450fa60ecc5af8f608ed73ecc2f585e917e63d9a3b1c3f5241a4adc15287d3096e3d8421484b109fe3d721efc5eb001e0f7a059c06701651d7e17b86c28a0b003c41d43c987922a0c282473d8bee3eca321c4b30bee17cc16885b5062d114610d82f312750f4e02e869d0fda1e648cf82290f262a7c25b84bd155212c426d898b07a617dc7aa83bb1f110f4e7a883bb1f090ee675285f71d5107be27081ed888e21c467241d782560c9406241af89c2239a0d6c4ff00f9062e3b08f4e82df17ac2f481051f522fcc7b141058bea17c47b240b9816617c47b988e11e4102ce7ba88e11e4502a67ce85f11f3d029e0d681af02dd0236349868f06761cf202ec08d145e02a454d80b31526116c033800310ba2f742cf87a7020a1d8c0538a3900ba0a145fb922f140a4612053c0a9153602cc549808d145e019c00181050ec6190c053876a816702e40138a5300361dac0468a2f01522a6c03380b2817304143b180b914a6033414a82910fc6020205cc1050ec602e43df876a820b02340828a2e823b18f48c040a98152238452940a9811a28bc2f580a90ed626b43b18105886a018c001846111aa217425b84bd13fe12cc29d84250c7a11bc5029186815302a45498021017102ce0598a51043227440e5825f05aa096414282cf05d607ba05cc8d5011a))))) (q (q (q (ReplayFast.packedGroup 6 0xcc01a8f5d02de041425b8071059e0d5c36d808d89b60d6a038c08d04260c4401985eb0bd22fcc17d82eb006a3d7425b807102de0f9c089878f1306134c1ad83b30dd60d1c26d883d096a1b548c98777033a4644057805b050a3c5c0788c6b0101023617585eb0bd22fcc01980351eba05bc3c781f30ffa01de95b877a80e31e3c019816f1d3208941528763107a1ff458a847c806b00cc0b781ad09fe006c2588e99096e1e74797403380e215bc7d98035006617dc39c8f79043601dc17582fb03e62f7c3fe825f08e233dc12c808105262c3203bc5f70c1a1ce47bc821b05a60b3c229834305aa0dc404081cb0fda464c604828512f900ce038856f0c1a3ecc2fb803501521ce41db808d006601dc7a681ad09fe006c2588e97096e0592019c0710ade3ecc01a808d0bee02cc10d8033028e006c0d680ab016607043f6919301860bac0ea4033816e227c0a5821b07ea0a9430c85bd0fda47343cc9193006630242ce80a502c5051e04680b3043617dc30685e91d4213fc25881470fda464c06182eb092e2aca0a3c9a31d2902de448920511d902ce39c8f71035a13fc00d84b1096e02da046c08d09761ce405984a90a76051c0a582a5076a10c42168e9f0b2e17720a5c83d108a464c44888ec828f12ec39c80b3095214ec44b84db0bd23a6c1fa8229054a19dc41e92b71062111c30d841f0dbe3dbc918846f10bd02ce4358869232647348dc88ed054a3a6a046c7390bd2006c31187f30ffa22e422388ed14d212ec3848b3d10d212a438384751ef901de3588f4706021e1201acfb30bee15bc03885e9016600d410d80771f7e3de43b081e51eaa0bac272898116da332c4358615113101de2b78035043608a405980710bd201dc7558e9b0dc2009c3b081e51d2e0bac2728623118a1afa03bc01b00ee17a425d86230dc222e4462869305aa0b6c1678f3105d61d841e584e51e5901de2f48f7b1e820b6c512886911c229c47948689108900d6059856f00e217a401a801b0f1e01dc7a089a30c461fca03bc01b0bd2188c2f487f3113a23140e5861f0da500d60598fb30bee15bc0468fbf1d520fd40c58f7900ee1b9c37281a90226051c17582cf05aa072c1f683d30fda1e648c98831006600d46048619090e052c1e787d0828f0fd45098bdf12761ff43fb83370f362f0c16f8035028e20820d4cfb30bee3de47aa8b610eda1ff20c5c5f70ec23d544288f3e80ef232c30d82eb113e01dc167408d816602347d985f70ade183403881c10bd212ec0d48761004a09340c586e1198a076c685858b03ea32ec27b8ba1099e15942ea85830af6161c2c2841117222ebc5458bbb17160d641a083f107e61f8443388430a7e10fa0fac3dd127a2e9c6688ba08317062c7bd41a9816615bc0d48f571d5622cc7a041a9897615bc03885e9198a3a5c27284a703ea21ac0ed8831117e009c0f282eb0da502ce0468fa08157268c79b408d8ade01c47d9808d01663eec25984f909de0eec2f481a9042608a410d823b05d6079474d803d010602ac2a78286847713e427784db0bee08ec04180ab0a9e101c143423b89f213bc26d83bb0bee08ec2ab830d007a3aa41e483ca807b17a400d83fd07b6125401e430d8baa3dbc7a58e9f0e560ff478e8175180908ee2ea80fd0abd06a6038856f1f6602340598fbb0966136c2fb81a90aa2153c186823b080f0eec2038f4b0e56238478e4407875a3f0403583c98cbe231a1d6c65f077108ee2b78fb3011a02cc7dd84b3035215442a7830d09b617dc143823b03e63f047cb920507710c3603883bb0bd20bac0f2828705e63d647a5863d02810a1e7be85131edd06a67dd81a9050e3ddc03883bb05e63d4a143c1a900e202342b78fb31f76136c1dd85f704763d541868f7884770f2c45e88c7239a48144d181f31e6106a6038808d09f213bc041856f1f6602cc7dd84b30bd207940d484c308c6124c3c7806b117a473441685f70abe106416885cf180506a62f4807103ca0bac013808d09f213bc041856f1f663eec26d83bb0bee30141f0849f07921b84035889b0c35050629b858d239a02c690280b0816715bc3068fb30bee01c404683bb096e0df40a080b31f7e1dc45788585068e3d0416d81a91ef6086c4d187f50d9a47340d98f99083a14da0d4c5f71f7e0b6c2f481e505f206a41f08675050e084c12f86b30cd906a600d85e907b606a419e85d88353006c2f4823b048e2dc439a40b380e202347d9856f0352136c27c83bb06fa101c25b85f7038217a43b8858501660eb430586ad08120b3c17583cb0f5222f457e87090d0229a2204c5f7038206021d6c5f703820eb41758181059d0eb61e588bd15120eb2203c4b70bd2079403582eb117a1c2416d88e1075b0eec796872b1e2506a62b780710282006c04683bb09f23ecc2fb860d0bd23d541d68f7903ca06a460282eb09b617dc2f5800b00860f267aa88370f2106a62fb85e903ca0bac2b081a915e2123c22641a9878a0eec0d482130bb2329c01ec03d00b506a600d85e907b617dc0f282eb0ac23e5c17c83bb06fa13e41e481a90dd621540da91cd0392097c3368c1706421d2a1e4c2d105aa072c44883b91f82331c39243b98c7a16320d4c01b0bd20f6c0f282f907760df427c85f70dd606d40d48b7102362cc4040874b056e016a0d4c4570cda305c3a581a917ba) (ReplayFast.packedGroup 6 0x62e302844b10bd05be0088b72823709f41908325023604820b2c22b0101058e84c90950e524272074ca2301d22822080c83702022df41c88b5682ab18044f0414b8c0208b20a3c4ff01d104f6582857d0f150496263810f903e14da078c85d0d2102963008c8f014a0f7206fc6070d4213fc037c06f096102e61698343059d02de2a98376816711142208082815f019425e8460815b00c41d840a9898e0132052c3ff010501f6192808080d701b456c8b0e80970924530404380860e2201ec0a5017200f4023c29305321cdc040403d81be02e4019863f00d6029407882e51a1a00f4164825a807b02e406f80a500d603c402582e501020ad415b86a500360b4c18d804701521c8403e834709f212cc26d803d00b6020c29d83e10a9e02cc03480b68153011c00d80b905a60c6c052806b01be03c42f9828505aa17a405780a9250a115c056810f00ca3c5478b8f2908a23c82087c0330c721932056cf471ee21b6478c40a98bd2136c1e2810f021602b2023c5eb003602e4005804b077602bc02380a9055902be2f483dd09b600cc31c80ae821f00cc31c844710e201946728f1e820b019478c40f1838a0dcc189829a81bf006c28240b9803617ac54080a504b2097c16a80330c7214dc8e681cd1ecd02de01983bb00fa12cc26d853b03ba02ce7b78f4b1e3a3e641798394815b00cc31c85e9015a4a1426d80af83da3e82056c3e1006618e422b8fa10a6e07dc8dc88a71e6902a64898138814b0b4419082cf06d600cc31f80ad021e02a405280b30a8602bc16882cf04b20e4c0d9854f0bf6190c54784cb02aa016c041832f01bd02ce05680b3015202dc01984330c7201a411940b7859e0bac7cb85f30bf63e4405c8f5e8153043c168831b006611cc29d84b509b601d490682cf01e20f0c0d9836b00d602a47bf801b016d03c60198457246202a47ca40a585a20c84167836b010203c408783bb016600cc31c81050be6190c25b81250be600cc31c8447027a25c405283e7075d04f601986390af23eaa092cf831eba048e10d8140820b0b4419082cf06d602be04080af01e3003c1358240815f043c05682d106420c6c167836b05d601ac7bc80330c7202bc8c981f3042604141dd80811f12111c28483e1002e24bc79380f100b604940654105806618fc2f58f550246041479341238e560b7413f410f815a0b4418d80330c72043c091844710e2260466a4123806618e47d180a90e5211cc7c785350a7610b441982590862194a087c0b3015a0b3c17580330c721a142f985fb021e006c00b825904be048c176919303e63eac10d8f450cba3d72091c9f914ee3d82087c2cf05d602cc2fd85f30d0a00cc08781231f0227e47b0821b0d2a030a091c0330c72152c32582ed097a464c79780c31e71043e2fd868501660b3c17580330c72043c4fc8f61022b086c118410f8be602cc05682d106360b3c1b580330c7217ac2f4854b0c9614d422384b7097a236c438871519ca1c9c26d86ab07ba1fac180800b008624bc0c48f12816700cc31c806b01663dc42a5864b097a3cc2059c06b01663db400d82d1059e0dac05bc3bb035a0c12059c06b05a20c6c16780330c7202cc7bc85f30bf63dcc7ad80b71ee2190c25b8578820b00548d38189174a096205bc1ef0cba3dec1808f46816700cc05484731ede14ec2a581b31ee102b6056806b1eed02b605682ce815f00cc31c82ec815b0a1417580330c722ef2054c54d08e501ae2f480190e9a0be4035820d0e960c843a440a580660a0c1538f5e80d700643a682f900d60b4403bc29100e30c84040406b80321d3417c82c9006e096a019c0330ed500d601985eb0bd22fcc01a806b1eb501be013824e80d701ac25b803300de3da43b08f450f1e05bc4708f1700ca063433b8e9900321d34175812309b613b403e8f5c80d700cc0378f690ec23d143c7898302de04142f484b10966136c65d80711eba079403582eb118a1f0c47089a51e2d01c62d184db0dc20edc1f387810a1e212c17b8527118629641e5811505d62cdc5e782d280df00cc0b781050e7214942b58f5d00323a6408784b706ae0a94166883d09b61e3201ac0330bd617a45f98105006a3d140388f6916f601bc09e4071806617ac2f48bf3006a3d143c7807105d601dc2638f2e80ef00cc16782d507763d743c7816f12ea01dc45c40718bd617a45f98033006a3d141dd8f5d0f1e05bc05484db16ba00cc0b7878f0bd617a45f980351e8a0eec7ae80a909b61b840388f5f014a0c3c35e863d117a3dac416864905aa1a4a052c5eb0bd22fcc019816f006a3d141dd8f5d0f1e02a426d80711ebe139c6a380770dc21ff445c844703e6464434786930c7a088c10f836706761742038c78f006605bc37083bb1eba31b47b58f2f0ad220f442092b7117e20d422384a10d7900d601985eb0bd22fcc3c7898302de044c01a8f6905e601c425b81d31d3202ac7ae801b00fa0df405680a503663d7a056c01b00fa17543b840ab85e613b4054c8ab0f010296019878f130605bc00d807d077e0df427c863d036a3dac32481810e4501c6179811300661e3c0b784b10966136c2d1865b07961ea41098225118a3a6490687811eba13bc01e80ad01063dac2a7863d1ebd00d601985eb0bd22fcc3c7816f006a3d7403884b109b61e0442391b90ef501c62f585e917e6)) (q (ReplayFast.packedGroup 6 0x36a020c041093e13a2020c04109cd01763a790aa8083017401a84fd0986010425690830a02009402784b10a7612dc03384a68083019c1d2837f0a020094027851f096214ec32084b709a213dc08e8fbd0436010227bc0670282086c1aa8fb089a3019c31e84a686ff104c1bf44c389a20ee202ec4c3074a1a14300860d00b9133e11784ce89d7137c27444c38986139e1d884df8c7a462226acafd0c99130e26183b98cbe0ee487344c3806a130c20984fd09a20dfc28080250ebe04d2268c2f30cbe0ee436e87fd018646021bfcafd073e05041ab821b1e9e0dfc76844c3874a18041d8924300d901761d8863b00ba17ba256c63d21cd127e31e9024889b0e6c2268230814b174c2e584ef014900d624f8609050200d456384c300d212b485344c3893e009c3048069092a0ccc80c4475804e18242aa80df85f2077201ac46f093e1824140806f09b6009c2aa82eb08ea01a406f83a50bde1344261803489a3011403b8bf688eb18f423a40df893e1824013855505f2037c0eec38501b2020206fc41300d6127c01386090aaa0bac03784db0502037c0ee84d109aa42c43d490ae89ab0774034849f004e18242aa82eb00de136c06f849509aa40a47f6838d00e913563d4902089a701ac32644d1804e18242aa82eb00de136c14080df09a2125485587a92151134680e87a92035127e237849e899f12c455783d6894f18c429b845723721f741ec449f894e104c24f44c3886a1b5a257c28503b112b60138609066506b60d685ee895309d412c44a788f21932250c3a50a2d127e0338718892f1e7c2ce4495804e01bc2aa84db091f0bac39540db8bfe036a1efc0630fc903462f480d0864f0c9c39942b3856a1c7a14ac397056506d62e481b480ef0a5403b4043893e010a0f2c60903c90da6296836884a3168c128419187be0642116c5ff0459121e1d4800a806b18fc01a447d874a2de20f4c63d0d9d001e00381e88673181c19c42038c0e080a141c4ef050511e631e912284ab180412a41dd83ba444430480270aaa0bac03785b309b6428c395901083bb077430080690752490c3a7911883bb01a40ee86010752490c3a7901883bb1804013855505d601bc26d8413018e0ea439581dd180a115c6668ccf096612dc23a8bdd10aa46e4449847683bb01bc26d8601004e1554175872b00d2104c06383a907c20774921874f21590776034854d03ba11de92190a6836b15fc0da84b288eb42cc395902488db428c78085a720cd107e0c6841e87fb0ff41ec44699f2226b47774467a25a18947ca4461a2623bd43128f988507180427c8282884b018c2124383802a03ac45a8382884b000c42e8435084a2da42304453800629d20e5c3950395113636f8be688970fa40018611108a136c5ae851c888b222c5b0443f8e9e3c221cec4ff0d42131425885db073a2e0a21cc2191345107e27682f317f5107618d853b04fd106626d835c882f09b404044118a92109a204c0f50fbd015e00683350b8e015c2d580f708ed0dfe1d2897682ab01a40328a7e829710d425e837e81d30e9c0aa814b01d1101e200809e87ff420c0a38eda87f7228c3c143f3888e21c490684e10ca90fc61f483ea858f180430540ed81da09b416343ed8cf211e20d7c689035d0106020861f0d990f761f483eb0f490f6e03080651e410f4e276835c87a31a6c12c43cf80060e2a0bfc557079e48c461983d108d205fa1e7c4ef0fe10f2e032846087930bac40843a380361e1a074c3a318da155c35084f901d10e8603080ba872330241c887f6828f005c3c340e981d2161439181470e390d76179872a831f15040c7819e86230c3c18882d0825701dc095832c867701dc1d041858702061423382c5025e2402123c295048d0ce6011833a859710d42d041f78c7a07dc223845710e20d7419c4279859609e460f43bf886a16c2199c63b023108f617f833305a60c940408077047a0cb21ddc3e7151a1e0c20b848a876b0bfc08142c192020a5c1c082c111a2002a1d8c0670c9903be077883684ab08fc3194087810e0c8412a439b91320bb2141c08307f60a0a1cac8910b190e4e29882d28723473448c430180aa0c04298437d89fe0df21c4c3b3000621121bec4b5096208bc5cc84d10c8e2e0c2e6801b08210a9628182a486ef084c5b3437189c220a21acc63d06b10d8e2e3835d89b62fa21acc4e10c59095e50c825686af10d42d08b6907350d3e16a8438869312ec333428380420a0c1ee4139886a1182099c133193204e21a0c1390426195a19dc2ff0aa90cbe31382d0862713941798b19242a2d82188c04704b90c3e0ae83250d6d0c3626d85c685e3003c00042e1887a013216fc3e905c10b362fd82e705a21aa416c85b4855b00c445642a58ab612d214cc3a918dd0a4639787310b3508de11b801906c6198c104420b8416198c1ae428781f20202141c17507b50a06280802509aa013a127c70f173107f62fa81fc848317cc0fe423b8aa206f2119c081047a0c12114c501095d088e2d186a2843f18f42a385a082eb13bc0ba41a3834604d2106c62105e107d617b923883b719bc0ed866c83db0d2414041db8be2305a0eac46508d907162968527096101be25a860900dd069684d90930dc242620cec39d009d0346285819d0d4d025606780d1003a02540d241a980420f620cec34f0e59) (q (ReplayFast.packedGroup 6 0x7ac036804901062bc40da8c9b00d6280417980c71de208c41129152818f0264000846f0096022427c84ef074a00d40f5806d0092020c57881b5193601ac26d8a0100d2000401083a5006a2dd404c82f3084a0b1c2d380c681cf1094069cf4f1e5a3d540ba84c70c3e0f32063cf390f523cfa04cc00100420e9401a8b750096280404484ef09f2030404c807b8c0217d403d409988de06740368049010606d42238af119364adc04c90f91dba039c48a40c189f200041d28a0100422dd4304829703ca06140b480d2813310947bb407b850617545f9803d820201b41e286f9091100d600083a508de012c04484db00f61804921806b006a026401e90cb073e3bc201ec46f00d6189406090cf007a41fa060c029018216343d1803d018e42548178061156d00f622384030c020a043b2803c818342748af8f9b20be0bcc030826113ba16b408386f6813311bc1d286012486012c03584e8806b012c044807b00020a0c23783a50c02490c2ea84f9013200d404390fc806b01ac0008625006a3dbc85b903f21f601840bb858d0f46276a04cc04b08de0e94300924300d602640438069000200841999118813301a430080010042189419a803508ae026420790ba813301a404c8f7d2096447c8d587a31119021e30080010042121c14b81e5070205a406582f90466021c162408980020084243846f096a12c42bd822f0abe0f641248c1904a101ee02584db011201ec06090cb08de0ee2060c04b08de03041008afd073e3b3a100c2f31de2454c100905a818301a438b80c115fa0e7c76940c180d20bcc222821b08d901ee025846f011201ec0d184e9219501ee000804b076e030484b846722a6086c03d40c180d21c5c000862508de42cc0348445043604742128fb08113012c237812f011242dc1d690c08113012c09790fd009611bc097819d0a29012e0008021090e11ac2159231018209f42a9804b106e034c044849b04aa2df2097c00100420e9430481e5025e0b020bacf4f0f523d52077c001004213bc27c817501de020a163cea90f523a8a01ac403066a171c30080010042155411f86c7098200d2092c2db02490a062c6920505e62d841bb839a84ab0004010846b160a1e2c09e855308aa03cc41b422980222b5a0d1c4ad21950306000802108d603020cec47921f905fe88c8639224503461638000818310ac3c58bc10882154c05b810109de0c62037c0010c160004010846b0f1604f4215817f0aa620dc24d80b709de132c1ec84010a6604045e080d0809f16ec12a4041886a0a9a01ac0c100b50006000803509fa01bc0d18501004a0674027813509620b342a78040834700d403780c304523f4413e81b30636160429d81a30a0e3c92114c06f018600d413e81b30636160429d81a304fe062e7a9850720610006237803500de181427f84f10d4212c4000854f03160df20fdcfd70a0e3caa0d1c27307a21d720cec035004a1404037860115c61bb431a81fb016e068c678822882c3018432641178eca3caa04fc3d90aa6101a01ac035013e4012074c06b0375027e03781fd006a0e74358846f01d2027c0378afd009e0b340ce409f81d200d4037858d0a6e4814416809f05d60b3c57d82d5033a42648498b1d205d027e04f806f006a454c84b8a13033a0bc477840e9806a027c17980e900de11bc04f806b05b20b9c20c824e81d30e942c68447240a454c5098ef10ede006c6278f94818f0e9476789771e95027e01a90fd08ea01be063806f01d2027c81140c781d23fa403780e9074a0a041bf827d0366031c18d83250a763f840b090110c02045c4f0901908e640821bfc0e906bb11bc812416183d61ac40b08450850303a40618ff281d30a04074806f066243940a99082866309f420e81b285030a040748331018e420a198c06506ba063426d84710b1e12d43fe87d90a76273c42d8172850303a485e80e90c1216cc24a908281d301bc1d283310c0203a4140811704fa06cc4f0831b0a7618041d2827f06fe11dc23990ae86ff42b485a85b720650cc6061806f04fa06cc063831b0a760c1413f837e860b09fc847416185aa0c1416740cd96420cc43a240c780de00940b08b72818709f403b80cc80df00d486580c30a0201bc01a80c7200a43f48a9821b09fa47f403283c8818700d4865803501860e76802839d0c0a458a1cec689108a11bc26784ff22c5030e01a9005073a00d41eb860108de030c8448afd0246424a061c06508e21ff406190fc87af00d41d2846f212e0194238864d0ffa01ac87e924301870bcc0619152873b00d4802806f004e18242aa82eb09b600d4395909684c718240028263021505860d985530a9e00140b0437f8e06428a0b0c50103460bdc05b81610026118c1fe409f8c0a13fc350852f0962154c21583d71706027a131c0cd08ae12ba0ecc72b11820762024c5d50dd60122127c4b5049e12c20d3cbff0b7212d208bc3a50c02490a01ac46f00d200d424f864c80db2bec1738262806b11bc01a404185ee136201ac041082600d425084a6806b010401a81eb00da000457d82e7001e0b441b58305009e069c28f406d80820ec431e806d20ee461c08b83df1f790676280802509621b0c375852d033a0f62018c03107650df65c184c4808311bc20980410c0a0df402086a10c0a104c1bf839c894f18141be437f89fe) (ReplayFast.packedGroup 6 0xd2180d143225a2cac1d842f980ca462438b916285c3139410e859f000611c42408831117e1fcc2c682e10c7a1c348a986bb22c10b862b3916523023a2c78691870a7e16f437084b907ee268216ec0270c1204ee17e813a859b18e485942c78656229484842c5908a213c214424785063eca108c49f2009083e00c820f048e0842016c4e300590b0e81286392031076e22d81da85831bbc35386c5061505261f48447241a1e6c3f783c1212e136c0a442bd8be20fb433542a38d120e2a146c3e90a1a228c1de423f88b62f720fbc63920321a5c575415980c23c7a09dc211026605642e5852b027504b603381f6809f000402785c70b7608fc32c84030ea604b402d8cbf028e0a3214bc44f0bee0402141c6391f790a0631c8f0c80af019402b427b80ce44b2134c001218d098e1c687f284ab10d4286425180c209361f483fb0a19075e46d84c8833f01248a64189813e4312062d12f0a8e451200fc297003e067c062825918d60c940c482bd0101067e14b81d7033d092603486cc80a703ac006805284670f9c1f48eee81f703ec259422f8d121482112c02704c62dca101c4bd0eb1080601386090d660b0c24e41f5804211ac3c582510299042623781f50402068c86581091fd1080681c8fe9013e06cc13e853b0636141c13f80651ece112c1ff41f5a07207d40d190cb013e0ea42128f67135a060c76d41f5813e0ea40d9827d0a760c6c2838f67135a0c440fa8eda8213042421341f59192060a0f3c44306f5076e033842105ba18c204fc46f013e432c86890e70346151c0ed90e503ce4374332842721063fa4187805483cf434404f90cb21ce2e745a841dba1a2027c865835921cd027e86883b7074e104c23790e703b6439413e831b0a96079c04f80a311c6437423990e283cf214c19c8fe904fe420a0edc1db08ae43442708b9d1009076e41790d083a7111c25d856d0e75074625d82e0837f09ec2248bf70d36311a0d6c38f072e0a6c63541a588e609a40cb418587ce06020c1c3e903030bb48cf83c116be00c20bac6030b6505a60e284cb02a213cc379853882c70064292414980460c0c1a08202815717fc180812900aa1bbc0c0409fa18e432c055809e82030404022412f8a9601841b8411980c2163a069cbc117ee112413d81da815742f423788c921b202ac2fb844f01a63d9a055c46f21b2438c05590e721a20f9c2ca40ab88de23240d9854f0a7609f487180ab054a0c6c84190390a0e131c13f8f670f3a3fa42248bcb1db502ae87181b30a7609f418d90e5207202ac28384c71ece074c1ff41078a360132080cbc108922fdc2e1827b0b9e076a077c54b029100ae223887109c6193c01540ed86361e22052c447241a4adc0f3409fa196436405290c7013e00a432e844707fe1d947b3409f813e3b6a073c4bd0061029686590c721a2029485e40d380c228a2068c06102ee09f40d98591063614ec58340a5814a0e9c86c83e701a61e1c0688f6681a743641f3800b049a102c76d822501a6420c5f182ec81a73b6c089903903ea2eaa068c0610111031e394858911ba09f42df81b2814b029486c8fe901830f9c0328088814b00540528ed901330fa404c40a5802a027c1518098813f0fbc04cc3eb088d02262ce861123721012043c63d1e1901be4ef866680db0124546406380c62a3201ac04f0069017625e8572809f171c32c86cb009d015e25d84528097035483b40498c7a45ea01ac0010b8e100c19a87530cb208fc363812d00ae0cf2000c001004200d428084b1009611ac582804906d20f62025c0350a020222024c0350a020004010846b0f16027c582403d886621fa01ac00100420e9401a8605035900d60008021074a012430080a509ae13e414185d52486012c01a8b75018217d401e40358096000423783a50092180492180d100d6008426b82830baa13e401a808700ba3bd4880839f2199017602480010042180426b82830baa13e4025808701a20e94921803508de01ac034806d00ba01a4000802109ae136c2ce874f087e16c43cb90e120e2086463b83ab037d01b608c911c809700041d280490c02490c0688035076e00a4571804b219a4174230915d00c205dc4f285908097012406880010c4a0e943009243006a11bc0358069084a1d3c7db4049813201bc025846f009200d4275806c813301bc0258089009200d40008021074a031c5ba80c10131031e044846f025e42fc0ce9049222a1cfc892406f80020084243804b009200d4312800f00de43348b3905d11023e62037c46f09d501b677a91572136459c0e8905c80930004010806f00920224243806d025e004c12680ef0baa13340da83170f5e189c33e804701d901b603d806c813344548808ee50da23dea03dc2e705a22bec1b581dc809301bc01a8001074a0edc014862505e2022409784f9009201ec23090cd0742455a03dc06908de137c23884250fe61ff47d788ed1ed101262379101217e41247bd819d225201a421a854d03d20d5442a84b70f3e12cc8d591a90abe447412f8743163e1d5201ac00100420e9401a8b75013207ac0258a01011213bc27c807b074a0004010803501b22dd404c81eb0306012c04484f909de136c237806d0dea012404181b515e2326c03580c701ce034c0b1902f034a05dc57040c7800211bc025808909f213bc1d280350132)))) (q (q (ReplayFast.packedGroup 6 0xa9c83b411780d2131c0ac80890272045a0acc63d1569055e03c9058829301e4835413b80c2046430887bb09b604460bb84b1096a12dc29d8111069e141a074c01103d603a413e827304b21cdc1928137052a0a6a096cfd71f9a0f1c7e440c38186304a07dcd0101f504ae000831e81b7036c25a411787d23ab2085c8572285041e16690a682073e9c31c8f9e81ff18ec31c914e81e33a8404c8f8080e30c9403840e9845209cc3f185f503c22bd412c82cf02b6336a066c435043d02fe066816f178202fc65540dd9e3a01e480040cd978232ac65985c2819301940ac40c580c22ad2029c00103e9005600a8052818717540da409fa172024e00f8018812300341c140798ee60b1203bc1b304fa14ec40c40239fd2008c868846f21ce40e4036c4bd045d0146083864a808b005c5b940279146122a011c001006900660138019004609a486840278046042200cc0230032128c04f8525004e431a00cc4a300463fa40118109218e008c86880450c120064011805121961c2c02cc46f03450146011822503b2420a022c0230212431c01386090276008c76d908321ca43442728353207100d608490c68047008c30382ff006a0b4c23785310ad601b403b832d041a084c02286df09b60b540c3824902c600047fa823d00a1008e022805900463f8202cc03500b2011403c846f04220ea42c6864d0cbe055464f81831d6501e60008ff508de0eb47fe405980b2017e13e822b06421b040404059808a00d403c80570586111c90680590532017c0c2901480bf055c451805e80b301e402282c30a6a236c01a81b304fa14ec18d805920524074264902680b300d40d9853b008a0b0c223920d02ae115c215843100be180c0c3805920320694810405980b2045a02fc4ed00bd01e60b6803480bf1694808405780023fea027c5cd08a9011601a84fd00ae011402f846f00f2032426d8175009e1fb4448919f058a21f48a94079a12e2bf40ed405f806a015c0b68001004606cc13e90b30a760c6c34c84470c72429c34b818a80af011401a805f00ae0bfc169831b0ad60b540b1806504fe1a24366853b108a084c259832d096e0a1428e86e31de101b617f82d301ba12d202fc05700be0114237868910ba462411f916280bf011401a800109da017c209845b10fa024c425921300da03342768113000213f40c68945168a2cfc17586b50c8a0b3c5a184b30d3e26ba036c001012613b408983a9249a069c184818d128a2d1459f86b516862e6c63789ae80bf011401a805709da0194344872b08960b141758ef10cb2454a02bc3310069013e17e818f00ee0b4a022c46f009e00d400080452122450c17e863d05410116237804f006a00048a1863d00ce000432f822101e20c6c212913d008a3e1a027c04f006a0004048404f806a0004198912c806b00d4805804f00ce11bc01a806c809f00d4061914c806b00d402b804f00be11bc03c81cf018a0ce47f040c580ba3f5203cc3592049017e027866500ad013e02b8035018611bc804804f1fb60ce4803821103dd013e02b80350186013c80381631d6621ec7e4404f806a030c237804e80af00d4104404f8422080c7e44035806a015c43a80c3009e0ce41da8afd0821013e01a8057009e11bc26f841080af00d406180570672058c1da805f1d9e2bf40a4405f818600d402b83b505fe0b4c18d843722c9015e02b804f806a030c23784e103be10848b24035806a013c06181632282058c00c83a50c1211bc64f916300ce04b426f83bf1f85013e01a804f00be450419c909080bf009c2928609027642c2027c0350186013c02f914105fe0b4c18d82ab04fd017e1da914080af030c8b1404f818611bc013852505f100d601a86090186019402782c721222cb417e82a0809f079410e8103168d00d6062804f006a196417e81e52121013e06280190186015c02785af2121013e00c80c3074a0804237805f009e1d5403c8afd0e15013e02f80c308de006403580e905fa013c07f40e980ce0ccc853407985fa1d8407f820f00ee09e202fc0c3003216bc84b405789ca015c2378b2d0c9a179c03381f680af0e94237805700ce04b403c84d30eaa461a02bc3a5193e11bc272801900be01ac3aa81df00ae45a202fc64d0bce017c25e8f34818b0314061846f060211bc06182dd00ca1352062c4e502160314304812a818b03a408580c3037603140f281b6818b09ec03c80c504390796272848e8377139424781e481d3042c07480c303762cb41d2875500ca0b82074c10b018603a20fbc4bd209904ae0ef91428217139424781028187042c80580c30216008c84f40c38216030c0fb812b22f107de27680650d121cac146892305d63be432c916e8187042c0619134839f40a419c8fe2821711bc085830f0256408c2709025076e07bc2a581f7039e3f840ba8302861f04ac237810b0d120194187887306e2295c83a430f8a9606bc8c44303a0220f547e8410b8256042c104c0c31ff5042e23780c302160246848802385fa008c115827d059e01dc12c80910411076617e841501fe08ac19d410b821608948a3822f097a4152085c4e500ca20a4240854b097a415c304802703b2115c085412b85fe08ac09582d285430b4c03b8395031d04ce1fc813302c23c7a099c06507f21932028d00105423aca027c133082a01442524035809e) (q (ReplayFast.packedGroup 6 0x11f48c3404b88de005c31e807f22860004025819e80ff11bc04980430422005c033819d004601fc05d813480ff11bc02180170422206c23780170c7a41dc23780430422005c033863d010e02ac210859d09be13843dc8049075204443208fbc802f416c2378093033a010c1088023002e2bf4237806b00ca05640cf800100e602ec0a440179ca6395c021802320b611bc049819d0422021c089801700ca05642ce859f0b22067c3cf87b9233e493c1d48001054a313c039814522c63e5410b813b02ee044426d819b08ba116426e810d096e0eac259807f0a76321a086c17700ca16743dc83cb021a10ec0be415988de01b48b2414987a6454c116916280e72cac8994043812611bc0a480431e1a0a0476d8ee31e0a03c475380531dd601cc77c815784fa06cc18d853b0a0e3b22039c06108e204bc4798f0b01463c02021c14902ae01cc021413d8a0e4142039c1b30a7609f418d850708de41dc31c831120d9010e0ab814908f60e9c4d6809308de010c01a813d1b8e411483b906320a218e4039906d20ce028c0979074827b0564237831107f1010e09e846b0f161eb42ae81a90b52010c5054159829212f45a6877302af052423783a7135a058a0a4c46f062201aa09cc25902ba096a09ac11d22a5021e23780871de104ce1308f30825b0c8c1944127802e13cc09a407387ce086c49183eb1122481444e8919039230240f986170c320c1c0398337053e0d7c23f867282430b6c37f89a30e0e164a08bc033021100ee1d286010ea9009e0138782807303dc07a803b0072020c33f8570821f10b4658842a820b1d442164103872e0aec3ef40918ba62f2c075800d02a210c43ef825f012103fe21181a881e32fdc06984490b862f042bf8c47037e03ac1bc40ef8202303c0df874301a503a6030810481c7473406040d7a0c645dc21c8ef8807f2ddc06b803e818708641f485e3076612dc25884db040e23641758847164a0b3a058c21b058a224405840c18436177c08a40bf806600d203cc8170c3e2042022c6392311003e007804480e3184c05f403388de00cc2fd8079030e0364038827502420992038c07105ce2bec16880a10d920d940f68a1080f300cc060807180f20b9c03882d0818300cc17385fb045206e416c8afb05a20bac1928321014204a4040826b04ca084c15981551021028617382d10bf61aa40f6872d0ba60c52019c1eb006609d42fc825904b60c94028807503c6023615a829a80eb17e40508c1e80a3036413a813704b100ce03a80c101ba0234061813300a203c43b980030066019431c8f2a818717d42f585e91402182c07180c3048e042c030824d194a03a2061c537088e46e44388a7901850306060826701b2045a060c07501ba0234060813300a203bc078c873108a2d341c58a79132a18e483c40ef8ee6091a028c92f0a220142060c08d01ba01d402980e300a60304123810b00c2000c12680e9969a0a044ca40c18a6e111c8dc887114f2030c5a587650181038e1fc84470eca03c2046c0dd00ea01ac07184470c9a05844c0841b0119038e074858d02c2038a074c0ff020641848a583df22e9038e32f8f8e81bb004413980d90f5e096414a8080817f004405f8cab01c62f045b78b228187030c829904f1d860fd43e940c3888e15641f88ec681833cfc7998e9505be3d02046cf8f1f363e5c0778f3481131ca431c810e80f309ac121826480eb11bc03a808d0002022482982e705a20364192811b00f1022604480d1000244b40448061000210d4001859110ba1e840f491e9228a097c57d826502be0962044c0e90111028615c82ee811b03a400090510002131c04480d100c204e48998b2b0c9902260008f8680eb11bc03a80e907520234044800f234e0bc40508fd3018241a2050c0a1027603443b983e7049e213c8aa8813202502867d680c11e4d0236093808980ea0234061907301420222061c0e91e7902360748075011a09f408d80d101b20c9403c8fb8811b01d404680c302761d941f487fd01123bca061c0e91f29023603a80e900d23294238884f10ba1ff4044824f1f72136c21a88d903d23c3a044cafb05ce0bac16880d903e60c94109807984ca09ac040407588de01d4093800f01d20234044827d0366050c18d853b018601e4835847320c9030e7a184731e7502260748075001e0ea48d38127011202340ab8f34811b01d409383a9001e469c074808d04fa06cc068814323ca0c6c29d80c307ce0b141f5868911be3cac03b8f2281873c8413f8f4e811b131c07483a900ea003c8d38685024e0224127815501ba02343be870500f210c48a880c3193502263428413049e136c0a48089025a10d422d82a7177241aa0a4c069098e056409c835b1f61049e2fa824504ce0b8c08bc7af010101d623780e900ea3cf4030844b1d9101d60748075022e049c09d80d10465049e26380e900ea045c342808d0366153c06c81271d4e22b4432883d08ae467c21588d909b612c43758ca108aa19f4952408d849e02347c8411788de104c3428117049e136c0448435054e0522044cf39078e3d0a03ac0e908de056c044868508de17d4764907720b609f40d983f101b20c94093807520da09d43308668811303a4044813b01a20fa4778408988de02240328f251d4e0ab40b1c311048d022604483e91d4d056e08b8f3d086a) (ReplayFast.packedGroup 6 0x92044c013006604540114025802600cc0118535022a009446d8077201d021e00980330046005c08a83da80ff005c03cc013059e00cc011800103d601e4810806b0a6e47340608ff9201e01d414b83da80f3004c16782d505a600cc01183250c4e01e403e83470396004c01980230002084c10d8ff903020f6c1f080f500b501f6009803300460ea4320814104360f6a03cc0130066008c3e581ca80eb01a4019802301624002012c03500023ff401a8025202d01ce00982ca807306cc2a9854f045a0ea4627800d007201c6013816b012d01ae16a804506b9017e00981fe808b3fcc0098089096e12cc29d847306360b4c17585370b1a48148e680330046073412f8256807701a400b4035802613a40b69004805f149417f856b065a06e4169825304160bd2012c0130309005e326801388de004c012805f08f1004e0178093008a004c0788016805f004c0228071005e005e00b8025208a3ddc030824d21e600040594013808a00d40098025005e067201ac013004a024c0ce40138026024c06c8013802600948448017207e04fc022862f1ede192408c817705aa022a012c02501a200d2012c06b007611bc012905e80d700ec0128b0a8077029c01a804503d603bc01d8aeb00e901661b6808c807700d40098045002e00a40108c0f08d61e2c0358b81179e097412d828504be021a01ac033002e00a4011805908de014c05f4025806600940118035000243444438059004b11bc012803b002e1e9443892b700ea00cc0f58045005203c403f805300db29e4064403b80e601b431e803b004a11bc0cf8665228501ce237801315f901b6237801315fa01b401d8017027e1e9403a87c310e211bc03984e302ce047a01dc03b01aa01b6012846f033d00ee012846f033e005c10c846f002600ec03c806d06262bf203cc4bf024101b68b1804508fa458201dc017043211bc0098045213a0c4c09f916b116211f48b44025802e086401280790f4a1e6c034800108de004c039848315f9009600080a6802700ec009802508de0672012c09301b2004c3b0807d0176009400b905b22ca01b403983e90c220e2426d84b7097a12c40cf406d80021d040cf806d042102ee01d80130c7a11bc0ce90770ec201f40348fbd086a02ec8a180010eb6067a06cc04504ea0e14096825a807711bc01d80330c7a0344873403b802600cc865846f002e0864022905b22ca03b409a80d9239a0a244d18b2b0076458206cc0450fee167406c81f081db005c02283f517861fdc2ce820501b31704012405980660162068c06900e902ee12a801680fb2564049402580d22a12009c0450026050c012807e80a309744be807c804b004c0128b7280270114237805f01e2005c01480510002014c0098033208a03a4059c7752211014602280b300a201fa05acf770a0e411203fc04500be03c403f40b3808a017c07880b3014f00cc05340b3802e43cc074824c80ff01fc053c03500ea011402f80f1014e01847c340a7802e0f74084407f80fe005a043c9fd002d017e02f804480ff43cc1288f7680eb071c00b406b81fa0116237804500cf024c1c280d902c901160bf806b002e011403387a508de00a423880650586014c085406b802e01141ee8067806611bc464404983320062022c46f00d5010e10d9148805f0e1413a825904b604c41c385f904ea126464d4017802e11bc13e811b064a019c0ee817f095209d42fc81e304ca01d200bc033002d00b60d9802f016e009e08d81c505ee016a00bc045005a005c021846f004e0b0c4308331004e00b431c804510c2000489e8f05008611bc1618017020e051c03f906c804f0114049801701e2009c77c81571d4d009e0218093002e03c403380450046009c02480011f0e000413e81b3063614ec09e404995d644d4024804b817645ba024cfa1074e18043aa91771102418a013c0430046005c04981ad00ce01140788aeb005a0124490916f1f4218e423780a320c60d440bb802707ca09f418d83250a0e1d1c040870d0a7a15144be867b056e271c22f8ade8093010c00b8093008a03c4024804b00ff010c011806715d6005c01383e507c61644927827d0366051418d853b042e0854283817102e6029c6b3817902f6064c0ca842e80970edc0218023002e024c0d68067008a03c4024892120ce08b483a83d3206209f40d9854309fa0c940254049a0163c9413e81b3063614ec2838fd0808b005c021809308de011416180f115d61dd47e84045802e01943ba806500ce00b400b80430046024c05d8ec900ca152c41484db0c720e9c836906701e2171c79e9051025e0a8c5c9402d802e010c237902500ca00b48a18001009100b62378043204a019400b802300fe460c01683f9066241dc24b846f1e1a0b340a38ab7050500b6237807f2306010c812806500ce005c011802d035e02ec16680450156460203fc46f008640940328093002e03c4024846f1f7a09f40d980ed20ed019e049801708de05fc89180f11eee41140339109097a02d430e406788de05fc07880d11eed012e0258127050e02da025c151010202cc13782bd085501268bd877520ed005e237804b15fa010c108801700ce18f4049819d004601fc8a1845b083e137c237806b0776199408e822d009101fe237804b15fa010c108801700ce18f40358001033e152410e834909be))) (q (ReplayFast.packedGroup 6 0x400e80df1fe6079c0d9827d0a7602dc18d85b5064a008489084cb096214a435580c10c4d00ae007800100ce00d43b28f6d01763a6a010c473006a43c41f88ee0803b019c07883110091003e00780672211003e0338035001e00f434c8ff2801f11bc8918039237200d44388a790116237413e8321064a0c6c00790bd094600bc25b84bb2242152c0438727003a40f4015902c803b020403d846f074e1a247f991b1003a0a4c188813920862e9413680cf00b2119435786ab025203142f985d30df5003e010800f207a12f406e8f6d08de448c2a5861d185a0c6c374806a801f11bc891800f0bea2d2c01a92b710e229e40539048801f01bc04c802b1dbe003c846406f87ce01f404c8035075e12ec89082f11d8100860e0802080d73db421e90f080b30b54099805e807b11ac3c58b050a7610c4035808b07c2478407f4021874a016485e8a01004243f42378052804300841d28b7500de3cc425e875b086200f464d86e90e4e0c6c3bc846f1ef901be0a5904480b3008c02c827504e209cc0fe80a521fa01bc1d282e7170a192405040a581d20e9423780a5091a0f3c050912080b3008c075805921fa152403980d51e61016612c825b00b2099407483cf224103ae06e802281cf431401990ee809f11ac027878a81533b140548efa81c7329c54740c9812e4082059c4e30a9602ca062c4550209013e215814d0afa013a052c03301c6029406490ef006617ec89085f921e2031406e8f6c8193032405280330bf60f9c01a81a1075d032605280330bf644842fa80c92209029601985fb224217e42fa80e7014a03ac88740a581ce17e407180330bf6448405290f101d7022446d8076814b0f9c01a80a5241a10341d740e782da038c01985fb224217d487a9117006a4adc2b4904a81c7037401985e90c160122070c06900c23dfa06fc065002d036e04080c184da04e2009c01301810366009857681a3004c09140cb80261a0a064c01303a5031e009812480c7004c03140a9802602a2062c01303a1026600980988187004c0ed40a58026029205fc013030102ee00981828173004c22640b3802612aa058c01306ad02b60098140814f004c0f7409f80260b5a026c0130099025e009892e8123004c113408580260212046c0130c95022e00985888113004c29a408780261c52004c0090c81020e006825904b62bd414a8321152a0a6a015c013005501fe00983f280fb004c073407b8026163203cc061002d01d600489ac80b7003400580098bd62564004404780262ad2004c00900b60bac023825d18d609641b5841680b70b4c05c800d00b5015612c8047850a00fe0098bbc806f004c546401584da1f7a004c009004601d47f9801300ca2a32004c01500120e5c13680eb001a1f7a004c009059e0dac00689e901020d14475400981d600241a182ef06de020200ac3a900ea003416982d1008e027c03c8ff301d6015400a808106960d344754015875201d403c8ff305a603ac02a83a721ee01a41688009002a17941598037007d00561cb80eb05a6002400682950122040c00a80ca80f30ea403a83a721ee0e94877801308b601a416882d5075201d41d3800d0d12109c37b885d0a760abc12f929b064e10c41454055801201ea023c03b008d00565b18014808f0e9c16882d300ea0e94023805500f1011e03a83a7074a43b417580090c1e138c3958ff301d6011c03dc37306ea032a023c0470bc901e6009903f22021a0c87640758bd617b4568809280d7004c056405780260bb2024c0e9002d01168e68039802614da01ac013088d00be0098628805b004c1cf40258026031200cc03500020ea4012802d0bfe054c00c8ff30066008c01790210be61bbc3aa8b4b07260b0406d82fb096e1334265834709f6020c01c80490e223fd478e80c31d6601e407c832e807300bc810802d004a0ea42ff8755203100be012802d005e08b480c402f804a00b401c8019803208e40174039802600943068ff300d600cc16882cf00460c6c17580390e52011429b853505da08c445088db232608540e187132322065c3288367090a0a3c07040398066008c0168001004a00d47fe8049201206cc1ee853b1d7e00e403a404980d21d3a016c035204a00b4012804900f601f402b90210a9a11cc18d806b05a101f6009802d004a012403d8ff30066008c176919307520d5c81190191e4a2fdc3208285139e3f82016d00500fa01fc016901880ff004c802835d00ae031c810407da00a004c1ae805720420094024807b04fa06cc0788535063614ec0eb9018805b009402b80490be20ea42f7827d036600b42e7867908820aa203dc31d003101e6006832100b70c9403c40578092016c13e81ad064a015c0068079810209b42044075806a07ea02bc01302c23c92024c04900ae3fca024c0490049015e009803300460e7c75d4031802600cc011839f0a6e038c75b4025804a3fcc00c805b2042015c03a82cf05a608dc27a8013030600c42638eae80eb00947f980df0031016e03d8018804b004c0008033004600940918ff8804b004c019802303020f842c680c301623adc012807500050096009803300460504109853511b6163401a9017004a09f40d9831b0a761c54393800300f201f41ed82c9062e132c1a380b701ee016a012c001204201fc175801701123fe404380750202) (q (ReplayFast.packedGroup 6 0x400640098006003c1db800900ea002c00e801f00020044003803308de00647c780610156010c0a2401f88de007c01d80791f35007e1d6801500f23cd200ec00f0006002403a801d08de007c06c83ad0cca3d6200fc46f00f23d2c0598f9a803b00040078003001201d4006800f000600240088075003300042a680731f410046000846f22f50026237800900022c5c01b400980f600d4344847100760554804800901663f6a007c0011df2000c01a887108de003c52b854b0a923bda002c01100020014003846f003200cc0728033011a005c25e8069206d0016003846f000a004c014803300a60044011401980220004003803321a10016003802d0009004e000801d0032000400381eb003a039c009803500223ba403a86dd1fed0076001800f01aa44b2009c01300f23ccc03c846f1f1a00d443880392372017453c8f7e8027004c0008019800644aa009c0011f0200042378041226d002e003800b0006000400980330312018c0008ef900ea3e82009c0011dda000403a800d80f23e3a005c0030016003406a800e801b00342378001006a21c41558a5720990036065800e8017000c0058075007601e47cc400b80063bd42378f1100ba3b2a000c0350de2000c0004005822e001a000c001000e00cc084800b000a131c0038001006a02b405f8021018e16dc026821507c60cfc2ba87650469002e00f8005800e0014005802d1de5002e00280350d321d9400c80751f2d0016003807b1122004c0168035000a00ac1d4876508d1001600385f3012e006403d800506421dcc016846f06220c2c006800b0d5e12dc02684311de22f2c7ca400d800e025c00c8005064204dc16a85e100bd001616882d505ca04dc55c805e80030004001800501c2005a002c0010006001c01990c3000a00b47734005805e001a001c0030622001406f8018800b001c0f58003001e03c401c8035002e46e4438806c8007001c0198005001a008c00e8005001a0004007802507462bac0018873108a29e48bb91731f420b6c37e4025800a00040068007004a402c06b806504c50096002800d001e11bc3ba80650a310076002800d001e001400e800703d609041588001004a019401e900a804b0514003401d800a0904000800f07462bac01e804b000d0036000846f00a601d40274005800a003c00e913504fa0c6c0d9853b001a00d40d58f86803b11bc8a180158a9612f4046400d808e001406f8ffa800b00740078007006604241db846f03d600c402881ad04fa0c940028025021e10c4008800d082e020a006c00d1d7a02bc77e400d80fe025c75a4005802a0edc00e80510092001c0f581ad006211bc18580050366154c0068070800b06cc2a9854f000e07ac0d680fb09fa09f419283b7009200cc0848005082e096404d8285088605ac14e84cb05aa12c40d8839104464b5478040058366154c07d827d064a0014040816b04da026a00ac3b7003a0144024800703d606b401883a700aa046c0d9827d09fa01142a98325004e00fc002816b016e1be42158491092618da002c4f30496001400a8080807f001c0f581ad007e0a72013c1b30aa6051c013812a80ab003c003803302120edc23781eb004a043c01c8057086247348c9862b00aa020c12f87b70191015604591e1007246e453c80a880a3011c00e4045806607ac2fe814e8063007401880448093001c0f583d1011e32d4215404784fa0c8419280da808b001c13e8321006602f413e8321064a001c175808104da015201fc00700660ba2018c27d06420c9400e8007074e07ac471808104da04e40418007008e019401840258baa110c082401d804a06cc29d827d000e0c6c00780330212141c1ee81b30a9e09f41908543064a00d47538699003a3c9404085db01e6011201ec039011646e48f08a78804b001c04591e1007246e4007804700c229e47d0401d8366153c003803308aa02dc21580e3004d003e01d905b001e419c0038033207211bc00e802520ee41d401c808b00ae47348f091930c563b245948ce5061a4142012c3a7003a003c23786b104fa0c6c83390771726028c2a5906d0e5212ec048401da0c6009400e8007006640e400090511d9200f482d402588de00fc0129076807f0ea400f8b93007d011614981d5012900fe0079066804b06cc0079067003e0094839853b000e00cc81c8057233e022446d803507d613741f083e31b8e09f4056831b064a0c8410a8217010e027c0408045007e0a1412c8051057e41b414880b8808b00747648007006640e402b919f05d60bcc35c82cf20620f0c16a800902d2115c02f8f3d016e10ac130844120d900960009050803f00048288007006640e4342801d1d9200f482d81b304fa007c2e7906d01a6009479e403d818602c47e880751e79007e04488db000e11bc03b8ecd003e3d0c017c0750057025c00c401f80724734130843d0e2207343468084803b001c0199039002300b4003400f800e00cc0689038801706f411d84cd06c1001e00b801d01260074007800711c203740aa4007803a0e140c8801f04e600443e78229000e34b4005809d03f202041928276803f0074007801f02a9008602287b6803b01ec007865f21f9003e033904500ce003c0d9827d003a14ec18d802b00420c1403a8ff28057051c05a4021806a06ac7bb401d8056019c007816d2246) (ReplayFast.packedGroup 2 0x28003001e11bc0048001000e00cc011807521a2432c87380cd1ecd0026001800f0012004c005800d01b2035401a807b10e22244902846f0036016c0038f4306c623b479c400d8036016c237801700c20e6400a8f9a8017004c00d805b0076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39565 : (runProg 6 (evenMask 217) (s39565,get4 s39565 0) p39565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h34 h50 h51 h55 h57 h69 h73 h74 h77 h85 h89 h92 h98 h117 h119 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s39565 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3508,Z7146,(R u1 Z13 1)⟩,⟨Z979,Z4848,Z979,Z979⟩,⟨Z1853,Z5576,Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z6380,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z270 u2 2),Z3760,Z7313,(R Z270 u2 2)⟩,⟨Z1140,Z5072,Z1140,Z1140⟩,⟨(R u48 Z2039 48),Z5770,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2891 u119 119),Z6680,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z405,Z3977,Z7610,Z405⟩,⟨(R u89 Z1402 89),Z5232,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2230,(R (R Z5938 u55 55) u119 119),Z2230,Z2230⟩,⟨Z3107,(R (R Z6870 u55 55) u119 119),Z3107,Z3107⟩⟩,⟨⟨Z697,Z4617,(R (R Z7839 u55 55) u119 119),Z697⟩,⟨(R u32 Z1628 32),Z5372,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2378 112),Z6108,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3324,Z7002,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3569,(R (R Z7167 u55 55) u119 119),(R u65 Z127 65)⟩,⟨Z997,Z4900,Z997,Z997⟩,⟨(R Z1892 u33 33),Z5649,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2669,Z6432,Z2669,Z2669⟩⟩,⟨⟨Z300,Z3810,Z7383,Z300⟩,⟨(R u32 Z1206 32),Z5127,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2076 112),Z5807,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2989,Z6724,Z2989,Z2989⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4124,(R (R Z7627 u55 55) u119 119),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5260,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2260 48),Z5996,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3155 u117 117),Z6895,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z771 u77 77),Z4717,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1657 96),Z5400,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2411 48),Z6158,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3375,(R (R Z7018 u55 55) u119 119),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z179,Z3637,(R Z7220 u74 74),Z179⟩,⟨Z1027,Z4942,Z1027,Z1027⟩,⟨Z1953,Z5695,Z1953,Z1953⟩,⟨Z2736,Z6592,Z2736,Z2736⟩⟩,⟨⟨Z336,Z3854,Z7500,Z336⟩,⟨(R u96 Z1244 96),Z5148,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u34 Z2153 34),Z5834,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6751 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z569,Z4229,(R (R Z7792 u55 55) u119 119),Z569⟩,⟨(R u32 Z1535 32),Z5288,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u13 Z2308 13),(R Z6036 u74 74),(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3189,(R Z6915 u74 74),Z3189,Z3189⟩⟩,⟨⟨Z883,Z4758,Z883,Z883⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5453,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2466 48),(R Z6212 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3427,Z7035,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z3675,(R Z7273 u74 74),(R u13 (R u1 Z199 1) 13)⟩,⟨Z1114,Z5053,Z1114,Z1114⟩,⟨(R Z2002 u55 55),Z5736,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2778,Z6628,Z2778,Z2778⟩⟩,⟨⟨Z372,Z3873,Z7559,Z372⟩,⟨Z1333,Z5190,Z1333,Z1333⟩,⟨Z2203,Z5861,Z2203,Z2203⟩,⟨Z3054,Z6813,Z3054,Z3054⟩⟩,⟨⟨(R u13 Z627 13),Z4457,(R (R Z7812 u55 55) u119 119),(R u13 Z627 13)⟩,⟨(R u32 Z1578 32),Z5337,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2346 u77 77),Z6080,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3264,Z6952,Z3264,Z3264⟩⟩,⟨⟨(R Z930 u81 81),Z4782,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1818,Z5537,Z1818,Z1818⟩,⟨(R u112 Z2484 112),Z6268,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3455,(R (R Z7064 u55 55) u119 119),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3515,Z7151,(R u65 Z27 65)⟩,⟨(R Z983 u81 81),Z4860,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1866 u98 98),Z5585,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2617 113),(R (R Z6388 u55 55) u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z286,Z3764,Z7324,Z286⟩,⟨Z1165,Z5083,Z1165,Z1165⟩,⟨(R u48 Z2047 48),Z5776,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2959,(R (R Z6696 u55 55) u119 119),Z2959,Z2959⟩⟩,⟨⟨Z478,Z4013,(R (R Z7614 u55 55) u119 119),Z478⟩,⟨(R u32 Z1418 32),Z5237,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2237,Z5954,Z2237,Z2237⟩,⟨Z3114,Z6876,Z3114,Z3114⟩⟩,⟨⟨(R Z723 u74 74),Z4629,(R (R Z7851 u55 55) u119 119),(R Z723 u74 74)⟩,⟨(R u32 Z1636 32),Z5377,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),Z6119,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3328,Z7006,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3591,Z7172,Z141⟩,⟨Z1005,Z4910,Z1005,Z1005⟩,⟨Z1899,Z5668,Z1899,Z1899⟩,⟨Z2673,Z6440,Z2673,Z2673⟩⟩,⟨⟨Z309,Z3827,Z7389,Z309⟩,⟨(R u32 Z1215 32),Z5133,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5813,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2994 u121 121),Z6728,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z546,Z4156,Z7632,Z546⟩,⟨(R u85 Z1507 85),Z5264,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2274 112),Z6008,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3163,Z6899,Z3163,Z3163⟩⟩,⟨⟨Z775,Z4734,Z775,Z775⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5405,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2431 112),(R Z6172 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3385,Z7022,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z183,Z3644,(R Z7225 u74 74),Z183⟩,⟨(R Z1036 u92 92),Z4981,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1960,Z5699,Z1960,Z1960⟩,⟨Z2748,Z6602,Z2748,Z2748⟩⟩,⟨⟨Z346,Z3858,Z7539,Z346⟩,⟨(R u89 Z1281 89),Z5154,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2159,Z5843,Z2159,Z2159⟩,⟨Z3034,(R (R (R Z6760 u55 55) u74 74) u119 119),Z3034,Z3034⟩⟩,⟨⟨Z586,Z4245,Z7797,Z586⟩,⟨(R u96 Z1549 96),Z5298,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u13 Z2313 13),Z6046,(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3208,Z6923,Z3208,Z3208⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4768,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1798,Z5478,Z1798,Z1798⟩,⟨(R u112 Z2472 112),(R (R (R Z6218 u55 55) u74 74) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3433,(R Z7045 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z3697,(R Z7280 u74 74),(R u13 (R u1 Z212 1) 13)⟩,⟨Z1121,Z5059,Z1121,Z1121⟩,⟨Z2014,Z5745,Z2014,Z2014⟩,⟨(R Z2782 u117 117),(R (R Z6640 u55 55) u119 119),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z379,Z3877,Z7565,Z379⟩,⟨(R (R Z1359 u74 74) u92 92),Z5198,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨Z2207,Z5865,Z2207,Z2207⟩,⟨Z3075,Z6849,Z3075,Z3075⟩⟩,⟨⟨(R u13 Z634 13),Z4509,Z7816,(R u13 Z634 13)⟩,⟨(R u32 Z1582 32),Z5348,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),(R (R Z6088 u55 55) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6957,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z934 u81 81),Z4796,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u34 Z1822 34),Z5548,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2506 113),(R (R Z6278 u55 55) u119 119),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,(R (R Z7091 u55 55) u119 119),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3534,(R (R Z7159 u55 55) u119 119),(R u65 Z67 65)⟩,⟨(R Z988 u81 81),Z4875,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1870 u98 98),Z5603,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2646,Z6398,Z2646,Z2646⟩⟩,⟨⟨Z292,Z3771,(R (R Z7366 u55 55) u119 119),Z292⟩,⟨(R u85 Z1175 85),Z5097,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2061 112),Z5780,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6708,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4029,(R (R Z7619 u55 55) u119 119),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1425 32),Z5247,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2241,Z5960,Z2241,Z2241⟩,⟨Z3121,Z6883,Z3121,Z3121⟩⟩,⟨⟨(R u13 Z737 13),Z4669,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u96 Z1645 96),Z5387,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),Z6146,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,Z7010,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z161,Z3616,(R (R (R Z7184 u55 55) u74 74) u119 119),Z161⟩,⟨Z1014,Z4921,Z1014,Z1014⟩,⟨Z1924,Z5679,Z1924,Z1924⟩,⟨Z2677,Z6574,Z2677,Z2677⟩⟩,⟨⟨Z320,Z3831,(R (R Z7393 u55 55) u119 119),Z320⟩,⟨(R u32 Z1221 32),Z5140,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5823,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2999,Z6734,Z2999,Z2999⟩⟩,⟨⟨Z558,Z4173,Z7774,Z558⟩,⟨(R u32 Z1521 32),Z5269,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),(R (R Z6016 u55 55) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3167,(R Z6904 u74 74),Z3167,Z3167⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4745,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5410,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2435 112),(R Z6184 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3394,Z7026,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z187,Z3658,(R (R (R Z7261 u55 55) u74 74) u119 119),Z187⟩,⟨(R Z1041 u92 92),Z5007,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1974,Z5707,Z1974,Z1974⟩,⟨(R Z2756 u50 50),Z6610,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R Z350 u69 69),Z3862,(R (R Z7548 u55 55) u119 119),(R Z350 u69 69)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5167,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2184 u74 74) u98 98),Z5849,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3044,Z6773,Z3044,Z3044⟩⟩,⟨⟨Z600,Z4341,Z7803,Z600⟩,⟨(R u96 Z1559 96),Z5306,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2327,Z6065,Z2327,Z2327⟩,⟨Z3234,Z6927,Z3234,Z3234⟩⟩,⟨⟨Z921,Z4772,Z921,Z921⟩,⟨Z1808,Z5505,Z1808,Z1808⟩,⟨(R u112 Z2476 112),(R Z6228 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3439,(R (R (R Z7049 u55 55) u74 74) u119 119),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z256,Z3704,(R Z7285 u74 74),Z256⟩,⟨(R u85 Z1126 85),Z5063,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2024 u119 119),Z5749,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2840,Z6652,Z2840,Z2840⟩⟩,⟨⟨Z385,Z3881,Z7600,Z385⟩,⟨Z1378,Z5211,Z1378,Z1378⟩,⟨Z2218,Z5870,Z2218,Z2218⟩,⟨Z3086,(R (R Z6859 u55 55) u119 119),Z3086,Z3086⟩⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z4536,Z7820,(R u13 (R Z643 u9 9) 13)⟩,⟨(R u96 Z1602 96),Z5359,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),Z6094,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6964,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4823,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u34 Z1830 34),Z5561,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2549 113),Z6290,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3493,Z7099,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3540,(R (R Z7163 u55 55) u119 119),(R u65 Z117 65)⟩,⟨Z992,Z4880,Z992,Z992⟩,⟨Z1879,Z5624,Z1879,Z1879⟩,⟨(R (R Z2651 u50 50) u51 51),Z6422,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z296 u69 69),Z3794,Z7374,(R Z296 u69 69)⟩,⟨(R u85 Z1188 85),Z5110,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2070 112),Z5787,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2985,Z6717,Z2985,Z2985⟩⟩,⟨⟨Z522,Z4053,(R (R Z7623 u55 55) u119 119),Z522⟩,⟨(R u32 Z1432 32),Z5255,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z5974,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3141,Z6888,Z3141,Z3141⟩⟩,⟨⟨Z741,Z4697,Z741,Z741⟩,⟨(R u96 Z1650 96),Z5392,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2406 48),(R (R Z6153 u55 55) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3352,Z7014,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z173,Z3620,(R (R (R Z7211 u55 55) u74 74) u119 119),Z173⟩,⟨Z1019,Z4932,Z1019,Z1019⟩,⟨(R u34 Z1941 34),Z5685,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u49 Z2686 49),Z6584,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z326 u3 3),Z3848,Z7494,(R Z326 u3 3)⟩,⟨(R u96 Z1236 96),Z5144,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2139,Z5827,Z2139,Z2139⟩,⟨Z3018,Z6743,Z3018,Z3018⟩⟩,⟨⟨(R Z562 u73 73),Z4209,Z7782,(R Z562 u73 73)⟩,⟨(R u32 Z1531 32),Z5280,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2292,Z6026,Z2292,Z2292⟩,⟨Z3180,(R Z6911 u74 74),Z3180,Z3180⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4752,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1770,Z5414,Z1770,Z1770⟩,⟨(R u48 Z2457 48),(R Z6204 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3412,(R (R Z7031 u55 55) u119 119),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z191,Z3665,(R Z7266 u74 74),Z191⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5018,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1984,Z5720,Z1984,Z1984⟩,⟨Z2774,(R (R Z6616 u55 55) u119 119),Z2774,Z2774⟩⟩,⟨⟨Z356,Z3868,(R (R Z7553 u55 55) u119 119),Z356⟩,⟨Z1324,Z5184,Z1324,Z1324⟩,⟨(R (R Z2188 u74 74) u98 98),Z5854,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R Z3048 u121 121),Z6800,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u92 92),Z4389,(R (R Z7808 u55 55) u119 119),(R (R Z617 u74 74) u92 92)⟩,⟨(R u32 Z1574 32),Z5330,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2342,Z6074,Z2342,Z2342⟩,⟨(R Z3259 u119 119),Z6931,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z925,Z4778,Z925,Z925⟩,⟨Z1813,Z5524,Z1813,Z1813⟩,⟨(R u112 Z2480 112),Z6239,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3446,Z7054,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z263,Z3715,(R Z7291 u74 74),Z263⟩,⟨(R u85 Z1130 85),Z5068,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z2028 u119 119),Z5759,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2878,Z6664,Z2878,Z2878⟩⟩,⟨⟨Z398,Z3886,Z7606,Z398⟩,⟨(R u89 Z1397 89),Z5225,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2226,Z5875,Z2226,Z2226⟩,⟨(R Z3101 u92 92),(R (R Z6865 u55 55) u119 119),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u13 Z677 13),Z4601,(R (R Z7828 u55 55) u119 119),(R u13 Z677 13)⟩,⟨(R u96 Z1606 96),Z5368,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),Z6100,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3320,Z6968,Z3320,Z3320⟩⟩,⟨⟨Z968,Z4830,Z968,Z968⟩,⟨Z1843,Z5565,Z1843,Z1843⟩,⟨(R u113 Z2555 113),Z6370,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3500,Z7139,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3510,Z7147,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z980,Z4849,Z980,Z980⟩,⟨Z1854,Z5581,Z1854,Z1854⟩,⟨(R u113 Z2605 113),Z6382,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z272 u2 2),Z3761,(R (R Z7316 u55 55) u119 119),(R Z272 u2 2)⟩,⟨Z1147,Z5075,Z1147,Z1147⟩,⟨(R u48 Z2041 48),Z5771,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2892,Z6686,Z2892,Z2892⟩⟩,⟨⟨Z471,Z3981,Z7611,Z471⟩,⟨Z1406,Z5233,Z1406,Z1406⟩,⟨Z2231,Z5943,Z2231,Z2231⟩,⟨Z3108,Z6871,Z3108,Z3108⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4620,(R (R Z7845 u55 55) u119 119),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1629 32),Z5374,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2385 112),Z6114,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3325,Z7003,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,(R (R Z7168 u55 55) u119 119),(R u65 Z128 65)⟩,⟨Z998,Z4903,Z998,Z998⟩,⟨(R Z1894 u33 33),Z5652,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2670,(R (R Z6433 u55 55) u119 119),Z2670,Z2670⟩⟩,⟨⟨Z302,Z3813,(R (R Z7384 u55 55) u119 119),Z302⟩,⟨(R u32 Z1209 32),Z5128,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2083,Z5809,Z2083,Z2083⟩,⟨Z2990,Z6725,Z2990,Z2990⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4148,(R (R Z7629 u55 55) u119 119),(R (R Z538 u3 3) u9 9)⟩,⟨(R u85 Z1501 85),Z5261,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2261 48),Z5998,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3156 u117 117) u121 121),Z6896,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R Z772 u77 77),Z4720,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 (R Z1658 u92 92) 96),Z5401,(R u96 (R Z1658 u92 92) 96),(R u96 (R Z1658 u92 92) 96)⟩,⟨(R u112 Z2428 112),Z6162,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3380,Z7019,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z180,Z3639,(R Z7222 u74 74),Z180⟩,⟨Z1028,Z4947,Z1028,Z1028⟩,⟨Z1954,Z5696,Z1954,Z1954⟩,⟨Z2742,Z6594,Z2742,Z2742⟩⟩,⟨⟨Z343,Z3855,Z7531,Z343⟩,⟨(R u96 Z1245 96),Z5150,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u34 Z2154 34),Z5836,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3030,(R Z6755 u74 74),Z3030,Z3030⟩⟩,⟨⟨Z573,Z4233,(R (R Z7793 u55 55) u119 119),Z573⟩,⟨(R u96 Z1546 96),Z5289,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u13 Z2310 13),Z6038,(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3201,(R Z6916 u74 74),Z3201,Z3201⟩⟩,⟨⟨Z894,Z4760,Z894,Z894⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5459,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2467 48),(R Z6214 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3428,Z7036,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3679,(R (R (R Z7274 u55 55) u74 74) u119 119),(R u1 Z201 1)⟩,⟨(R Z1116 u21 21),Z5056,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2004,Z5738,Z2004,Z2004⟩,⟨Z2779,Z6630,Z2779,Z2779⟩⟩,⟨⟨Z374,Z3874,(R (R Z7561 u55 55) u119 119),Z374⟩,⟨(R u89 Z1338 89),Z5192,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2204,Z5862,Z2204,Z2204⟩,⟨Z3056,(R (R Z6814 u55 55) u119 119),Z3056,Z3056⟩⟩,⟨⟨(R u13 Z628 13),Z4461,(R (R Z7813 u55 55) u119 119),(R u13 Z628 13)⟩,⟨(R u32 Z1579 32),Z5338,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2347 u77 77),Z6084,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6953,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z931 u81 81),Z4783,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u34 Z1819 34),Z5543,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u112 Z2485 112),Z6270,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3456,Z7067,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3528,(R (R Z7154 u55 55) u119 119),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R Z984 u81 81),Z4861,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1867 u98 98),Z5586,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2626 u119 119),Z6392,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z287,Z3765,Z7325,Z287⟩,⟨(R Z1169 u21 21),Z5085,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u48 Z2048 48),Z5777,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2962,(R (R Z6697 u55 55) u119 119),Z2962,Z2962⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4017,Z7615,(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z5239,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2238,Z5955,Z2238,Z2238⟩,⟨Z3115,(R (R Z6879 u55 55) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z724,Z4632,Z724,Z724⟩,⟨(R u32 Z1638 32),Z5379,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2389 112),Z6134,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3331,Z7007,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z158,Z3613,(R Z7174 u74 74),Z158⟩,⟨Z1010,Z4911,Z1010,Z1010⟩,⟨(R (R Z1920 u69 69) u117 117),Z5669,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2674,Z6442,Z2674,Z2674⟩⟩,⟨⟨Z310,Z3828,Z7390,Z310⟩,⟨(R u32 Z1216 32),Z5137,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5814,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2995 u121 121),Z6729,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z547,Z4161,Z7769,Z547⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5265,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2275 112),Z6010,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3164,Z6900,Z3164,Z3164⟩⟩,⟨⟨Z777,Z4740,Z777,Z777⟩,⟨(R u34 Z1723 34),Z5406,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2432 112),(R Z6178 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3388,(R (R Z7023 u55 55) u119 119),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z184,Z3647,(R Z7226 u74 74),Z184⟩,⟨(R Z1037 u92 92),Z4992,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1971 u98 98),Z5702,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2749,Z6604,Z2749,Z2749⟩⟩,⟨⟨(R Z347 u69 69),Z3859,(R (R Z7542 u55 55) u119 119),(R Z347 u69 69)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5159,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2165,Z5844,Z2165,Z2165⟩,⟨Z3035,(R Z6762 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z588,Z4249,Z7798,Z588⟩,⟨(R u96 Z1556 96),Z5303,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u13 Z2314 13),Z6048,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3210,Z6924,Z3210,Z3210⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4769,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1799,Z5480,Z1799,Z1799⟩,⟨(R u112 Z2473 112),(R (R (R Z6220 u55 55) u74 74) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3434,(R Z7046 u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z247,Z3699,(R Z7282 u74 74),Z247⟩,⟨(R u85 Z1122 85),Z5060,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2016,Z5746,Z2016,Z2016⟩,⟨(R Z2783 u117 117),Z6644,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z380,Z3878,Z7566,Z380⟩,⟨Z1360,Z5203,Z1360,Z1360⟩,⟨Z2208,Z5866,Z2208,Z2208⟩,⟨Z3077,(R (R Z6852 u55 55) u119 119),Z3077,Z3077⟩⟩,⟨⟨(R u13 Z638 13),Z4512,Z7817,(R u13 Z638 13)⟩,⟨(R u96 Z1599 96),Z5353,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),Z6089,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6958,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z936,Z4803,Z936,Z936⟩,⟨Z1825,Z5558,Z1825,Z1825⟩,⟨(R u113 Z2509 113),(R (R Z6280 u55 55) u119 119),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3488,Z7092,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3536,Z7160,(R (R Z87 u74 74) u98 98)⟩,⟨Z989,Z4876,Z989,Z989⟩,⟨Z1871,Z5610,Z1871,Z1871⟩,⟨Z2647,Z6400,Z2647,Z2647⟩⟩,⟨⟨Z293,Z3773,Z7371,Z293⟩,⟨(R u85 Z1177 85),Z5100,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2064 112),Z5784,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6712,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z512,Z4033,Z7620,Z512⟩,⟨(R u32 Z1426 32),Z5248,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),(R Z5962 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3127 u57 57),(R Z6884 u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u13 Z738 13),Z4673,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u96 Z1646 96),Z5388,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),Z6148,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,Z7011,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3617,(R Z7187 u74 74),(R (R Z164 u2 2) u3 3)⟩,⟨Z1015,Z4926,Z1015,Z1015⟩,⟨(R u34 Z1930 34),Z5680,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2678,Z6578,Z2678,Z2678⟩⟩,⟨⟨(R Z321 u3 3),Z3832,(R (R Z7394 u55 55) u119 119),(R Z321 u3 3)⟩,⟨(R u96 Z1229 96),Z5141,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5824,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3005,Z6740,Z3005,Z3005⟩⟩,⟨⟨(R Z559 u73 73),Z4181,Z7775,(R Z559 u73 73)⟩,⟨(R u32 Z1522 32),Z5271,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),Z6018,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3175,(R Z6908 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4746,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5411,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2436 112),(R Z6198 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3395,(R (R Z7027 u55 55) u119 119),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z188,Z3660,(R Z7262 u74 74),Z188⟩,⟨(R u85 Z1070 85),Z5014,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1975 u98 98),Z5712,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2759 u50 50),(R (R Z6613 u55 55) u119 119),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z352 u69 69),Z3863,Z7550,(R Z352 u69 69)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5173,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2185 u74 74),Z5850,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3045,Z6778,Z3045,Z3045⟩⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z4349,(R (R Z7804 u55 55) u119 119),(R (R Z612 u74 74) u92 92)⟩,⟨(R u96 Z1560 96),Z5309,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2332,Z6066,Z2332,Z2332⟩,⟨(R Z3235 u55 55),(R (R Z6928 u55 55) u119 119),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z922,Z4773,Z922,Z922⟩,⟨Z1809,Z5508,Z1809,Z1809⟩,⟨(R u112 Z2477 112),(R Z6230 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3441,(R Z7050 u74 74),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z257,Z3706,(R (R (R Z7287 u55 55) u74 74) u119 119),Z257⟩,⟨(R u85 Z1127 85),Z5064,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2025,Z5750,Z2025,Z2025⟩,⟨(R Z2864 u55 55),Z6656,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z386,Z3882,(R (R Z7601 u55 55) u119 119),Z386⟩,⟨Z1380,Z5213,Z1380,Z1380⟩,⟨Z2219,Z5871,Z2219,Z2219⟩,⟨Z3092,Z6860,Z3092,Z3092⟩⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z4569,(R (R Z7823 u55 55) u119 119),(R u13 (R Z644 u9 9) 13)⟩,⟨(R u96 Z1603 96),Z5360,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),Z6095,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3317,Z6965,Z3317,Z3317⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4824,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u34 Z1832 34),Z5562,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2550 113),Z6350,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,(R (R Z7103 u55 55) u119 119),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3542,Z7164,(R u65 Z118 65)⟩,⟨Z993,Z4881,Z993,Z993⟩,⟨Z1880,Z5634,Z1880,Z1880⟩,⟨(R (R Z2652 u50 50) u51 51),Z6426,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z297 u69 69),Z3797,Z7375,(R Z297 u69 69)⟩,⟨(R Z1199 u119 119),Z5116,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2071 112),Z5788,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2986,Z6718,Z2986,Z2986⟩⟩,⟨⟨Z531,Z4093,Z7624,Z531⟩,⟨Z1466,Z5257,Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z5978,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3147,Z6892,Z3147,Z3147⟩⟩,⟨⟨Z742,Z4701,Z742,Z742⟩,⟨(R u96 Z1651 96),Z5393,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2407 48),(R (R Z6154 u55 55) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3357,Z7015,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z174,Z3632,(R Z7214 u74 74),Z174⟩,⟨Z1021,Z4939,Z1021,Z1021⟩,⟨(R u34 Z1942 34),Z5686,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u49 Z2687 49),(R (R Z6586 u55 55) u119 119),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z331,Z3849,Z7496,Z331⟩,⟨(R u96 Z1238 96),Z5145,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u34 Z2144 34),Z5829,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6744 u55 55) u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z564 u73 73),Z4212,Z7784,(R Z564 u73 73)⟩,⟨(R u32 Z1532 32),Z5284,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,Z6030,Z2295,Z2295⟩,⟨Z3181,(R Z6912 u74 74),Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4754,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5415,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2461 48),(R Z6206 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3417,(R (R Z7032 u55 55) u119 119),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z192,Z3668,(R (R (R Z7268 u55 55) u74 74) u119 119),Z192⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5024,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1990,Z5727,Z1990,Z1990⟩,⟨Z2775,Z6620,Z2775,Z2775⟩⟩,⟨⟨Z359,Z3869,Z7554,Z359⟩,⟨Z1327,Z5185,Z1327,Z1327⟩,⟨Z2189,Z5857,Z2189,Z2189⟩,⟨(R Z3049 u121 121),(R (R Z6802 u55 55) u119 119),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u13 Z620 13),Z4397,Z7809,(R u13 Z620 13)⟩,⟨(R u32 Z1575 32),Z5332,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2343 u77 77),Z6075,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3260,Z6946,Z3260,Z3260⟩⟩,⟨⟨Z926,Z4779,Z926,Z926⟩,⟨Z1814,Z5526,Z1814,Z1814⟩,⟨(R u112 Z2481 112),Z6240,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3447,Z7060,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z267,Z3756,Z7307,Z267⟩,⟨(R u85 Z1131 85),Z5069,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2029 u119 119),Z5760,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2879,Z6668,Z2879,Z2879⟩⟩,⟨⟨Z400,Z3902,Z7607,Z400⟩,⟨(R u89 Z1399 89),Z5229,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2227,Z5879,Z2227,Z2227⟩,⟨(R Z3103 u92 92),Z6866,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u13 Z678 13),Z4605,(R (R Z7829 u55 55) u119 119),(R u13 Z678 13)⟩,⟨(R u96 Z1607 96),Z5369,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),(R Z6102 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3321,Z6969,Z3321,Z3321⟩⟩,⟨⟨Z969,Z4839,Z969,Z969⟩,⟨Z1850,Z5571,Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z6372,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3503,(R (R Z7141 u55 55) u119 119),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3512,(R (R Z7148 u55 55) u119 119),(R u65 Z19 65)⟩,⟨Z981,Z4854,Z981,Z981⟩,⟨Z1863,Z5583,Z1863,Z1863⟩,⟨(R u113 Z2615 113),Z6384,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z284,Z3762,Z7317,Z284⟩,⟨Z1148,Z5077,Z1148,Z1148⟩,⟨(R u48 Z2044 48),Z5774,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2946,(R (R Z6692 u55 55) u119 119),Z2946,Z2946⟩⟩,⟨⟨Z472,Z3989,Z7612,Z472⟩,⟨(R Z1411 u92 92),Z5234,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2235,Z5951,Z2235,Z2235⟩,⟨Z3109,(R (R Z6874 u55 55) u119 119),Z3109,Z3109⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4621,Z7847,(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1632 32),Z5375,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2386 112),Z6116,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3326,Z7004,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,(R (R Z7169 u55 55) u119 119),(R u65 Z129 65)⟩,⟨Z999,Z4904,Z999,Z999⟩,⟨(R Z1896 u33 33),Z5658,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2671,(R (R Z6434 u55 55) u119 119),Z2671,Z2671⟩⟩,⟨⟨Z303,Z3823,Z7385,Z303⟩,⟨(R u32 Z1210 32),Z5129,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5811,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2992,Z6726,Z2992,Z2992⟩⟩,⟨⟨Z544,Z4149,Z7630,Z544⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5262,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2269 112),Z6002,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z6897 u55 55) u119 119),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z773 u77 77),Z4732,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5403,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2429 112),Z6166,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3382,Z7020,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z181,Z3641,(R (R (R Z7223 u55 55) u74 74) u119 119),Z181⟩,⟨Z1031,Z4969,Z1031,Z1031⟩,⟨Z1958,Z5697,Z1958,Z1958⟩,⟨Z2743,Z6598,Z2743,Z2743⟩⟩,⟨⟨Z344,Z3856,Z7532,Z344⟩,⟨(R u96 Z1247 96),Z5151,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2155,Z5837,Z2155,Z2155⟩,⟨Z3031,(R Z6757 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z579,Z4236,Z7795,Z579⟩,⟨(R u96 Z1547 96),Z5291,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u13 Z2311 13),Z6040,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3206,Z6918,Z3206,Z3206⟩⟩,⟨⟨(R Z904 u2 2),Z4763,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1796,Z5464,Z1796,Z1796⟩,⟨(R u48 Z2468 48),(R Z6216 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3430,(R Z7037 u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z3680,(R Z7278 u74 74),(R u13 (R u1 Z205 1) 13)⟩,⟨(R Z1117 u21 21),Z5057,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z2007,Z5743,Z2007,Z2007⟩,⟨Z2780,Z6632,Z2780,Z2780⟩⟩,⟨⟨Z377,Z3875,(R (R Z7562 u55 55) u119 119),Z377⟩,⟨(R u89 Z1340 89),Z5196,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2205,Z5863,Z2205,Z2205⟩,⟨Z3060,Z6816,Z3060,Z3060⟩⟩,⟨⟨(R u13 Z632 13),Z4485,(R (R Z7814 u55 55) u119 119),(R u13 Z632 13)⟩,⟨(R u32 Z1580 32),Z5342,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2348,(R (R Z6086 u55 55) u119 119),Z2348,Z2348⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6954,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z932 u81 81),Z4789,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u34 Z1820 34),Z5545,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u112 Z2487 112),Z6272,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3460,Z7082,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3531,Z7155,(R u65 Z62 65)⟩,⟨(R Z985 u81 81),Z4862,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1868 u98 98),Z5591,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2628,Z6394,Z2628,Z2628⟩⟩,⟨⟨Z288,Z3767,Z7326,Z288⟩,⟨(R (R Z1170 u21 21) u55 55),Z5091,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u48 Z2050 48),Z5778,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2965,(R (R Z6698 u55 55) u119 119),Z2965,Z2965⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4021,Z7617,(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z5240,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2239,Z5956,Z2239,Z2239⟩,⟨Z3119,(R (R Z6880 u55 55) u119 119),Z3119,Z3119⟩⟩,⟨⟨(R u13 Z735 13),Z4653,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u32 Z1642 32),Z5380,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),Z6138,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3333,Z7008,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z159,Z3614,(R Z7175 u74 74),Z159⟩,⟨Z1011,Z4912,Z1011,Z1011⟩,⟨(R (R Z1922 u69 69) u117 117),Z5671,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2675,Z6448,Z2675,Z2675⟩⟩,⟨⟨Z314,Z3829,Z7391,Z314⟩,⟨(R u32 Z1218 32),Z5138,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2110,Z5815,Z2110,Z2110⟩,⟨(R Z2996 u121 121),Z6730,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z548,Z4169,(R (R Z7772 u55 55) u119 119),Z548⟩,⟨Z1519,Z5266,Z1519,Z1519⟩,⟨(R u112 Z2279 112),Z6012,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3165,(R Z6901 u74 74),Z3165,Z3165⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4741,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5408,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u112 Z2433 112),(R Z6180 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3392,Z7024,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z185,Z3649,(R Z7257 u74 74),Z185⟩,⟨(R Z1039 u92 92),Z5001,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1972 u98 98),Z5704,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2750,Z6606,Z2750,Z2750⟩⟩,⟨⟨(R Z348 u69 69),Z3860,Z7544,(R Z348 u69 69)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5160,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2168,Z5847,Z2168,Z2168⟩,⟨Z3042,(R Z6763 u74 74),Z3042,Z3042⟩⟩,⟨⟨Z590,Z4293,(R (R Z7799 u55 55) u119 119),Z590⟩,⟨(R u96 Z1557 96),Z5304,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u13 Z2315 13),Z6050,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3211,Z6925,Z3211,Z3211⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4770,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1800,Z5491,Z1800,Z1800⟩,⟨(R u112 Z2474 112),(R Z6222 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3436,(R Z7047 u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z249,Z3701,(R (R (R Z7283 u55 55) u74 74) u119 119),Z249⟩,⟨(R u85 Z1124 85),Z5061,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2018,Z5747,Z2018,Z2018⟩,⟨(R Z2784 u117 117),Z6648,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z382,Z3879,Z7597,Z382⟩,⟨Z1369,Z5204,Z1369,Z1369⟩,⟨Z2209,Z5867,Z2209,Z2209⟩,⟨Z3078,Z6856,Z3078,Z3078⟩⟩,⟨⟨(R u13 (R Z639 u9 9) 13),Z4525,Z7818,(R u13 (R Z639 u9 9) 13)⟩,⟨(R u96 Z1600 96),Z5357,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),Z6090,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6962,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z941,Z4816,Z941,Z941⟩,⟨Z1827,Z5559,Z1827,Z1827⟩,⟨(R u113 Z2513 113),Z6286,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3489,Z7093,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3538,Z7161,(R u65 Z115 65)⟩,⟨Z990,Z4877,Z990,Z990⟩,⟨Z1873,Z5621,Z1873,Z1873⟩,⟨Z2648,Z6414,Z2648,Z2648⟩⟩,⟨⟨(R Z294 u69 69),Z3774,Z7372,(R Z294 u69 69)⟩,⟨(R u85 Z1185 85),Z5104,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2065 112),Z5785,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6714 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z518,Z4041,Z7621,Z518⟩,⟨(R u32 Z1430 32),Z5252,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2247 48),(R Z5964 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3130 u57 57),Z6885,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u13 Z739 13),Z4676,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u96 Z1647 96),Z5389,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),Z6150,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3341,(R (R Z7012 u55 55) u119 119),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3618,(R Z7202 u74 74),(R (R Z165 u2 2) u3 3)⟩,⟨Z1016,Z4927,Z1016,Z1016⟩,⟨(R u34 Z1931 34),Z5681,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2679,Z6580,Z2679,Z2679⟩⟩,⟨⟨(R Z322 u3 3),Z3842,Z7396,(R Z322 u3 3)⟩,⟨(R u96 Z1232 96),Z5142,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5825,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3006,Z6741,Z3006,Z3006⟩⟩,⟨⟨(R Z560 u73 73),Z4197,(R (R Z7778 u55 55) u119 119),(R Z560 u73 73)⟩,⟨(R u32 Z1523 32),Z5272,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),Z6020,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3177,(R Z6909 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4750,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5412,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2437 112),(R Z6200 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3397,Z7028,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z189,Z3661,(R Z7263 u74 74),Z189⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5015,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1976 u98 98),Z5713,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2771,(R (R Z6614 u55 55) u119 119),Z2771,Z2771⟩⟩,⟨⟨Z353,Z3864,Z7551,Z353⟩,⟨Z1307,Z5178,Z1307,Z1307⟩,⟨(R (R Z2186 u74 74) u98 98),Z5851,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R Z3046 u121 121),Z6793,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u92 92),Z4353,Z7805,(R (R Z614 u74 74) u92 92)⟩,⟨(R u96 Z1561 96),Z5312,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2333,Z6067,Z2333,Z2333⟩,⟨(R Z3236 u55 55),Z6929,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z923,Z4774,Z923,Z923⟩,⟨Z1810,Z5511,Z1810,Z1810⟩,⟨(R u112 Z2478 112),(R Z6232 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3443,(R Z7051 u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z261,Z3708,(R (R (R Z7288 u55 55) u74 74) u119 119),Z261⟩,⟨(R u85 Z1128 85),Z5066,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z2026 u119 119),Z5751,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z2865 u55 55),(R (R Z6660 u55 55) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z391,Z3884,Z7604,Z391⟩,⟨(R Z1381 u25 25),Z5217,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2223,Z5872,Z2223,Z2223⟩,⟨Z3099,Z6861,Z3099,Z3099⟩⟩,⟨⟨Z671,Z4572,Z7824,Z671⟩,⟨(R u96 Z1604 96),Z5362,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),Z6096,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3318,Z6966,Z3318,Z3318⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4825,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u34 Z1834 34),Z5563,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2552 113),Z6366,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3496,Z7137,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3564,Z7165,(R u65 Z125 65)⟩,⟨Z995,Z4882,Z995,Z995⟩,⟨Z1881,Z5635,Z1881,Z1881⟩,⟨Z2661,Z6428,Z2661,Z2661⟩⟩,⟨⟨(R Z298 u69 69),Z3799,Z7376,(R Z298 u69 69)⟩,⟨Z1201,Z5117,Z1201,Z1201⟩,⟨(R u112 Z2073 112),Z5795,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2987,Z6722,Z2987,Z2987⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4101,Z7625,(R (R Z533 u3 3) u9 9)⟩,⟨(R u13 Z1482 13),Z5258,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u48 Z2255 48),Z5980,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3152 u117 117) u121 121),Z6893,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z743,Z4705,Z743,Z743⟩,⟨(R u96 Z1655 96),Z5394,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2408 48),(R (R Z6155 u55 55) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3359,Z7016,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z175,Z3633,(R Z7218 u74 74),Z175⟩,⟨Z1022,Z4940,Z1022,Z1022⟩,⟨(R u34 Z1943 34),Z5692,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u49 Z2698 49),(R (R Z6588 u55 55) u119 119),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z332,Z3850,(R (R Z7497 u55 55) u119 119),Z332⟩,⟨(R u96 Z1241 96),Z5146,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u34 Z2145 34),Z5831,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6746,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4221,(R (R Z7787 u55 55) u119 119),Z565⟩,⟨(R u32 Z1533 32),Z5285,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u13 Z2305 13),Z6032,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3182,(R (R (R Z6913 u55 55) u74 74) u119 119),Z3182,Z3182⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4755,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5416,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2462 48),(R Z6208 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3420,(R (R Z7033 u55 55) u119 119),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z193,Z3670,(R Z7270 u74 74),Z193⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5028,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1995,Z5733,Z1995,Z1995⟩,⟨Z2776,Z6624,Z2776,Z2776⟩⟩,⟨⟨Z365,Z3870,(R (R Z7557 u55 55) u119 119),Z365⟩,⟨(R Z1329 u25 25),Z5186,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2197,Z5859,Z2197,Z2197⟩,⟨(R Z3051 u121 121),Z6810,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u13 Z621 13),Z4401,Z7810,(R u13 Z621 13)⟩,⟨(R u32 Z1576 32),Z5334,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2344 u77 77),Z6076,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R Z3261 u119 119),Z6950,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z927,Z4780,Z927,Z927⟩,⟨Z1815,Z5529,Z1815,Z1815⟩,⟨(R u112 Z2482 112),Z6242,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3452,Z7062,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3758,Z7311,(R Z268 u2 2)⟩,⟨Z1133,Z5070,Z1133,Z1133⟩,⟨(R u48 Z2032 48),Z5764,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2887 u119 119),Z6672,(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z403,Z3906,(R (R Z7608 u55 55) u119 119),Z403⟩,⟨(R u89 Z1400 89),Z5230,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2228,(R Z5887 u74 74),Z2228,Z2228⟩,⟨(R Z3104 u92 92),Z6867,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u13 Z679 13),Z4609,Z7834,(R u13 Z679 13)⟩,⟨(R u96 Z1608 96),Z5370,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),(R Z6104 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3322,Z6970,Z3322,Z3322⟩⟩,⟨⟨Z971,Z4843,Z971,Z971⟩,⟨Z1851,Z5573,Z1851,Z1851⟩,⟨(R Z2574 u98 98),Z6374,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3505,Z7144,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3514,Z7150,(R u65 Z23 65)⟩,⟨Z982,Z4859,Z982,Z982⟩,⟨(R Z1865 u98 98),Z5584,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2616 113),(R (R Z6386 u55 55) u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z285,Z3763,Z7319,Z285⟩,⟨Z1154,Z5078,Z1154,Z1154⟩,⟨(R u48 Z2045 48),Z5775,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2958,(R (R Z6694 u55 55) u119 119),Z2958,Z2958⟩⟩,⟨⟨Z475,Z3993,Z7613,Z475⟩,⟨(R u32 Z1414 32),Z5236,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2236,Z5953,Z2236,Z2236⟩,⟨Z3113,Z6875,Z3113,Z3113⟩⟩,⟨⟨(R Z721 u77 77),Z4625,(R (R Z7850 u55 55) u119 119),(R Z721 u77 77)⟩,⟨(R u32 Z1633 32),Z5376,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2387 112),Z6118,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3327,(R (R Z7005 u55 55) u119 119),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,Z7170,(R u65 Z130 65)⟩,⟨Z1001,Z4905,Z1001,Z1001⟩,⟨(R Z1897 u33 33),Z5666,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2672,(R (R Z6436 u55 55) u119 119),Z2672,Z2672⟩⟩,⟨⟨Z308,Z3826,(R (R Z7388 u55 55) u119 119),Z308⟩,⟨(R u32 Z1212 32),Z5132,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5812,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2993 u121 121),(R (R Z6727 u55 55) u119 119),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z545,Z4153,Z7631,Z545⟩,⟨(R u89 Z1505 89),Z5263,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2273 112),Z6006,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,Z6898,Z3158,Z3158⟩⟩,⟨⟨(R Z774 u77 77),Z4733,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5404,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2430 112),(R Z6170 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3384,Z7021,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z182,Z3642,(R Z7224 u74 74),Z182⟩,⟨Z1034,Z4971,Z1034,Z1034⟩,⟨Z1959,Z5698,Z1959,Z1959⟩,⟨Z2744,Z6600,Z2744,Z2744⟩⟩,⟨⟨Z345,Z3857,(R (R Z7535 u55 55) u119 119),Z345⟩,⟨Z1250,Z5152,Z1250,Z1250⟩,⟨(R u34 Z2156 34),Z5840,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3032,(R Z6758 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z580,Z4241,Z7796,Z580⟩,⟨(R u96 Z1548 96),Z5293,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,Z6045,Z2312,Z2312⟩,⟨Z3207,Z6919,Z3207,Z3207⟩⟩,⟨⟨(R Z905 u50 50),Z4767,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1797,Z5476,Z1797,Z1797⟩,⟨(R u48 Z2471 48),(R (R (R Z6217 u55 55) u74 74) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3432,(R Z7039 u74 74),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3686,(R (R (R Z7279 u55 55) u74 74) u119 119),(R u1 Z207 1)⟩,⟨(R Z1119 u21 21),Z5058,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2010,Z5744,Z2010,Z2010⟩,⟨(R Z2781 u117 117),(R (R Z6638 u55 55) u119 119),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z378,Z3876,(R (R Z7563 u55 55) u119 119),Z378⟩,⟨(R u89 Z1342 89),Z5197,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2206,Z5864,Z2206,Z2206⟩,⟨Z3061,Z6848,Z3061,Z3061⟩⟩,⟨⟨(R u13 Z633 13),Z4493,Z7815,(R u13 Z633 13)⟩,⟨(R u32 Z1581 32),Z5345,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),(R (R Z6087 u55 55) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6955 u55 55) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z933 u81 81),Z4794,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u34 Z1821 34),Z5547,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6276,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3462,Z7088,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3533,Z7158,(R u65 Z64 65)⟩,⟨(R Z986 u81 81),Z4863,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1869,Z5597,Z1869,Z1869⟩,⟨Z2645,Z6396,Z2645,Z2645⟩⟩,⟨⟨Z289,Z3769,(R (R Z7328 u55 55) u119 119),Z289⟩,⟨(R (R Z1172 u21 21) u55 55),Z5092,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u112 Z2058 112),Z5779,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6700 u55 55) u119 119),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4025,Z7618,(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1424 32),Z5242,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2240,Z5958,Z2240,Z2240⟩,⟨Z3120,Z6882,Z3120,Z3120⟩⟩,⟨⟨(R u13 Z736 13),Z4665,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u96 Z1643 96),Z5381,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,Z6142,Z2401,Z2401⟩,⟨Z3335,Z7009,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z160,Z3615,(R Z7180 u74 74),Z160⟩,⟨Z1012,Z4916,Z1012,Z1012⟩,⟨(R (R Z1923 u69 69) u117 117),Z5674,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2676,Z6570,Z2676,Z2676⟩⟩,⟨⟨Z316,Z3830,(R (R Z7392 u55 55) u119 119),Z316⟩,⟨(R u32 Z1219 32),Z5139,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2130 u121 121),Z5816,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z2997 u121 121),(R Z6731 u74 74),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z557,Z4172,Z7773,Z557⟩,⟨(R u32 Z1520 32),Z5267,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),(R (R Z6014 u55 55) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3166,(R Z6903 u74 74),Z3166,Z3166⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4743,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5409,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u112 Z2434 112),(R Z6182 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3393,Z7025,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z186,Z3651,(R Z7259 u74 74),Z186⟩,⟨(R Z1040 u92 92),Z5002,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1973 u98 98),Z5706,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2754,Z6608,Z2754,Z2754⟩⟩,⟨⟨(R Z349 u69 69),Z3861,Z7545,(R Z349 u69 69)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5164,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2183 u98 98),Z5848,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3043,Z6771,Z3043,Z3043⟩⟩,⟨⟨Z591,Z4333,Z7802,Z591⟩,⟨(R u96 Z1558 96),Z5305,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2326,Z6052,Z2326,Z2326⟩,⟨(R Z3233 u55 55),Z6926,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z920,Z4771,Z920,Z920⟩,⟨Z1801,Z5501,Z1801,Z1801⟩,⟨(R u112 Z2475 112),(R Z6224 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3437,(R Z7048 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z251,Z3703,(R Z7284 u74 74),Z251⟩,⟨(R u85 Z1125 85),Z5062,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2021,Z5748,Z2021,Z2021⟩,⟨(R Z2785 u117 117),Z6650,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z383,Z3880,Z7598,Z383⟩,⟨Z1377,Z5205,Z1377,Z1377⟩,⟨Z2217,Z5869,Z2217,Z2217⟩,⟨Z3080,Z6857,Z3080,Z3080⟩⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z4533,(R (R Z7819 u55 55) u119 119),(R u13 (R Z640 u9 9) 13)⟩,⟨(R u96 Z1601 96),Z5358,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),Z6093,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6963,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z958 u51 51),Z4820,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1828,Z5560,Z1828,Z1828⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z6288,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩,⟨Z3491,Z7094,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3539,Z7162,(R u65 Z116 65)⟩,⟨Z991,Z4879,Z991,Z991⟩,⟨Z1874,Z5622,Z1874,Z1874⟩,⟨(R (R Z2650 u50 50) u51 51),Z6418,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R Z295 u69 69),Z3793,(R (R Z7373 u55 55) u119 119),(R Z295 u69 69)⟩,⟨(R u85 Z1186 85),Z5105,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2067 112),Z5786,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2984,Z6715,Z2984,Z2984⟩⟩,⟨⟨Z519,Z4049,Z7622,Z519⟩,⟨(R u32 Z1431 32),Z5253,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),Z5966,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3131 u57 57),Z6887,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u13 Z740 13),Z4693,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u96 Z1649 96),Z5391,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),Z6152,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3351,Z7013,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z172,Z3619,(R Z7207 u74 74),Z172⟩,⟨Z1018,Z4929,Z1018,Z1018⟩,⟨Z1934,Z5684,Z1934,Z1934⟩,⟨Z2680,Z6582,Z2680,Z2680⟩⟩,⟨⟨(R Z323 u3 3),Z3847,Z7493,(R Z323 u3 3)⟩,⟨(R u96 Z1235 96),Z5143,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,Z5826,Z2136,Z2136⟩,⟨Z3009,Z6742,Z3009,Z3009⟩⟩,⟨⟨(R Z561 u73 73),Z4205,Z7781,(R Z561 u73 73)⟩,⟨(R u32 Z1530 32),Z5274,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),Z6022,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3179,(R Z6910 u74 74),Z3179,Z3179⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4751,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1765,Z5413,Z1765,Z1765⟩,⟨(R u48 Z2456 48),(R Z6202 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3399,Z7029,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z190,Z3663,(R Z7264 u74 74),Z190⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5016,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1977,Z5714,Z1977,Z1977⟩,⟨Z2773,(R (R Z6615 u55 55) u119 119),Z2773,Z2773⟩⟩,⟨⟨Z354,Z3866,Z7552,Z354⟩,⟨Z1322,Z5183,Z1322,Z1322⟩,⟨(R (R Z2187 u74 74) u98 98),Z5852,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R Z3047 u121 121),Z6797,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z616 u92 92),Z4361,Z7806,(R Z616 u92 92)⟩,⟨(R u32 Z1573 32),Z5327,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2338,Z6073,Z2338,Z2338⟩,⟨(R Z3258 u119 119),Z6930,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z924,Z4775,Z924,Z924⟩,⟨Z1812,Z5513,Z1812,Z1812⟩,⟨(R u112 Z2479 112),Z6238,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3445,(R Z7052 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z262,Z3710,(R (R (R Z7289 u55 55) u74 74) u119 119),Z262⟩,⟨(R u85 Z1129 85),Z5067,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2027 u119 119),Z5757,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2866,Z6662,Z2866,Z2866⟩⟩,⟨⟨Z392,Z3885,Z7605,Z392⟩,⟨(R Z1382 u25 25),Z5224,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2224,Z5874,Z2224,Z2224⟩,⟨(R Z3100 u92 92),Z6862,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u13 Z676 13),Z4577,(R (R Z7827 u55 55) u119 119),(R u13 Z676 13)⟩,⟨(R u96 Z1605 96),Z5363,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),Z6098,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3319,(R (R Z6967 u55 55) u119 119),Z3319,Z3319⟩⟩,⟨⟨Z967,Z4828,Z967,Z967⟩,⟨Z1837,Z5564,Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z6368,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3498,Z7138,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3566,Z7166,(R u65 Z126 65)⟩,⟨Z996,Z4889,Z996,Z996⟩,⟨Z1891,Z5636,Z1891,Z1891⟩,⟨Z2664,Z6430,Z2664,Z2664⟩⟩,⟨⟨Z299,Z3800,(R (R Z7379 u55 55) u119 119),Z299⟩,⟨(R u32 Z1203 32),Z5122,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2074 112),Z5801,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2988,Z6723,Z2988,Z2988⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4121,Z7626,(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5259,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2259 48),Z5994,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3153 u117 117) u121 121),Z6894,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z749,Z4713,Z749,Z749⟩,⟨(R u96 Z1656 96),Z5396,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2409 48),(R (R Z6156 u55 55) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3372,Z7017,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z177,Z3635,(R Z7219 u74 74),Z177⟩,⟨Z1025,Z4941,Z1025,Z1025⟩,⟨Z1948,Z5694,Z1948,Z1948⟩,⟨Z2734,Z6590,Z2734,Z2734⟩⟩,⟨⟨Z333,Z3852,Z7499,Z333⟩,⟨(R u96 Z1242 96),Z5147,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2146,Z5832,Z2146,Z2146⟩,⟨(R (R Z3023 u51 51) u57 57),Z6747,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z567,Z4225,Z7788,Z567⟩,⟨(R u32 Z1534 32),Z5286,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2306,(R Z6034 u74 74),Z2306,Z2306⟩,⟨Z3184,(R Z6914 u74 74),Z3184,Z3184⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4757,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5417,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),(R Z6210 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3424,Z7034,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3672,(R Z7271 u74 74),(R u1 Z195 1)⟩,⟨Z1095,Z5037,Z1095,Z1095⟩,⟨Z1999,Z5735,Z1999,Z1999⟩,⟨Z2777,Z6626,Z2777,Z2777⟩⟩,⟨⟨Z366,Z3871,Z7558,Z366⟩,⟨(R Z1330 u25 25),Z5189,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2199,Z5860,Z2199,Z2199⟩,⟨Z3052,Z6812,Z3052,Z3052⟩⟩,⟨⟨(R u13 Z622 13),Z4449,Z7811,(R u13 Z622 13)⟩,⟨(R u32 Z1577 32),Z5336,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2345 u77 77),Z6078,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R Z3262 u119 119),Z6951,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z929,Z4781,Z929,Z929⟩,⟨Z1817,Z5534,Z1817,Z1817⟩,⟨(R u112 Z2483 112),Z6258,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3454,Z7063,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3759,Z7312,(R Z269 u2 2)⟩,⟨Z1138,Z5071,Z1138,Z1138⟩,⟨(R u48 Z2038 48),Z5765,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2890 u119 119),(R (R Z6676 u55 55) u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z404,Z3954,Z7609,Z404⟩,⟨(R u89 Z1401 89),Z5231,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2229,Z5934,Z2229,Z2229⟩,⟨Z3105,Z6869,Z3105,Z3105⟩⟩,⟨⟨(R u13 Z680 13),Z4613,Z7836,(R u13 Z680 13)⟩,⟨(R u32 Z1627 32),Z5371,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2377 112),Z6106,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3323,Z7001,Z3323,Z3323⟩⟩,⟨⟨Z972,Z4846,Z972,Z972⟩,⟨Z1852,Z5574,Z1852,Z1852⟩,⟨(R u113 Z2603 113),Z6378,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3506,Z7145,Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39565 ok39565)
