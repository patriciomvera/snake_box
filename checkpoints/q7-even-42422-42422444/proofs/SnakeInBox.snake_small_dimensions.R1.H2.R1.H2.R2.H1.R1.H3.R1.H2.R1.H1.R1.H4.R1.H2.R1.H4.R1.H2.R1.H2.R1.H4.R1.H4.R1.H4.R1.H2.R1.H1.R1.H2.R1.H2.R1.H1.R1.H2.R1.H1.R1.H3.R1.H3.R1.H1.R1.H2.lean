import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s19475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7748299120674179547148) (lf 57349) (lf 57349)) (node (lf 3825655833) (lf 945866977925742642) (lf 3825655833) (lf 3825655833)) (lf 62129453998121) (lf 810737553325326360)) (node (node (lf 43433863667727) (lf 675618011981463566) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564861) (lf 115455969525842) (lf 1564861) (lf 1564861)) (lf 66528440393833) (lf 963869287243235380)) (node (node (lf 6107160605) (lf 1098959680723894292) (lf 6107160605) (lf 6107160605)) (lf 44535388872717) (lf 3457297) (lf 6862963500321660567580)) (node (node (lf 7315234829) (lf 9224317875248083648534) (lf 7315234829) (lf 7315234829)) (lf 135804116066455) (lf 3162451) (lf 639585917232857096))) (node (node (node (lf 1543577607) (lf 909804095509151756) (lf 1543577607) (lf 1543577607)) (node (lf 1531963) (lf 137447141638194) (lf 1531963) (lf 1531963)) (lf 139654084772014) (lf 963859940924637212)) (node (node (lf 82209907429036952849055752) (lf 78072305303566) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1459212463588810756) (lf 1702429936633724986) (lf 954865386523361338)) (node (node (lf 86441664369572614550765582) (lf 7748542319452104507412) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 5436465229) (lf 3440925) (lf 8043591150937750011934)) (node (node (lf 7583703087) (lf 945863679390810150) (lf 7583703087) (lf 7583703087)) (lf 6107586635) (lf 3514795) (lf 882780298319020040))) (node (node (node (lf 110512261243017) (lf 7748515293456293724172) (lf 110512261243017) (lf 110512261243017)) (node (lf 8389107765) (lf 9224317900536851087428) (lf 8389107765) (lf 8389107765)) (lf 68727597867093) (lf 837761900606865448)) (node (node (lf 116558702772373) (lf 909805197034340366) (lf 116558702772373) (lf 116558702772373)) (lf 117661167575234) (lf 17114816759) (lf 963883583041880142)) (node (node (lf 160532187676676) (lf 891795194289373206) (lf 160532187676676) (lf 160532187676676)) (lf 1089988771796639938) (lf 3260715) (lf 7822230229749414133804)) (node (node (lf 168228903354419) (lf 1098989367538040870) (lf 168228903354419) (lf 168228903354419)) (lf 1679517) (lf 3424633) (lf 882780300735184904))) (node (node (node (lf 9887797121271134789636) (lf 945832894541742092) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 4228341791) (lf 1098987168515031110) (lf 4228341791) (lf 4228341791)) (lf 9298276040562678857908) (lf 1144008874291871788)) (node (node (lf 117658348617879) (lf 81367216209940) (lf 117658348617879) (lf 117658348617879)) (lf 1486237360290627659) (lf 3326211) (lf 1144034163059310682)) (node (node (lf 7046766601) (lf 882787997316579350) (lf 7046766601) (lf 7046766601)) (lf 134704470319253) (lf 3506497) (lf 115454224154657)) (node (node (lf 65424767508531) (lf 1126034055449444390) (lf 65424767508531) (lf 65424767508531)) (lf 1990891) (lf 3359103) (lf 1107960283043528712)))) (node (node (node (node (lf 13020446858) (lf 9076464693983683182604) (lf 13020446858) (lf 13020446858)) (node (lf 8120639529) (lf 1107996566926999602) (lf 8120639529) (lf 8120639529)) (lf 68727060930637) (lf 981891931351760920)) (node (node (lf 113810124972175) (lf 675618016410648590) (lf 113810124972175) (lf 113810124972175)) (node (lf 1548465) (lf 1126015363751706706) (lf 1548465) (lf 1548465)) (lf 113643749955258445950812216) (lf 1080962877555081268)) (node (node (lf 155037179559964) (lf 7453367392674450538516) (lf 155037179559964) (lf 155037179559964)) (lf 13758980237) (lf 3211543) (lf 6862999529118679597084)) (node (node (lf 11812577420) (lf 1125982378402840598) (lf 11812577420) (lf 11812577420)) (lf 135254360244374) (lf 3293523) (lf 9076437670186895654920))) (node (node (node (lf 2617368583) (lf 1098955282677284876) (lf 2617368583) (lf 2617368583)) (node (lf 8254873651) (lf 891820485607211076) (lf 8254873651) (lf 8254873651)) (lf 13577380161132188991536) (lf 1134996726765027356)) (node (node (lf 96766755192972) (lf 1125977980355887118) (lf 96766755192972) (lf 96766755192972)) (lf 1026932878649893058) (lf 9372081034555501134010) (lf 981891933633462330)) (node (node (lf 12751986830) (lf 9224281845351552991252) (lf 12751986830) (lf 12751986830)) (lf 5436448785) (lf 3359007) (lf 7600896314765679738910)) (node (node (lf 7583703057) (lf 1107993268392067110) (lf 7583703057) (lf 7583703057)) (lf 16846119123) (lf 3342701) (lf 74773770321928))) (node (node (node (lf 109962438312073) (lf 9076680866765797359628) (lf 109962438312073) (lf 109962438312073)) (node (lf 12685107381) (lf 1098986069003436100) (lf 12685107381) (lf 12685107381)) (lf 1675407239156768820) (lf 783720904101576748)) (node (node (lf 1237015) (lf 9224317870850037137422) (lf 1237015) (lf 1237015)) (lf 57729259987013) (lf 1056895) (lf 981901280086278228)) (node (node (lf 30239321546759) (lf 82470620151830) (lf 30239321546759) (lf 30239321546759)) (lf 48933972369477) (lf 3522863) (lf 8043618180232095678508)) (node (node (lf 4094074931) (lf 115455969345574) (lf 4094074931) (lf 4094074931)) (lf 6376087631) (lf 3219847) (lf 891787499989942280))) (node (node (node (lf 918820095555379338) (lf 1098955282677825548) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8523341855) (lf 9224471024023693590598) (lf 8523341855) (lf 8523341855)) (lf 8523800663) (lf 954870335063883822)) (node (node (lf 1253401) (lf 945837291111497748) (lf 1253401) (lf 1253401)) (lf 120410282221707) (lf 3547567) (lf 6862900443329807499280)) (node (node (lf 11812544648) (lf 9224254824853300346902) (lf 11812544648) (lf 11812544648)) (lf 134704470204565) (lf 3227973) (lf 1108000964973576225)) (node (node (lf 65424633258023) (lf 945863679390810162) (lf 65424633258023) (lf 65424633258023)) (lf 1990819) (lf 774708755769425936) (lf 639588116256112652)))) (node (node (node (node (lf 4630585349) (lf 7748308127873434304524) (lf 4630585349) (lf 4630585349)) (node (lf 12416639129) (lf 1098993765584617522) (lf 12416639129) (lf 12416639129)) (lf 1639371844329504812) (lf 783715955829489692)) (node (node (lf 783713206245908618) (lf 909805195020779534) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1630403) (lf 1108019656671527016) (lf 1630403) (lf 1630403)) (lf 136905708437688) (lf 837769597188259894)) (node (node (lf 1946329101) (lf 9002893894868871446548) (lf 1946329101) (lf 1946329101)) (lf 12322848423588720623686) (lf 3424537) (lf 7527046288075924013086)) (node (node (lf 3154436111) (lf 111055640870950) (lf 3154436111) (lf 3154436111)) (lf 5973401625) (lf 3473749) (lf 666607518621007880))) (node (node (node (lf 4765048839) (lf 891789696731332620) (lf 4765048839) (lf 4765048839)) (node (lf 137451705696443) (lf 909834884116725828) (lf 137451705696443) (lf 137451705696443)) (lf 1974448) (lf 837759151492251678)) (node (node (lf 46731190542357) (lf 882783599270068238) (lf 46731190542357) (lf 46731190542357)) (lf 43435608825863) (lf 68727732084845) (lf 1135009371618508858)) (node (node (lf 270361) (lf 1098959680724336660) (lf 270361) (lf 270361)) (lf 1728595) (lf 3260709) (lf 9297996769550045495326)) (node (node (lf 16174686383) (lf 108858631045158) (lf 16174686383) (lf 16174686383)) (lf 1794261) (lf 3482023) (lf 1125974681820905480))) (node (node (node (lf 111060205011083) (lf 891789699281633292) (lf 111060205011083) (lf 111060205011083)) (node (lf 12685058221) (lf 9224480030123436720196) (lf 12685058221) (lf 12685058221)) (lf 139104933028021) (lf 918828892922937388)) (node (node (lf 47832446984199) (lf 1125977980356329486) (lf 47832446984199) (lf 47832446984199)) (lf 110514274869385) (lf 3162371) (lf 1080981571400237142)) (node (node (lf 3154436103) (lf 945838390623223830) (lf 3154436103) (lf 3154436103)) (lf 64327135043605) (lf 3309875) (lf 8043618181331607306286)) (node (node (lf 7852171285) (lf 7248609318) (lf 7852171285) (lf 7852171285)) (lf 8523604047) (lf 3342715) (lf 9002920909869565952008))) (node (node (node (lf 1171471) (lf 9224470992137856385036) (lf 1171471) (lf 1171471)) (node (lf 17114325179) (lf 1098989367538286666) (lf 17114325179) (lf 17114325179)) (lf 140204444672215) (lf 1135002774548742190)) (node (node (lf 84628054252200188107194376) (lf 1107966880112754708) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 8634058124478159274122) (lf 3244301) (lf 6715326495137909162008)) (node (node (lf 19998818348) (lf 9002902903167637831702) (lf 19998818348) (lf 19998818348)) (lf 47834326425623) (lf 3162443) (lf 7231754255613330292744)) (node (node (lf 135802102669463) (lf 1107993268392067122) (lf 135802102669463) (lf 135802102669463)) (lf 974953) (lf 918823943845543952) (lf 639588120148426764)))) (node (node (node (node (lf 172037) (lf 9224047653772882788364) (lf 172037) (lf 172037)) (node (lf 16711622837) (lf 134148204068914) (lf 16711622837) (lf 16711622837)) (lf 16174932143) (lf 900809546141335580)) (node (node (lf 82208726765350394861289480) (lf 1098956382188912654) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 46734412161093) (lf 69827377979483) (lf 981891933365026870)) (node (node (lf 12684861581) (lf 891794097328144404) (lf 12684861581) (lf 12684861581)) (lf 113813078204559) (lf 3293467) (lf 9150359766565317345310)) (node (node (lf 104465417232526) (lf 135247849472038) (lf 104465417232526) (lf 104465417232526)) (lf 8120901705) (lf 3375457) (lf 675614717875765256))) (node (node (node (lf 79791760605864921497911300) (lf 76973062111244) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4094124085) (lf 945863680867319876) (lf 4094124085) (lf 4094124085)) (lf 16846348531) (lf 981874339568369694)) (node (node (lf 10182981059645553156100) (lf 7453376396575170412558) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 5302181895) (lf 16980599029) (lf 981896879892283468)) (node (node (lf 3557138437) (lf 1125981278891245588) (lf 3557138437) (lf 3557138437)) (lf 185823505596499) (lf 3424553) (lf 9298077834343338311710)) (node (node (lf 11879653521) (lf 1126008766681628710) (lf 11879653521) (lf 11879653521)) (lf 1745101) (lf 3309941) (lf 1107960283043086344))) (node (node (node (lf 24740957888517) (lf 909804097791148044) (lf 24740957888517) (lf 24740957888517)) (node (lf 16980091053) (lf 9224281872839343685702) (lf 16980091053) (lf 16980091053)) (lf 9298276040563618513076) (lf 981879287706239020)) (node (node (lf 100615985504407) (lf 7305586274501646270484) (lf 100615985504407) (lf 100615985504407)) (lf 13490503816) (lf 3260675) (lf 1080983770423492698)) (node (node (lf 3288670247) (lf 1125982378402398230) (lf 3288670247) (lf 3288670247)) (lf 16443416787) (lf 3350935) (lf 9298140900131284402234)) (node (node (lf 134153036562613) (lf 134148204101670) (lf 134153036562613) (lf 134153036562613)) (lf 1925349) (lf 3441021) (lf 945830695786921992))) (node (node (node (lf 43432789811215) (lf 7305577264003856629774) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819226783) (lf 1107996566927278154) (lf 12819226783) (lf 12819226783)) (lf 1144050661371822294) (lf 918833290969448500)) (node (node (lf 101165338640532) (lf 909808493555761172) (lf 101165338640532) (lf 101165338640532)) (lf 59928551710789) (lf 3244303) (lf 6862900449926877265948)) (node (node (lf 401453) (lf 9076707893861119770646) (lf 401453) (lf 401453)) (lf 103367511432038939215052822) (lf 3293515) (lf 9224002615577585745928)) (node (node (lf 135252279746710) (lf 108858631045170) (lf 135252279746710) (lf 135252279746710)) (lf 974887) (lf 981891930814890000) (lf 666609713215078412))))) (node (node (node (node (node (lf 17314136068) (lf 666609717644263436) (lf 17314136068) (lf 17314136068)) (node (lf 8120639543) (lf 111057654333490) (lf 8120639543) (lf 8120639543)) (lf 2056427) (lf 837759151089598488)) (node (node (lf 9961593105864873598982) (lf 675618012786769934) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1564857) (lf 1098993765584797778) (lf 1564857) (lf 1564857)) (lf 66528440393817) (lf 963877534721294388)) (node (node (lf 6107389981) (lf 1107966880112853012) (lf 6107389981) (lf 6107389981)) (lf 59928551661581) (lf 3490065) (lf 7527046286976412385308)) (node (node (lf 7315234829) (lf 82470620692502) (lf 7315234829) (lf 7315234829)) (lf 135254360342726) (lf 3195219) (lf 7231763262812585050120))) (node (node (node (lf 2617319431) (lf 945832893064986636) (lf 2617319431) (lf 2617319431)) (node (lf 4228341811) (lf 1126034055449444402) (lf 4228341811) (lf 4228341811)) (lf 131957100495022) (lf 981874339434151964)) (node (node (lf 79724190736521) (lf 78072573739022) (lf 79724190736521) (lf 79724190736521)) (lf 1459212463857246212) (lf 140204578857147) (lf 963872585778118714)) (node (node (lf 105014031999119) (lf 909808495569223700) (lf 105014031999119) (lf 105014031999119)) (lf 5436465225) (lf 3473693) (lf 6863008537417445982238)) (node (node (lf 3288703017) (lf 107759119400998) (lf 3288703017) (lf 3288703017)) (lf 8255135827) (lf 3539297) (lf 891787497707978760))) (node (node (node (lf 92369178460297) (lf 882782499758440460) (lf 92369178460297) (lf 92369178460297)) (node (lf 4094009373) (lf 107759388131396) (lf 4094009373) (lf 4094009373)) (lf 68727597867061) (lf 954855490918711336)) (node (node (lf 116560313385109) (lf 9076707889463073259534) (lf 116560313385109) (lf 116560313385109)) (lf 117661570228418) (lf 17114816703) (lf 981897979403911246)) (node (node (lf 30239724216359) (lf 909809593067290646) (lf 30239724216359) (lf 30239724216359)) (lf 1089990970819895490) (lf 3309867) (lf 9150395803058917769260)) (node (node (lf 168229171789875) (lf 1107996566926999590) (lf 168229171789875) (lf 168229171789875)) (lf 2072733) (lf 3449251) (lf 9076680864566774104072))) (node (node (node (lf 86321394720907) (lf 945832894810177548) (lf 86321394720907) (lf 86321394720907)) (node (lf 4228309039) (lf 1107994367903989830) (lf 4228309039) (lf 4228309039)) (lf 2023543) (lf 810743601377476654)) (node (node (lf 117659959230615) (lf 882786895388786708) (lf 117659959230615) (lf 117659959230615)) (lf 181424653697099) (lf 3350935) (lf 1135039058432458864)) (node (node (lf 89464347826477860678582280) (lf 882787997585014806) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 16443416773) (lf 3522881) (lf 6979633185)) (node (node (lf 34638307680295) (lf 1126035154961088550) (lf 34638307680295) (lf 34638307680295)) (lf 1925315) (lf 3383707) (lf 1125974681821446152)))) (node (node (node (node (lf 872488965) (lf 9224038646573628030988) (lf 872488965) (lf 872488965)) (node (lf 8120639513) (lf 1126010965704917042) (lf 8120639513) (lf 8120639513)) (lf 68727060930605) (lf 734173611149213724)) (node (node (lf 113811198713999) (lf 78068681326606) (lf 113811198713999) (lf 113811198713999)) (node (lf 1515697) (lf 134148204101736) (lf 1515697) (lf 1515697)) (lf 113643749955258445145505848) (lf 1116991674574110772)) (node (node (lf 155037179789340) (lf 7748515297854340235284) (lf 155037179789340) (lf 155037179789340)) (lf 13758931085) (lf 3277079) (lf 8043591149838238384156)) (node (node (lf 12617883788) (lf 1125982378402873366) (lf 12617883788) (lf 12617883788)) (lf 1108003719927611542) (lf 3342675) (lf 9224011622776840503304))) (node (node (node (lf 4764852231) (lf 1107962482066243596) (lf 4764852231) (lf 4764852231)) (node (lf 8254873651) (lf 9224263857341322543172) (lf 8254873651) (lf 8254873651)) (lf 13577380161132188794928) (lf 1144003926019784732)) (node (node (lf 96766755176584) (lf 7305793436785970806798) (lf 96766755176584) (lf 96766755176584)) (lf 1026937276696404162) (lf 9298289549712696230074) (lf 1080966176089964602)) (node (node (lf 104464276177038) (lf 945837292588253204) (lf 104464276177038) (lf 104464276177038)) (lf 7583965257) (lf 3522847) (lf 7822257243650597011486)) (node (node (lf 11879702701) (lf 1126007667169984550) (lf 11879702701) (lf 11879702701)) (lf 16846119115) (lf 3285391) (lf 74774038757384))) (node (node (node (lf 9597722763) (lf 9224254819355742208012) (lf 9597722763) (lf 9597722763)) (node (lf 12685107373) (lf 1107993268392394820) (lf 12685107373) (lf 12685107373)) (lf 1675405039931916340) (lf 810742501865848876)) (node (node (lf 30238650327047) (lf 78072574181390) (lf 30238650327047) (lf 30238650327047)) (lf 40136939708425) (lf 1056893) (lf 1135023665269669972)) (node (node (lf 3691323431) (lf 1107967979624382486) (lf 3691323431) (lf 3691323431)) (lf 64327135158341) (lf 3162419) (lf 9150539918246993887276)) (node (node (lf 3557187605) (lf 1098993765584617510) (lf 3557187605) (lf 3557187605)) (lf 6376054863) (lf 3244411) (lf 9224263824355973709832))) (node (node (node (lf 918828891648401546) (lf 1107962482066784268) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819325111) (lf 945866979402203210) (lf 12819325111) (lf 12819325111)) (lf 8523800631) (lf 963877534318641198)) (node (node (lf 84628054144109948558278664) (lf 81370840088596) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 8634058124478226456770) (lf 3211529) (lf 7526983229984559317008)) (node (node (lf 12349415560) (lf 7453376400973216923670) (lf 12349415560) (lf 12349415560)) (lf 1098995421161226388) (lf 3260741) (lf 5239505895649074839560)) (node (node (lf 65424633258007) (lf 107759119401010) (lf 65424633258007) (lf 65424633258007)) (lf 1089999767986520226) (lf 810737552788455440) (lf 7231763265011608305676)))) (node (node (node (node (lf 1409392645) (lf 675616916899020812) (lf 1409392645) (lf 1409392645)) (node (lf 16711622839) (lf 1108000964973576242) (lf 16711622839) (lf 16711622839)) (lf 1639378441399271468) (lf 810737553593761820)) (node (node (lf 927828394321764490) (lf 945833992576614414) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1663171) (lf 1126035154961088616) (lf 1663171) (lf 1663171)) (lf 16712122552) (lf 954870335600754742)) (node (node (lf 10478020867438799912972) (lf 9076680871163843870740) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 12322848423588720623630) (lf 3195163) (lf 7600833264370896437278)) (node (node (lf 11142112670088899641358) (lf 115454224252966) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 5973385289) (lf 3359063) (lf 9224038644374604775432))) (node (node (node (lf 1122313) (lf 909804095509250060) (lf 1122313) (lf 1122313)) (node (lf 16778756283) (lf 9002920942854914785348) (lf 16778756283) (lf 16778756283)) (lf 16577896691) (lf 878304192522305566)) (node (node (lf 46731190509573) (lf 882783599538503694) (lf 46731190509573) (lf 46731190509573)) (lf 5839069255) (lf 14020102025499227619388) (lf 1144016570873266234)) (node (node (lf 270353) (lf 1107966880113295380) (lf 270353) (lf 270353)) (lf 50033618231379) (lf 3309861) (lf 9371783745845017919518)) (node (node (lf 11879686313) (lf 108858899480614) (lf 11879686313) (lf 11879686313)) (lf 1794253) (lf 3506545) (lf 882780298319118344))) (node (node (node (lf 1155085) (lf 9002902897670079692812) (lf 1155085) (lf 1155085)) (node (lf 12685058205) (lf 7748542346939895201862) (lf 12685058205) (lf 12685058205)) (lf 136905641205973) (lf 927836092177694764)) (node (node (lf 10256632915856673923078) (lf 1125977980356362254) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 13490503876) (lf 3195139) (lf 1135024764781297750)) (node (node (lf 3691307015) (lf 82470351814678) (lf 3691307015) (lf 3691307015)) (lf 12544308436063486623764) (lf 3326259) (lf 8043618184630142189620)) (node (node (lf 134702591025301) (lf 134148204068902) (lf 134702591025301) (lf 134702591025301)) (lf 6375989279) (lf 3375485) (lf 9076707886164538376200))) (node (node (node (lf 17043571204103) (lf 666610812726706190) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819292335) (lf 1107996566927245386) (lf 12819292335) (lf 12819292335)) (lf 140204444672183) (lf 819754099167117364)) (node (node (lf 84122774184073) (lf 1125981278890672148) (lf 84122774184073) (lf 84122774184073)) (lf 1679437) (lf 3293453) (lf 6346391615862070296604)) (node (node (lf 19998916652) (lf 9224263832052555104278) (lf 19998916652) (lf 19998916652)) (lf 65426781003799) (lf 3195211) (lf 7748263089678137262088)) (node (node (lf 104465954168982) (lf 1126007667169984562) (lf 104465954168982) (lf 104465954168982)) (lf 860231) (lf 954870333050617872) (lf 9002650696090946486284)))) (node (node (node (node (lf 4630683653) (lf 76969169698828) (lf 4630683653) (lf 4630683653)) (node (lf 12416524441) (lf 135247849914418) (lf 12416524441) (lf 12416524441)) (lf 17114685647) (lf 918823944650850332)) (node (node (lf 82209907356971112272592904) (lf 1107963581577871374) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1459212463857270853) (lf 69827377979451) (lf 900822190994817082)) (node (node (lf 1302559) (lf 9002902902068126203924) (lf 1302559) (lf 1302559)) (lf 13893197967) (lf 3326235) (lf 9297933719155262193694)) (node (node (lf 1450033) (lf 137447141163046) (lf 1450033) (lf 1450033)) (lf 8120901657) (lf 3408225) (lf 9076473698983914684424))) (node (node (node (lf 92919001391241) (lf 1098955282677383180) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094124077) (lf 945863681135755332) (lf 4094124077) (lf 4094124077)) (lf 16577880275) (lf 1134996726899245086)) (node (node (lf 99516339658901) (lf 891790798524825614) (lf 99516339658901) (lf 99516339658901)) (lf 5839052807) (lf 2089087) (lf 1080976071694614604)) (node (node (lf 160532187676712) (lf 9224470996535902896148) (lf 160532187676712) (lf 160532187676712)) (lf 120410953392339) (lf 3162411) (lf 9298086841542593069086)) (node (node (lf 16174686377) (lf 945866977925742630) (lf 16174686377) (lf 16174686377)) (lf 2072789) (lf 3342709) (lf 1125974681821003784))) (node (node (node (lf 42333143932933) (lf 9002920912068589207564) (lf 42333143932933) (lf 42333143932933)) (node (lf 1564735) (lf 945864780378947654) (lf 1564735) (lf 1564735)) (lf 9298276040563618382004) (lf 1080958479508570156)) (node (node (lf 118208171548823) (lf 7453160227091591118868) (lf 118208171548823) (lf 118208171548823)) (lf 13490487432) (lf 3285391) (lf 1117012565295038554)) (node (node (lf 3825541159) (lf 7305793441184017317910) (lf 3825541159) (lf 3825541159)) (lf 14295916693) (lf 3408193) (lf 1107967980363235350)) (node (node (lf 134152768102548) (lf 135247849947174) (lf 134152768102548) (lf 134152768102548)) (lf 1990885) (lf 3473789) (lf 9002956938666584981512))) (node (node (node (lf 43433863553039) (lf 666610817155891214) (lf 43433863553039) (lf 43433863553039)) (node (lf 17114325167) (lf 9076897073632771997770) (lf 17114325167) (lf 17114325167)) (lf 1144050661371822262) (lf 927840490224205876)) (node (node (lf 101165338640520) (lf 945837291111596052) (lf 101165338640520) (lf 101165338640520)) (lf 42336231399437) (lf 3293455) (lf 7526983236581629083676)) (node (node (lf 7315267629) (lf 9224281846451064619030) (lf 7315267629) (lf 7315267629)) (lf 135804116164807) (lf 3342667) (lf 5460875831733246869512)) (node (node (lf 135252682399894) (lf 108858899480626) (lf 135252682399894) (lf 135252682399894)) (lf 581671) (lf 1134996725959720976) (lf 666609714020384780))))) (node (node (node (node (node (lf 1335435) (lf 666609717912698892) (lf 1335435) (lf 1335435)) (node (lf 3825639465) (lf 111057922768946) (lf 3825639465) (lf 3825639465)) (lf 1925323) (lf 878304192119652376)) (node (node (lf 87420906365067) (lf 7305586271203111387150) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564849) (lf 1108000964973756498) (lf 1564849) (lf 1564849)) (lf 66528440393785) (lf 981883685752750132)) (node (node (lf 6107389983) (lf 1125981278890770452) (lf 6107389983) (lf 6107389983)) (lf 13758980293) (lf 3277077) (lf 7600833263271384809500)) (node (node (lf 103365905588364) (lf 1098960780235964438) (lf 103365905588364) (lf 103365905588364)) (lf 118211594469526) (lf 3227987) (lf 7748272096877392019464))) (node (node (node (lf 4764803079) (lf 76972793577484) (lf 4764803079) (lf 4764803079)) (node (lf 516155) (lf 7748524331441874059332) (lf 516155) (lf 516155)) (lf 139653681889454) (lf 1080953531236483100)) (node (node (lf 97316510998665) (lf 1098956382189010958) (lf 97316510998665) (lf 97316510998665)) (lf 125907840344261) (lf 140204578660539) (lf 963877535123947578)) (node (node (lf 10671538318) (lf 909808495837659156) (lf 10671538318) (lf 10671538318)) (lf 5436465169) (lf 3490077) (lf 8043600158137004769310)) (node (node (lf 3288702993) (lf 107759387836454) (lf 3288702993) (lf 3288702993)) (lf 8255135819) (lf 3178861) (lf 909801896485896200))) (node (node (node (lf 109961364504713) (lf 882782500026875916) (lf 109961364504713) (lf 109961364504713)) (node (lf 8389107757) (lf 1107993268392362052) (lf 8389107757) (lf 8389107757)) (lf 66528305913909) (lf 981877088682983464)) (node (node (lf 116560313417877) (lf 945833994053369870) (lf 116560313417877) (lf 116560313417877)) (lf 1646665) (lf 17114783935) (lf 963886881576763476)) (node (node (lf 25841275035655) (lf 945838390623125526) (lf 25841275035655) (lf 25841275035655)) (lf 1089990970954113218) (lf 3326251) (lf 9297969755648862617644)) (node (node (lf 168229171806259) (lf 1126010965704917030) (lf 168229171806259) (lf 168229171806259)) (lf 1135026967093543068) (lf 3539321) (lf 9224254817156718952456))) (node (node (node (lf 112711552868493) (lf 9002956940865608237068) (lf 112711552868493) (lf 112711552868493)) (node (lf 8523341879) (lf 1126008766681907270) (lf 8523341879) (lf 8523341879)) (lf 8523817079) (lf 837765199141748782)) (node (node (lf 963870386419859607) (lf 891794094777745428) (lf 963870386419859607) (lf 963870386419859607)) (lf 181425459003467) (lf 3449251) (lf 1144052854756982908)) (node (node (lf 101166882300040) (lf 9002893895968383074326) (lf 101166882300040) (lf 101166882300040)) (lf 14295802005) (lf 3547567) (lf 8657895462)) (node (node (lf 65425170161715) (lf 891820483057057842) (lf 65425170161715) (lf 65425170161715)) (lf 1925283) (lf 3539327) (lf 9224479997138087886856)))) (node (node (node (node (lf 1409359877) (lf 675616912469835788) (lf 1409359877) (lf 1409359877)) (node (lf 12416639157) (lf 115455700910130) (lf 12416639157) (lf 12416639157)) (lf 62129722466349) (lf 756694358065217564)) (node (node (lf 113810124955787) (lf 882783596853903374) (lf 113810124955787) (lf 113810124955787)) (node (lf 104466222612656) (lf 135247849947240) (lf 104466222612656) (lf 104466222612656)) (lf 113643749955257345633878072) (lf 1135006073083625524)) (node (node (lf 155037179789342) (lf 882786897804951572) (lf 155037179789342) (lf 155037179789342)) (lf 1695823) (lf 3375385) (lf 9297996768450533867548)) (node (node (lf 1433647) (lf 107756703334438) (lf 1433647) (lf 1433647)) (lf 5973401685) (lf 3391829) (lf 666607514191822856))) (node (node (node (lf 2617434119) (lf 1125976880844161036) (lf 2617434119) (lf 2617434119)) (node (lf 1007675) (lf 7748542345840383574084) (lf 1007675) (lf 1007675)) (lf 13577380161131920359472) (lf 774708756708950046)) (node (node (lf 1220629) (lf 7453367389375915655182) (lf 1220629) (lf 1220629)) (lf 1026937276964839618) (lf 9372076526007534436538) (lf 1080971125435793466)) (node (node (lf 270367) (lf 945837292856688660) (lf 270367) (lf 270367)) (lf 5436416017) (lf 3178789) (lf 8043618172535514284062)) (node (node (lf 11879702697) (lf 909835981346619430) (lf 11879702697) (lf 11879702697)) (lf 138003407855819) (lf 3408241) (lf 1098953083654029320))) (node (node (node (lf 13624254603) (lf 7453376395475658784780) (lf 13624254603) (lf 13624254603)) (node (lf 12685107357) (lf 1126007667170312260) (lf 12685107357) (lf 12685107357)) (lf 1675407238955171892) (lf 837764099630121004)) (node (node (lf 47830836371463) (lf 1098956382189453326) (lf 47830836371463) (lf 47830836371463)) (lf 44535120437257) (lf 1056889) (lf 1144030866671910996)) (node (node (lf 2751782919) (lf 1125982378402299926) (lf 2751782919) (lf 2751782919)) (lf 46734814781461) (lf 3227955) (lf 9298113870836938735660)) (node (node (lf 7852171315) (lf 1108000964973576230) (lf 7852171315) (lf 7852171315)) (lf 8523604055) (lf 3277179) (lf 909801898499457032))) (node (node (node (lf 918828892453707914) (lf 1098955282677858316) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12819325103) (lf 945866979670638666) (lf 12819325103) (lf 12819325103)) (lf 69826975031351) (lf 981880387217866798)) (node (node (lf 84628054252200188107210772) (lf 81371108524052) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8634004080183119200394) (lf 3326217) (lf 9297870661063897497616)) (node (node (lf 101166882300040) (lf 891795196571336726) (lf 101166882300040) (lf 101166882300040)) (lf 1761367) (lf 3293509) (lf 630578717172793352)) (node (node (lf 65424633159703) (lf 107759387836466) (lf 65424633159703) (lf 65424633159703)) (lf 16443547845) (lf 837759150552727568) (lf 7305550241306580729868)))) (node (node (node (node (lf 106501) (lf 675616917167456268) (lf 106501) (lf 106501)) (node (lf 12416622761) (lf 1126015363751493682) (lf 12416622761) (lf 12416622761)) (lf 17114734799) (lf 819744752848519196)) (node (node (lf 927837190414786698) (lf 78072305205262) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1728707) (lf 1126034055449444460) (lf 1728707) (lf 1728707)) (lf 16712106168) (lf 963877534855512118)) (node (node (lf 103914386137229) (lf 9224254823753788719124) (lf 103914386137229) (lf 103914386137229)) (lf 12322848423588720590862) (lf 3244315) (lf 7822194193255813709854)) (node (node (lf 11879702671) (lf 6979731494) (lf 11879702671) (lf 11879702671)) (lf 8120901717) (lf 3539287) (lf 675614713446580232))) (node (node (node (lf 40133315338247) (lf 945832893065084940) (lf 40133315338247) (lf 40133315338247)) (node (lf 16778772667) (lf 9076707919149887209540) (lf 16778772667) (lf 16778772667)) (lf 16846332147) (lf 918823944785068062)) (node (node (lf 46732801187861) (lf 9076680867865308987406) (lf 46732801187861) (lf 46732801187861)) (lf 4899528711) (lf 14020102025499227553852) (lf 981894680869027912)) (node (node (lf 3557138473) (lf 1125981278891212820) (lf 3557138473) (lf 3557138473)) (lf 185823237144659) (lf 3326245) (lf 7822338308443889827870)) (node (node (lf 11879686289) (lf 1098987168514752550) (lf 11879686289) (lf 11879686289)) (lf 2072795) (lf 3178869) (lf 909801896485994504))) (node (node (node (lf 24740957921293) (lf 9224263826554996965388) (lf 24740957921293) (lf 24740957921293)) (node (lf 16980091061) (lf 909835983359918150) (lf 16980091061) (lf 16980091061)) (lf 136905641074869) (lf 954857689941966892)) (node (node (lf 10256777031044749778950) (lf 9224480000436622770190) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 110514207752328) (lf 3227907) (lf 1144031966183538774)) (node (node (lf 10846928735012546469894) (lf 82470620250134) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 12544308436063486509076) (lf 3359031) (lf 9150422830154240180278)) (node (node (lf 134702859460757) (lf 135247849914406) (lf 134702859460757) (lf 134702859460757)) (lf 8523603999) (lf 3391869) (lf 9224281838754483224584))) (node (node (node (lf 43431850270727) (lf 666610813532012558) (lf 43431850270727) (lf 43431850270727)) (node (lf 12819292319) (lf 1126010965705162826) (lf 12819292319) (lf 12819292319)) (lf 136905775308983) (lf 837768497676632116)) (node (node (lf 101715094462601) (lf 882786895388885012) (lf 101715094462601) (lf 101715094462601)) (lf 44535388921925) (lf 3326221) (lf 6641539521041959993372)) (node (node (lf 19998916654) (lf 909809595080851478) (lf 19998916654) (lf 19998916654)) (lf 65426780905495) (lf 3244363) (lf 630578721601978376)) (node (node (lf 135252682408119) (lf 909835981346619442) (lf 135252682408119) (lf 135252682408119)) (lf 860199) (lf 963877532305375248) (lf 9224011624975863758860)))) (node (node (node (node (lf 565253) (lf 882782497342275596) (lf 565253) (lf 565253)) (node (lf 16711622825) (lf 137447141605426) (lf 16711622825) (lf 16711622825)) (lf 17114456239) (lf 927831143905607708)) (node (node (lf 82209907429036952849072140) (lf 1125977980355788814) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11953868503918762827780) (lf 68727731871803) (lf 918836589504331834)) (node (node (lf 2080563215) (lf 9076689878363098628116) (lf 2080563215) (lf 2080563215)) (lf 13893165199) (lf 3375389) (lf 9297942726354516951070)) (node (node (lf 3288719401) (lf 891820483057057830) (lf 3288719401) (lf 3288719401)) (lf 1794139) (lf 3440993) (lf 9224047651573859532808))) (node (node (node (lf 110511187435657) (lf 1125976880844259340) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094124061) (lf 9002956971651933814852) (lf 4094124061) (lf 4094124061)) (lf 16846315731) (lf 774711505823563816)) (node (node (lf 117110136316053) (lf 891790798793261070) (lf 117110136316053) (lf 117110136316053)) (lf 118211393167559) (lf 14093889002893577273406) (lf 1117004868713644108)) (node (node (lf 160531650772996) (lf 82466727837718) (lf 160531650772996) (lf 160531650772996)) (lf 8929206034056162730178) (lf 3195179) (lf 9298239963929923944478)) (node (node (lf 16174686353) (lf 111057654333478) (lf 16174686353) (lf 16174686353)) (lf 1745053) (lf 3252619) (lf 7305793433487435923464))) (node (node (node (lf 42334217805837) (lf 9076707888363561631756) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228341815) (lf 9224317901636362715206) (lf 4228341815) (lf 4228341815)) (lf 9150688575524852891828) (lf 1116987276527599660)) (node (node (lf 118209782161559) (lf 675621314945531924) (lf 118209782161559) (lf 118209782161559)) (lf 1663051) (lf 3293443) (lf 1117012567442522202)) (node (node (lf 2751782921) (lf 7453367393773962166294) (lf 2751782921) (lf 2751782921)) (lf 134704470319301) (lf 3440961) (lf 108856349081633)) (node (node (lf 134153036538004) (lf 137447141638182) (lf 134153036538004) (lf 134153036538004)) (lf 1876163) (lf 3506557) (lf 9224317867551502254088))) (node (node (node (lf 25840603750407) (lf 666610817424326670) (lf 25840603750407) (lf 25840603750407)) (node (lf 17114325151) (lf 9224471026222716846154) (lf 17114325151) (lf 17114325151)) (lf 1117028513516011702) (lf 954862087988478004)) (node (node (lf 101165338624136) (lf 81370840186900) (lf 101165338624136) (lf 101165338624136)) (lf 59928551710733) (lf 3375377) (lf 6346436651858344083484)) (node (node (lf 368653) (lf 945838392099880982) (lf 368653) (lf 368653)) (lf 118211661586583) (lf 3359055) (lf 5534662808028219293704)) (node (node (lf 1515577) (lf 1098987168514752562) (lf 1515577) (lf 1515577)) (lf 7584161865) (lf 734172511369134104) (lf 7231790286609372577804))))) (node (node (node (node (node (lf 1597579) (lf 9002677717688710758412) (lf 1597579) (lf 1597579)) (node (lf 3825541145) (lf 1098989367538040882) (lf 3825541145) (lf 3825541145)) (lf 16846250187) (lf 981874339165716504)) (node (node (lf 96217938927759) (lf 7748308128972945932302) (lf 96217938927759) (lf 96217938927759)) (node (lf 1548473) (lf 1098993765584830546) (lf 1548473) (lf 1548473)) (lf 113643749955258445950943320) (lf 981891933230809140)) (node (node (lf 155035032076316) (lf 7305793440084505690132) (lf 155035032076316) (lf 155035032076316)) (lf 112713566560397) (lf 3293461) (lf 9297933718055750565916)) (node (node (lf 12617908397) (lf 1107967979624923158) (lf 12617908397) (lf 12617908397)) (lf 135254360342678) (lf 3277139) (lf 639585920856735752))) (node (node (node (lf 1543626759) (lf 76973062012940) (lf 1543626759) (lf 1543626759)) (node (lf 483379) (lf 891820485338775620) (lf 483379) (lf 483379)) (lf 1974385) (lf 1116982328255512604)) (node (node (lf 79724123619464) (lf 1107963581577969678) (lf 79724123619464) (lf 79724123619464)) (lf 954875284611965122) (lf 9372081034555501134042) (lf 981886984287633466)) (node (node (lf 12751986838) (lf 9002920916466635718676) (lf 12751986838) (lf 12751986838)) (lf 7583965261) (lf 3522845) (lf 9150404802561591132190)) (node (node (lf 7583703081) (lf 1098986069003108390) (lf 7583703081) (lf 7583703081)) (lf 14698569931) (lf 3244397) (lf 945830694041731080))) (node (node (node (lf 109962438246537) (lf 9002893890470824935436) (lf 109962438246537) (lf 109962438246537)) (node (lf 8389107741) (lf 1126007667170279492) (lf 8389107741) (lf 8389107741)) (lf 68727329169461) (lf 1134999476013858856)) (node (node (lf 954862087519273109) (lf 945833994321805326) (lf 954862087519273109) (lf 954862087519273109)) (lf 48933166964805) (lf 140204511772862) (lf 981901277938794580)) (node (node (lf 3154452519) (lf 82470351716374) (lf 3154452519) (lf 3154452519)) (lf 1744981) (lf 3359023) (lf 7527109346167288709164)) (node (node (lf 1482805) (lf 115455700910118) (lf 1482805) (lf 1482805)) (lf 6376087639) (lf 3187075) (lf 7453376393276635529224))) (node (node (node (lf 774704907479523466) (lf 76973062553612) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8523341871) (lf 1126008766681940038) (lf 8523341871) (lf 8523341871)) (lf 66528440148023) (lf 918829992434565166)) (node (node (lf 117659959279767) (lf 909808493555662868) (lf 117659959279767) (lf 117659959279767)) (lf 181425459019851) (lf 3482023) (lf 6346391609265000529936)) (node (node (lf 12349472937) (lf 9076680872263355498518) (lf 12349472937) (lf 12349472937)) (lf 16443416725) (lf 3178821) (lf 137447141163041)) (node (node (lf 30239992635415) (lf 909834881834975282) (lf 30239992635415) (lf 30239992635415)) (lf 1990851) (lf 734172510832263184) (lf 639588115450806284)))) (node (node (node (node (lf 73733) (lf 675616913275142156) (lf 73733) (lf 73733)) (node (lf 12416639145) (lf 115455969345586) (lf 12416639145) (lf 12416639145)) (lf 68726792233005) (lf 774708756574732316)) (node (node (lf 113811198828687) (lf 891790796242862094) (lf 113811198828687) (lf 113811198828687)) (node (lf 1614019) (lf 137447141638248) (lf 1614019) (lf 1614019)) (lf 16712122612) (lf 1144013272338382900)) (node (node (lf 1286173) (lf 882786898073387028) (lf 1286173) (lf 1286173)) (lf 43435743043599) (lf 3408153) (lf 6862963501421172195358)) (node (node (lf 4228243495) (lf 108856349179942) (lf 4228243495) (lf 4228243495)) (lf 5973401673) (lf 3424597) (lf 7305577260705321746440))) (node (node (node (lf 4764917767) (lf 882782497342373900) (lf 4764917767) (lf 4764917767)) (node (lf 12752224443) (lf 909834883848290372) (lf 12752224443) (lf 12752224443)) (lf 111225898279994892218925104) (lf 810737553727979550)) (node (node (lf 15944596496389) (lf 7748515294555805351950) (lf 15944596496389) (lf 15944596496389)) (lf 1630279) (lf 2072701) (lf 1116994973108994106)) (node (node (lf 270365) (lf 9002956945263654748180) (lf 270365) (lf 270365)) (lf 7583965201) (lf 3227941) (lf 9150422816960100646942)) (node (node (lf 11879702673) (lf 945864778902454310) (lf 11879702673) (lf 11879702673)) (lf 137453652033738) (lf 3457393) (lf 1107960283042988040))) (node (node (node (lf 13624270987) (lf 891789699013197836) (lf 13624270987) (lf 13624270987)) (node (lf 16980091067) (lf 9224471022924181962820) (lf 16980091067) (lf 16980091067)) (lf 139104933028069) (lf 900814494413422636)) (node (node (lf 47832447049751) (lf 1107963581578412046) (lf 47832447049751) (lf 47832447049751)) (lf 57729259970569) (lf 1056881) (lf 981902377450422358)) (node (node (lf 3691372583) (lf 909809593067388950) (lf 3691372583) (lf 3691372583)) (lf 64327135158293) (lf 3277107) (lf 9298276000423524368428)) (node (node (lf 64324987412501) (lf 1126015363751493670) (lf 64324987412501) (lf 64324987412501)) (lf 6376054815) (lf 3309947) (lf 909801898767892488))) (node (node (node (lf 918828892453732493) (lf 1125976880844734476) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819325087) (lf 111057923014730) (lf 12819325087) (lf 12819325087)) (lf 7986667575) (lf 981891932828155950)) (node (node (lf 84628054252200188107210760) (lf 1098959680723795988) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8634058123378647646346) (lf 3178765) (lf 6862963493724590800912)) (node (node (lf 3959808045) (lf 891795196839772182) (lf 3959808045) (lf 3959808045)) (lf 65426781003847) (lf 3342661) (lf 630578717978099720)) (node (node (lf 93696104730989123407757334) (lf 1098986069003108402) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16376438980) (lf 878304191582781456) (lf 7748272099076415275020)))) (node (node (node (node (lf 4630618117) (lf 9002686724887965515788) (lf 4630618117) (lf 4630618117)) (node (lf 12416622745) (lf 7248609330) (lf 12416622745) (lf 12416622745)) (lf 17114734767) (lf 837759151358033948)) (node (node (lf 9346855575561) (lf 78072573640718) (lf 9346855575561) (lf 9346855575561)) (lf 1613893) (lf 2056315) (lf 981884785264377910)) (node (node (lf 10537312397) (lf 891794097059708948) (lf 10537312397) (lf 10537312397)) (lf 13893198023) (lf 3277083) (lf 8043555122140730982430)) (node (node (lf 12819226767) (lf 7248166950) (lf 12819226767) (lf 12819226767)) (lf 5973385241) (lf 3318163) (lf 7748308125674411048968))) (node (node (node (lf 40134926016521) (lf 76972793675788) (lf 40134926016521) (lf 40134926016521)) (node (lf 1548349) (lf 9224281871739832057924) (lf 1548349) (lf 1548349)) (lf 16443662547) (lf 963877533244899358)) (node (node (lf 10182981059645284720644) (lf 9224254820455253835790) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 5839118407) (lf 14020102025498824900668) (lf 954875282128011340)) (node (node (lf 3020234757) (lf 1098959680724369428) (lf 3020234757) (lf 3020234757)) (lf 185823505580115) (lf 3211559) (lf 9150503881753393463326)) (node (node (lf 16174686381) (lf 1107994367903711270) (lf 16174686381) (lf 16174686381)) (lf 1794205) (lf 3277173) (lf 74773770420232))) (node (node (node (lf 42333143965709) (lf 7748542315054057996300) (lf 42333143965709) (lf 42333143965709)) (node (lf 12684992669) (lf 9076707920249398837318) (lf 12684992669) (lf 12684992669)) (lf 9298276040563618513108) (lf 963864889196724268)) (node (node (lf 10256777044239291965446) (lf 7231799298206673846292) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 110514207752328) (lf 3252619) (lf 1080983768276009050)) (node (node (lf 1384489) (lf 1098960780235522070) (lf 1384489) (lf 1384489)) (lf 14295916741) (lf 3522871) (lf 9150548933142830039098)) (node (node (lf 103366442524820) (lf 137447141605414) (lf 103366442524820) (lf 103366442524820)) (lf 12987084340326780502048) (lf 3416479) (lf 945830695518486536))) (node (node (node (lf 25840603766799) (lf 7231790287708884205582) (lf 25840603766799) (lf 25840603766799)) (node (lf 17114325175) (lf 1098989367538319434) (lf 17114325175) (lf 17114325175)) (lf 140204310421719) (lf 900818892459933748)) (node (node (lf 84122707067016) (lf 891794094777843732) (lf 84122707067016) (lf 84122707067016)) (lf 59928820162635) (lf 3211535) (lf 6715326497336932417564)) (node (node (lf 1417261) (lf 9002920917566147346454) (lf 1417261) (lf 1417261)) (lf 103366625961301253300994070) (lf 3260747) (lf 9076428662987640897544)) (node (node (lf 1107989974287310998) (lf 945864778902454322) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 974919) (lf 981874338628845584) (lf 5534689831825006821388)))) (node (node (node (node (lf 1006706695) (lf 891789696731234316) (lf 1006706695) (lf 1006706695)) (node (lf 16711622809) (lf 134148204101682) (lf 16711622809) (lf 16711622809)) (lf 139654084772046) (lf 954852741669879836)) (node (node (lf 82209907429036952849072136) (lf 882783596854001678) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1459208065542299652) (lf 1702428837122097210) (lf 927843788759089210)) (node (node (lf 6375596047) (lf 9224263830953043476500) (lf 6375596047) (lf 6375596047)) (lf 113813011087502) (lf 3391773) (lf 6862999530218191224862)) (node (node (lf 3288719377) (lf 909834881834975270) (lf 3288719377) (lf 3288719377)) (lf 67626072694859) (lf 3473761) (lf 74770146443272))) (node (node (node (lf 110512261177481) (lf 7453367388276404027404) (lf 110512261177481) (lf 110512261177481)) (node (lf 8389107771) (lf 9076743947946906239044) (lf 8389107771) (lf 8389107771)) (lf 2007157) (lf 810740302842593320)) (node (node (lf 98966516727957) (lf 9224263827654508593166) (lf 98966516727957) (lf 98966516727957)) (lf 113263121064130) (lf 14093889002893308837950) (lf 1135019267223158860)) (node (node (lf 160532187643908) (lf 882787994900414486) (lf 160532187643908) (lf 160532187643908)) (lf 981902380739748034) (lf 3244331) (lf 8043618178033072422952)) (node (node (lf 32439284441139) (lf 111057922768934) (lf 32439284441139) (lf 32439284441139)) (lf 2072781) (lf 3408249) (lf 7453367386077380771848))) (node (node (node (lf 9887797121270329483268) (lf 9224281840953506480140) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4228341807) (lf 108858899759174) (lf 4228341807) (lf 4228341807)) (lf 9298262528114529304756) (lf 1135001675037114412)) (node (node (lf 100066162573463) (lf 9076473705580984451092) (lf 100066162573463) (lf 100066162573463)) (lf 50033081294923) (lf 3318163) (lf 1135026963804553306)) (node (node (lf 7046766631) (lf 7748515298953851863062) (lf 7046766631) (lf 7046766631)) (lf 117112149942421) (lf 3473729) (lf 108860308766758)) (node (node (lf 1499191) (lf 1108019656671526950) (lf 1499191) (lf 1499191)) (lf 1876131) (lf 3539325) (lf 74774039298056))) (node (node (node (lf 43432789794823) (lf 9002677718788222386190) (lf 43432789794823) (lf 43432789794823)) (node (lf 96718788214909369626001440) (lf 9224480033421971603530) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1144050111280234678) (lf 954870335466537012)) (node (node (lf 3959676957) (lf 81371108622356) (lf 3959676957) (lf 3959676957)) (lf 59928820162629) (lf 3408145) (lf 6715389547731715719196)) (node (node (lf 892973) (lf 945838392368316438) (lf 892973) (lf 892973)) (lf 135804116164759) (lf 3539279) (lf 639585916427550728)) (node (node (lf 3825655849) (lf 1126008766681628722) (lf 3825655849) (lf 3825655849)) (lf 8121032745) (lf 774708756306296856) (lf 7453151215494289850380))))))
set_option maxRecDepth 524288 in
private def p19475 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d7618582ac96530be45944b5b82fe2d660b08b57801e04f25aac5a705ce0db41868ae296a70e8415f82c1061a0db45a8c2e715e6169a5a7caf50b4d2d3601084dc96972b2c2994b49863a0afa2e0ca9b0aea167c0b882e3082206342e04b3f839600642de4b3d858a0c3415f4b3b886a12e42554ae9839a16f60e0855f958205021e9c01502790bde14784350abd079607980c082f70fc40bd899483c30cd456882a282f70fc41fb89d10b7a1d943b182270742169c563858503ca078428a8a9b0aea0434085817302ea0b9c172824302f60f4c04082f7168615fc18a45c9888e070a2e3c2fd05c5170e2118427082116f61f883f713620db42378ae3061a26542dbc3a1044e0b9c2dac1c50aa615ea2d5c425073a0c3417345a787420ce22cdc3f113a1166623085988b2f04bc2cd4501826214022c6c12f16751596265858c8ab304bc57441a1899e0682294c4cb167d13260978528891b1334246448b899a122a243c4cd090d044e0978112897b132425e40998266026204dc133013512262668488814304cc050409d82660272214c4cf085103ae09880ea81db04c407640ef826203ba259c4cb096512de26584b6896b132c25a442b899e10aa2a4c5650a91149e2b2852689c3156427045538ab2154a28dc5590a3513d62ac84f489db156427645198b2e1462283c5970a0d13ce2cb84f28b1f170c2c745a38b5616da28bc5ab0a2d14162d585048b3f16f42d344f18b7a13c2275c5c909d516762e385b487af168c1eb45998b3e0f5a2b0c59d07ad13462cc83d684ff158413f400389a2000a270c4e10005134e2698002961f0a3c54f409f8266027a090c12d024115760998b3c8a730a3c58742a9851e0aa2176c29305d90a9e14782a6855b0a3c1564341852a0d0219fc295067d0cf614a833c834f133c0d342c185220b0215fc291057d0d0e14a8342868b0a541a242eb85260baa178c29305e10bbe14982ee82c7058c13f855d0b8614e25a3c1c50a9e05ca5a2c4af09551706213830d0845158e13f83d70b82158a5a1c27f0aca158a57dc1c502ea153e57d854e8bc70c7457145cf8096028c03545478bc6151a2bcc4a10b9e15e226cc4d9000513ee2cb84fa8b9b16ac2e64ae5874a0b9a55bc4a115ca0ce23a4c1010e911bbe3a3870100ae1bba27cc11d004e020c0018ab709f12d060da80a8885b133c21641a1834210aa59fc2470969037606e88f7842203e22d9c1cd03a223da2a2c0030a8a041a2d0c437052a0d841a1450184160e6c1eb850101d9147e28f82a08a0716cc2d08502967b06a4197809c967714a459b84b696730a4416882a8966f1774292c5a10a492a6621983ea8abf0fb41f5452b852210dc54c44e989d214aa217c55f085d2cd6116817281e304c40784b3384fe03bc2ae85118b8614422e2c55d04fd155e2e281ef09d2155a2aac5e30aa92cc60278008965f037407d4529848e044a280c5110b861672273c4e70a01143e2f1852881e303c42878112965b03cc0714b23851e2c8a595c39f16412c8e1b48b2a8baf2c8c09f45af853e147e591813c8a1f147c2eb850e88c3139c2d7445b88c20f6c22d4b2b87da0ab2594c011053d2c9e02680088bab175c2ea458d88820e5424683530b1a16fa592c56f0a6a0502591c5330adb165c2b64b2184522b1a58fc3390b0f000c2c385ab09b12c761be8ae2953b074454e4b1b873e0cda58cc22903852c5e13781288b370f1c2cd4b1584fe122c272855c8b37166c0894b13850e0a0c1174b11857a0b623fcc7f907ea200a587c3b107660ab2586c43915e1156e2ad827e85570a3c1554b0b91c60fe44894b09845207122e0c4e90b45139627285c08b370f5c28f85d70b3516362eb858c8bc3178c2f045138a2614262e48508960f04342c285158b7a1452582c43907d52c0e12881d895fb043457e81729603089c4c8426b84d608ba57fc29100112b9e1478ae695fb145c57dc5ab0a812be61718ab1956205ca512c30f14492bde19b8af585ca2bce2ba85848b9f165c2e74ae9848e2ba2578c40307d52bbe260847e95db1304201841e897f13241e884be95d7132425f4ae9899609fc089855b0bae147a2d8c4cf085a157e13f85af0b62157a573c35f0685136e086851709b615dc1734ae58b0a172e2de85ca8587001c16145938bc6164a2bec5e30af92b8e14882c28b130cdc26fc589089a137c2dc45a58b8e1692285c5ab0a152ae655c82e695c32b740ba44d589aa000a56fc19102e9151655b851489c7138c2a24add8a86137600184df09b92b6e1738ad9956205d227bc5c909ed2b5e1be80e68aeb16f42ba453f803a050226bc53f027a135c297453589c614d256ac293060e0ab2569c52d0a752b462b38580959f044400980609547000c5518140959b04440854ac583862b1419b4acb8b2e1622564c5ab0b0d2b1e19c81c5158b16242cb85508173044400980b8958707a40e24ac18a9614b62e3852c957f07340e144ef8b8e13ba55ec5ab0a9d2aee1728ab9800615d455bc5bd09a92ad602580949567007409e4aab95560a7a558c543155f165c2bc4aad85f20b92555c5710acf171c2b34aa98096028c04a4aa7827e2a960018aa38a5a171c2684aa18222018254fc04b00112a7600c8140953716f429f4a9986fa0d1229bc5c90a6d069e19581a7080210b254bc2bd05a5) (ReplayFast.packedGroup 6 0x107423f4c77839a31d611583a3158931b61ce8c6c98e70c5c638c2ed18df0ecc1784b83805e0dc45c14c6d85e60bba635c3fb11770fd445d4c3d8416223a5fec587066d082e1f98894826304c4105442f826610ba58ac13116290e3e0098c3c847b08f45fe432386460e3a280c4cd0a011636123858c813b06a404e43cb802a0f2a0b5c3ed06d20aaa0b4c16b051605a2617c02b185d2fee1088bfa980b101c6024aef88722bba603c439180d31a613e84c6825709f40954c67843e125262cc21f01f10276197809d0a0631622aac1ab03311436139819883df0a2c14481d681df03bc0f785550a192cce1c082c084170e6c1058b3298cb10f41f5442f83520cbc217470b81fe1c2a26fc1cd09be0cd2631c04d05dd318626084ac98bf10ec1bd834498bb0c6c61f4c5b86360bc262cc1a90855315e56e8170962b082c1cd8b148e230f5438845bf8b7e123262ac47109250f5e1d98b3a879705f409e438f871e0f2c1eb4c5382fe05ca628cad30281313e12881d689f713ec0ba4b0783160e8c5834c4d83020bf45584c4b8af60b9a624c54d0b0a070c19b81c7188f0d1c0624c4583121942621c43d046931061a68336987f10141784c3d82fa02e40a085050a6111e61a0845308f1157e2af81c2987710c42114b25803a2c9261cc2470965062e1d1833883130624144818a885b06a4197842c986f0a44149831e986b0a3c14882d298670a5414883829863082c2444c2f8052007c3d14c2d87460cda615c49508f530a619a8ad195a20a82613c04f06320bb2582c40716093096202831b05d9308e1b8833498430b6c1604c1f84fa04a2045c1af011602a260ec2c9053d306e20f8c19884a305e0d88430982b0bec14f4af3873e2bca609c2cf053d304604b8038849b093403344ed89da15ba607c39f16a130361d284a098170d441504c098ace2f92603c4c108f130161d682ee8a3f007428f421384261252601c475168930061bf843b06812ffe10e849497fb175411684b497f7036407c4bf987022b8a5fbc3ad087a0d0a11ac3b307720d0a119c11706b603ee06280c1042e03ea0eec233050208d20edc1dd050e076a5a5cb4b066d1d1e2a981c28baf00742eb82a08e2f06040b8471184d212f2381c7470e0603fc388470f8de61c5c081870e97eb028c0224bf38b962a6c0b9840f093d2fc6116817497df079c0e04bed84522bea5f5c37d06892fa61d2822d15b52f6e00c8bda97cf0e8419b4be5803a0a7a5f1cabd03812ac655882e496430e8c5904513823a009c086851301ad13ee27d808297a3009c5e84be1809a0c1c1764bdf803a0a8a56ccad905c52f760b3804697b7074409f4bd9853e2f5e2b3853a8b5f00742d74bd5853e2b4419a4bd3803a2aaa5e8c11d01052c96592829e979f17342a04b7596ea15aa5e6c55103892f2e1cf8338979305f429683d2978f08a45a34bc584f204a25e1c041043603f25e0c23f09662efe2ea855a977b0be415182e5068e0e741a14bbb95ba05ca5d2c02717492ee61868b1c976f136428b8108976b07a40e04bb385fa0be44174b8f869623ba14dc29b0ad215d4171830d171e2b8a594c2cf16512ec62ba82e4973f0fe45cf429b85360b141608b8f86da2e3a5d7c18100bd2eb619a8bab858a0db41604ba9844e2bea5d3c2f905452e9626a8b8d0aea2cf25c9c1c516df2af426c41a7887a069a5b5caa502792d1610984908ac7158c034476183d60712297c52f0ebf2a6c0b9475d82fe17060e68599844e153e0b9854f038507ee16882c083f307ec14181f88ac7095c0c3439396d60a8a19ec35b06850cae1f68b92859b10f41af81a787520d0a0bdc17b02fe0cf417c801d07ee0fe41f887610ebe1d7420185c116de14bc2b48141027a0a8c1c982cd0a8614ec55785a505c60b942088323079216640d342cd8726081417c817f02e605c411c825f065606742b8816305c60b9416683c90ac51d8600e82f9174a1d8421e817f003a0be42018b6f058a0afc18682e30ae216941d48b448ec305fc0b88173003a0be43b0840306562dbc2b88b3c974b150c2b68aaf053e2cf659e82e2867b0fe419e8b9f87ee0fc44d84b998032238a19ec33d02f62e6415f8b9f0a860fe41f88b9717460df4168894716ee1ea25cfc17f02e60fe41f88b9b844e26525ccc17b061a0af45cc8543155e0b8c5cb8b9f17452e6615e830d08062e645cd8ba387f22e861f889a297372e6c1718b9f85e62e761ab82a6973710f40bf85710b4a0ea41ab8b4505e60a9a5ccc17b172f0fe41f889c6972b26840c888ae867b05ec19e4b9386ba0ab25c8c43d06890cf61fc83f1138e268c21e83a906ae0cf25c7c3350b0a16042ba856705c62cf414d4b8d96d60a7a5c5c021001a1362579c2e715e60cda5c4c40305ed2e1e1d08b50970b2bcc17344fb89f6150a5c1c587066913d627a856e8657097c00e852d0ace16940a0813d053e104411c8205033a0cac2d84b8195c60b045bfc30d058a2df655582e296f70b441554b5782ba2d5a5bcc01502812dde0078b4c96eb2b2419c4b73873a0ce25b7c2f916dd2dc6079804896df0a7c2e085688f43007400787a096db07340e04b6b8ace000a0bdc3f902f52da60bf814096cf06440b84b4582e6104c1108b4496cb12042254b63803e13725b0c4dd0aa207025afc461085916fe2df85d50965)) (q (ReplayFast.packedGroup 6 0x71c0624d939b2626e2161c317066e0cd41ce836d058630fa639cc731b39369e1498b308633013c18c488580522212614c01d185136960bf82f91561368e1f989d694cb0fd45324da19a9e26e26cfc5d5096d367600b84e09b3711bc23485d1038925c64b88d4f13690ace1a682b29b330e8c52c48c187e223025f8c18d17e117462e884a09b2f0fc44e64d95841e07d26c9c01d1a9d364664c845e8197032c5834d8f84e208ba6c6c9c31b170fc44de459b8b36276a6c4c3f1138534be00f8d2e9b0f072c0e085531aa92d360088b4c9a8b35144dd4d859046360e1fa88609b0304740864a8195020fd44e44af787422bda6bfc5531a5935360168d4c9a9f00b46a740cf8a2a2af40674d7d873e31026bdc2fb02fa2ac25c9c229172535e62c9837898ef0d2c63b47478e8e35526bbc3f512f935d60a781c49ae700a41148adc9ae3138c6964be7803e1ec2568c34b15a22f9a6b7c3a1138935b60da8cae828b04f40a2817097c72f8c67140d7804e047406b84d89ab305fc66982270a8635645a34c9b874608ac5bac027023a326c26c42e185f200745ba830d05c215c42bb856715920a7c5d5833896eb0afc57182c506da2dd45f240d78a16035a6b5c47f08362b8a6b4c403138913a6575812109d217926b3c3f91411340600b8d009acb0e941724d6387f22a126b0c3f9132131ce08680cb0389319622f84570432124a5c0c40518e52d9617c8b808b3b101c632454b8a9616745b24d5f869a35761d082f91761356e1c085e294270fc45094b6780522d9a66fc3db070211f25d6c1cd19be2eb256ecadd15bd35660a984dc9aaf138c6694d5580360d345d64d5383ce2d826a8c3f511f9353e1138d4d83ce2e4a6a3c0111a8d352e4ca8d4987e226626a3c2cf00422e326a2c3f514d5350e1fa88c49a8305fc0b84d3f87ea283269ec37b0bc534ee50b83f5132d34e61b68d37862e2b8a559ccd302fe2acc29d4d3587ea296a699c02709b92ec65d882a29a630fd44654c4189c2162c2bd8b54970b0e845c28c409a5f1384696c58b0af60e845aa40c7838e043c19980c701d20352695c3ab167534a61fa89f889eb060c27a4d27932234961fa8a029a470fd452a44f580360c0c08884f505452d9e26e8b6685370be414d4ab38ace2f942d2852d1565348605180689a3f0fd44c74b3789662cdc2644d19875634625b5c02d16d534760138b8c9a370db42f140cf821a033c0e24c9b8a2e0432604cc9b16a615c41628c089a330c241774c6f87ea207a636cc6d05452eb62c5856f175931b66368336984f009c2704319984e0c646374aad87422ab266ac1bd0376011a57ac2f915e9312e1878cd518952dae0af8b6a9a2f0fcc4a34d158b4e0adc1734d1387f634461f989d09517290c1f68a8a9903154c6404d0f861e13e2159c01b0565151e2a381929a1b05fc685c227177534262c7835295eb0e8457a8be786962f9a683c3f3137934161138d03830205ca27ac4f500c133fe00a817d15452a0e42183ed10d1067654183ed1471058e0ce8162943f074450f42b399fe0aca680c303072532ae6558ce1844e338267fc2bb056a30a267eccfd002e004c4874cfd908a006c4024cfb99f6005c009891499f7212c00d880a99f302a40214cf7869a0d2c49b4cf5836e10c2679c34d0696201a2afc1cd044e05f42af4ac19582070a611c34f184530761818c1c99e3043428c855099df089c38f4ca3839e328a676c551190133ae00c88f499d300644884ce787e623aa672c3fb07e6274a069c0e901a5338e00c81cb027d32f60078cbc925724ac54081cb0e1133862a1817296cf150c5b34cdf844e1d1a66ec02b09b92b1611381cf1589336e11389f299b30fec1f989a2999700646654b698032072c5b44b0784562c1a66bc0a300cd335601584e099a705fc668c22702e5333e1f98994856713841594ccd87b2306a26fc34b09bd16be16781610b5d2ace208840115652b1e0658ac69997072c6434cc9839e02da2e8c5530ba1331e0178371192d33161a88a8699870e845fe4cc187422ae265fc371170d32f60108b5b954a2d6a60cc3d9098230645764cbb84f2049a5d8cbb10ad132e60da8186889f113c2544cb780ce0f0403548d591a20fc446a4cb58a662cf62b68aaf167a2f925d6cbad0541233e1fc88ce99670df41604cb187660bb2657c251030d32b610c84948baf0b3c0b085d6995700bc26e4ca9842e0302653c4b1093d329608b80c08ea70f6c64e4721841622ec447471f96de070a385c22715611c261138c508deb1c2438586f502061c82385c1050e151c26384875302021c7a651c2270385328626084a6914b0d6c43fc117018921d643a887f0396229264fc13f17c72f8c2984875839a074443a4c7d874231f264ec4c108f5326e1d082e489bf073400e833509be160429685670282103c5ef4c79870231e45fc42b38036162c2b7833505660a8264cc3b107720bba64bc4e10b16169a64ac3a105cd324e64983f907e22252649c89b119f0fd44674c9187be0f740044c0598863012647c02d09c132364488c8b87ea2302616c52d0a962afa55dc3a115752fbe0e68bee8b0f161c6164c8987ea2282643c22918a132161138c8396de2afa628c17f18a2314a640c227157d31fe0ef8aee98fb089c562420b87f6082a63dc1c50942077c25d847e98f3) (q (ReplayFast.packedGroup 6 0xfa404583df08ae08640eb8189022e050203bc25107d2022c1ef84570432075c056810f00ee1b7c1d9839880ef043c05e84c90a46062465784e702820a140da81ab036e0ecc2fb866d0dae15740388077025218e205ec053031102de1e38333071a34242b0408b816e02f40298189011502f605e83bd07720bfc1ccc14103110e4624b849d182205743204301892e12741188616817b0ef41dc80bd028300140348d6d00d902f61d880bd07ca001464c83471b6502f61f4833d1856076a05bc36306ca076a045cdb1077a183c1dc865100ae17a417f83b10cb2001403680b705f60b7c4d28653011619240c888b30112040431640b787ca001464c83b905fe36c432883bd0c1e016c1d88659068e071c4df8a0514620c040a085330a62141c2b68acb157a168c15080b703b629dc056835b017a2fbc53685ff089614041e38334816f0f941dd800519320bfc50289bf077a36c4307865f048e0d1c0e3843f06ce115425b89250cba176405b8399176a139461842ff877a36c430783bb077219441f2800500da0ec464c81c705fe076c22a8dab06b20e4418182fd022224221c8c4df0cbe102432d865907d20f9417c82df1082194c1cf839089bf0fa41f2883f106600746438c5110be088425542ff877a36c430783bb0cbe091c26583b10cb20ee4328800500da0f9464c81c7015a0d9c1b2835b017a17fc6db82ff0cbe102432d865907d20f9417c82df108e194c25883919096105425342ff90b620fc42b883309be0bfc1c885969b6f0fa41f2830305fa016c5198c51096208842558a369b6300141de83b907ca32641a38db103b60d6c0bf800500da05f46d9c1c71b5936c61f283b9000a0ef40368c99068e071c1ac8db11b6536d636f81030d6136ce0be8dac9b630d9c0f783bb077236c435f840d08621b8a6d8c3b906ce07bc207840b08621aea6d7c629081e186a6d6c85910c631f441c4dab87d20f7c1b182ad077e115a6d4c1a9013d36861af859c98e3001c6384d99809e01343f847d181e603823e7c1cd14ed1ed63e787d10eba1ed2630c439080631826cac34107620d126c4c43706ba167226bc4d702e535be1d8834088a7114c633849503e2038a6aac39f169d31760278c5c9aa70fc44f14d1b85a232ca674c3f313713286270857b19420b9a663c1cd19fd32ee1d28b74984b013c6124ca181022b8264dc17d0a5e0f2a5dbc027023a2eda63bc17d0b811c2e0be8b3480b3016426e417182fa05c2269c39d0e1500e6269803898530d346144c71800a2bc25f1c1cb17c531be007815d154d13ae55f800f16dd134e27584d296af0fd43c34b55803e2a945ac4b3180462d5a52ec4391661155e5658aaf16a9122e2ab848a94a709d407181248c0b18146cc8a528c0b0e841d28a5c8c07180c30280088c6718c4319800882130e840844c5b84ea3652615c35915dd2cbe1088b2e834311840d04c1d983a0e841d18a36983b29041d28a2c982330444e783a5137530461d18d6e971f02d406549a7971e26844d3834f11c52e3e6088b8f11d130461a8834d1395179609380908a9315242f24bad837a02a2577c4370685084e603821315dd2e0e21b835d06812cc62018ca0960b0d3432a4aed85f60b92559c1170789167615683b306850aa615583b90551020e08d8082818f079c01680c68b1b005c60e442f899e10ba29bc2930b39055600e8ce88197132c2c640c789a6354c29b819102aa04d45b340c381860fcc06183fb018e26f400e8cc6818f030c1f98227018600bc1b883fb003a2e0c0658b1f069a275c1ce88eb080e031c44a804f18b529ce1488a9e92e3028c025831d012632ec55440d387ea1dd2068cc6f109d033e0c88afa8187007406980c3019d03361da84a88187033406180d11a9e36223a9c3f514e5030e4b88027184e326c26c858b157a31dc3a98227038a070c0ef8aef06da0cd40618d5511cd25c64b8875315662242563c24b045d2ace24b8d6909820c7460d497198ee1d4c4488d1b01951d4e1fa80d19a9e26f2067c0d3019e033611380cc819f353c4d640cd8742033464b84d5019e1362066c3a1019a043428a854d0b0a071406885a6819b033456340c3804e134c2848347023a031c0e381bf01850c66167816118210b0e2718cd081a70c646a780d3197e0b0c1b981eb01ae324a161ccbf1136309c113858b05860d3406388f081a7353c18c89b107e226da061c0d30185142e1fa8a92889f0fd4531431992e22c1455983d906320f6c22740c7804e136455e850b068e0474063444f862e1304576842503620664141827304da30ac2278752956725c41ef82931a9e26c44d98ab306062c9c40f4b0592e20f6458283191a9e31c444e802709aa2a6c66989dc960b0f7c1498da11936353c598888e92e30a4c4b88bad160a00145c04d9d821e36725d6c9711a9e2eb4447802709ba150c69cccd313652eb62608407063610945768195086125c64b88bad1a9e31c41138cbf113a2dd41ce8293062e101454c8005187d31c669c80cb87462c840658b1e975b368464d8d4f111e27860278405063631c24b8c971175a353c4f08cbf809e0c641f28afe93c3278464d88988a8b0c3c65f40c796ea151406381c296af2a945ab4d93809a2e025d6c34b175931de6a789c492e303246c98c7712e1354e0168d5298db162c2b78c6c9b3b) (ReplayFast.packedGroup 6 0x21ba055c0ab0112197a055c089047e0f9400282ef07d20d0c1ef82ad0ca219642ff86551822307424e8397053212cc32785d30bb215f42c783530666195c1fd8605057a194c1e4832105be0c4203bc04100ca022c1f4800507ca076c03b825307820edc08b80bb03b20d0c177828303fa086410a822f095602ac32f86590bfe1954326865d0c7a304424e8397047e11040af85be81570f941f484ab01120bfc082817d10d902260be814280ef076c020806501160fa400283e50182085c0ec824900ee12ac25483b300da022432f86cb0d7e1ac4104840d0dc6105c0b786708113001403283e50116076c060821703b209241f4804100ee12ac1d9806d04620a2414080ad0112177429284c9016e02ac02e82510d3902ae32685e901fe02ac31680f3024d02261f280650082022c0ed80c1042e076412483e900ee12ac1d984a9092e08c42948c39034a195422080890cb9069620786b708821af4044c4c1092101de11880770116076c060821703b20924144828100ca0f7c044853916ba196435383010bee01540a1c17f02d10226118812f00ee022c0ed80c1042e0764124823705120a04056804100ca00140a183b30dbe196435384cb034a014c03381130a4e09fc0938129011203cc06d8ae30d861b3c16a83230d69069605683010bee01540d280ff0c72049c07980d902ca1a5c322825d03fe1562180c0ab01e6049c13fc0ff0c71050e0a1817f04fd0bfe358840f0d3909fe0a180650082022c0ed80c1042e076414486510cbe1024054c4310cb5016e328805706060bf402d85e90152309451b8c8713cd050e032800500da08c404581db0182085c0ec8249051209fc32886550c9a05a402b85e9015600f43278299028509fe0328041000a01b4045823103b6030410b81d904920a24140827f0d3a1a8402e886d108a20e44138105069612444318c0103e620540f3869084ff05a402a805d04a317c405580f301fe049c31a423180ee022c0ed80c1042e0764124804100ca001430786230c3e185c1d9806d1b5e07b4104c3df0a720ea40be886d108a0d2c43141ed82fa05a6437822b1071050e526822b13d901de656807682830fec30240778116076c060821703b2010403b81410c4e18a4220861e8283022c02082490206041635886af08821a8203bc08b03b6030410b81d904920e7402083c505120a040328077061204140818133800a0f941ce82f1063604a4098c1010c6104161f283e9073a12ac30786290c2e127454a818310e101de1ce83e507d212ac1a180c1182201dc30786290c2e12740bf8a9480ef02b40028101020618cc09380f301b603640b286b10d5e1a8435186910c820ccc101815f0ac901060458255078601040ed8ca903b101061da83e5000a0efc17783e901160d0c1e1825500ca10fc22884b900ee075c05680c1026204cc14283df055a07746088c1d03da05a430b8141020a1864305804104ea09e43068615028618420b4c24302061a7435786a100ba0e540b4811283db074c30741418c3e0a6430d413387d2022c1da8343077e12e40328255078610fc228807703ae02b4060813107ca0014177823118220a340cd81330c1e189c30f8617099a0e5411d81050282182c09380d901b61854310847d0406097419984670ed21712099c13303a7040c326416982821482099c1030265050627283f907ea121a099c2430d3a1abc350805d072a044c290852309ca04cc32081b9037606b42f686ab0cca0ca420681a0826708240af848c8263196436d86c70d72188c121839500ba04bc08985210a4a13942c7835505321ad4099823102621a9a099c4cd04b60a1402086450346082413f404180820592098c28d033604c41048645008205a2098c4cd04fe122412e846303ea1a5a03bc00500da0f9417783df055a0fa41a18283042a085c10681d3046201dc32c86070d8e1ae431180b100ba1ffc40280bd85f21ff203bc00500da304403b860f0c4e18342fe86150c2e13340d1815d02be097411d8b1503da04c203bc3df055a307403b80bd0266040c34e413380ba0bec18185ff0162249205ec65500ba1ada03bc077017a001405881030c0502f608186a0816f015402b865080ef1ffc1d2880a80cb01dc03283bf07860e6203bc2510116076c581828b042e32940c2406584a2022c1f483df08ae08640eb8077073a0194559818880cb32bc032812f0282022c12883e907be115c10c81d700ee02b421f80bd07ca0a140cd81b5035606cc17f813309260c0436586e3099e0cbc05b842108e21b4a180c4c90a46149427385dd1872125c24e82310c821aac34d832f006e028217fc5fb099214942ee8c39092e127411885ec8267022c05e825107d20f7c22b821903ae02b403b814100ca06ac0d981890612066c142812f073a0d0c21f81330992148c29284e70bba30e424b849d04621aac1978391014104ce1ef808b16ba10fc36586e3099e0cbc05b86d3152e0f9421140658782050431286290996022c30f825107d20f7c22b821903ae030403b839d015a10fc0c48caf16ba019414281ab0366179c18086110c1a04cc19780b70c420bfc30c86110bce0fa41f28493152e11d4238861d156a1854253807b0286227217fc60d0bce189416280370802011c3d48b2f028618520a0c1b7195d01de03b814107820ecc311414184a2)))) (q (q (ReplayFast.packedGroup 6 0x188c24e84b50ece2efa06ec4cb025e08f42ad408b811618a204ac3b102b2056c05583e507d212ac04a83b107720104059812f048e0374076c67501d7040c34240dd8996057c0ad815903a212dc2e985db0bbe15f42308b43031e0894353869d0cca155403884290d56106434f83c906420b7c18940b3800a0ec41f28c990082184c30b86230396074424e8a0b14460e841ac8a1481570f941f484ab0082096c0c480530156025426580b30c26185c31182410396074424e8767177e12da059c4cb008204bc123855b0baa12dc29481d1045a19d2055c3e507d212ac04a80410996156430986170c46090424e84b50bbe2d0c113876680ef016c02080c500ee02ac05986430cfa057c0e688fc816702ac02080c511fe02ac03b8041018a0fa41ef845f00b600141f281cd0d1a184c31f824708821a2c059867318062d14239868108c61a3c1c683cd044e19d413581dd094e0ecc29c80dd049601b467e40dd839a32146a785bd006205f41bc81130a4e1652059c15b02b2078c0a48cc70ab102ae03b804107d20f7c22f81d10d1a02ac309407780b6010403b80b30c7e183405a864281670104062815902b6057c05980dd0d1a02d436540dd825e01042658247096e174c2ef85931686096c07581cb03c619f433980b10c0203741088bfb11ee0fec34081f50c5e03241e7838d08c60de2075c3e907be117c50c40b382be01041f483df08be184c0e58a1880ef010406283e907be117c02d890100ca01041f483df08be057c49840658c8e1834065822700a605f4320863d049608bc142818480b7010402d807703a21a3430980b3068e0ec4342838f0206019433a40b3887e0104055c67d088202c43458c670c0102a60be882680ef016c02083e907be265c0e582270c2619d4088806508be2762032c1dd07d200141f283b90762129c138822f049601b4413405d87d20f7c22f80c511dd016e02d8041000a0f944cb88ed039a03141ad83471932272463e89be80b7010447689d906ce0312020c3e9008201dc02d83e500ba0f5c12483b31b1e129a02ec05d02fa02ac02d83b303ba010403280959b6a18a2045c1030dbd019602d83b303ba022c04a80650d42040c36340958156016c1d981dd00ba185c311849d044e05fc510406580b60ecc0548065012a019402d83b303ba04c43534095893a09fa032c0a9000a016c1d9805d07d2010404583df00ee115c10c843f00ca02b40ea80cb081602cc24e849b0dae025437040b3800a016c1d981dd07d2010404583df00ee115c10c86a70d5612643598095983e09f41468c17037a105404a4065815201740ee83e90082022c1ef807708ae08640f781d70502049c0648065048a00140758521016614440198165045a180c32080b1072e081c07640eb800a044c11680b10c0502ce00285210a2208b430180b1072e03aa032c0ab07d2010404583df00ee115c10c81d7050204a403280fd01660fa4020808b07be01dc22b821903ae0a04054805b0766077411a822d0d4e0e941d1813310ad02a602e82450156016c1d981dd07d208d4020808b07be01dc22b8219087e019461c85d30bba164c2928113015a02c40eb828101521a9c30380ff01fa18e409480890167001466b40a9800a040c08086030c66316406d80c90d460f1c199838d06ee0fec4e7405d80b60ecc05580650c1e196402e81dd03a50176020805b07660fa403b83e507ae129c1248d8e80b702ac02080650116071c1ef8005055a0f14036814300ba194432f860f0c9a02a402b85e9016605a4204865b037a016a0b4c0b3044e08b451040b3875602cc113812193da0bec50240b386060bf411389e681530194020805d0cbe02ac307824702861934328800500da01dc21f8089092e30e42ee8525022605a4056840903de02a2044c22d044e20f202ec14300ca010400280ab00da022431486bf0d6201740bf81688113050c0328005015601b4090869d016602220b7c1bd086102ce0a181210d3a02ac30d81c70116010403b843f000a019403683c5073a02cc122849718721774292816f08161aec0c08113015a07bc218416f81fe18d460f8169016e17c4043816f0ccd05a61138838824301940208005015601b404583c5038e103c09083a9075602ee0be8839044e02ea090c077087e103c0e3808b008202ac002806500da0f141ce8143016612ec0d2822d0c2e017441c85d1038502ce1f483e5095202cc08d8121081e06940fe862b0d6601740b441fd881e126c30b805d107233c40e141a583da21bc02e86168243022434e40b38166186c34e80ff0c6902ce122840f096e174c2ee85e10a1e1494059862b0c16185c24d8710816701740b481131072209c43786a10d6618c40598d4f07aa09a46b981208287077412480650082022c05583c500ee10fc24b84a5045e09bc0a1865f0c1e19843168c390ba61784388414382fa0924020808b01560f14117826f04b612941d583a9092e0fa41ef807708ae08640eb80ad04420194002806d087e071c05d8daf0486044c28e85250bc217740a18c390d7d050e20786e50c760f5425e40bb9072209c42c886307f6070c6bf885081570fa4020808b07be01dc22b8219087e01941f2825307820edc0eb80ad022e02ec0558105845e077413884a681570f9400282ef07d212ac05586a70c9a0bfc0be8859074a) (ReplayFast.packedGroup 6 0xec02083df000a0f94043808b018a045c1e083b703120ab417780b31766279c1818832816705fc328408b80820fa41ef808708be00ec480817f011612c422381310caa06245ae88f5014223e405982f907661ada050c00507ca3462045c04107d20f7c22f89010d96197c0c48b5d11ea0d2c47d823506861afc1d382f911f1021e01d800507ca0d1c64c83b90762021c04588f9012a23d41ab80a111f612c41cf86de812b05fc17c80950d7e1ae42b4849d0ebd022e1d883b907ca001464c803b06ce0d941ad808b09621afc36f80bb0746280205dc2f9073e27a2045c9ef140e284417c839f0d71021e1f280051932021c0458a0706ce23e2045c0a107620d1c01d83e907ca02cc1b389ef0116288a059c3e907ca241447a808b82fe022a050c36306ca2402043c0871aa2238204ac01d174d021e01d817f07620f940028c99068e0fa41b2835b010e285450089e9011712ac00e822102e62f5c5d34087810e26445058a5d1acd021e57a89f302f629744f8405b924e072c503403f8a861464085403b80760f041f28005076e0bbc1f483bd06860f7c15680410786117c01f8133022e062409081cd0f9e2a1c436817d00af0e8432c403f80760f041f28005076e0bbc1f483bd06860f7c15680410786117c33e8685007e015c0ac8cf71989015e01d83c107ca00141db82ef07d20ef41a18041022e062405d864a807f28ec1d08a30807701041ef800500ae02cc04a805b018a19f401d81b30312061c5ae82870496059407683b30cf201a40a1803f0c0219dc0588299121d00ee02080950076016e059805b00820254346824700ae055c00283e519320ee41d886790d0a03b411080870c9601b40be81790142022c436885905be19ec06585230a4a11842ee8529073e1264431868f06ae211420a82f508561a22065c113185a2f6a050c3e5000a32641a383591b5900ee33e83e907be02cc02d845f0d1a015c325803b17fe05f4300868b01621104065403b8082025402b80c5178619dc10d80fd007617ac19680330cfa0fa41ef80b300b6117c34682470c962ffc0be81790d1602842208d9f09fd025602080dd017e02cc02d805707d20f7c00283e5026a04cc64c83b9076211641b1821d029201b403481770366061c0b2824b01462cec04a80190396265c5b388a2829304840e5814881bb02cc02d805700820fa41ef800507ca03740ad845f06ce0d8c64c83b9028605264878925029220120adc0b300b6015c020800507ca04d40998c9907720d940a18121039a1f3c524886d029305f417d8c448287086c002806d00d206cc01d816481bb015c10d80b300b6010405681cb016a2f0c07c80fd0076050c06e4121907205f40908c448287015c10d80b300b6055c02083e907be00140b38c67092606cc22f83631666019c4fd883913da285c0be82c90a3d03761f483df08b204ca059c057016606ec21840b38082184c06e8057026a0ee40598289050e059a09ac3e907be117c06281328167010430980dd0c5209043128057016602fc062836704360ec4311813503ba185c24e8a21039a2a5209ac61b064e18a41f483e5092e12ac25384b504e204d42ed40b38c4a186c19380410c260374314824100ae0fa41ef83e5026610fc22f8459096e0ec410e85db016612ac2538271026b0a340d681a10c2102ce1d883e5000a32640ee80b301290376020861307d20f7c00283e5076a0eec1df834305de188c062861f055a050c0ee8c1d012a072c1a68a0e80af01041f4800507ca015c1da83bb077e0d0c17780c500b6184c3068623028604d4102860f04b2077430b8c110472057c11280dd0c4a10bc65c85e681bb09640db818680b7037402d8285051208bc0a44159921e33dc4964149876a010407640dd80820eec062814303ba01041dd80c501ba050e25c81338266072c50f413391fe073449b40dd87760efc1f28005076a0bbc06e4131920a073449d4105845a1a9c1d283a31241037604a81cb016a2884055c22d0d410256492893900ef0e94032c22d0d4d016e02083b50d0a016c081867480b701041dd867d018a0fa41da8343077e001412781dd0972061c036864b02fa2014436834f10c5015e020805b00ee0ec402b80650d1a184c31f8247025e05640ad815f03ba010434684cb07d20f9424b84a7096a176c2ef84611686063c331841708521a22032c05700ee0ec41dc83e5000a326402d806502b2056c0af8135010e197c30786510cb204bc04a83e907ca129c0ee40958482132c04a865b082e105432486530322063c1e4832105be2d0c2bf8312812b090419384290b6216b40c785d50c9212dc20e81cd0ca60b7c502408787d20f9404a406587d20f940328087011602561258104811700140368838810f014c0be81890c79015e03b83b100b6015c306864102061912032c1cb039a019202bc00507620f941f484ab077201040ac815b00ae01b4043813502621932043c67503da192a02bc15b02b20ec402080570d1a184c33a824701ba088c0454057812a0ee41d8815902b602ac0af81310d62185c353869d048204cc0e68617000a0404319812900ae051c33240578d3a185c002808700d217b402b8836826704bc2658005096e032c2ef805300ae04045a185ed0c66063c5a080870cc904c61d88239044e022e1f283e90956089404584cb01ba)) (q (ReplayFast.packedGroup 6 0x95e02580a30bc9094e079804484a30fb46c4424f801e2d8a125c4ef0ace0184151810f188d09260ae816111d5039609480e4848b0fec51342438d0e1aa40df869884830074687423f8376059a11ec7ad02c2274a118c92f039a23ea112c2c91851088e0278c0484330d5c1a141d1869e07442c4421785f22f4c17241d9896207620b7c3db02dd08562578ac9157a100c21c84c114ba12a41ce82210b920cda106c43d1b41037e07980de825f0f6c1a04109825e04b40844209839a2d82103c04d060e0bba0fec50901a907be1c08d3683db0e845578acb1a29076608e873083ab08a42a741d385262c9a0e4c43d052a2bc20dec3f50f2106de5e283af009e023c65841b582360db407341b386f636520d2c04d1809068620382f68327073c2a58bb4831f207c1f98824830f0a041448198830b0c0c0c0841282f3006c6054177887605be1d3834282db06b40cc828302d905a610681f5050207620b2c4c10806306a0adc2d3009105660798343076e03020abc39d17610526144828b03b1050e1818183164904d609a897906fa295a09ac37b06fe25aa099ca25115d04c61ed8d94824f09f409341218982100c2104117899609845e0410595d615240c940ed85a20afa075c27b098d037614284c681b707a45b040cb936602f64c7875d136902ee6388b80815710b428180aa816f10dc1b083408167036c09340b1845228aa034c04b0b9e095c03440ab865e36a2050c17f02fa214204ac28718a9022e66682ac810f1e440af878c80ef25044a5836f128901965d089a880bb0fd450d405b83ce2ea202bc17d002a315a020ca53025100ee01d8057008205fc325805b0cf20ecc1e0861301da092c0c38285045d016e01d80570082016c0bf864b0d1a102467a868880b7015c01d8041077e02aa02bc0650396073401d804107d20f7c00283e502fe016c1d983bf07820ee4062805d08be015c493830505e205545b3831b10e9015e03281cb07d2016c11a83bf00820f7c1dc845f039a0f04062892f00ba0ecc01d817f00ee0c2c0c4805680ef07340aa8d5880b700ec0bf80650396073402083e907be021c05d805b00ee0ab422f808b12220be4269803b00ca07341f480bb00820f7c22f82ad0396022c48882f906861ae41d0892e80ef016c01d80870176014c03281cb039207341f4800507ca0d1c1d883bd00da01a40da8187049612ac03b82f9012a1afc59b861a80ef0ec416e8065039601dc1b1836706b2041448a407787620b7403281cb039a01dc1b28357020a24ea03bc077149d016e01d8087017601940e581cd07d200141f280a107620ef464c806d00d206d40c3824b095602cc02d80b106ca28ca059c00507620f9464c836706b2041449440b1803a35644e040a18076021c05d80650396073402083e907be0ab422f808b02aa3564477408b808221fa043c03b02fe01940e581cd00820fa41ef800507ca0624622808b0cbe102432d80a1010e0ab422f80b3060628cc05889108167010400283e510b6201c058c2ef076e0312043cc45000a0f9464c80b1052e0c0c043836710b502c60c483bd0c1e0f940028c99016202dc0b785e88163216c41f83690ffd028601d818902fe311403281cb0116197c204865b0392073402080b305f202841d883bd0cb2183c16f81130ca614942ee8c390932105433040a187d20f7c156845f108d022e01d804107be00141f283b507760f0c17782ad018a021c05980bc810f1ffc181890880cb00ec020800507ca021c0508065077e0ed41dd83c301760bbc062818911f205fc04540a1810e00ec02083e907be02841df83c10772117c33e80c502fe192c0c483090616279c47c8351140d028601d8041014202ae05d818902fe192a050c0410cf2021c01d83e907be00143468409081e1a2432581b70312061c14382570496184c03480ab076214e422f867d018a02c447c88f5120202841d384b106962852058c0410c96062400c80b10c0203f4051803d0cee0a644c68b67113d021e043803b00820f940bf864b01960bcc1d983c1015608841258af9030e0c340d581b70845032e0c4804107d20f7c33c80bb05f21a342048689036e061c12b824b01560ec429c845f0cfa031447a89ef069e12c44f483a913e502ae33a80eb0c25021e01d83df0156021c059817f188a2ecc156836306ca20ec0e887fa8167060c17e8c44810f02ac01d83e9000a0f9405d8087016600640e8834707620ef40368069036a061c12584ab01960d8c1ac83e907ca12ac03b89f31aba2852065c077144502ee00283c300da01a412c8cb8816702ac1ef82ad007601041f4808708be07444f782f90d6e0d3405a8a110c360edc1a140ab807601041f483df046a0efc1e083b9010e117c00c81d1142205fc04581890616357c4f7408b8caa02d43074065810e074401d804107d20f7c03283b9046a117c5088a0702fe0c1418489ef03122c12032c08703a201041f483df000a0f9404580b300d201b40da8187049602ac22f83591b220ec450084ab14160e8c03240ab83a20f7c00283e5140e326456a80a105de27bc51183a714220d3405540b380820fa41ef83e5077a0edc22f8c63140d022e04381d1007601041f483df000a0f94045845f06c636444f3883302fe0c0c622408b80760f7c00283e5140e20ec0bf8c99188a0ab418189ee810f) (q (ReplayFast.packedGroup 6 0x15605d8073062e101465f82ed05d601341ce8055115e2904420811d045a060457e4055862e1014175807305da34dc1da83b1076e03241c38cbf024a013407685390116029c1f68471031201543ee87850ee61f6c08e818107a9015602a88c90fde2314165822d001601ee0b084d680ab062408e80ff00f61bac39a86fb0e721cdc02a844110c903fe38a87190e361b9c220809710c901ee206840f0e761bb439e807b182e1c7205dc073062e101465f8a891476231c5f0886301760bac076839d0fb2002c20440bb860a28ea04fc3f10f5101d600a87f680e7059418b84051b260afc69b82c506da02ec039809f00ea064c17f80ff0a8615b45658be505e60c0c1758b731001064e0c9834d058a05fc07f85430a7615b42968be516d20c0c41a419380320b141508569153605fc07fc40502e60884695407580ea02ec21f82930076101421a83eb05c605941fa88ec813f0c5c5fb83b904fd01d6202831700ea0bcc0ff40759b260c1c0be803b0176364c0d0816519fa0c5c15f82c500e60a7c2b484f115420c1a039c31700760a4c05d8405086a0fac60c8d930312068421f8165092e32fc07f80331836307c1d58b3b05d6088417983c100e633f4183890f116605f4550811109e21bcc382807f09a901ce0bf81730a8614ec27985a5082610442238015175e01840d4832f1872176c273809f09ba01cc03a871281ff0c5c15f803b0176068416d40bb862e0afc20280bb01fe0a940ff411787e2200a07fc3ef01770c5c20283ab05d60c146c9818901760c5c2028c1b094632fc60f84c31b260efc1e083b305e612a401d853702ca0dac69b8293161a123c1b6849703c2108c218819b051606ec0fa8193053a05f408b870f01fe1d220f0cd93007614dc1498b0d1a6e0bcc1b681650462064e23981e1108e20bc40e875d03250786679801d03c108c60b284a9002a063418b82bf077e0bcc01d853706d60a4c586848f058a08c42598181095e0f3451e44b3950e0a760be83cc84630c5c0b28d93057e0b1469b836d007614dc05d82f3095206342028c1b098632fc60f8293161a0efc1e084a3046200540cc828b03ea06b40cd836b091e125c14e84af19ee2f52257cbd90e2d0a760c98181079a045c08889108327290c4878a491496064c4f64231802a269c11883350b0a160454d85670e2e0a744d24231934e26844e4847509ea08c2254c1db02cb059418b840503ff0eac17541178e021bfc37987070dfa07fc08b44a5802a003c3b8449d916a0fe4446435986b227aa24dc3f50fad12361fa87c089170fd452244899342121e1fa8a3882cb059418b82bf060a0b6a23acb2502fe05f44314165862e34dc1dc8bf70782059406080f3070d11ce43288630eba20d2235cbc90a75119e0078b5a80d3028c0344461873e08a46cd8229073e2cac2358ab6806f00542a1853b09e615b4296805f17ca00dc09e442f89720fba180c301085d115606c8090827705fc297813a88a30fd440d430187e20c02223c84307e22122222c0f304a601240dc808502ce04a61418128860f0c1c433444383d2089c067442f904a10b61fc886a885700ec5864429839a0752204c22d16e90f7e1bd81308407112c12e820309150b8e17188cb0812274417188cb151600740c883138666285a171c31313a10ac615882e286270c4c5378a8b07be0f74214803114be2a7c43382fb167a10aa214c3df07ba2a7c43384290857150c29983cb028e05c2214ca8b003a1372210c2fb196a0f2a189c3df13a2108443383131b4e232a189c17d06262a2a210c04d1921102e560853e881300a44e8440189aa13842ba83e98ade2ef207ccb1301f10f96616820087ab12c438d43cf9a3e27e21bcc3791a590e3e1c78532879b0f341e7874b088e1d3a1e7c44508861d321e6c7450e8611043a0426985a22d220e8c3a1069e09a40e8840f15ed0e5e00780150edd0e561cb802d07290e5e1cb888100461df21cbc029004e0e5a1e2c3f513250f0e1e18a15074a28021e1c3a10746282a1ccc75d14bd03961ed838119be356c23f8c67098a03921cbc01f0f290e5601380210efd0e461688b52871f0e842ab438d86160a9a1bcc00f004213820eac17f03a90dde0af8019154a338a1bac3f112cd0dce69684e306e3334c4d2412d825a093c299436786da2e1a1b1c3f913e10d6e6b88b3486b30fd44c6426787b60f64133435583be16da1a0c1e706810d461798af684cf1304066c0cd18c108060e6812c835f0e043e880f3008106ae0d581af196d04fe17d8d46825b0584007813e820b099c0824117825a045a077c20101dd0c6600f831883270d3c0c94269869e09a21a5c01d05410d161478008868307ac4d44337870a11fa01fc227007e05d2165c17d02fe1fc2164c2cb059202aa199c22715c10ca61078166864f133458a4323804e33fa190c1e7019d0c6e48183f911c10c4e00e8b66860f0fd441342d585aa16cc4fe430187ea20aa17fc17d02fe2012178c17f0fbd0bbe4db83f313a901de03b82ef136e0dc44e642ef86e60dd44d742df92960fc44a342d58396073448d42bd839608c214cc3a917210a261368187045d0a066bc84d0849309ec13684a8810f0924043427f880e0eb4175426f90a620c43ae885084d710ec1a2426996962a72130c3f11295096e4a3829107e6250212cc01d1731) (ReplayFast.packedGroup 6 0xfbe69483f51ab2297a1f5c3f9089d0fa6016895a87ab079c4ad4085858a02121aec35d16f50f4e0be8b78822b10f41454067822a019a1e6c57b15d90f261108c608763007c620433d87520cf21d5c1eb004e2d821d3c57905cd0d160b98bcf194d0cfe147832387da0c8a07dc43b06be2b9c60080fa8677008c637433982fa022a197cac917150cae1c080e5180e07c424a403b80760d12194c03b14e50c8e01d8a98862f00ec54f42f780760bda188c03b15fd0c2601d8b0e801300ec004430580760faa17fc14d02a6327a176c01d05d72a9c0a58b6085d30f7c0e442e5839a2a9a0f0c1e106fa06ea16dc03b17110a961528b8285970df414e42a986da2cb2145c37d1ade2faa129c22909d506e61f68369055a0f040f2416985a20aa205fc2d1010b094c5b8808503720ca2042c03b15fe111406f406380761f440798009165a09d4021816903ea021405f828b00c633e20acc35f02b10a961bd819b86ba066a14ec4371ade14aa142c43b036502361c08bf9035e02343e8427f875230aa0e9c03b03a5091e0e5871e846b072c478423182fa00545dd41ff82fa2f1a081c1d708b903861fd81d880830104070406185fa06041e980150a66135c2798aaf00c2040c17240f781fa03dc1088ad683fb0e0407341ef85a22e720f0c35f025e0a9c168835f06fa0ab41ed821901f70edc07d412f86be04bc15640dd863a037421141c9807607220ddc3b303750766113822d13fd06ee1af833e83430d7c0b7419b87da10dc63283bf065505be1688b7b054e0f6c11a415786ae0e32089c17f09ad01ee0bf807a822330041bf834702ae09aa076c57b07d1022e0078b3080e70b440b54005880a0c5c039800503de022c06ec43101ba306a074c3f912cd00166c9800480b30fe43e1405594a20fe44d54005800a101418b807300aa016469b836d01d203b41758331197e0efc1dc83870222044c1c38125149e22dc08e8c1b08e202ec0ee872f0e6211043954111880a0db40768c1b097611c422d81c7017604444258323116d04461d18ab681db044c4b440e9862e101418282ea80b30e7402a800500e60c5c2028cbf1a6e0db408880e902de03b402c8339116e25a42c1811d004e07f20c9ca4707ea26aa0b7c16f1a6d04461ce8055000a01cc18b8405197e0db41db83b1018205bc07680591096245467d8059022222dc5db896882df32fc1ca800500e60db41ce8339163e161454d8015060e02246294165927e0fd44b04143911a04061fa88b080ab0c5c0398405000a34dc1b680550202044e1d180588203005c40c80c3107901560028073062e32fc02a81251a6e1014175839d06da01641db83390312162c27081130442050c46987f5059604020a1c02700522532089c58b09c2161454d8515021a05d40b9807d05950166116818b156e161425d8a9b17e2109202ac005066201cc18b8cbf05e600ec1df83b9057e34dc162838706da0a5c202829318360594238845b038e0a7c2b58ac9031601540618d1d115101564c581431031001618b840502260bac1dc8317022630fc15f8d37080a0bac162804d000a015402c807305260bcc14b8c1b077e11d406a81c702ca11c422d416587de306c23b83ea822732fc039805500b22e040268317080a306c5408c1f03120edc17481dd02fe3614080c3030e0503166bb8944814f029c1fa8d96814f358c4e3408b80e60c5c202842301d6107a02cc3a7197e01cc2028317011601645778b1d024a30fc02682eb05e60afc16283bf018a0f0462f82af014e005c14f8d1d171a15bc016855311aa08ac3b0889a814f30fc026840505d60bcc06281dd0112029c438875d10dd029e053840505d60bcc61f804d05ba04046cc84b10fe5040668e811d00361be439887290e5a091c089849907921474399857d01d60c442118325175a1ba2062c1dd018a022441c87e91076076441e40c5802e0a7c68e88a90ad215bc54d8c27166a0604451408b80b20c5c58e840500e62e0402682bf058a0e9c1758aef05e6007414f85690ade2a6c2cf8553011603143858d051315031640b8089157d022e4ac8955101e255c258818480ab01540458059020e0e9c18b8b1d080a01cc4b48cbf05d62bbc09281dd017625944b184b107820efc053c7310e1a04043ac408b862e101405382eb00e60bb41d883b7073a01340b781ef011628ec5208841030208b40b985430a322b3448580c5038e16644f4408b862e10140398165011505be18b8405014e01cc176804d00aa26044af897f102203b40c0822d12fa1e5c0b98ad316b1029e02a80a7060a257a053c2f300e60c5c20281ef1b260c1451d8a411082060411680a680b30c5c2028d3706760ee4175405580aa0164083c35702de0c141564059862e101402c83a705d5016602c8d3681ab059460d405986120dec0648cbf080a0c5c09282f300e60ecc1dc8aef07820efc02c80bb845a336a02cc05910960354526405983ba02ec4598a4b108a27b4013811d03d61d8437c8b4700b2154205dc0bb01aa1faa05dc1dd017603560c080a68177076442340a782e614ec2d28c1b01d6170a02ac073062e32fc05d8055014e30fc0268d3706da0c144578a4110820474013822d07820ee40c081730a7a150c284851901aa041c07481110182242a0b2c0eb098e108c142843081ff08a419040a78766))))) (q (q (q (ReplayFast.packedGroup 6 0xe746bd432186420fd40948057007e089c19e892b052a10f41bb891712620bb45f5837d17060e746bd890c86ef072c384811514bd0c861fa8129064200b446e81cb0e12260a190c12907ea089c67781cb1a9a2372183c317060d0bb618b8802848b0c5c421412987f604a20dec861061228e2094c3f500ae2834094805b11f904a61f78a0313f204a4016803f0032138426e85a90a860c840be8171031a100c18e8423142e109c17e841082530fec0948d29022a0572094c057007e28344fb89511ab6284a05fc31710d5015e1fd83f5037a00fc09481bd007e015c184828f0732103418083ed0855015e01f8057037a0ccc016828f062e053412280bf0732204a05fc1b9017e10245304245833a200a0dec245007e0fec1fa81bc848b0fd41cc803f05da210c194824485db0fec02b80c300ae00fc1cc82ed06ee0ca44098803070e1dd4045817f10cd0e1e046830086ef0bb4427896d122e0ddc3e4802306650dde07982a185a62fd20afc1cb069a175a0a2c317106d015e02b815f07ea00fc1fd8129851e0c5c0078015109e09a43ba405782be0fd40a283ef007e0a841988101005a13542ba84dd0a860324184883702fa015c0b9818d0442178c094838685430a84501415f807e0ddc00e801507f6057a1bbc3f5007e0e640808321865220da150c2a107e60dda150c17d16d506f600e84450652289a0a2c3fb007e051400a8019001e06f41508329101e1fec05f876e854306f40a28015007e0c2420741bd828a005400e803f02bf0c844f24145807e05146948d5b02bb0fd44a9414582ba0512042c3f5010905761fa803f06120e64216414588e2051401f83ef069a0574692815f1a5206f4194880e837b2ccc5fc82c5061a0a842b485751929057e17d817d0725057601f83eb06520e64180414588e206f401f81451aa2057c0ae8d29065210846ad880e82bf00fc69483290882057c210880f011a1dba220c7b7011a254a0a2c1bd08820bec1d0817d15da2aec0a2857a888300fc1f58329060106f601f83ef08ea06f44a7408d811a0c4221cc019157110c600e801912110bb60e582ff05d90e4e1c98bdf028a15ba1ccc19d028f1374299814686ef20cc19489f486c70bec22341458a6a138c0a24333844e137419985511ae90cf664281cd05fd0c86194882e8513060c1818446837b356c4fa414d82a605345f1414780ae051c1e5419d82a2053423581708253100c26085ab18c104061fd89f8807f0fec01f40fd825203f201fc101007e10f445d81b319250406080819d007e06f4166801d001e12320dec19d037a04020cec03f00b60672080c1af02010676080803f087a06741fc83fb00320074144832111b206cc46f428987ea243468d8916833b040401f83fb087a0fe40ce828903660fd401484d9157a10f414a896d08e62fbc260842b06da11e4530428987ea261c239836d1b2906761fc819d00520a241bb811512390a2608a8a62835f00a424b419d852a10ac1bf8c0108a6301a099c1a10ff50406080801d007e04cc1668470826700646a841018052137422d408587f2261a041c37d0fa1016e21e833c807f00fc6a1803f010a016c0078b5680b7021401f83ef003a0404646839118d500fe01f8085001e126c1f78085003200fc144801d00b60a3c0c88443044e05d42a08abd07ea2afc0ce842b1509016e0008a2d172a242c221822700b628fc067817512be077c29e81af01be13dc099808285130fec01f8085001e0a2424d801907de23ec69a82d106220144195c36507190a2600e89e8807f0fec01f421388060cfc10940d3801e00540694121801e12a2087c3f50f6d033626084390806033201fc121010a003c00c839905220d8c16d803f08560cac087839107ea064402d8798821f0a44215845b155e32541868c18807f0e842188191044e00fc1fa8adf021e0a24220443187ea0fe450d436387320e84201801d06c610e426084710322089c5d48adb07ea016c0ef830d12c231e4212436386c60074221848a8733100c00c801d0862113c19f8d2907ea0e64530444f9a52110c2274363803a0d8a218c3a1120e27940c88227007e2b7c087828995363122090c085001e00741f78d23052211dc16d84af08561ed416882670512048466a8430895f0fbc042801d08ee0b6c692844314f61d7453c41bd801e00640de44a987ea1f8223ac3ef027b0fe43a94085827a02146a1445b8322150c22d413d810a00a40c883331a7d02161f78313191631ac0428d31027a00b423a817b1ab2220c4538381042511d609e80231ab21e0444f843587da05a209ec4dd0a66150c0bf8cd3027a057c45040859a622ab417c8d5d0af62aec1a68c8f0046021423a435196720d445bd4313805213742a18435005206441fa8312894710d4537449999860d1c15682f31575125e1138adc881b21a441b840d0ee90d461a38350892b0bf455d447787ea28ba18cc31909da304a223c447000502161d083f511961e1c4448085042d11d61d082e110f90f3627083cc85db072c176447383ce035a104c3fb1a6907a60f4820888e30fd44f5445b87ea350450b43ef87f60fba223caa3038e092a1f7c00507dd111600e80151085110647e887b088624ca21ac1911a810fbe0e983ee8643089c19043ef87de104e00a840f87ea213a206c1cd06751026427855f13f1) (ReplayFast.packedGroup 6 0x1406b89a913aa278c4e189db074a0be40318d4700f9035e11380050ec2154455783f11746275c4de89d105f2359203ac27f007e0b7c020823500ea02de4ef89d5044e31dc1f2807d905625c43d74075800a100c18e81eb07e2268c4e989bd044e05ec5d48761031a15442128b4d09861ea463b825710cd018e57685770af6145c55e8c7280b70bec5558aec80af01f40864041800a010402b80628083016c08380b700ea015c02d828514fe28241528a7b039a01044bc802704a633fc3e9815710b902de02d810700b602dc2318057033601046b080d707b60fc40b48a7104a61f3206bc22d1b2a08641b6839d07e225d40f58512816f118c02d805700ea282c0ee822700820a94092897b14fa04742478a7509021cba03ac23500b7015c002805b050a01d450440af873a0d1203ac0051ac1016e02b800500b6018e14288c3000a015c460405b80b6001402b82af015e01d411580b706fa0b041658285058a018c4e18a7b0052320a031c28501ae036c4e08abf0aa215b412781790f4a018c47340db80522dbc56140d79466267c01481e8816f250c01484dd0aa22b0c55f81c3026a25dc0e580b711b501d602d80af00ae001403a80d7138a0734014828501b629fa03ac005022a01d206bc00512f60b2c53e40af800a015c00e800f086225743df808d00c5016e02d80ff007e001402b83f514e9016e02d8057050a08ac01380d709ba02bc5e640d7800a007451a83f1145d016e02b805b050a02bc01384dd0aa2001406b8b6d06da04c46ca81c9086e29f2057c00503d6270a02dc005003a10c402d8a36812b072c4734075807e250a02cc00f00b1015e03a82e900ad020e0e688ee80af01d411a805702de020c04a801b06350256041816f19d6015a041c16f00ae020c04a801b002e045c404409580ae05bc041809507e2210c009890c812b212400989128107015c041805302de00cc03a843d0806072408a812502620ea413f81a7077605541de84ab094e09c407c822f046e0a1c04a81f701e206f405783f9034106f600e81e0815f047405740f1803a06f2057c1eb0dee1c9c3788483090a02bc07841e18032235a0dec019122505be02d80748243005440e409f813e1eba041c07500ae00fc3d04075850a01d40908d1b0106015c031801d003221da090c075008206f403a408380ae01d40908d1b0106018c0b7801d19d505be0c88001044e2bec0ef8ad702362ee427d406386fa0a4403140839a360df4148825900c7020c59680b718b6018a090c0750082015c3d0816f003a04820b7c01d0886003c3e14121801e1eca03ac12100ea0d5c0b7407580ea015c00e849c83430074446412180ea015c0d082330241068600780190ef504ce00e800f0f05048600780150ed503f61ba896081d30fe428540d393c60fc44eb407580ae034c03a8019001e03a41fc80fc81d3007407440fd91be06843cd40758032003c07b807501fa1e6a03ac157034201d207ec00f07e21e6207bc01d127d034e02b80f701fa034c0ab83f90241034e00c801501a606843fc40fd80ae03dc07e800f0266055c3dc83f10f6d04ce00c801502660e5a07ec05701ee003c00a801901fa07840ab828b0fc9055e168815685170fc43f141e18ef2068440540fd80ae006400780f701fa07ac09440fd8f5e068447840f780ae03dc00e89f107e227aa07bc0fd01ed04a61148b090aa214641d28d8081ef07e41a081dd024a02ec07b40fd803a015a07bc11d0e45015e02b803f0251015e1428057119e04a202bc12907ea015c21b8129054a00a41fc8a8d0802291202bc057025203dc21d828b02ba0fd44c489830852261207bc057025202146598b1d058a0c3414c804186fa346c02081e101fa03da14cc3f907ea2a3452282f916f9015e14c843b06f60a441ef830500ae077c6b54057825203241668c8907ea015a166c129018e00b41fa8b9311a10a6609482991926017469983f50aa22fbc548429987f204a2130c89d004e253211ac357034d07be1d28ae5045615dc55e85cd18f506f61be8c20825304a41748c93025209840de81ef046a0a944c64235887a0fc44d482cd07da1ebc6d08235025907be0948261037a35241f889df1352073409687af188607ba0dec99513aa268c0de82a513a50986649831902520a641be8307004e0982183c43d08020c1a18cc129087a04544a38027080227420dec1cd075604544a34129850a04a419089e313320b2c0de8b1c825304a4130831902520cf41f889e31352226c4cc80271a6616e415289df0962073422483ff154d0cf618c812905f20fc45d2889a86430fc4094431982520c1e1f889da84a7007c12942ed802e0c62166c3ed06b90a761fd83ea84970074252420d802e092a0d9c3a5157104a60d9837d0252275c58e829d037b0c3411383a515ca2fa455c85770a2e2af40868abf00fa22620d9c129044e251c44a8cbb13ad04a609481dd06fa0a1458e829d061a286c50e848f074a08b41d3846508d21d5a094c8a100af254c50e822d197500fe1fa81b30032005400e812900ae00fc0de8295048a0bb41068307062e1d7454141bd802a00740de41b387f60b341fa83ef14aa015c535843d036604f2166c3fb06420fd40948057007e089c19e8333004600b4166805b14b61f5c0468d62859b25f44b68985059a0ca42d089611026)) (q (ReplayFast.packedGroup 6 0x2ac453082f31645060e002818307ea29ac03d8a0c830701541fa819302fe0bc45478a6f0046060a0c9c0550325066e15f831d00a1064e04587e306b61f320c5c2d10655060e0078d7c82f30014390417587f62992080c3f5020105ce0028a6a82df003c5aa4039801600e2090c01d0241059616e805482b3005c1b14157875a055621e81550685042e113810b1b3a070a0aac3bb14b905161168344828708b41d18344827b013401d413587b20f846d040658a2e2af4564822b0746062c03281c48073007c01c406580ca0432098c00f03062d5204bc1cd154500e604b80388253001402a411f802a0a2208dc00f004a325c08bc2b71981045600e800f0f7d042629983ca820f0dbc11240438146010a07ec34f199102d605a810a81f3003424c40f186fe09aa075c32f184503a61af815903ca0f6c1e082ac80cb077c0da405b844e0e8456d405987da10dc6d0403780b200dc03d803f00b6003c01183f51afa2a4a02dc2dd00aa12a202cc3f9006f03ac02c89d5006e01ec032805b113501960758059006e01ec2f1836d00ca277c16d89e3073e08a45e58d550b0a2fcc4ed406593aa089c1f2405b801e0ec4096839f039a278c16d89de80b3016403d83f108c2275a02cc3f1006e01ec2018059190234b202cc2f713a500de01b803f00f60fe402c801d00b6008c6be803f01d1016e16e80550fca016c3bb8329035e1e2202cc03707f200fc03d82dd00aa01643e18a51004635f201bc0eb01e20194180817d05f600dc66840f181d6003c03d83291a5e324a075c2dd00aa027a06ec2fb05d9035e06b8b3280f70374020800f044e01ec6ac8a8080f7003c4e4807b138d037616e80550082126c3d340db802a0e6206bcb7f17f1031600b83cc80bb05f40b9405b873e0bec03a8bab1aa9015602a8d2700ba09a406b805b00ba015414881fb06da002402880c5068e0cd42c28a9b07ea128c64640d780ba0b445a4805b00ba015414881fb06da002402880c5068e0cd42c280d59536334c4df40c585a20e3202ec05d00aa349a05fc1df055102260ef80de80bb0174044801d044e0ccc05bc15302a22bea044c05d00aa11da02ec05500b6267c0618227128601740468d8c80bb239c04a874680b701046a2805580b60e4402a405b80820224148805505a200240b483ed16920104028805b007e0ebc0ee80a71666049418582a706ca0ef40ed82bd0de9016e02a816907da01044e5875d1391015602a805b16920b1402e835906520e84148807508a2051202ec05b00b902261e28a0c810b012c1d983b71a41020e00b8c1480b7016c02a85e306da020c19480c30bc60db404285a70b0a15d41d08aed0b16154c00e803f163e02240a981c4810b178c1b685a70b0a15d41d08aed101a356c18040838b4e161454d807106e200fc5c385a70b16154c2c285cb0742064c05d8b2109422c1c56181e303ce0f44274405b80aa010424483290106016c19480411b05020e020882300b70bec0be8b3d19c1015e02089a10082121a02ac04100ae015402d83c300ba00745a98d2d058a138410b89970052322202ec0411326010469f405b80aa015c02d805d010608ac5a98d2d058a154c0e283a10a36043408d81df03fa030c00e821709c2054c4a440838186007469684e1010600a41fa88d0810725345fc808d061a2e14479405d80ae015402d80831926007411580c307420abc5a98d2d058a146c2a984e10212043402e81c48107015c07480d280b700740418085074a08ac05b8bf916660e0418682c516ca0b9c02d85710aee159c28b8abd0b9a0d2c0858b19157e2e3c24f40b78456007402080b71126353444340b7803a010465d80c4810b007402088c9035e273a041c041014d01fe5a98017058a016a02ec1df0236007408f807f181e2bcc5be836d08de0d2417a80e70eb60a0202ac04100ae0ebc60e835900ba01540a18d2d0a36154c0c9822b1632360455f81cb02ca2fe40468381061a244421981ee80ab127402e8d2d0a36154c041805504562c6408681c50396046c0ef80df1615020e09281f901fa0d0408e872480bb010452088af13d2268401483f9147e01744af8bf9011a0c3421c890a80bb079c0944057810a007401f805d0742015c1488083111610ac133822116ea24f41c08b65132d020e042801d00ba00fc02b8291018610ac1338b1701060e0404681fd16ca077c6c388ec81070a442158c1901062522042c03f00ba015c4c6803f111a0e84148842b04ce10bc1108a5d076e2c5c042893f17f207f418681df0b6a3252042cb751b02096428a8c4881070c341b38b6480bb015c0208291007e10ac1338221085e29741ce805d112600745ba894507022d944e44057810602141d0801d007e324c696851b09c613846a5822700ae05d2042c03f00c9020e020803f139a01045cb405d807e2682020c05d06fa178c020405d808234f402e407d874a08b46264075802e016a031c1cb010501760318d4b00ba018c1fc8d4a80c701f4042807500c6010418e80b707b2333407580dc80c701f403a8063008102de020831d06ae16741f080d480fb01d403e81f903ba0b7c020848f016e089c00281eb0ec2362c3aa854d0b96089c1f88465181a275a03ec07500fa0a94020808500c700141fc829101d20fd409e822b074a291403180be80fb0a9402082df044e) (q (ReplayFast.packedGroup 6 0x12614a829100ce01ac024827d04ee016a024c06700d60a541478291070601e4169820f01ea012203cc29505220e0c0fa8c1f01cd01ae03380e1052a000c0238291071601dc09586c10c6e020403c866b0bea09ec052819880cf038414a8003008e0a441f18425083e061c0d8850d033209e403380df04b60e2c03b811d0c6d019e1368283052a000c148829303ae019c1c580770d821a543528683037e0254187898e80cf09e414a829100b70e0c0734047986e011c044806701e601ac02d80e1000e0f8c05180910246021404784c70132124459d8ac7049a08ba04cc295051e0a440368103134e076c083408f808e0224033808505220a541c1805b000e028c0488123034201c4079806b01c20a3c249806d0206269c10c86690d8a17cc3668693078e067c23681048113011c02d80e1000e014c61b807101460244091808f011202cc61a8bf4811f0a4c14a828f0522105426083af03ba304435485f90db202ec11381d9013a0b2410b89908113001c0518091051e0f9c148847f01b20a82023c05b008e050461b404780b6038414a829100a600cc1c581f900ee19ac04480710146011a044c291052a01dc1c5825b00060474092863680d7016c141806b04ae30da035c283050e08bc02d80e1052a0a4c01980c901ea019c23181f102b6038c1d78c110dba19bc35486990c120e6c12f80ee80cf035c61b4047852a0a441c580770bea1a540cf809904c6151c27e4045808e086c022405b861a063420c808f00d606b403880a3032e038414a828f000e0a4c02981df0112016c5638067045d022614a829313762644061822715f6022412d405b85260a3c14a81df00b6264c11385ef0d5a2b6417c809c80b732542bd84e300b635044cb41df9342267c02d898c835b023c035830d0356038414a8003031a0a3c148829304e6037c12d84f903be00744cf8545133906ae0cc81ad0419023e1488293011e0c7a035c291052601ac051831e80d710741488007052606ac18f821d0ac601aa10ec08501c20a541f383dd07c60a4c1e083b9077e05dc657845f094e304410c4095812a264210cc295051e269c1b586c8820f041c33f40e387ce07c40ad8c9c81af028c0218c3301c6083c06b81f4842b0a5414880f300860e0c10a410387ce0f74108810280db0a5414783e707ba001c1b583bd07720eec0368c4f08b1083e07a820f01c508565968c5b0fa108461f383dd08ba095422b420d851e0a4405282d3008d056e1478291043a087c0ad420b852a0f9c148820102f20e1423e4201843a087c02140e1807e03820a0c29507ce0a4400380a304ae024406b8127824e0cda070c293052a0ebc0ee80e102821aa2070c29101c1050614a8291052605020efc9a1135e09044dd41a18146001c22a825682f30844107804281af001c1398275012101ce68389ac800701cc446889702f2224417c88950416223c02a877f00222ca42b38c930006035c1ca4073912e068444e807310e6332c44541a185b60396039821910e60834449834f02f2224410a872080e71c841068893111601cc4408c9317f20e0418681791122039410c81a70866106c1aa847e80e7222c03980e5034101ce44a8073043106860bc889080e701cc3bf8cbd112d039621f8233111a05943bf8895042a0d1c649800f039a08040b08c9f0a66077c55780e516ee2202072cbf901ca0c345ae81a0842b0594445877f112a08344498c93039a080429985311596168c58d844d042a2272119c1650efe08641068893002222541678ad0820305fc6858100844b1d740804219919a0fd444c40b7816e043a106c041187907f6020803f187907ee16b8b11184107de00c824683df2afc17141e98f7a00f43c741e5805e009c4474149932a0fcc4c7410785aa018c08340fb8292001402a80fa8293008c00280550faa05243dd81e39ab600da0f0c7c5007a1e4a0e2c9bd13c22252083c98d132623844cc8107132906ee4a081bb1282251c0b2879502c2003c4a48227022506f649f894102521e544a4800512860be40bf85af128d06ee0028942836b26bc1f989c6804f00ac0138940835f05fc4d941a785220c8a062c04100f626ea03ac075056a03120d0c7e70b8e225a0c9cbe71139043e08083f5000a280c08083f5021e064c0078023007e31041cf8a1c83270104506410f8202001402a810e83130c5c43c40b584560e8c2c384d90e3e145c05a41778096335a0bac031005222f2086c3a10219053e01883e88293008c016879c81e30eb4078406580ca1362050cd0303020c0c050412f808225ba07dc02900461e2a074c03100461f1a060c22d074a2ac205bc229016e08a45c9814f15c10286106853a80df074c02a405989820c7c212403d807e05d401e804101f60a7201ec17501d205d402c835f00de0a3c18b804108762b9c1d982a7076e030401e83fb031207740ec80a10dde09ba037c06f032605d2037c17502ee0684037817500820a72037c05906be10ec57383b3054e0edc45280c1029232bc01e806e81d304bc02080e9071104be0dd812e8343014401d419386be010416c82ab054e0f6c0c9417782ea0d7c02081770539064e1d98ae6830700c4016888482eb060c1fa83fb14be0fec1fa819303060a740ba89f9080a10a419f8a608327060c1fa83fb02ea297c52d8a5502fe0e7c4fc82290852) (ReplayFast.packedGroup 6 0xfc0f38041052a0074007801903d200cc066803d0312023448f40cd808202c4066402d818e00b40f380d701b213742a88b0917de00fc02080a314d10366020841281af0fec051806107e61d744e840d58016088c02540c7818e345c1fd80c7808206ec01f897301aa031c665812e81ab007405b40b3807e28da051c251008202cc01380a301aa043c001800b01ae00744c640d7861e043c0d9827f009503561fd82270082009c128800300160c3c06a825901ee168408e839d09b5035611384d91a16312c55e817f074a0fcc0f781c90095028e02080b301460f3a013c0270306000a069c041079d028e21b82510082028c06983d51339034e020801d01a6060c0f3810112dd028e113843704a20104066801d0146034e06c800a814701040c18b93014503364ce80a5115502ce069801d086e033400580d901ae02cc06a899681af10dc688801d01ad036600e8041131e26cc06bcd5701d9033600e804107f6033404a896e81ab00bc20040d384a20104069809d127e26744c68cab02fe2692069c2510082043c0a782270462094414a83f50489033e020803d04a2246a063c8d9007a256a051c03f117e00fc0638972813b1e84019812081130e840448b8705722c7a044c2bb022d021600e83a118120ec417d876c80ff2e7c177404b81120046042804b002201fc025809d139d012e4d589cf1b46012c4dc408385f6005c2b68aaf09ba0ac4041409d80160cc4184882d02fa30444eb8b4905a21ec40518b588097266c061894d00960272063c0c7021d03366ac810e8193060c0f240a5819e043a04acd4f021d01de6b9810e80530fec03b40278052009a046c0ff021d000600082fe80ff0014042401180fe000400a8011105901fe001807f0f6202344eb407f85a2275c03f82611666354a03fc9dd0082273c03f80a510590236046882d00ff01044e781d300fe002a046c13113b901fe194807f11e60044194818b032501fe03f83ed13ba0744030407f86a21ec40c980f88097012c41683a100fe01d44dc407f809620b4029c3a100fd012e14b83a10662014c479801b012a2e145fe830d009626e45fc80d280a70a5c4eb8ce913ae2d4c1f889e317f202340fd404b8056014c025800280a7009402187b08023014c00889aa80a701bc3d8899b00a60fb44eb8061001e058417240538f6201044e7800f09320272008c06f0f62004402089cf09c2074c029408f811e23b205dc0370139008e53a8023045607da05ac019029a35f2059c15d127902a60dd893c814b125404e40a38aae14ca02dc05b13490276002800a81370104035405b80b601aa04cc00500a5016e002805b001502564e7834d1355024e020807b1325024600780910082356c5fc899300060c3400f8cc0812302441bc893c812301044c9405b80b62632047c04111d20b8402083a111d1016612880e507ee0c3c015805907e627540aa839d0871016612880e5061e0b7421e804119ce0d7c09a8ae7073a0fdc173857307e613dc4ea8059180206345e8894681130104042cda31371020647281cb131d01e600c800f0f1901de1f983f713a901ce00280c480db0ee41df845e80d733644ce40699a2226ca033c1c30406070202dc17f00b500e64e889970b360fcc4d981650f5605840338069000604b401c81cd03960b14030816b11d901a66ad894916ee0422033c9b3134a037409f80031ab606f2030cce5136a0a444ec817f02521eb40308829062e274c0b7800280c3276467289b502520014005823d00c1016e1618d2c80a734b40054049801e0ec2023c17f0151002e4de83f3135a01543d283f11386264400589c107ca0884066822b1389002e023800b133d011e4de80490f4a0fcc4d68047128632f44df4047937a264402483f11386356c023400b80b6208402987a502fa002c0b08b0109ad016e0398d8d1322016c1f6836916b9016e02089bb034e014c3d288e7001a0ca4001801f016a35a2029cd07086a26b2024c05500e5011e3d28003003e004406a84d4808b26f402083f3135900ce019831680870024019c3e707c60384023803300e2010c212841f030e06c40cc850d050609e4136804501be075c02484ad076a0922024c29505260ebc1498295052230443548243199e0762022c04707ce010c0248295006601c41f18425083e06c4286847f05220e12021c045014a0f8c023804318750116147829105a60f8c0238043084633540228bdc80870124262803300e206aa019c049008e038414a800707c60a4c019800301462aa404980430982016c0db8c110bf1010e02980471552065400380a30126019c0bc80d902ce010a033c3e3008e107c0518aa9032e001c049804907ce11fc23d80b3040208fc021405b85260a5414883e30982105c0ee81b718221aa436c81d907e602aa029c0471552065c00380a30126012414a83e70522082c0f981268093011c07082950522014c019804900e2028c554805b04b60e2c0fc80770d821a542fa8325013613f42f0857d00ce1b5420b86d101560fcc4c781eb136d019e1e88265097e0fdc18a405b808e01245548197032a038414a828f07ce0f8c149821501ae03d4146806900b6124c1df806d0422269c04286c9094e304202dc049008e2aa40cb819501ae03d41468069000e028c049821501c20f8c6348099092204641eb8ac702ed)))) (q (q (ReplayFast.packedGroup 6 0x1e00a810f000e00fc004815302a22fb407d40098012007400a8333021d005600a8009000e001400580530125005600b8009003a001c00a899310360ca403780030f3e007c2708098802b002400e8007002a0ca4037800303a6002c06283a118120be41d887aa802b005c0048007055e208c06180a9002a000c002800b00aa021200ac00503c6002a004c0070012005402d8056801300540038009000a02cc02a81150f7e01dc19c88ad065220fa004c10f000e0b7402a8009002e001c16e8055002a0ca401f8227183a07741d78029026606440528751029605b439f4029807e02dc18988b680130054056824b016e00fc0f083391095001e0038029002a00241fd803f02fe02dc5334009807e0fec00e813702722794058813b1451001e01483f507f60054513802907ea0fec4fc802b01860024014802b003a2d9c01f83fb0062001c01c80b7117e022c0468033005900e600e803f07f629644b58095109a010c074806480630024014801d16ce00fc1fd803114b222e404a8317109900c6014801d16ce00fc1fd80b7117e0c5c016c855033a0562004c029003a2d9c1fd8293001200fc026804f0fda025445f402b802e0824014c02f0052005466c8017006200a4016802b0016020c03a8543073a0e7c02e83c9002100ae1f982dd13a20714015811e806305240188017001600a400a80270f42027400e800313420c3c2a283a116a216dc05f893e806300a41f981d3104900a600a899d079e00c440f822703a600a2018c3cf044e00544ce83cf02fa102c0e380a1136500a600b89af001626cc1d08da4804f02240174015807a00a40a48015007a00a4013881f173e26dc63b806107da2c8c21982db1366012c03681c703a900a6018802705a20c44002819a802b0fcc013803d104a274400a802918a200f45cd4029805200f40e3803900c20fb4591843300d900e601e82af039a052201acd7d00430abc00f80210006356c05440318062009c01e8035005a0c04002817d001600e41f887af071e2d6201cc035005a00f4002800b006e265201ac027007a00d43b6882507e6207c01e803908ce209a01cc01f0042000c6ad880c806b00f401a8039000a10140a4833f198e018201cc035006200f40058015092a00e201ac031004e00f401d8035000630bc0028050806b005c01d817d007a0a3c027800b006a0c741ad8011183210aa01ac03907420bf46268b4f044e0aec1e74031802e00f43d38017007a029c01780050082002a013c017007a074c0058027006200d405387a7008301ec0484035807a009c01a809f007a074c00583a1004e00c41948049000500d601e81d30016009c0188329000600d41d085571a5a0d942a8851b02161e7a01ac3a10122003c00f822709b2328428b810c806300bc01883f302361ea2018c9b10f46058400789b30226089c1e74027807a074c005818b005e009c0dc8061006203241e7403187e607b46768994804f00f40c5802f005a00cc00181d30016009c1f98545128d009e01e800b136605fc01382db1646012c17980c0804f005c030802700220e14109402f802e06d2013c17f0285005e01383fb002e01043908027005e01040bf8b67003200741fa8225019e289a017c017004e00fc0208175005e299c45e810f032208a457081f7003a246401e8a28805f0fec013c045006200bc00b807f004e012c0ab800b00b23362013c031005e336403f843b02fe00c4013801904a201841f988eb045a02bc5734031805e01044d9899d04a202f2013c04100fe0114018825100c2011c0bf898f004e2ba42148034808f00c41288061002e000c015804502fe025c6674031813600be0178031008200b402089b3079e05fc0138ccb167e00d61bf8c7f009500c60178041131e009c472803106c2300401640318082032c017cd11002e000c015801d07e634344ca4017805e010400b803101a1005e06d801680630fec00bc045002e0944030802f008e00c400580d518ba0e740a24031805e011c00b825100c2170440d807d009605ec0188998802f00bc00b802f0082063c113809d00e206046818bbb0a8614ec279856d0b4a0104035818106060a7c5d78411006a0ff40554045808201a200bc98d1036005c069403187520552017c295062d005e1fb8031004e043c00b802f1279005e063805f004e043c025843d002e3404200834717ee0112063c0271a7500c600b80c70062051a063c05f0096031c02280d517ee03c40fe834713b600ac68040c780be012c21e801705f6044400b89db133203b42718d0480bf005c198822d1a2606041818d030a8614ec279856d0b4a017c567858d053e0a8c0c28411065a0b1c25881a906a62d7c2c84095845207fc0a58c9a811b1e8c05b87ca80ff0104016c29d00fd009e0638027005a025404680d8805b0fec013c0c7004e00b402385c100c209440908caa805b074c01640a399961eaa013c02d018e0104013804d0146008402187a2814701040168027034a012c114813d133a00740d78bba804f009c020881f002a05f46854027808200b414a8027009e0022016c02d01ae0104051801d133a094403080c98eba26ca051c04101ae00b4064881f014631dc03040c9805a035c0638041019a1e8c01980c90146321403040cd818e00b45bb854301ae010469c402d81ae031c0168095011b) (ReplayFast.packedGroup 4 0x23944d78009133a0d34006804b010231d2006c003000e020400b8003044e001c47289af001226741a6801b18fa070c00585510aa6101c2838c6d0172013440f4009802e000c003800900c2004c47289af039e0d3c006800b002a0e7463a8ca30022154420385070172081c40f4015802e000c00989af0012018400388e5069e2b12006c0170012000c009800700c223940e7800d135d004e003800500160154062800900c6018401b807908c6004c5518aa709ba13645b0871f0476021c0d185b90a0a09741a7844b01fa0ffc1934013800a002c01b800700aa0314004806300c200843c6800d869e31f2004c017000e00241f6800311ca05a43c688e9001e001416d800b009600d401b4009802e0024001800d199626ca006c3ed017600140b480c501460014005800d0069002616d8010800700241f983fb000e23ac1598cd9132a000c03082db0096332c4e8400387f60fcc00180250012001c4758995001a136428284dd0aa213842dd83f701d60d3c0e780fd00ce0e6c225400987f60abc017400387f60fcc15780070f5223ac017800300662784412800b00260222001c3fb07e6001c47587650ec6000c00a882500263374004401587f60fcc00388eb00320fec0e9800b055e009a004c5430a660f2c1e9805d02e2081411c825f02c5)) (q (ReplayFast.packedGroup 2 0x5941fa8007001a1f8c49a81cb06750036004816507ea001c05a8791001e02da004c00d000e00440058009011e0034004801300220154005801505361eac0af89d0801300540098009000e004400588e3039631f200ac0130012001c006801100160dcc1a6808e802701cc0064011800a003600b8003000e) (q (ReplayFast.packedGroup 1 0xc003800907ea003448b81cb0032002400082ea801b005c00483f5001a01ec0b9400d801a001400483f5000e248c02a803f00461f32006c009007e) (ReplayFast.packedGroup 0 0x40878009000a002c00180551a9602443cf4005800a000e00183cf0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19475 : (runProg 6 (evenMask 217) (s19475,get4 s19475 0) p19475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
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
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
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
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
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
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h13 h18 h21 h50 h51 h57 h66 h67 h73 h77 h82 h83 h85 h89 h110 h116 h118 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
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
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s19475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6910,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z1419 32),(R Z7705 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2647,Z4070⟩,⟨⟨Z320,(R Z7055 u83 83),Z320,Z320⟩,⟨(R u96 Z1643 96),(R (R Z7818 u116 116) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z3054,Z4446⟩,⟨⟨(R u13 Z622 13),(R Z7245 u89 89),(R u13 Z622 13),(R u13 Z622 13)⟩,Z1937,Z3395,Z5091⟩,⟨⟨(R u21 Z1105 21),Z7382,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2235,Z3697,(R Z6737 u89 89)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6963 u83 83),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1466,(R (R Z7726 u89 89) u118 118),Z1466,Z1466⟩,(R u119 (R Z2835 u115 115) 119),Z4166⟩,⟨⟨Z379,(R (R Z7122 u89 89) u116 116),Z379,Z379⟩,(R (R Z1736 u33 33) u50 50),(R (R Z3131 u53 53) u57 57),Z4526⟩,⟨⟨Z749,Z7265,Z749,Z749⟩,(R u48 Z2032 48),Z3454,Z5242⟩,⟨⟨(R u32 Z1210 32),(R Z7590 u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u13 Z2313 13),Z3763,(R Z6808 u83 83)⟩⟩,⟨⟨⟨Z187,Z6994,Z187,Z187⟩,⟨(R u32 Z1532 32),Z7753,(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2958,Z4270⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z7146 u116 116),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R (R Z1815 u67 67) u115 115),(R u119 Z3248 119),Z4628⟩,⟨⟨(R (R u18 (R Z908 u17 17) 18) u50 50),(R Z7323 u83 83),(R (R u18 (R Z908 u17 17) 18) u50 50),(R (R u18 (R Z908 u17 17) 18) u50 50)⟩,(R Z2133 u73 73),Z3522,Z5436⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7609 u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 (R u110 Z2389 110) 112),Z3860,(R Z6842 u116 116)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z7016 u116 116),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1575 32),(R Z7784 u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2998,Z4366⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z7216 u83 83) u89 89),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R (R Z1892 u33 33) u53 53),Z3327,Z4706⟩,⟨⟨(R u18 Z1005 18),(R Z7356 u116 116),(R u18 Z1005 18),(R u18 Z1005 18)⟩,Z2172,Z3618,(R Z6421 u83 83)⟩,⟨⟨Z1364,(R Z7631 u83 83),Z1364,Z1364⟩,(R u113 Z2515 113),Z3880,(R Z6872 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z6915,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u32 Z1431 32),(R Z7710 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2748,Z4104⟩,⟨⟨Z335,(R Z7062 u116 116),Z335,Z335⟩,⟨(R u96 Z1649 96),(R Z7826 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3075,Z4454⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z7249,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,(R u110 Z1959 110),Z3424,Z5116⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z7387 u116 116),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,(R (R Z2240 u108 108) u111 111),Z3704,Z6746⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6968 u83 83),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1484 21),(R Z7736 u118 118),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R Z2862 u55 55),Z4182⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z7127 u89 89),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R Z1761 u66 66),Z3153,Z4536⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z7271,(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,(R u48 Z2045 48),Z3460,Z5260⟩,⟨⟨(R u32 Z1221 32),(R Z7595 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u110 Z2327 110),Z3817,(R (R Z6812 u83 83) u116 116)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z6999,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1546 96),(R Z7760 u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z2968 u50 50) u57 57),Z4314⟩,⟨⟨Z512,Z7157,Z512,Z512⟩,Z1821,(R u48 (R u32 Z3274 32) 48),Z4656⟩,⟨⟨Z944,(R (R Z7327 u83 83) u118 118),Z944,Z944⟩,Z2138,Z3543,Z5459⟩,⟨⟨(R u18 Z1312 18),(R (R Z7613 u83 83) u118 118),(R u18 Z1312 18),(R u18 Z1312 18)⟩,(R u48 Z2403 48),Z3868,(R Z6850 u116 116)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z7024 u116 116),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1582 32),Z7795,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u51 Z3016 51),Z4396⟩,⟨⟨Z565,(R Z7220 u83 83),Z565,Z565⟩,Z1906,Z3339,Z4773⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z7361,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,Z2182,Z3635,Z6645⟩,⟨⟨Z1375,(R Z7690 u89 89),Z1375,Z1375⟩,(R u113 Z2519 113),Z3990,(R Z6890 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6925,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1445 96),(R Z7715 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R Z2757 u50 50) u53 53),Z4134⟩,⟨⟨(R Z347 u67 67),(R Z7099 u83 83),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7840 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z3101 u108 108) u128 128),Z4470⟩,⟨⟨(R u13 Z676 13),Z7254,(R u13 Z676 13),(R u13 Z676 13)⟩,(R Z1998 u55 55),Z3434,Z5213⟩,⟨⟨(R u21 Z1160 21),(R (R Z7580 u83 83) u89 89),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2249 48),Z3712,(R Z6758 u116 116)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6983 u89 89),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7743 u118 118),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R (R (R (R Z2892 u104 104) u116 116) u118 118) u128 128),Z4210⟩,⟨⟨Z472,(R Z7131 u116 116),Z472,Z472⟩,Z1772,Z3163,Z4546⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7280 u116 116),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2083,Z3493,Z5266⟩,⟨⟨(R u96 Z1236 96),(R (R Z7599 u83 83) u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 (R u110 Z2375 110) 112),Z3830,(R Z6817 u83 83)⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),(R Z7004 u118 118),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1556 96),Z7768,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2985,Z4334⟩,⟨⟨Z532,(R Z7162 u116 116),Z532,Z532⟩,Z1848,Z3317,Z4680⟩,⟨⟨(R u51 Z955 51),(R Z7346 u89 89),(R u51 Z955 51),(R u51 Z955 51)⟩,Z2156,Z3560,Z5537⟩,⟨⟨(R u18 Z1327 18),(R (R (R Z7618 u83 83) u116 116) u118 118),(R u18 Z1327 18),(R u18 Z1327 18)⟩,(R u48 Z2409 48),Z3872,Z6860⟩⟩,⟨⟨⟨Z300,Z7035,Z300,Z300⟩,⟨(R u96 Z1602 96),(R Z7805 u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z3031,Z4414⟩,⟨⟨Z591,(R Z7225 u83 83),Z591,Z591⟩,Z1923,Z3375,Z4925⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z7367,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,Z2204,Z3661,Z6721⟩,⟨⟨Z1396,(R Z7695 u89 89),Z1396,Z1396⟩,(R u51 (R u49 Z2577 49) 51),Z4014,(R Z6896 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z6931,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u96 Z1452 96),(R (R Z7720 u89 89) u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u119 Z2823 119),Z4150⟩,⟨⟨Z374,(R Z7104 u83 83),Z374,Z374⟩,Z1723,Z3108,Z4496⟩,⟨⟨(R u110 Z717 110),(R Z7260 u118 118),(R u110 Z717 110),(R u110 Z717 110)⟩,Z2016,Z3447,Z5219⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z7586 u83 83) u89 89),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R u48 Z2259 48),Z3758,(R Z6773 u116 116)⟩⟩,⟨⟨⟨Z164,(R (R Z6987 u89 89) u118 118),Z164,Z164⟩,⟨(R u32 Z1520 32),(R Z7748 u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2930 113),Z4234⟩,⟨⟨(R Z484 u9 9),Z7137,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u51 Z1784 51),(R u110 Z3190 110),Z4602⟩,⟨⟨(R u18 Z900 18),(R Z7286 u118 118),(R u18 Z900 18),(R u18 Z900 18)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3510,Z5283⟩,⟨⟨(R u96 Z1244 96),(R Z7604 u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 (R u110 Z2385 110) 112),Z3848,(R Z6837 u89 89)⟩⟩,⟨⟨⟨Z264,(R Z7011 u118 118),Z264,Z264⟩,⟨(R u96 Z1560 96),Z7775,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2994,Z4350⟩,⟨⟨Z544,Z7179,Z544,Z544⟩,(R (R (R Z1869 u104 104) u108 108) u116 116),Z3323,Z4696⟩,⟨⟨(R u18 Z990 18),(R Z7352 u89 89),(R u18 Z990 18),(R u18 Z990 18)⟩,(R u110 Z2168 110),Z3613,Z5745⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R Z7624 u83 83) u118 118),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u113 Z2507 113),Z3876,(R Z6864 u118 118)⟩⟩,⟨⟨⟨Z309,Z7044,Z309,Z309⟩,⟨(R u96 Z1606 96),(R Z7810 u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R Z3046 u115 115),Z4434⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z7240 u89 89),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1930,Z3385,Z5062⟩,⟨⟨(R u21 (R u18 Z1096 18) 21),Z7375,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,Z2214,Z3668,Z6730⟩,⟨⟨(R (R Z1410 u83 83) u89 89),(R (R Z7699 u89 89) u116 116),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u51 (R u49 Z2590 49) 51),Z4032,(R Z6904 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R Z6911 u116 116),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1420 32),(R (R Z7706 u89 89) u116 116),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u119 (R u113 Z2718 113) 119),Z4078⟩,⟨⟨(R Z326 u5 5),(R Z7057 u89 89),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1644 96),(R Z7820 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3055,Z4448⟩,⟨⟨(R u13 Z628 13),(R Z7246 u89 89),(R u13 Z628 13),(R u13 Z628 13)⟩,Z1943,Z3397,Z5093⟩,⟨⟨(R u18 Z1114 18),(R (R Z7383 u116 116) u118 118),(R u18 Z1114 18),(R u18 Z1114 18)⟩,(R (R Z2236 u108 108) u111 111),Z3699,Z6738⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6964 u83 83),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1477 21),(R Z7731 u89 89),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u119 (R Z2836 u115 115) 119),Z4170⟩,⟨⟨Z380,(R (R Z7123 u89 89) u118 118),Z380,Z380⟩,(R (R Z1737 u33 33) u50 50),Z3144,Z4530⟩,⟨⟨Z767,(R Z7266 u116 116),Z767,Z767⟩,(R u48 Z2035 48),Z3455,Z5247⟩,⟨⟨(R u32 Z1212 32),(R (R Z7591 u83 83) u116 116),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u13 Z2314 13),Z3764,(R Z6809 u83 83)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6995 u116 116),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1533 32),(R (R Z7754 u116 116) u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2959,Z4286⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z7150,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R (R Z1817 u67 67) u115 115),(R u119 Z3252 119),Z4630⟩,⟨⟨Z941,(R Z7324 u83 83),Z941,Z941⟩,(R Z2134 u73 73),Z3524,Z5440⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7610 u83 83),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 (R u110 Z2390 110) 112),Z3861,Z6846⟩⟩,⟨⟨⟨Z275,(R Z7017 u118 118),Z275,Z275⟩,⟨(R u32 Z1577 32),(R Z7785 u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2999,Z4370⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z7217 u83 83),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3328,Z4714⟩,⟨⟨Z1014,(R Z7357 u118 118),Z1014,Z1014⟩,(R u110 Z2179 110),Z3619,(R (R Z6425 u83 83) u116 116)⟩,⟨⟨Z1371,(R Z7632 u83 83),Z1371,Z1371⟩,(R u113 Z2516 113),Z3881,(R Z6873 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6916,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1432 32),(R Z7711 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2749,Z4122⟩,⟨⟨Z336,(R (R Z7096 u83 83) u89 89),Z336,Z336⟩,⟨(R u96 Z1652 96),(R (R Z7834 u116 116) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3077,Z4458⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z7250,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,(R u110 Z1968 110),Z3427,Z5122⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z7391 u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,(R Z2241 u111 111),Z3706,Z6747⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6969 u83 83),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u13 Z1485 13),Z7740,(R u13 Z1485 13),(R u13 Z1485 13)⟩,(R Z2864 u55 55),Z4186⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z7128,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R Z1762 u66 66),Z3156,Z4538⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z7272 u116 116),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R u48 Z2047 48),Z3467,Z5261⟩,⟨⟨(R u96 Z1229 96),(R Z7596 u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u110 Z2329 110),Z3823,(R (R Z6813 u83 83) u118 118)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7000,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1547 96),(R Z7761 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2970 u50 50) u57 57),Z4318⟩,⟨⟨Z529,(R (R Z7158 u116 116) u118 118),Z529,Z529⟩,Z1822,(R u48 (R u32 Z3280 32) 48),Z4666⟩,⟨⟨(R u51 Z945 51),(R Z7330 u83 83),(R u51 Z945 51),(R u51 Z945 51)⟩,Z2144,Z3553,Z5491⟩,⟨⟨(R u18 Z1315 18),(R Z7615 u83 83),(R u18 Z1315 18),(R u18 Z1315 18)⟩,(R u48 Z2406 48),Z3869,Z6855⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z7025 u116 116),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1599 96),(R Z7797 u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u51 Z3017 51),Z4400⟩,⟨⟨Z587,(R (R Z7221 u83 83) u116 116),Z587,Z587⟩,Z1918,Z3352,Z4775⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z7362,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,(R Z2186 u108 108),Z3637,Z6713⟩,⟨⟨Z1376,(R (R Z7691 u89 89) u116 116),Z1376,Z1376⟩,(R (R u113 Z2521 113) u115 115),Z3998,Z6891⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6926 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1446 96),(R Z7716 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R Z2759 u50 50) u53 53),Z4138⟩,⟨⟨(R Z348 u67 67),(R Z7100 u83 83),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7842 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R (R Z3103 u108 108) u116 116) u128 128),Z4488⟩,⟨⟨(R Z697 u46 46),Z7255,(R Z697 u46 46),(R Z697 u46 46)⟩,(R Z2001 u55 55),Z3443,Z5214⟩,⟨⟨(R Z1173 u55 55),(R (R Z7581 u83 83) u89 89),(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u48 Z2253 48),Z3716,Z6763⟩⟩,⟨⟨⟨Z141,(R Z6984 u89 89),Z141,Z141⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z7745,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R u113 Z2921 113),Z4212⟩,⟨⟨Z477,(R Z7132 u118 118),Z477,Z477⟩,(R u51 Z1773 51),(R Z3181 u46 46),Z4550⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7281 u116 116),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2084,Z3495,Z5267⟩,⟨⟨(R u96 Z1238 96),(R (R Z7600 u83 83) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 (R u110 Z2376 110) 112),Z3831,(R Z6829 u89 89)⟩⟩,⟨⟨⟨Z247,Z7006,Z247,Z247⟩,⟨(R u96 Z1557 96),Z7769,(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2986,Z4338⟩,⟨⟨(R Z533 u9 9),(R Z7166 u118 118),(R Z533 u9 9),(R Z533 u9 9)⟩,(R (R (R Z1865 u104 104) u108 108) u116 116),Z3319,Z4686⟩,⟨⟨(R u51 Z956 51),(R (R Z7347 u89 89) u116 116),(R u51 Z956 51),(R u51 Z956 51)⟩,(R Z2159 u46 46),Z3561,Z5603⟩,⟨⟨Z1349,(R (R Z7620 u83 83) u116 116),Z1349,Z1349⟩,(R u48 Z2410 48),Z3873,Z6861⟩⟩,⟨⟨⟨Z305,(R Z7040 u83 83),Z305,Z305⟩,⟨(R u96 Z1603 96),(R Z7806 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z3032,Z4422⟩,⟨⟨Z593,(R Z7226 u83 83),Z593,Z593⟩,Z1924,Z3378,Z5058⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z7369,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,Z2205,Z3663,Z6724⟩,⟨⟨(R (R Z1407 u83 83) u89 89),(R Z7696 u89 89),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u51 (R u49 Z2578 49) 51),Z4024,Z6898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z6960 u83 83) u89 89),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1456 96),(R (R Z7721 u89 89) u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u119 Z2827 119),Z4154⟩,⟨⟨Z375,(R Z7105 u83 83),Z375,Z375⟩,(R (R Z1733 u33 33) u50 50),Z3109,Z4514⟩,⟨⟨Z724,Z7262,Z724,Z724⟩,(R u119 Z2019 119),Z3449,Z5220⟩,⟨⟨Z1201,(R (R Z7587 u83 83) u89 89),Z1201,Z1201⟩,(R u48 Z2261 48),Z3759,Z6777⟩⟩,⟨⟨⟨Z184,(R Z6989 u89 89),Z184,Z184⟩,⟨(R u32 Z1521 32),(R Z7749 u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2933 113),Z4246⟩,⟨⟨Z497,(R Z7139 u116 116),Z497,Z497⟩,(R u51 Z1785 51),Z3211,Z4606⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u50 50),Z7291,(R (R u18 (R Z905 u17 17) 18) u50 50),(R (R u18 (R Z905 u17 17) 18) u50 50)⟩,Z2110,Z3517,Z5290⟩,⟨⟨(R u96 Z1245 96),(R Z7605 u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 (R u110 Z2386 110) 112),Z3849,(R Z6838 u89 89)⟩⟩,⟨⟨⟨Z265,Z7013,Z265,Z265⟩,⟨Z1572,(R Z7776 u116 116),Z1572,Z1572⟩,Z2995,Z4354⟩,⟨⟨Z545,Z7180,Z545,Z545⟩,(R (R (R Z1870 u104 104) u108 108) u116 116),Z3324,Z4698⟩,⟨⟨(R u18 Z991 18),Z7353,(R u18 Z991 18),(R u18 Z991 18)⟩,(R u110 Z2169 110),Z3615,Z6287⟩,⟨⟨(R (R Z1357 u82 82) u89 89),(R (R Z7625 u83 83) u118 118),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R u113 Z2508 113),Z3877,Z6866⟩⟩,⟨⟨⟨Z310,(R Z7047 u116 116),Z310,Z310⟩,⟨(R u96 Z1607 96),Z7815,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z3047 u115 115),Z4438⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z7241 u89 89),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1931,Z3388,Z5064⟩,⟨⟨(R u21 Z1099 21),Z7376,(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2229,Z3670,Z6731⟩,⟨⟨(R (R Z1412 u83 83) u89 89),(R (R Z7700 u89 89) u118 118),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u51 (R u49 Z2591 49) 51),Z4042,(R Z6906 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z6912 u118 118),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1424 32),(R (R Z7707 u89 89) u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u119 (R u113 Z2719 113) 119),Z4080⟩,⟨⟨Z328,Z7059,Z328,Z328⟩,⟨(R u96 Z1645 96),(R Z7821 u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3056,Z4450⟩,⟨⟨(R u13 Z634 13),(R Z7247 u89 89),(R u13 Z634 13),(R u13 Z634 13)⟩,(R u110 Z1955 110),Z3417,Z5094⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7385 u116 116),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R (R Z2237 u108 108) u111 111),Z3701,Z6741⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6965 u83 83) u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R u13 Z1480 13) 21),Z7734,(R u21 (R u13 Z1480 13) 21),(R u21 (R u13 Z1480 13) 21)⟩,(R u119 (R Z2839 u115 115) 119),Z4174⟩,⟨⟨Z391,(R Z7125 u89 89),Z391,Z391⟩,Z1750,Z3147,Z4532⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R Z7267 u118 118),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,(R u48 Z2039 48),Z3456,Z5253⟩,⟨⟨(R u32 Z1215 32),(R (R Z7592 u83 83) u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u13 Z2315 13),Z3810,(R Z6810 u83 83)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6996 u118 118),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1534 32),(R Z7757 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2962,Z4294⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z7152 u116 116),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1818,(R u119 Z3255 119),Z4652⟩,⟨⟨Z942,(R Z7325 u83 83),Z942,Z942⟩,(R Z2135 u73 73),Z3525,Z5441⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7611 u83 83),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u110 Z2399 110),Z3864,Z6847⟩⟩,⟨⟨⟨Z289,Z7019,Z289,Z289⟩,⟨(R u32 Z1579 32),(R Z7786 u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u51 Z3004 51),Z4378⟩,⟨⟨(R Z563 u67 67),(R Z7218 u83 83),(R Z563 u67 67),(R Z563 u67 67)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3333,Z4730⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z7359,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,(R u110 Z2180 110),Z3620,(R (R Z6427 u83 83) u116 116)⟩,⟨⟨Z1373,(R Z7688 u89 89),Z1373,Z1373⟩,(R u113 Z2517 113),Z3886,Z6883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6919 u83 83),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1440 96),(R (R Z7712 u89 89) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2750,Z4126⟩,⟨⟨Z341,(R Z7097 u83 83),Z341,Z341⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7835 u116 116) u118 118),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3078,Z4462⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),(R Z7251 u116 116),(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,Z1977,Z3432,Z5146⟩,⟨⟨Z1148,(R (R Z7578 u83 83) u89 89),Z1148,Z1148⟩,(R u48 Z2243 48),Z3708,(R Z6751 u83 83)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6970 u83 83),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 (R u13 Z1486 13) 21),Z7741,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,(R Z2865 u55 55),Z4194⟩,⟨⟨Z459,Z7129,Z459,Z459⟩,(R Z1763 u66 66),Z3157,Z4540⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7273 u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2048 48),Z3488,Z5263⟩,⟨⟨(R u96 Z1232 96),(R Z7597 u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2338,Z3827,(R Z6815 u83 83)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7001,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1548 96),(R Z7762 u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R (R Z2971 u50 50) u57 57),Z4326⟩,⟨⟨Z530,(R Z7160 u116 116),Z530,Z530⟩,Z1831,(R u48 (R u32 Z3283 32) 48),Z4672⟩,⟨⟨(R u51 Z946 51),(R Z7331 u83 83),(R u51 Z946 51),(R u51 Z946 51)⟩,Z2145,Z3557,Z5492⟩,⟨⟨(R u18 Z1316 18),(R Z7616 u83 83),(R u18 Z1316 18),(R u18 Z1316 18)⟩,(R u48 Z2407 48),Z3870,(R Z6857 u116 116)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z7028 u118 118),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1600 96),(R Z7798 u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z3018,Z4402⟩,⟨⟨Z588,(R (R Z7222 u83 83) u118 118),Z588,Z588⟩,Z1920,Z3359,Z4782⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R Z7364 u116 116),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,Z2189,Z3639,(R Z6718 u83 83)⟩,⟨⟨Z1380,(R (R Z7692 u89 89) u118 118),Z1380,Z1380⟩,(R u113 Z2556 113),Z4006,Z6892⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z6927 u118 118),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u96 Z1450 96),(R Z7717 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u119 Z2821 119),Z4142⟩,⟨⟨(R Z349 u67 67),(R (R Z7101 u83 83) u116 116),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7847 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R (R Z3104 u108 108) u116 116) u128 128),Z4492⟩,⟨⟨Z714,Z7256,Z714,Z714⟩,(R Z2002 u55 55),Z3445,Z5215⟩,⟨⟨(R u119 Z1184 119),(R (R (R Z7582 u83 83) u89 89) u116 116),(R u119 Z1184 119),(R u119 Z1184 119)⟩,(R u48 Z2254 48),Z3724,(R Z6766 u83 83)⟩⟩,⟨⟨⟨Z148,(R Z6985 u89 89),Z148,Z148⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z7746,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R u113 Z2924 113),Z4218⟩,⟨⟨Z478,Z7135,Z478,Z478⟩,(R u51 Z1775 51),(R Z3182 u46 46),Z4570⟩,⟨⟨(R u18 Z894 18),(R Z7282 u116 116),(R u18 Z894 18),(R u18 Z894 18)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3496,Z5278⟩,⟨⟨(R u96 Z1241 96),(R Z7602 u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 (R u110 Z2377 110) 112),Z3842,(R Z6831 u89 89)⟩⟩,⟨⟨⟨Z261,Z7008,Z261,Z261⟩,⟨(R u96 Z1558 96),(R Z7770 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2988,Z4342⟩,⟨⟨(R Z534 u9 9),Z7172,(R Z534 u9 9),(R Z534 u9 9)⟩,(R (R Z1866 u104 104) u108 108),Z3321,Z4692⟩,⟨⟨(R Z957 u17 17),(R (R Z7348 u89 89) u118 118),(R Z957 u17 17),(R Z957 u17 17)⟩,(R Z2162 u46 46),Z3572,Z5660⟩,⟨⟨Z1352,(R (R Z7621 u83 83) u116 116),Z1352,Z1352⟩,(R u48 Z2411 48),Z3874,Z6862⟩⟩,⟨⟨⟨Z307,(R Z7042 u89 89),Z307,Z307⟩,⟨(R u96 Z1604 96),(R Z7807 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z3035,Z4426⟩,⟨⟨Z599,(R Z7238 u89 89),Z599,Z599⟩,Z1925,Z3380,Z5060⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z7371 u116 116),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,Z2209,Z3665,(R Z6725 u116 116)⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R Z7697 u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u51 (R u49 Z2579 49) 51),Z4028,Z6900⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z6961 u83 83),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u96 Z1457 96),(R (R Z7722 u89 89) u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u119 Z2833 119),Z4158⟩,⟨⟨Z377,(R Z7106 u83 83),Z377,Z377⟩,(R Z1734 u33 33),Z3115,Z4518⟩,⟨⟨(R u13 Z735 13),Z7263,(R u13 Z735 13),(R u13 Z735 13)⟩,(R u119 Z2022 119),Z3451,Z5233⟩,⟨⟨(R u32 Z1206 32),(R Z7588 u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2295,Z3760,Z6778⟩⟩,⟨⟨⟨Z185,(R Z6991 u89 89),Z185,Z185⟩,⟨(R u32 Z1522 32),Z7751,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2936 113),Z4254⟩,⟨⟨Z501,(R Z7140 u118 118),Z501,Z501⟩,Z1796,(R Z3235 u55 55),Z4610⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u50 50),(R (R Z7321 u83 83) u89 89),(R (R u18 (R Z906 u17 17) 18) u50 50),(R (R u18 (R Z906 u17 17) 18) u50 50)⟩,Z2130,Z3519,Z5308⟩,⟨⟨(R u96 Z1247 96),(R (R Z7606 u83 83) u116 116),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 (R u110 Z2387 110) 112),Z3854,Z6839⟩⟩,⟨⟨⟨Z267,Z7014,Z267,Z267⟩,⟨(R u32 Z1573 32),Z7781,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2996,Z4358⟩,⟨⟨Z548,(R Z7182 u116 116),Z548,Z548⟩,Z1871,Z3325,Z4700⟩,⟨⟨(R u18 Z992 18),Z7354,(R u18 Z992 18),(R u18 Z992 18)⟩,Z2170,Z3616,(R Z6413 u83 83)⟩,⟨⟨(R (R Z1358 u82 82) u89 89),(R (R Z7626 u83 83) u118 118),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R u113 Z2509 113),Z3878,Z6868⟩⟩,⟨⟨⟨Z317,(R Z7048 u118 118),Z317,Z317⟩,⟨(R u96 Z1608 96),Z7816,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z3049 u115 115),Z4442⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z7242 u89 89) u116 116),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1934,Z3392,Z5073⟩,⟨⟨(R u21 (R u18 Z1101 18) 21),(R Z7377 u116 116),(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,Z2230,Z3680,Z6732⟩,⟨⟨Z1413,(R Z7702 u89 89),Z1413,Z1413⟩,(R u51 Z2634 51),Z4050,Z6907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z6914,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1430 32),(R Z7709 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u113 Z2724 113),Z4102⟩,⟨⟨Z334,Z7061,Z334,Z334⟩,⟨(R u96 Z1648 96),(R Z7824 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3073,Z4452⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z7248,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,Z1957,Z3418,Z5100⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z7386 u116 116),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,(R (R Z2238 u108 108) u111 111),Z3703,(R Z6742 u116 116)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6966 u83 83) u118 118),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 (R u13 Z1483 13) 21),(R Z7735 u116 116),(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,Z2840,Z4178⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z7126 u89 89),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R Z1760 u66 66),Z3152,Z4534⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),Z7269,(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,(R u48 Z2044 48),Z3458,Z5255⟩,⟨⟨(R u32 Z1219 32),(R Z7594 u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u110 Z2326 110),Z3813,(R Z6811 u83 83)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z6998,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1535 32),(R Z7758 u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2965,Z4306⟩,⟨⟨(R Z511 u66 66),(R Z7153 u118 118),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1820,(R (R Z3260 u111 111) u128 128),Z4654⟩,⟨⟨(R u51 Z943 51),(R (R Z7326 u83 83) u116 116),(R u51 Z943 51),(R u51 Z943 51)⟩,Z2136,Z3536,Z5455⟩,⟨⟨Z1307,(R (R Z7612 u83 83) u116 116),Z1307,Z1307⟩,(R u48 Z2402 48),Z3866,Z6848⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z7022 u116 116) u118 118),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1581 32),(R Z7790 u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z3009,Z4386⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z7219 u83 83),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3335,Z4769⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z7360,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,(R u110 Z2181 110),Z3632,(R Z6529 u89 89)⟩,⟨⟨Z1374,(R Z7689 u89 89),Z1374,Z1374⟩,(R u113 Z2518 113),Z3978,(R Z6888 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z6921 u89 89),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u96 Z1444 96),(R (R Z7713 u89 89) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2754,Z4130⟩,⟨⟨Z346,(R Z7098 u83 83),Z346,Z346⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7836 u116 116) u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R (R Z3099 u108 108) u116 116) u128 128),Z4466⟩,⟨⟨Z671,(R Z7252 u118 118),Z671,Z671⟩,Z1990,Z3433,Z5211⟩,⟨⟨(R u21 Z1159 21),(R (R Z7579 u83 83) u89 89),(R u21 Z1159 21),(R u21 Z1159 21)⟩,(R u48 Z2247 48),Z3710,Z6755⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6982 u89 89),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z7742 u116 116),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,Z2866,Z4202⟩,⟨⟨Z470,Z7130,Z470,Z470⟩,Z1765,Z3158,Z4542⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7275,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2050 48),Z3491,Z5265⟩,⟨⟨(R u96 Z1235 96),(R Z7598 u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R (R Z2347 u77 77) u111 111),Z3829,(R Z6816 u83 83)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7003 u116 116),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1549 96),Z7767,(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2983,Z4330⟩,⟨⟨Z531,(R Z7161 u116 116),Z531,Z531⟩,Z1834,(R u48 (R u32 Z3284 32) 48),Z4674⟩,⟨⟨(R u51 Z954 51),(R Z7345 u89 89),(R u51 Z954 51),(R u51 Z954 51)⟩,Z2146,Z3559,Z5506⟩,⟨⟨Z1317,(R Z7617 u83 83),Z1317,Z1317⟩,(R u48 Z2408 48),Z3871,(R Z6858 u118 118)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z7030 u118 118),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1601 96),(R (R Z7803 u116 116) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u51 Z3019 51),Z4404⟩,⟨⟨Z590,(R Z7224 u83 83),Z590,Z590⟩,Z1922,Z3372,Z4802⟩,⟨⟨(R u21 Z1044 21),(R Z7365 u118 118),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2203,Z3641,(R Z6720 u89 89)⟩,⟨⟨Z1385,(R Z7694 u89 89),Z1385,Z1385⟩,(R (R (R Z2574 u82 82) u116 116) u118 118),Z4008,Z6894⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6929,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1451 96),(R (R (R Z7718 u89 89) u116 116) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u119 Z2822 119),Z4146⟩,⟨⟨Z354,(R (R Z7102 u83 83) u118 118),Z354,Z354⟩,Z1712,Z3105,Z4494⟩,⟨⟨(R u110 Z715 110),(R Z7259 u116 116),(R u110 Z715 110),(R u110 Z715 110)⟩,(R u119 Z2015 119),Z3446,Z5217⟩,⟨⟨(R u119 Z1194 119),(R (R (R Z7583 u83 83) u89 89) u118 118),(R u119 Z1194 119),(R u119 Z1194 119)⟩,(R u48 Z2255 48),Z3756,Z6772⟩⟩,⟨⟨⟨Z160,(R (R Z6986 u89 89) u116 116),Z160,Z160⟩,⟨Z1519,Z7747,Z1519,Z1519⟩,(R u113 Z2927 113),Z4232⟩,⟨⟨(R Z483 u9 9),Z7136,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u51 Z1782 51),(R Z3184 u46 46),Z4594⟩,⟨⟨(R u18 Z895 18),(R Z7284 u118 118),(R u18 Z895 18),(R u18 Z895 18)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3500,Z5282⟩,⟨⟨(R u96 Z1242 96),(R Z7603 u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 (R u110 Z2378 110) 112),Z3847,(R (R Z6833 u89 89) u116 116)⟩⟩,⟨⟨⟨Z262,Z7009,Z262,Z262⟩,⟨(R u96 Z1559 96),Z7774,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2993,Z4346⟩,⟨⟨(R Z538 u9 9),Z7178,(R Z538 u9 9),(R Z538 u9 9)⟩,(R (R Z1867 u104 104) u116 116),Z3322,Z4694⟩,⟨⟨Z989,(R Z7350 u89 89),Z989,Z989⟩,(R u110 Z2167 110),Z3579,Z5740⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R (R Z7622 u83 83) u116 116),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R u48 (R Z2471 u46 46) 48),Z3875,(R Z6863 u116 116)⟩⟩,⟨⟨⟨Z308,Z7043,Z308,Z308⟩,⟨(R u96 Z1605 96),(R Z7809 u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z3037,Z4430⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z7239 u89 89),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1927,Z3384,Z5061⟩,⟨⟨Z1095,Z7374,Z1095,Z1095⟩,Z2211,Z3666,Z6729⟩,⟨⟨(R Z1409 u89 89),(R Z7698 u89 89),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u51 (R u49 Z2589 49) 51),Z4030,Z6901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z6962 u83 83),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1458 96),(R (R Z7724 u89 89) u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u119 (R Z2834 u115 115) 119),Z4162⟩,⟨⟨Z378,(R Z7118 u89 89),Z378,Z378⟩,(R (R Z1735 u33 33) u50 50),(R (R Z3130 u53 53) u57 57),Z4522⟩,⟨⟨(R u13 Z739 13),Z7264,(R u13 Z739 13),(R u13 Z739 13)⟩,(R (R Z2025 u104 104) u111 111),Z3452,Z5236⟩,⟨⟨(R u32 Z1209 32),(R Z7589 u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2312,Z3761,(R (R Z6807 u83 83) u89 89)⟩⟩,⟨⟨⟨Z186,Z6993,Z186,Z186⟩,⟨(R u32 Z1523 32),Z7752,(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2946,Z4262⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z7144,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R (R Z1814 u67 67) u115 115),(R Z3236 u55 55),Z4614⟩,⟨⟨(R (R u18 (R Z907 u17 17) 18) u50 50),(R Z7322 u83 83),(R (R u18 (R Z907 u17 17) 18) u50 50),(R (R u18 (R Z907 u17 17) 18) u50 50)⟩,(R Z2131 u73 73),Z3521,Z5368⟩,⟨⟨Z1255,(R (R Z7607 u83 83) u118 118),Z1255,Z1255⟩,(R u112 (R u110 Z2388 110) 112),Z3859,Z6840⟩⟩,⟨⟨⟨(R Z270 u5 5),Z7015,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1574 32),(R (R Z7782 u116 116) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2997,Z4362⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z7186,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1873,Z3326,Z4702⟩,⟨⟨(R u18 Z993 18),Z7355,(R u18 Z993 18),(R u18 Z993 18)⟩,Z2171,Z3617,(R Z6415 u83 83)⟩,⟨⟨Z1360,(R Z7630 u83 83),Z1360,Z1360⟩,(R u113 Z2510 113),Z3879,(R (R Z6869 u116 116) u118 118)⟩⟩,⟨⟨⟨Z318,Z7050,Z318,Z318⟩,⟨(R u32 Z1642 32),Z7817,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z3051 u115 115),Z4444⟩,⟨⟨(R u13 Z621 13),(R (R Z7243 u89 89) u118 118),(R u13 Z621 13),(R u13 Z621 13)⟩,Z1936,Z3393,Z5090⟩,⟨⟨(R u21 (R u18 Z1102 18) 21),(R Z7378 u118 118),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,Z2231,Z3688,(R Z6735 u83 83)⟩,⟨⟨(R u32 Z1418 32),(R Z7704 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u51 Z2637 51),Z4062,Z6909⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19475 ok19475)
