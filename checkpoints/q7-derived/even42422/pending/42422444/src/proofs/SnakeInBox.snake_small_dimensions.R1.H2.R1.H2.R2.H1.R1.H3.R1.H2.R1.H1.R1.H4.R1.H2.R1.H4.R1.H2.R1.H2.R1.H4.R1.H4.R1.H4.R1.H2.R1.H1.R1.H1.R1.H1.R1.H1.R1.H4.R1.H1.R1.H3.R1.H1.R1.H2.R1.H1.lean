import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s35285 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 810737553593761820) (lf 1071946879455838244) (lf 548875)) (node (lf 11611185293) (lf 7527028270378879615000) (lf 11611185293) (lf 11611185293)) (node (lf 7583965201) (lf 5682227753418909384712) (lf 7583965201) (lf 7583965201)) (node (lf 3482023) (lf 882783596854001678) (lf 3482023) (lf 3482023))) (node (node (lf 43432789811215) (lf 918828887084392492) (lf 7748524331441874059332) (lf 43432789811215)) (node (lf 65424633258007) (lf 7379535384781250838556) (lf 65424633258007) (lf 65424633258007)) (node (lf 2039961) (lf 9076536749378697986056) (lf 2039961) (lf 2039961)) (node (lf 3244331) (lf 108856349081620) (lf 3244331) (lf 3244331))) (node (node (lf 31337759301653) (lf 927843783054745658) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 7896044225443127574568) (lf 12685058221) (lf 12685058221)) (node (lf 16913105068) (lf 1098955282677137420) (lf 16913105068) (lf 16913105068)) (node (lf 3318163) (lf 891795194289373206) (lf 3318163) (lf 3318163))) (node (node (lf 104464276209806) (lf 6198790635077291409424) (lf 104464276209806) (lf 104464276209806)) (node (lf 117661570236615) (lf 9371900851529957670964) (lf 117661570236615) (lf 117661570236615)) (node (lf 1144050661371822262) (lf 891789700221157388) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 102265520676922) (lf 1107970178647736346) (lf 102265520676922) (lf 102265520676922)))) (node (node (node (lf 40134926016521) (lf 1116978477548462108) (lf 1098986069003108390) (lf 40134926016521)) (node (lf 130854635823246) (lf 7822230218754297856024) (lf 130854635823246) (lf 130854635823246)) (node (lf 1744981) (lf 7748272096877392019464) (lf 1744981) (lf 1744981)) (node (lf 3490065) (lf 8560181040999756775438) (lf 3490065) (lf 3490065))) (node (node (lf 1187857) (lf 927837191689322542) (lf 1098986069406154820) (lf 1187857)) (node (lf 3825655849) (lf 8043537107742221467678) (lf 3825655849) (lf 3825655849)) (node (lf 6241820701) (lf 1098953083654127624) (lf 6241820701) (lf 6241820701)) (node (lf 3375425) (lf 945863679390810132) (lf 3375425) (lf 3375425))) (node (node (lf 50031738707979) (lf 963880282359513160) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341855) (lf 7379481350381815316524) (lf 8523341855) (lf 8523341855)) (node (lf 139654017433774) (lf 693631311784656908) (lf 139654017433774) (lf 139654017433774)) (node (lf 3309929) (lf 8560172038198548529174) (lf 3309929) (lf 3309929))) (node (node (lf 810740302977712260) (lf 7526983229984559317008) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 110514274869385) (lf 8855365006862502707272) (lf 110514274869385) (lf 110514274869385)) (node (lf 1121531563521933496) (lf 78068681179150) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 900809545336029200) (lf 945840592331096090) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 900812294652502148) (lf 963859941058854942) (lf 1099009158747635750) (lf 900812294652502148)) (node (lf 11879686313) (lf 7896161310237346398232) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 74774978134024) (lf 1761367) (lf 1761367)) (node (lf 3162395) (lf 82465922400276) (lf 3162395) (lf 3162395))) (node (node (lf 14161207443) (lf 954862087988478004) (lf 1044950570459005010) (lf 14161207443)) (node (lf 12416524441) (lf 7822203200455068467230) (lf 12416524441) (lf 12416524441)) (node (lf 1056861) (lf 9002956938666584981512) (lf 1056861) (lf 1056861)) (node (lf 3293511) (lf 1071984262045827092) (lf 3293511) (lf 3293511))) (node (node (lf 981886983952621714) (lf 1117005968225271886) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 466977) (lf 7379517379178834346028) (lf 466977) (lf 466977)) (node (lf 66528305913909) (lf 9002749775282748817420) (lf 66528305913909) (lf 66528305913909)) (node (lf 3342709) (lf 1044917585110171670) (lf 3342709) (lf 3342709))) (node (node (lf 89464347826477860678565896) (lf 7379508356586416799760) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535388872717) (lf 90162369667092) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980541628) (lf 8559964868217642598414) (lf 16980541628) (lf 16980541628)) (node (lf 702645109250031640) (lf 90168141070372) (lf 702645109250031640) (lf 702645109250031640)))) (node (node (node (lf 9887797112474236461066) (lf 900812295390167080) (lf 1098987168514752562) (lf 9887797112474236461066)) (node (lf 64325524299827) (lf 7822176177757792567324) (lf 64325524299827) (lf 64325524299827)) (node (lf 14430036119) (lf 7231817306008113594376) (lf 14430036119) (lf 14430036119)) (node (lf 3178789) (lf 1071941381091704852) (lf 3178789) (lf 3178789))) (node (node (lf 1252030385236410391) (lf 954863187500105782) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12752216218) (lf 9371720700947792756776) (lf 12752216218) (lf 12752216218)) (node (lf 132506789159081) (lf 639588116256112652) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162451) (lf 8781343815899115896854) (lf 3162451) (lf 3162451))) (node (node (lf 17044242358287) (lf 1117010366271782998) (lf 17044242358287) (lf 17044242358287)) (node (lf 11953868503918762827842) (lf 9371846805035894243374) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 69827109511223) (lf 1071933684510507020) (lf 69827109511223) (lf 69827109511223)) (node (lf 3244411) (lf 738675009471676442) (lf 3244411) (lf 3244411))) (node (node (lf 7181131823) (lf 8855139800492854706200) (lf 7181131823) (lf 7181131823)) (node (lf 100949364644900102929432590) (lf 1107975676205760545) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1056889) (lf 7305649321597894688782) (lf 1056889) (lf 1056889)) (node (lf 954852741401444376) (lf 7748524313849688014884) (lf 954852741401444376) (lf 954852741401444376))))) (node (node (node (node (lf 1335443) (lf 837755297094647836) (lf 107756703334438) (lf 1335443)) (node (lf 3288719399) (lf 6715389545532692463640) (lf 3288719399) (lf 3288719399)) (node (lf 1522266157712302146) (lf 7231754255613330292744) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 3211529) (lf 1071934784022134798) (lf 3211529) (lf 3211529))) (node (node (lf 43433863536651) (lf 981879287706239020) (lf 9076689904751377694788) (lf 43433863536651)) (node (lf 93696104730989123407855638) (lf 7822338307344378200092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072694811) (lf 891787497707978760) (lf 67626072694811) (lf 67626072694811)) (node (lf 3391789) (lf 134148203528212) (lf 3391789) (lf 3391789))) (node (node (lf 10330428900450345582600) (lf 963872580610580538) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16980091053) (lf 7527172394363048755240) (lf 16980091053) (lf 16980091053)) (node (lf 62129856700463) (lf 6051207673089068548108) (lf 62129856700463) (lf 62129856700463)) (node (lf 3473761) (lf 1098960780235423766) (lf 3473761) (lf 3473761))) (node (node (lf 270361) (lf 6715299469142098378768) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 7822320307239519846454) (lf 1646665) (lf 1646665)) (node (lf 66528440393833) (lf 9076743917160580661260) (lf 66528440393833) (lf 66528440393833)) (node (lf 702640711203520528) (lf 8560172040397571784730) (lf 702640711203520528) (lf 702640711203520528)))) (node (node (node (lf 1188989886728896521) (lf 774708756708950046) (lf 1044943972181000230) (lf 1188989886728896521)) (node (lf 3288719377) (lf 7527091320773662916632) (lf 3288719377) (lf 3288719377)) (node (lf 46734814781461) (lf 639585922064695304) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293461) (lf 8560235084195285319694) (lf 3293461) (lf 3293461))) (node (node (lf 44531361882121) (lf 1080959579020197934) (lf 9076743949046417866822) (lf 44531361882121)) (node (lf 3825639449) (lf 6862963501421172195358) (lf 3825639449) (lf 3825639449)) (node (lf 6376087639) (lf 7748515291257270468616) (lf 6376087639) (lf 6376087639)) (node (lf 3506497) (lf 1107993268392067092) (lf 3506497) (lf 3506497))) (node (node (lf 10404369013426501148682) (lf 1117002669690388552) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325179) (lf 6715425585324827770924) (lf 17114325179) (lf 17114325179)) (node (lf 111225898279995991730552880) (lf 8559982881516640485388) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3260783) (lf 882787998524538902) (lf 3260783) (lf 3260783))) (node (node (lf 161631833489447) (lf 9297870661063897497616) (lf 161631833489447) (lf 161631833489447)) (node (lf 15638012101) (lf 9298113888429124780108) (lf 15638012101) (lf 15638012101)) (node (lf 68727731871803) (lf 1044913185855012878) (lf 68727731871803) (lf 68727731871803)) (node (lf 927831143100301328) (lf 9076870025646728658970) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 106507) (lf 1116982328389730334) (lf 134148606820390) (lf 106507)) (node (lf 16174686377) (lf 6420178592157042720796) (lf 16174686377) (lf 16174686377)) (node (lf 65426781003799) (lf 675614714251886600) (lf 65426781003799) (lf 65426781003799)) (node (lf 3375389) (lf 945838390622994452) (lf 3375389) (lf 3375389))) (node (node (lf 46731190542357) (lf 981883685752750132) (lf 1108000965242306642) (lf 46731190542357)) (node (lf 4094124083) (lf 7600869293167915466782) (lf 4094124083) (lf 4094124083)) (node (lf 876611) (lf 9076842994153359736840) (lf 876611) (lf 876611)) (node (lf 3457353) (lf 1099009158747635732) (lf 3457353) (lf 3457353))) (node (node (lf 85835946946058649289785356) (lf 1144027563506122819) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564861) (lf 7896161321232462676012) (lf 1564861) (lf 1564861)) (node (lf 1675407238955171892) (lf 882782497342275596) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3277175) (lf 9076897045045469675542) (lf 3277175) (lf 3277175))) (node (node (lf 828759099802157192) (lf 7896107262643771342864) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1495245659191222284) (lf 135247849332756) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 69827243663455) (lf 675618017618608142) (lf 69827243663455) (lf 69827243663455)) (node (lf 774708756306296856) (lf 1044925280483164196) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 95118293082253) (lf 963862690173468712) (lf 1098993765584617522) (lf 95118293082253)) (node (lf 64324987297813) (lf 7822194192156302082076) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164759) (lf 8781343808202534502408) (lf 135804116164759) (lf 135804116164759)) (node (lf 3309861) (lf 90162503909396) (lf 3309861) (lf 3309861))) (node (node (lf 100615985504407) (lf 1080963977066709046) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124061) (lf 7527082322370501181480) (lf 4094124061) (lf 4094124061)) (node (lf 131957033337000) (lf 9002650696090946486284) (lf 131957033337000) (lf 131957033337000)) (node (lf 3293523) (lf 738672804811276310) (lf 3293523) (lf 3293523))) (node (node (lf 52228882882575) (lf 1117012565295038554) (lf 52228882882575) (lf 52228882882575)) (node (lf 117111747322053) (lf 7527091336166825705524) (lf 117111747322053) (lf 117111747322053)) (node (lf 1684412239320891446) (lf 7305793435686459179020) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3391869) (lf 945840589646381082) (lf 3391869) (lf 3391869))) (node (node (lf 1342130966965370924) (lf 6420178589958019465240) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 16040714383) (lf 135247849472033) (lf 16040714383) (lf 16040714383)) (node (lf 3195139) (lf 9002749776382260445198) (lf 3195139) (lf 3195139)) (node (lf 1116982327987077144) (lf 9076689887159191650340) (lf 1116982327987077144) (lf 1116982327987077144))))) (node (node (node (node (lf 13221568645) (lf 918820090991370268) (lf 130849266090022) (lf 13221568645)) (node (lf 7449468943) (lf 9371720692151699734552) (lf 7449468943) (lf 7449468943)) (node (lf 133605361377491) (lf 9076428662987640897544) (lf 133605361377491) (lf 133605361377491)) (node (lf 3293453) (lf 7305793436785970806798) (lf 3293453) (lf 3293453))) (node (node (lf 96217938927759) (lf 810743601377476654) (lf 9076743947946906239044) (lf 96217938927759)) (node (lf 104465954168982) (lf 9298113862040845713436) (lf 104465954168982) (lf 104465954168982)) (node (lf 12765696389844770185242) (lf 1098953083654029320) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3277107) (lf 108856349179924) (lf 3277107) (lf 3277107))) (node (node (lf 101165338640520) (lf 1116994973108994106) (lf 101165338640520) (lf 101165338640520)) (node (lf 4228341807) (lf 7822338313941447966760) (lf 4228341807) (lf 4228341807)) (node (lf 13503584176538449985582) (lf 7305586270103599759372) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3162467) (lf 891795194289471510) (lf 3162467) (lf 3162467))) (node (node (lf 29140078370853) (lf 7822104113566684741648) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 7822338321638029361206) (lf 57729259986953) (lf 57729259986953)) (node (lf 13872528070710125199416) (lf 1044912087552032780) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 774708755769425936) (lf 882790197547794458) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 110510650499205) (lf 819744752982736926) (lf 1071972167417741350) (lf 110510650499205)) (node (lf 7583703085) (lf 7527109335172172431384) (lf 7583703085) (lf 7583703085)) (node (lf 12544200348022960848916) (lf 74769340989448) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3293463) (lf 9076842997451894620174) (lf 3293463) (lf 3293463))) (node (node (lf 79724190736521) (lf 1135002774548742190) (lf 1044943973389238342) (lf 79724190736521)) (node (lf 8120639513) (lf 7822194193255813709854) (lf 8120639513) (lf 8120639513)) (node (lf 8523604055) (lf 882780301943144456) (lf 8523604055) (lf 8523604055)) (node (lf 3195205) (lf 1071965570347876372) (lf 3195205) (lf 3195205))) (node (node (lf 102814874558611) (lf 1144024264971190339) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819226783) (lf 7600869300864496861228) (lf 12819226783) (lf 12819226783)) (node (lf 132507192074417) (lf 693631316616495116) (lf 132507192074417) (lf 132507192074417)) (node (lf 3441009) (lf 9002902903167637831702) (lf 3441009) (lf 3441009))) (node (node (lf 31338833174565) (lf 7822176171160722800656) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044945627757707400) (lf 74775448141832) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13946297033705294348346) (lf 78073513017358) (lf 13946297033705294348346) (lf 13946297033705294348346)) (node (lf 963859940119330832) (lf 90163309232164) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 1155085) (lf 1144001175226966046) (lf 1044942872669356082) (lf 1155085)) (node (lf 168228903354419) (lf 7822131141761518780444) (lf 168228903354419) (lf 168228903354419)) (node (lf 12617996332616565440534) (lf 8559964864919107715080) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3490077) (lf 82471559544852) (lf 3490077) (lf 3490077))) (node (node (lf 1243039678521868309) (lf 1135006073083625524) (lf 1108013059870212200) (lf 1243039678521868309)) (node (lf 3959840795) (lf 7527109338470707314718) (lf 3959840795) (lf 3959840795)) (node (lf 1908841) (lf 9076897037348888281096) (lf 1908841) (lf 1908841)) (node (lf 3457357) (lf 134148606820372) (lf 3457357) (lf 3457357))) (node (node (lf 85837127663781805736230924) (lf 1080980466318344259) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548465) (lf 9298276000423524368428) (lf 1548465) (lf 1548465)) (node (lf 139104664330421) (lf 1071933684510408716) (lf 139104664330421) (lf 139104664330421)) (node (lf 3408249) (lf 738675004639838234) (lf 3408249) (lf 3408249))) (node (node (lf 1044936280432255112) (lf 6346382606463792283672) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1679501) (lf 1107967980363235350) (lf 1679501) (lf 1679501)) (node (lf 140204310388927) (lf 7231817309306648477710) (lf 140204310388927) (lf 140204310388927)) (node (lf 810731500307120152) (lf 90168141168676) (lf 810731500307120152) (lf 810731500307120152)))) (node (node (node (lf 112711552966797) (lf 1144006675268616232) (lf 1099005860212703282) (lf 112711552966797)) (node (lf 134153036562613) (lf 7896017197248293535772) (lf 134153036562613) (lf 134153036562613)) (node (lf 1761481) (lf 738665108229881864) (lf 1761481) (lf 1761481)) (node (lf 3227943) (lf 945846087204503572) (lf 3227943) (lf 3227943))) (node (node (lf 118209782210711) (lf 1135007169977540662) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 6863008542915004121128) (lf 8389107765) (lf 8389107765)) (node (lf 1007723) (lf 738667307118788620) (lf 1007723) (lf 1007723)) (node (lf 3359063) (lf 7748371183765775745046) (lf 3359063) (lf 3359063))) (node (node (lf 86441664369572614550765582) (lf 1117024659922944112) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 112163609419908) (lf 7896044232040197341236) (lf 112163609419908) (lf 112163609419908)) (node (lf 136905775538359) (lf 9002893890470824935436) (lf 136905775538359) (lf 136905775538359)) (node (lf 3359103) (lf 1107970178647638042) (lf 3359103) (lf 3359103))) (node (node (lf 1417261) (lf 7600770210677578252312) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 945863682545041476) (lf 5436465225) (lf 5436465225)) (node (lf 3260675) (lf 882783596853903374) (lf 3260675) (lf 3260675)) (node (lf 1143997876692082712) (lf 9002956954059747770404) (lf 1143997876692082712) (lf 1143997876692082712))))) (node (node (node (node (lf 882795696314450053) (lf 963859940924637212) (lf 891820483057057830) (lf 882795696314450053)) (node (lf 104465417232526) (lf 6715425574329711493144) (lf 104465417232526) (lf 104465417232526)) (node (lf 981902380739747986) (lf 639585916427550728) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 3293455) (lf 9002893891570336563214) (lf 3293455) (lf 3293455))) (node (node (lf 95668115996815) (lf 900815593925050414) (lf 1044942873877610564) (lf 95668115996815)) (node (lf 1107989974287310998) (lf 6862945487022662680606) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8389369947) (lf 891787497708077064) (lf 8389369947) (lf 8389369947)) (node (lf 3359031) (lf 134148203626516) (lf 3359031) (lf 3359031))) (node (node (lf 50031738724379) (lf 1144016568389754938) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 9371900844932887904296) (lf 4228309023) (lf 4228309023)) (node (lf 140203773255855) (lf 9076473701182937939980) (lf 140203773255855) (lf 140203773255855)) (node (lf 3309923) (lf 1107967979624480790) (lf 3309923) (lf 3309923))) (node (node (lf 99517413531813) (lf 6420178585559972954128) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101532530700077023240) (lf 7896107285733515526202) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16712130745) (lf 675618010907705358) (lf 16712130745) (lf 16712130745)) (node (lf 810737552788455440) (lf 891797396802551834) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 110512261177481) (lf 900806791725080606) (lf 1071984262045827110) (lf 110512261177481)) (node (lf 11879702701) (lf 9371846792941266337816) (lf 11879702701) (lf 11879702701)) (node (lf 16443416787) (lf 1044909887320129544) (lf 16443416787) (lf 16443416787)) (node (lf 3424537) (lf 1071934784827932686) (lf 3424537) (lf 3424537))) (node (node (lf 96766755192972) (lf 837768491234181172) (lf 1098987168917782598) (lf 96766755192972)) (node (lf 16711622839) (lf 6641611579735509680158) (lf 16711622839) (lf 16711622839)) (node (lf 8523603999) (lf 9076689871766028861448) (lf 8523603999) (lf 8523603999)) (node (lf 3162439) (lf 1071972167417741332) (lf 3162439) (lf 3162439))) (node (node (lf 120409073901723) (lf 1144026463994478659) (lf 120409073901723) (lf 120409073901723)) (node (lf 516145) (lf 8855247897879028072492) (lf 516145) (lf 516145)) (node (lf 16577880275) (lf 7305649320498383061004) (lf 16577880275) (lf 16577880275)) (node (lf 3539313) (lf 9002956946363166375958) (lf 3539313) (lf 3539313))) (node (node (lf 57727112241161) (lf 7379472327789397770256) (lf 57727112241161) (lf 57727112241161)) (node (lf 1687756) (lf 882782501436162060) (lf 1687756) (lf 1687756)) (node (lf 114852675792889672658288700) (lf 675618012786769934) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 1116982327450206224) (lf 1044925280483065892) (lf 1116982327450206224) (lf 1116982327450206224)))) (node (node (node (lf 42333143965709) (lf 810740302842593320) (lf 107760327360562) (lf 42333143965709)) (node (lf 31339638579237) (lf 9371657643955939688476) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134471) (lf 675614719083724808) (lf 14430134471) (lf 14430134471)) (node (lf 3440927) (lf 882790193923571732) (lf 3440927) (lf 3440927))) (node (node (lf 30238650343447) (lf 837769590745808950) (lf 1108019656939978868) (lf 30238650343447)) (node (lf 104466222637210) (lf 6715389554328785485864) (lf 104466222637210) (lf 104466222637210)) (node (lf 66527500509225) (lf 5534662810227242549260) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440975) (lf 693636809342795798) (lf 3440975) (lf 3440975))) (node (node (lf 12617752730) (lf 1144030864524427348) (lf 12617752730) (lf 12617752730)) (node (lf 581699) (lf 7379517380278345973806) (lf 581699) (lf 581699)) (node (lf 1135041812513849524) (lf 882782497342373900) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 3506553) (lf 8560027925209495666714) (lf 3506553) (lf 3506553))) (node (node (lf 3959791627) (lf 7526974227183351070744) (lf 3959791627) (lf 3959791627)) (node (lf 12322920488879407095878) (lf 882795691481792545) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 17114710206) (lf 693632416128122894) (lf 17114710206) (lf 17114710206)) (node (lf 900809545872900120) (lf 8781532974780047196196) (lf 900809545872900120) (lf 900809545872900120)))) (node (node (node (lf 918828892453732493) (lf 819749701120606252) (lf 130850071887922) (lf 918828892453732493)) (node (lf 65424767508519) (lf 7527091322972686172188) (lf 65424767508519) (lf 65424767508519)) (node (lf 2040021) (lf 7748371176069194350600) (lf 2040021) (lf 2040021)) (node (lf 3424553) (lf 1107975676205760532) (lf 3424553) (lf 3424553))) (node (node (lf 963870386419859607) (lf 900822184887869498) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107381) (lf 7896026211044618059816) (lf 12685107381) (lf 12685107381)) (node (lf 16980222125) (lf 891789696731086860) (lf 16980222125) (lf 16980222125)) (node (lf 3539287) (lf 9076536757075279380502) (lf 3539287) (lf 3539287))) (node (node (lf 105014031999119) (lf 1144050653250650179) (lf 105014031999119) (lf 105014031999119)) (node (lf 47834058006599) (lf 7822338320538517733428) (lf 47834058006599) (lf 47834058006599)) (node (lf 140204310421719) (lf 8560181039900245147660) (lf 140204310421719) (lf 140204310421719)) (node (lf 3473791) (lf 945840589646479386) (lf 3473791) (lf 3473791))) (node (node (lf 26941055082509) (lf 6346436649659320827928) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965261) (lf 115456908869665) (lf 7583965261) (lf 7583965261)) (node (lf 3326211) (lf 1071934784022036494) (lf 3326211) (lf 3326211)) (node (lf 774708756574732316) (lf 9076843009546522525732) (lf 774708756574732316) (lf 774708756574732316)))))) (node (node (node (node (node (lf 17314627594) (lf 810733699330375708) (lf 9076897052742051069988) (lf 17314627594)) (node (lf 12684992653) (lf 7822176175558769311768) (lf 12684992653) (lf 12684992653)) (node (lf 1728595) (lf 6051162634893771505672) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 891790796242960398) (lf 3514795) (lf 3514795))) (node (node (lf 43433863553039) (lf 927836092177694764) (lf 8560181070686570725444) (lf 43433863553039)) (node (lf 34638307581975) (lf 7822257242551085383708) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117010369560772760) (lf 738665113867026440) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 3260715) (lf 115454224154644) (lf 3260715) (lf 3260715))) (node (node (lf 10330320810210796666888) (lf 954865386523361338) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12685058205) (lf 9150422822457658785832) (lf 12685058205) (lf 12685058205)) (node (lf 1957999) (lf 1107962482066096140) (lf 1957999) (lf 1957999)) (node (lf 3375457) (lf 945838390623125526) (lf 3375457) (lf 3375457))) (node (node (lf 104464276177038) (lf 6346364587667236257808) (lf 104464276177038) (lf 104464276177038)) (node (lf 13826064583) (lf 7379535399074901999670) (lf 13826064583) (lf 13826064583)) (node (lf 1117028513516011702) (lf 8560235083095773691916) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 734170311808974864) (lf 84670583029786) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 40134926082057) (lf 1144003926019784732) (lf 1107993268392067110) (lf 40134926082057)) (node (lf 1450033) (lf 7896017195049270280216) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 8559928836122088685576) (lf 51132995625029) (lf 51132995625029)) (node (lf 3522833) (lf 8781541969884674048014) (lf 3522833) (lf 3522833))) (node (node (lf 9346855575561) (lf 954858789453594670) (lf 1107993268660912196) (lf 9346855575561)) (node (lf 3825655833) (lf 9297915704756752678942) (lf 3825655833) (lf 3825655833)) (node (lf 8389369933) (lf 1107960283043086344) (lf 8389369933) (lf 8389369933)) (node (lf 3408193) (lf 1044942872669356052) (lf 3408193) (lf 3408193))) (node (node (lf 10404224882845128286218) (lf 963880277192015939) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12819325111) (lf 7527055302971760164908) (lf 12819325111) (lf 12819325111)) (node (lf 1974385) (lf 7231817308207136849932) (lf 1974385) (lf 1974385)) (node (lf 3342697) (lf 8781532967083465801750) (lf 3342697) (lf 3342697))) (node (node (lf 810742502000967812) (lf 7822131135164449013776) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15638012103) (lf 7896161336625625464904) (lf 15638012103) (lf 15638012103)) (node (lf 69827377979483) (lf 882783596853755918) (lf 69827377979483) (lf 69827377979483)) (node (lf 900799095143686160) (lf 9076843004048964386842) (lf 900799095143686160) (lf 900799095143686160)))) (node (node (node (lf 900812294652559497) (lf 963857187447791646) (lf 1108016358136594470) (lf 900812294652559497)) (node (lf 11879686289) (lf 9371900836136794882072) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470535) (lf 5682272789415183171592) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244315) (lf 82466727706644) (lf 3244315) (lf 3244315))) (node (node (lf 14161240211) (lf 954862082686738484) (lf 9076870056433054236754) (lf 14161240211)) (node (lf 16711622825) (lf 6715425577628246376478) (lf 16711622825) (lf 16711622825)) (node (lf 761889) (lf 945830696726446088) (lf 761889) (lf 761889)) (node (lf 3342663) (lf 1099005860212703252) (lf 3342663) (lf 3342663))) (node (node (lf 1286173) (lf 1117005965339246659) (lf 1286173) (lf 1286173)) (node (lf 1056825) (lf 7527091331768779194412) (lf 1056825) (lf 1056825)) (node (lf 68727329169461) (lf 9076536751577721241612) (lf 68727329169461) (lf 68727329169461)) (node (lf 3211639) (lf 9003083047152732979222) (lf 3211639) (lf 3211639))) (node (node (lf 128104447385737) (lf 7379517363785671557136) (lf 128104447385737) (lf 128104447385737)) (node (lf 51132458639373) (lf 107756703195156) (lf 51132458639373) (lf 51132458639373)) (node (lf 2089087) (lf 8781325797102559870990) (lf 2089087) (lf 2089087)) (node (lf 734173610880778264) (lf 882795691481907236) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 9887797121271134789642) (lf 918826693899681832) (lf 1107994367903711282) (lf 9887797121271134789642)) (node (lf 29140480991253) (lf 7895963154052764991516) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650839) (lf 7305604282303086018568) (lf 16577650839) (lf 16577650839)) (node (lf 3195173) (lf 1098962979258581012) (lf 3195173) (lf 3195173))) (node (node (lf 1252047979033067543) (lf 954863182198366262) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1548349) (lf 6715425583125804515368) (lf 1548349) (lf 1548349)) (node (lf 136904835670185) (lf 7231763265011608305676) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195219) (lf 9002704744784033169430) (lf 3195219) (lf 3195219))) (node (node (lf 52228882915351) (lf 1135024764781297750) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459208065542299714) (lf 8043699246124900122670) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 66528440148023) (lf 1098955282677383180) (lf 66528440148023) (lf 66528440148023)) (node (lf 3277179) (lf 84665751093274) (lf 3277179) (lf 3277179))) (node (node (lf 7181033483) (lf 9371648634557661675544) (lf 7181033483) (lf 7181033483)) (node (lf 12322920488879339913230) (lf 90168141053985) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1056881) (lf 7748371179367729233934) (lf 1056881) (lf 1056881)) (node (lf 963859940656201752) (lf 8560181053094384680996) (lf 963859940656201752) (lf 963859940656201752))))) (node (node (node (node (lf 10872832132) (lf 900809546141335580) (lf 108856349179942) (lf 10872832132)) (node (lf 4228243495) (lf 7379472332187444281368) (lf 4228243495) (lf 4228243495)) (node (lf 1522266157846519874) (lf 7748263089678137262088) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 3293449) (lf 1098956382189010958) (lf 3293449) (lf 3293449))) (node (node (lf 43433863667727) (lf 1080958479508570156) (lf 891820486546735172) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 9298077833243826683932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696389844770185298) (lf 945830694041731080) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3162419) (lf 135247849373716) (lf 3162419) (lf 3162419))) (node (node (lf 101715094462601) (lf 981886984287633466) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091037) (lf 7822320299542938452008) (lf 16980091037) (lf 16980091037)) (node (lf 69826438094895) (lf 675616912469835788) (lf 69826438094895) (lf 69826438094895)) (node (lf 3490145) (lf 1107967979624382486) (lf 3490145) (lf 3490145))) (node (node (lf 270353) (lf 6862873421732043227152) (lf 270353) (lf 270353)) (node (lf 57729259987013) (lf 7896107283534492270646) (lf 57729259987013) (lf 57729259987013)) (node (lf 13872528070710259515496) (lf 945832895749701644) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 734173610343907344) (lf 8781532969282489057306) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 1188989886728962057) (lf 783715955963707422) (lf 1098987168514752550) (lf 1188989886728962057)) (node (lf 7583703087) (lf 7822239225953552613400) (lf 7583703087) (lf 7583703087)) (node (lf 64327135158293) (lf 675614712372822024) (lf 64327135158293) (lf 64327135158293)) (node (lf 3326229) (lf 8781596013080202592270) (lf 3326229) (lf 3326229))) (node (node (lf 82209907429036952849072140) (lf 1080959575597277230) (lf 945864781586907206) (lf 82209907429036952849072140)) (node (lf 8120639541) (lf 7379472335485979164702) (lf 8120639541) (lf 8120639541)) (node (lf 8523604059) (lf 8560172030501967134728) (lf 8523604059) (lf 8523604059)) (node (lf 3522881) (lf 107760327360532) (lf 3522881) (lf 3522881))) (node (node (lf 87421711769747) (lf 1117002666804314179) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819292335) (lf 6862999537914772619308) (lf 12819292335) (lf 12819292335)) (node (lf 13577380161131920359472) (lf 8781343810401557757964) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3285391) (lf 7748524306153106620438) (lf 3285391) (lf 3285391))) (node (node (lf 161631833538599) (lf 6641584550441164013584) (lf 161631833538599) (lf 161631833538599)) (node (lf 13490495625) (lf 9371900864724097204300) (lf 13490495625) (lf 13490495625)) (node (lf 69827243499579) (lf 1071934784021889038) (lf 69827243499579) (lf 69827243499579)) (node (lf 927820693310562320) (lf 1071941381897699354) (lf 927820693310562320) (lf 927820693310562320)))) (node (node (node (lf 1812062219) (lf 1116979577060089886) (lf 135248118464550) (lf 1812062219)) (node (lf 16174686353) (lf 6862900449926877265948) (lf 16174686353) (lf 16174686353)) (node (lf 65427317907527) (lf 7231799291609604079624) (lf 65427317907527) (lf 65427317907527)) (node (lf 3391773) (lf 1071939182068416532) (lf 3391773) (lf 3391773))) (node (node (lf 46732801155093) (lf 1080962877555081268) (lf 9003083092232709718120) (lf 46732801155093)) (node (lf 8254890043) (lf 7896017198347805163550) (lf 8254890043) (lf 8254890043)) (node (lf 23757406274) (lf 1044909888528777224) (lf 23757406274) (lf 23757406274)) (node (lf 3490121) (lf 1108016358136594452) (lf 3490121) (lf 3490121))) (node (node (lf 85837127537679366701088780) (lf 963886879429279828) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564857) (lf 9150539918246993887276) (lf 1564857) (lf 1564857)) (node (lf 139104933028083) (lf 891789696731234316) (lf 139104933028083) (lf 139104933028083)) (node (lf 3309943) (lf 1098960780638715926) (lf 3309943) (lf 3309943))) (node (node (lf 1044936280432255140) (lf 9371846788543219826704) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 12249052440094493409292) (lf 738672804677034006) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 115457138711704186634616894) (lf 6051225688587089690638) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (node (lf 783715955561054232) (lf 1071946878650040356) (lf 783715955561054232) (lf 783715955561054232)))) (node (node (node (lf 112710479126669) (lf 981877088682983464) (lf 1108000964973576242) (lf 112710479126669)) (node (lf 93091568025198314593337364) (lf 7379508363183486566428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 9002704737087451774984) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326245) (lf 90163309215764) (lf 3326245) (lf 3326245))) (node (node (lf 118208171548823) (lf 1116992774085738550) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107771) (lf 7822230227550390878248) (lf 8389107771) (lf 8389107771)) (node (lf 136355079848104) (lf 639588121087950860) (lf 136355079848104) (lf 136355079848104)) (node (lf 3342675) (lf 738672805616582678) (lf 3342675) (lf 3342675))) (node (node (lf 86440483642843358226989070) (lf 1135026963804553306) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 117111478853765) (lf 7822239241346715402292) (lf 117111478853765) (lf 117111478853765)) (node (lf 1684415537855774774) (lf 7748515293456293724172) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3416479) (lf 1044919782924927002) (lf 3416479) (lf 3416479))) (node (node (lf 1342130966160048138) (lf 6641539518842936737816) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 131405532684431) (lf 891820483057057825) (lf 131405532684431) (lf 131405532684431)) (node (lf 3219847) (lf 9076536752677232869390) (lf 3219847) (lf 3219847)) (node (lf 1116976278525206552) (lf 891802894360690724) (lf 1116976278525206552) (lf 1116976278525206552))))) (node (node (node (node (lf 11074117765) (lf 927831143905607708) (lf 134148203626534) (lf 11074117765)) (node (lf 61026049777679) (lf 6715398552731947221016) (lf 61026049777679) (lf 61026049777679)) (node (lf 133605092909203) (lf 630578722809937928) (lf 133605092909203) (lf 133605092909203)) (node (lf 3162383) (lf 7748515294555805351950) (lf 3162383) (lf 3162383))) (node (node (lf 113810124972175) (lf 819750800632234030) (lf 945863682075279428) (lf 113810124972175)) (node (lf 135252682408119) (lf 9371900838335818137628) (lf 135252682408119) (lf 135252682408119)) (node (lf 14698569883) (lf 1107960283042988040) (lf 14698569883) (lf 14698569883)) (node (lf 3309875) (lf 115454224252948) (lf 3309875) (lf 3309875))) (node (node (lf 1269787) (lf 1116994970222878778) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 7896125290236420390952) (lf 4228341791) (lf 4228341791)) (node (lf 140203907735759) (lf 7748308127873434304524) (lf 140203907735759) (lf 140203907735759)) (node (lf 3195235) (lf 945838390623223830) (lf 3195235) (lf 3195235))) (node (node (lf 160531650773029) (lf 5829873768000938803216) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729259970569) (lf 7896125297933001785398) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905775554793) (lf 1071933685316304908) (lf 136905775554793) (lf 136905775554793)) (node (lf 774698305241579536) (lf 7748524308352129875994) (lf 774698305241579536) (lf 774698305241579536)))) (node (node (node (lf 92919001325701) (lf 837759151492251678) (lf 1098993765584617510) (lf 92919001325701)) (node (lf 3288670225) (lf 7822257240352062128152) (lf 3288670225) (lf 3288670225)) (node (lf 12544308438262509879316) (lf 74770146295816) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3326231) (lf 1044913187063660558) (lf 3326231) (lf 3326231))) (node (node (lf 97316511015053) (lf 1144009973803499566) (lf 9003083073541012045894) (lf 97316511015053)) (node (lf 12416639157) (lf 7895981169550786134046) (lf 12416639157) (lf 12416639157)) (node (lf 6376054815) (lf 7748524298456525225992) (lf 6376054815) (lf 6376054815)) (node (lf 3260741) (lf 1098987168514752532) (lf 3260741) (lf 3260741))) (node (node (lf 120407060603027) (lf 954875282128011340) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325167) (lf 7822230229749414133804) (lf 17114325167) (lf 17114325167)) (node (lf 132507124957360) (lf 738667307253137420) (lf 132507124957360) (lf 132507124957360)) (node (lf 3457393) (lf 9076689879462610255894) (lf 3457393) (lf 3457393))) (node (node (lf 22542605918217) (lf 9371702673355143708688) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698537165) (lf 675616918576742412) (lf 14698537165) (lf 14698537165)) (node (lf 13946306040904549089338) (lf 5682272792713718054926) (lf 13946306040904549089338) (lf 13946306040904549089338)) (node (lf 963849490866397200) (lf 882795691481808932) (lf 963849490866397200) (lf 963849490866397200)))) (node (node (node (lf 42332338626571) (lf 774711505823563816) (lf 1071964470836232242) (lf 42332338626571)) (node (lf 168229171789875) (lf 8855148809891132719132) (lf 168229171789875) (lf 168229171789875)) (node (lf 12618104422856248672278) (lf 8781325793804024987656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3522845) (lf 738675003700232212) (lf 3522845) (lf 3522845))) (node (node (lf 1243039680132481045) (lf 1144013272338382900) (lf 9076897093423981297774) (lf 1243039680132481045)) (node (lf 8254873651) (lf 7822257243650597011486) (lf 8254873651) (lf 8254873651)) (node (lf 66528037642313) (lf 1098953084057321480) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490125) (lf 135248118464532) (lf 3490125) (lf 3490125))) (node (node (lf 103914386186381) (lf 1117009266760155220) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515697) (lf 7379508373079091216430) (lf 1515697) (lf 1515697)) (node (lf 1135043461982863572) (lf 1098955282677284876) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3424633) (lf 7231862351899992031258) (lf 3424633) (lf 3424633))) (node (node (lf 3959808045) (lf 6420169582758764707864) (lf 3959808045) (lf 3959808045)) (node (lf 13758931085) (lf 891797393312587802) (lf 13758931085) (lf 13758931085)) (node (lf 17114775790) (lf 7748326143371455447054) (lf 17114775790) (lf 17114775790)) (node (lf 819744752580083736) (lf 7305793448880598712356) (lf 819744752580083736) (lf 819744752580083736)))) (node (node (node (lf 774704907479523460) (lf 783720904101576748) (lf 1108013059601662002) (lf 774704907479523460)) (node (lf 134152768102564) (lf 9371756723147742019612) (lf 134152768102564) (lf 134152768102564)) (node (lf 2040023) (lf 738665109035188232) (lf 2040023) (lf 2040023)) (node (lf 3260711) (lf 1044925280483049492) (lf 3260711) (lf 3260711))) (node (node (lf 819742003801809042) (lf 1144014371850010678) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4094009373) (lf 7379517376979811090472) (lf 4094009373) (lf 4094009373)) (node (lf 16980517069) (lf 76968364245004) (lf 16980517069) (lf 16980517069)) (node (lf 3424599) (lf 8560027923010472411158) (lf 3424599) (lf 3424599))) (node (node (lf 87421577519247) (lf 1144046257687216240) (lf 87421577519247) (lf 87421577519247)) (node (lf 116561655931012) (lf 7822320306140008218676) (lf 116561655931012) (lf 116561655931012)) (node (lf 140204444672215) (lf 9076680866765797359628) (lf 140204444672215) (lf 140204444672215)) (node (lf 3383707) (lf 84670582931482) (lf 3383707) (lf 3383707))) (node (node (lf 3288703013) (lf 7822131139562495524888) (lf 3288703013) (lf 3288703013)) (node (lf 7583965263) (lf 1098986069003108385) (lf 7583965263) (lf 7583965263)) (node (lf 3285391) (lf 891790796242862094) (lf 3285391) (lf 3285391)) (node (lf 734173611149213724) (lf 9076743930354720194596) (lf 734173611149213724) (lf 734173611149213724))))) (node (node (node (node (lf 1122313) (lf 963856087936163868) (lf 945863679390810150) (lf 1122313)) (node (lf 130854635831471) (lf 6862999526919656341528) (lf 130854635831471) (lf 130854635831471)) (node (lf 1089988771796639890) (lf 639585917232857096) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 3375377) (lf 9076680867865308987406) (lf 3375377) (lf 3375377))) (node (node (lf 113260302041231) (lf 900815587818102830) (lf 9003083072441500418116) (lf 113260302041231)) (node (lf 135252682399894) (lf 7379454321087469649950) (lf 135252682399894) (lf 135252682399894)) (node (lf 6241869853) (lf 945830694041829384) (lf 6241869853) (lf 6241869853)) (node (lf 3424567) (lf 135247849472020) (lf 3424567) (lf 3424567))) (node (node (lf 32437673615371) (lf 927851479636181059) (lf 32437673615371) (lf 32437673615371)) (node (lf 8523341879) (lf 9371909852132142661672) (lf 8523341879) (lf 8523341879)) (node (lf 139654084813006) (lf 675616918106980364) (lf 139654084813006) (lf 139654084813006)) (node (lf 3342691) (lf 82471559774230) (lf 3342691) (lf 3342691))) (node (node (lf 6641602578041397330052) (lf 6641539514444890226704) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12101532530700077006856) (lf 7896125300132025040954) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16712114409) (lf 693632409685622798) (lf 16712114409) (lf 16712114409)) (node (lf 810727102260609040) (lf 8560235090792355086362) (lf 810727102260609040) (lf 810727102260609040)))) (node (node (node (lf 756688309946753156) (lf 927831144039825438) (lf 1099005860212703270) (lf 756688309946753156)) (node (lf 11879702697) (lf 7600977376260437671960) (lf 11879702697) (lf 11879702697)) (node (lf 134704470319301) (lf 1071931485487005704) (lf 134704470319301) (lf 134704470319301)) (node (lf 3473689) (lf 1098956382592204814) (lf 3473689) (lf 3473689))) (node (node (lf 96766755192968) (lf 900818892459933748) (lf 1107994368172539974) (lf 96766755192968)) (node (lf 12416622761) (lf 6862972508620426952734) (lf 12416622761) (lf 12416622761)) (node (lf 778333) (lf 891787501197901832) (lf 778333) (lf 778333)) (node (lf 3211591) (lf 1098993765584617492) (lf 3211591) (lf 3211591))) (node (node (lf 837756402579759250) (lf 963883575726948419) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 516129) (lf 9150395803058917769260) (lf 516129) (lf 516129)) (node (lf 2007157) (lf 7748371178268217606156) (lf 2007157) (lf 2007157)) (node (lf 3178869) (lf 9076743922658138800150) (lf 3178869) (lf 3178869))) (node (node (lf 57727112224777) (lf 7379481334988652527632) (lf 57727112224777) (lf 57727112224777)) (node (lf 1786060) (lf 891789696731193356) (lf 1786060) (lf 1786060)) (node (lf 14020102025499227422780) (lf 7231799294908138962958) (lf 14020102025499227422780) (lf 14020102025499227422780)) (node (lf 1116971880478695440) (lf 1071946878649942052) (lf 1116971880478695440) (lf 1116971880478695440)))) (node (node (node (lf 42334217707533) (lf 819747502097350696) (lf 945864778902454322) (lf 42334217707533)) (node (lf 31339638579221) (lf 6346436651858344083484) (lf 31339638579221) (lf 31339638579221)) (node (lf 16577650899) (lf 6051225685288554807304) (lf 16577650899) (lf 16577650899)) (node (lf 3473695) (lf 891797393312530452) (lf 3473695) (lf 3473695))) (node (node (lf 47830836387863) (lf 900819991971561526) (lf 47830836387863) (lf 47830836387863)) (node (lf 12752224443) (lf 7379472340983537303592) (lf 12752224443) (lf 12752224443)) (node (lf 1621361844068098120) (lf 5682236762817187397644) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3457359) (lf 7231817313704694988822) (lf 3457359) (lf 3457359))) (node (node (lf 103364630364300) (lf 1144030862041055299) (lf 103364630364300) (lf 103364630364300)) (node (lf 680003) (lf 7896044228741662457902) (lf 680003) (lf 680003)) (node (lf 1135043461982617780) (lf 891789696731332620) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3539321) (lf 8781388854094412939290) (lf 3539321) (lf 3539321))) (node (node (lf 7181131821) (lf 7600761203478323494936) (lf 7181131821) (lf 7181131821)) (node (lf 12322848423588720590862) (lf 891802890870751265) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 140204243271870) (lf 738668406764765198) (lf 140204243271870) (lf 140204243271870)) (node (lf 918823944382414872) (lf 9002893903664964468772) (lf 918823944382414872) (lf 918823944382414872)))) (node (node (node (lf 918828892453707908) (lf 837764099630121004) (lf 1108019656671526962) (lf 918828892453707908)) (node (lf 34638307680295) (lf 7822239228152575868956) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745049) (lf 8560027915313891016712) (lf 1745049) (lf 1745049)) (node (lf 3522857) (lf 90168141053972) (lf 3522857) (lf 3522857))) (node (node (lf 963870386419851410) (lf 918836589504331834) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107373) (lf 9371765736944066543656) (lf 12685107373) (lf 12685107373)) (node (lf 16913400012) (lf 945832893064839180) (lf 16913400012) (lf 16913400012)) (node (lf 3359067) (lf 738672810448420886) (lf 3359067) (lf 3359067))) (node (node (lf 855771350710796430) (lf 1144052854756982908) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1468216364308684866) (lf 7896125296833490157620) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 140204310421687) (lf 8781541968785162420236) (lf 140204310421687) (lf 140204310421687)) (node (lf 3506559) (lf 1044919782925025306) (lf 3506559) (lf 3506559))) (node (node (lf 33538124849165) (lf 6641584554839210524696) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436448785) (lf 5239505895649074839560) (lf 5436448785) (lf 5436448785)) (node (lf 3350935) (lf 1098956382188912654) (lf 3350935) (lf 3350935)) (node (lf 774704902311346204) (lf 1044925281691566116) (lf 774704902311346204) (lf 774704902311346204)))))) (node (node (node (node (node (lf 1204357) (lf 819744752848519196) (lf 1098968477220110372) (lf 1204357)) (node (lf 846773498580074636) (lf 9371702677753190219800) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 50033618231379) (lf 630578717172793352) (lf 50033618231379) (lf 50033618231379)) (node (lf 3547567) (lf 945833992576712718) (lf 3547567) (lf 3547567))) (node (node (lf 25840603750411) (lf 954857689941966892) (lf 8781541999571487998020) (lf 25840603750411)) (node (lf 65425170161703) (lf 9371783744745506291740) (lf 65425170161703) (lf 65425170161703)) (node (lf 1794139) (lf 74770146443272) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 127550328455188) (lf 3309867) (lf 3309867))) (node (node (lf 10330428900450345598996) (lf 954865381221621818) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16980091061) (lf 9297996775047603634216) (lf 16980091061) (lf 16980091061)) (node (lf 69826572574799) (lf 76974001389580) (lf 69826572574799) (lf 69826572574799)) (node (lf 3408225) (lf 1044917583901671446) (lf 3408225) (lf 3408225))) (node (node (lf 270367) (lf 6420151563962208682000) (lf 270367) (lf 270367)) (node (lf 14362935495) (lf 7527109351664846848054) (lf 14362935495) (lf 14362935495)) (node (lf 1144050111280234678) (lf 8781596011980690964492) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 684626312694005776) (lf 7305793443383040573466) (lf 684626312694005776) (lf 684626312694005776)))) (node (node (node (lf 1188972293469110281) (lf 1144000075715338268) (lf 107760327360550) (lf 1188972293469110281)) (node (lf 3288719405) (lf 9371756720948718764056) (lf 3288719405) (lf 3288719405)) (node (lf 51132995624981) (lf 8781289765007005958152) (lf 51132995624981) (lf 51132995624981)) (node (lf 3178773) (lf 9002902898769591320590) (lf 3178773) (lf 3178773))) (node (node (lf 26939175854093) (lf 963865988708352046) (lf 8781596043866528170054) (lf 26939175854093)) (node (lf 8120639543) (lf 6420241643651337650206) (lf 8120639543) (lf 8120639543)) (node (lf 6241755165) (lf 74774978379784) (lf 6241755165) (lf 6241755165)) (node (lf 3440961) (lf 1071964470836232212) (lf 3440961) (lf 3440961))) (node (node (lf 10404368998033204142090) (lf 1080973872671359048) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819325103) (lf 7600842279266732589100) (lf 12819325103) (lf 12819325103)) (node (lf 13577380161132323209296) (lf 7305604284502109274124) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3211631) (lf 9002893895968383074326) (lf 3211631) (lf 3211631))) (node (node (lf 30239724216359) (lf 7895918111459421437968) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512009) (lf 9371900862525073948744) (lf 13490512009) (lf 13490512009)) (node (lf 69827377979451) (lf 891790796242714638) (lf 69827377979451) (lf 69827377979451)) (node (lf 918823943845543952) (lf 1044919784133427226) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 1006739467) (lf 981874339568369694) (lf 130850071887910) (lf 1006739467)) (node (lf 16174686381) (lf 9372062965723380514840) (lf 16174686381) (lf 16174686381)) (node (lf 65426781003847) (lf 6051207670890045292552) (lf 65426781003847) (lf 65426781003847)) (node (lf 3277083) (lf 882787994900283412) (lf 3277083) (lf 3277083))) (node (node (lf 115459056910483) (lf 963869287243235380) (lf 1071972168223277138) (lf 115459056910483)) (node (lf 16711622809) (lf 6862999530218191224862) (lf 16711622809) (lf 16711622809)) (node (lf 663585) (lf 8781695088973470040072) (lf 663585) (lf 663585)) (node (lf 3375433) (lf 1108013059601661972) (lf 3375433) (lf 3375433))) (node (node (lf 15944730714125) (lf 1135020366734786638) (lf 15944730714125) (lf 15944730714125)) (node (lf 401441) (lf 7822239236948668891180) (lf 401441) (lf 401441)) (node (lf 1675407239156768852) (lf 738667312890281996) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3228023) (lf 9076870023447705403414) (lf 3228023) (lf 3228023))) (node (node (lf 128104984289417) (lf 7527091316375616405520) (lf 128104984289417) (lf 128104984289417)) (node (lf 1495245659191222340) (lf 115454224113684) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 69827243729007) (lf 9002686725987477143566) (lf 69827243729007) (lf 69827243729007)) (node (lf 711652308504789016) (lf 891802890870865956) (lf 711652308504789016) (lf 711652308504789016)))) (node (node (node (lf 86321394720901) (lf 927833893154439208) (lf 108859839004722) (lf 86321394720901)) (node (lf 64324987412517) (lf 9371702679952213475356) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 7748326140072920563720) (lf 135804116164807) (lf 135804116164807)) (node (lf 3227941) (lf 1107970178647539732) (lf 3227941) (lf 3227941))) (node (node (lf 1252047979033116695) (lf 963870386754863158) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094124085) (lf 6862999535715749363752) (lf 4094124085) (lf 4094124085)) (node (lf 136355549880520) (lf 7305550241306580729868) (lf 136355549880520) (lf 136355549880520)) (node (lf 3227987) (lf 9076491721079005593622) (lf 3227987) (lf 3227987))) (node (node (lf 34636696870927) (lf 1144031964036055126) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459212463588810818) (lf 6863008549512073887796) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 69826975031351) (lf 1107962482066341900) (lf 69826975031351) (lf 69826975031351)) (node (lf 3342715) (lf 882790193923670042) (lf 3342715) (lf 3342715))) (node (node (lf 7181131787) (lf 6198817661073102192664) (lf 7181131787) (lf 7181131787)) (node (lf 16040714439) (lf 107756703236129) (lf 16040714439) (lf 16040714439)) (node (lf 3162371) (lf 8560027918612425900046) (lf 3162371) (lf 3162371)) (node (lf 981874339165716504) (lf 8781541981979301953572) (lf 981874339165716504) (lf 981874339165716504))))) (node (node (node (node (lf 9463472261) (lf 900805692213452828) (lf 115454224252966) (lf 9463472261)) (node (lf 3154436111) (lf 7527046284777389129752) (lf 3154436111) (lf 3154436111)) (node (lf 120410953392339) (lf 8559919828922833928200) (lf 120410953392339) (lf 120410953392339)) (node (lf 3178765) (lf 1107963581577969678) (lf 3178765) (lf 3178765))) (node (node (lf 9961593105863934074890) (lf 1116987276527599660) (lf 8560235113882099269700) (lf 9961593105863934074890)) (node (lf 135802102669463) (lf 9371864809538799108124) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955625000986) (lf 1044909887320277000) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195187) (lf 8187592724) (lf 3195187) (lf 3195187))) (node (node (lf 10268893321) (lf 1080966176089964602) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 7896107275837910876200) (lf 1564735) (lf 1564735)) (node (lf 13503584177088541573198) (lf 675616913275142156) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3514795) (lf 82471559675926) (lf 3514795) (lf 3514795))) (node (node (lf 1351843) (lf 7379382255796850196496) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 9371846809433940754486) (lf 40136939708425) (lf 40136939708425)) (node (lf 13872528070710259515448) (lf 9003056020057410568204) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 711647910458277904) (lf 9002893898167406329882) (lf 711647910458277904) (lf 711647910458277904)))) (node (node (node (lf 84122371432581) (lf 783713201077731358) (lf 1107994367903711270) (lf 84122371432581)) (node (lf 3288703017) (lf 7896026202248525037592) (lf 3288703017) (lf 3288703017)) (node (lf 64327135043605) (lf 693629111150739464) (lf 64327135043605) (lf 64327135043605)) (node (lf 3211543) (lf 9002956941965119864846) (lf 3211543) (lf 3211543))) (node (node (lf 82209907429036952849072136) (lf 1116988376039227438) (lf 8781695123058330501190) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 7527046288075924013086) (lf 3825541145) (lf 3825541145)) (node (lf 6376087583) (lf 8781532959386884407304) (lf 6376087583) (lf 6376087583)) (node (lf 3547567) (lf 945864778902454292) (lf 3547567) (lf 3547567))) (node (node (lf 102815008792731) (lf 1135017068199903304) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292319) (lf 7379508371979579588652) (lf 12819292319) (lf 12819292319)) (node (lf 16175194345) (lf 9002704739286475030540) (lf 16175194345) (lf 16175194345)) (node (lf 3342703) (lf 8560181045397803286550) (lf 3342703) (lf 3342703))) (node (node (lf 1384489) (lf 7379454313390888255504) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 74769341095944) (lf 128106595131529) (lf 128106595131529)) (node (lf 13946306041455445885018) (lf 1098956382188765198) (lf 13946306041455445885018) (lf 13946306041455445885018)) (node (lf 954852740864573456) (lf 1098962979661971482) (lf 954852740864573456) (lf 954852740864573456)))) (node (node (node (lf 122891) (lf 1134996726899245086) (lf 891820483057057842) (lf 122891)) (node (lf 32439284441139) (lf 7379409283991684235292) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426780905495) (lf 7305586267904576503816) (lf 65426780905495) (lf 65426780905495)) (node (lf 3440925) (lf 1098960780235292692) (lf 3440925) (lf 3440925))) (node (node (lf 46732801187861) (lf 1116991674574110772) (lf 9076870068527682142312) (lf 46732801187861)) (node (lf 4228341811) (lf 7527091324072197799966) (lf 4228341811) (lf 4228341811)) (node (lf 1990819) (lf 9003083039456151584776) (lf 1990819) (lf 1990819)) (node (lf 3539273) (lf 130850071887892) (lf 3539273) (lf 3539273))) (node (node (lf 85837127663781805736280084) (lf 963886874261880899) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 9298113870836938735660) (lf 1564849) (lf 1564849)) (node (lf 139104933028053) (lf 945832893064986636) (lf 139104933028053) (lf 139104933028053)) (node (lf 3342711) (lf 1107967979893473302) (lf 3342711) (lf 3342711))) (node (node (lf 1044931881915941000) (lf 5829873772398985314328) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1679557) (lf 882787994900373526) (lf 1679557) (lf 1679557)) (node (lf 115457138711704186097745982) (lf 693632410490978318) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (node (lf 783709902542848024) (lf 1098968476816916516) (lf 783709902542848024) (lf 783709902542848024)))) (node (node (node (lf 112711552868493) (lf 1080956280485314600) (lf 115456908869682) (lf 112711552868493)) (node (lf 103366442524836) (lf 7527082315773431414812) (lf 103366442524836) (lf 103366442524836)) (node (lf 1108003719927611542) (lf 9076491713382424199176) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162407) (lf 882795691481792532) (lf 3162407) (lf 3162407))) (node (node (lf 118209782161559) (lf 1116992771199623222) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 7896017203845363302440) (lf 4094074925) (lf 4094074925)) (node (lf 8255299691) (lf 675616911396077580) (lf 8255299691) (lf 8255299691)) (node (lf 3391829) (lf 7231862349700968775702) (lf 3391829) (lf 3391829))) (node (node (lf 86441664369572614550798358) (lf 1144034163059310682) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 116561924391109) (lf 7896026217641687826484) (lf 116561924391109) (lf 116561924391109)) (node (lf 140204444672243) (lf 8560172032700990390284) (lf 140204444672243) (lf 140204444672243)) (node (lf 3441021) (lf 1071941381091803162) (lf 3441021) (lf 3441021))) (node (node (lf 1342130966965354506) (lf 6862900447727854010392) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 130855776862350) (lf 891820487016497220) (lf 130855776862350) (lf 130855776862350)) (node (lf 3227907) (lf 738668412401909774) (lf 3227907) (lf 3227907)) (node (lf 1134996726496591896) (lf 8560235096289913225252) (lf 1134996726496591896) (lf 1134996726496591896))))) (node (node (node (node (lf 13221601413) (lf 927827290380328988) (lf 135247849472038) (lf 13221601413)) (node (lf 131403519221903) (lf 7379481339386699038744) (lf 131403519221903) (lf 131403519221903)) (node (lf 133605361344659) (lf 5534662808028219293704) (lf 133605361344659) (lf 133605361344659)) (node (lf 3211535) (lf 8560172033800502018062) (lf 3211535) (lf 3211535))) (node (node (lf 113811198713999) (lf 837765199141748782) (lf 8781695121958818873412) (lf 113811198713999)) (node (lf 1107989974287310998) (lf 9298122869240100470812) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14698561690) (lf 74774978281480) (lf 14698561690) (lf 14698561690)) (node (lf 3326259) (lf 127550328553492) (lf 3326259) (lf 3326259))) (node (node (lf 32437673631771) (lf 1135009371618508858) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 9371864816135868874792) (lf 8523341883) (lf 8523341883)) (node (lf 140203907735727) (lf 8781325796003048243212) (lf 140203907735727) (lf 140203907735727)) (node (lf 3228003) (lf 1071939182068645910) (lf 3228003) (lf 3228003))) (node (node (lf 160532187643941) (lf 6198817656675055681552) (lf 160532187643941) (lf 160532187643941)) (node (lf 12101424440460528091144) (lf 9371864823832450269238) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16712130805) (lf 1098955283080577036) (lf 16712130805) (lf 16712130805)) (node (lf 783715955024183312) (lf 8560181047596826542106) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 92919001391241) (lf 837756396606275614) (lf 1108000964973576230) (lf 92919001391241)) (node (lf 7583703081) (lf 7527172385566955733016) (lf 7583703081) (lf 7583703081)) (node (lf 12544308438262509764628) (lf 882780298318872584) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3375385) (lf 9003083042754686468110) (lf 3375385) (lf 3375385))) (node (node (lf 97316510998665) (lf 819754099167117364) (lf 9076870049835984470086) (lf 97316510998665)) (node (lf 12416639145) (lf 8043555122140730982430) (lf 12416639145) (lf 12416639145)) (node (lf 8523604047) (lf 8560181037701221892104) (lf 8523604047) (lf 8523604047)) (node (lf 3293509) (lf 1107994367903711252) (lf 3293509) (lf 3293509))) (node (node (lf 120409073885339) (lf 963882481382768716) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325151) (lf 7896017206044386557996) (lf 17114325151) (lf 17114325151)) (node (lf 16577896691) (lf 738667308058443788) (lf 16577896691) (lf 16577896691)) (node (lf 3482023) (lf 891795197779296278) (lf 3482023) (lf 3482023))) (node (node (lf 57727112241189) (lf 6641602564839673528336) (lf 57727112241189) (lf 57727112241189)) (node (lf 14631420108) (lf 738667307118895116) (lf 14631420108) (lf 14631420108)) (node (lf 2072701) (lf 6051207674188580175886) (lf 2072701) (lf 2072701)) (node (lf 981874338628845584) (lf 891802890870767652) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 42334217674763) (lf 783718705078321192) (lf 1098986069003108402) (lf 42334217674763)) (node (lf 168229171806259) (lf 9150296715071022415900) (lf 168229171806259) (lf 168229171806259)) (node (lf 12618104422856248573974) (lf 9002686722688942260232) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3359007) (lf 84664945688596) (lf 3359007) (lf 3359007))) (node (node (lf 1243039680132513813) (lf 1144013269854871604) (lf 1099009159150338158) (lf 1243039680132513813)) (node (lf 67623924949019) (lf 9297996769550045495326) (lf 67623924949019) (lf 67623924949019)) (node (lf 66528037642281) (lf 1107960283312078856) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359055) (lf 6051225692985136201750) (lf 3359055) (lf 3359055))) (node (node (lf 103364630364300) (lf 1117009263874179139) (lf 103364630364300) (lf 103364630364300)) (node (lf 104466222612656) (lf 7527082325669036064814) (lf 104466222612656) (lf 104466222612656)) (node (lf 1135043461982863540) (lf 1107962482066243596) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3449251) (lf 7305649328194964455450) (lf 3449251) (lf 3449251))) (node (node (lf 3154485259) (lf 6862891440528599253016) (lf 3154485259) (lf 3154485259)) (node (lf 1695823) (lf 90163309215777) (lf 1695823) (lf 1695823)) (node (lf 140204243271870) (lf 8781343811501069385742) (lf 140204243271870) (lf 140204243271870)) (node (lf 837759151089598488) (lf 7748515306650433257508) (lf 837759151089598488) (lf 837759151089598488)))) (node (node (node (lf 918820095555379332) (lf 783720897659125804) (lf 127551536955442) (lf 918820095555379332)) (node (lf 134153036538020) (lf 6863008536317934354460) (lf 134153036538020) (lf 134153036538020)) (node (lf 1761433) (lf 7231862342004387381256) (lf 1761433) (lf 1761433)) (node (lf 3309863) (lf 1071946878649925652) (lf 3309863) (lf 3309863))) (node (node (lf 963857191877664914) (lf 1144014369366499382) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8389107757) (lf 7527091329569755938856) (lf 8389107757) (lf 8389107757)) (node (lf 16980517037) (lf 76969169551372) (lf 16980517037) (lf 16980517037)) (node (lf 3473751) (lf 8781388851895389683734) (lf 3473751) (lf 3473751))) (node (node (lf 105014032031895) (lf 1135043456478969976) (lf 105014032031895) (lf 105014032031895)) (node (lf 116561924366468) (lf 7896107282434980642868) (lf 116561924366468) (lf 116561924366468)) (node (lf 140204444672183) (lf 882782500966400012) (lf 140204444672183) (lf 140204444672183)) (node (lf 3408255) (lf 882790193923768346) (lf 3408255) (lf 3408255))) (node (node (lf 4094009381) (lf 7895918115857467949080) (lf 4094009381) (lf 4094009381)) (node (lf 5436465169) (lf 1107993268392067105) (lf 5436465169) (lf 5436465169)) (node (lf 3293443) (lf 945833992576614414) (lf 3293443) (lf 3293443)) (node (lf 711654507528044572) (lf 945846089889234980) (lf 711654507528044572) (lf 711654507528044572))))) (node (node (node (node (lf 22541666230281) (lf 1080949679992627228) (lf 1044942872669356070) (lf 22541666230281)) (node (lf 130853696299150) (lf 7379508360984463310872) (lf 130853696299150) (lf 130853696299150)) (node (lf 1089990970819895442) (lf 7231763262812585050120) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 3440913) (lf 882783600478027790) (lf 3440913) (lf 3440913))) (node (node (lf 113261375783055) (lf 918829992434565166) (lf 9076870048736472842308) (lf 113261375783055)) (node (lf 1515577) (lf 7600815249972386922526) (lf 1515577) (lf 1515577)) (node (lf 6241820749) (lf 1044909887320375304) (lf 6241820749) (lf 6241820749)) (node (lf 3522871) (lf 8187691028) (lf 3522871) (lf 3522871))) (node (node (lf 50029859659787) (lf 954873083104755784) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228243487) (lf 9372062974519473537064) (lf 4228243487) (lf 4228243487)) (node (lf 139654084812974) (lf 6051225687487578062860) (lf 139654084812974) (lf 139654084812974)) (node (lf 3178857) (lf 7305793441184017317910) (lf 3178857) (lf 3178857))) (node (node (lf 810742502202319010) (lf 6862900443329807499280) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13490512069) (lf 9371864826031473524794) (lf 13490512069) (lf 13490512069)) (node (lf 16712114361) (lf 738668406630416398) (lf 16712114361) (lf 16712114361)) (node (lf 819744752043212816) (lf 9002956948562189631514) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 900803498022609028) (lf 927828389891956766) (lf 1108013059601661990) (lf 900803498022609028)) (node (lf 11879702673) (lf 7822338305145354944536) (lf 11879702673) (lf 11879702673)) (node (lf 16443416773) (lf 1098953083653881864) (lf 16443416773) (lf 16443416773)) (node (lf 3490073) (lf 693636807732150292) (lf 3490073) (lf 3490073))) (node (node (lf 96766755176584) (lf 918833290969448500) (lf 8781695129655400267858) (lf 96766755176584)) (node (lf 12416622745) (lf 7379481342685233922078) (lf 12416622745) (lf 12416622745)) (node (lf 778273) (lf 8560235080896750436360) (lf 778273) (lf 778273)) (node (lf 3227975) (lf 1108000964973576212) (lf 3227975) (lf 3227975))) (node (node (lf 981871590655615122) (lf 1080977171206242382) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 499745) (lf 9297969755648862617644) (lf 499745) (lf 499745)) (node (lf 68727597867093) (lf 8560027917512914272268) (lf 68727597867093) (lf 68727597867093)) (node (lf 3277173) (lf 945838393307840534) (lf 3277173) (lf 3277173))) (node (node (lf 57727649128457) (lf 7527055287578597376016) (lf 57727649128457) (lf 57727649128457)) (node (lf 1786062) (lf 1044912086343491596) (lf 1786062) (lf 1786062)) (node (lf 14020102025498824769596) (lf 7305586271203111387150) (lf 14020102025498824769596) (lf 14020102025498824769596)) (node (lf 1144003925214478352) (lf 1098968476816818212) (lf 1144003925214478352) (lf 1144003925214478352)))) (node (node (node (lf 42334217805837) (lf 837761900606865448) (lf 1044943972181000242) (lf 42334217805837)) (node (lf 33538661834789) (lf 7379454319987958022172) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134423) (lf 693629111956094984) (lf 14430134423) (lf 14430134423)) (node (lf 3490079) (lf 945840589646282772) (lf 3490079) (lf 3490079))) (node (node (lf 47832447000599) (lf 918834390481076278) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466222637210) (lf 7822194198753371848744) (lf 104466222637210) (lf 104466222637210)) (node (lf 1621357445551554600) (lf 6051171644292049518604) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3490127) (lf 7305604289999667413014) (lf 3490127) (lf 3490127))) (node (node (lf 12617752716) (lf 981902377450422358) (lf 12617752716) (lf 12617752716)) (node (lf 1613893) (lf 9371783754641110941742) (lf 1613893) (lf 1613893)) (node (lf 2023543) (lf 945832893065084940) (lf 2023543) (lf 2023543)) (node (lf 3187075) (lf 9002749782979330211866) (lf 3187075) (lf 3187075))) (node (node (lf 7181017099) (lf 7822122132363240767512) (lf 7181017099) (lf 7181017099)) (node (lf 12322920481182758518798) (lf 945846087204503585) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1056895) (lf 738668407570071566) (lf 1056895) (lf 1056895)) (node (lf 927831143637172248) (lf 9076680879959936892964) (lf 927831143637172248) (lf 927831143637172248)))) (node (node (node (lf 1171471) (lf 900814488306475052) (lf 134148606820402) (lf 1171471)) (node (lf 30239992635415) (lf 7896026204447548293148) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040009) (lf 8781388844198808289288) (lf 2040009) (lf 2040009)) (node (lf 3162411) (lf 3355754516) (lf 3162411) (lf 3162411))) (node (node (lf 1253401) (lf 918836583665786938) (lf 1253401) (lf 1253401)) (node (lf 12685107357) (lf 7527109343968265453608) (lf 12685107357) (lf 12685107357)) (node (lf 16913399980) (lf 1044912086343385100) (lf 16913399980) (lf 16913399980)) (node (lf 3490139) (lf 82466727837718) (lf 3490139) (lf 3490139))) (node (node (lf 87421510402190) (lf 5756068777307456864272) (lf 87421510402190) (lf 87421510402190)) (node (lf 1468220762355195970) (lf 9371864822732938641460) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 140204310192311) (lf 9002902897670079692812) (lf 140204310192311) (lf 140204310192311)) (node (lf 3539327) (lf 1071941381091901466) (lf 3539327) (lf 3539327))) (node (node (lf 11068316686594672459788) (lf 6715371531134182948888) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7583965257) (lf 630578715964833800) (lf 7583965257) (lf 7583965257)) (node (lf 3416479) (lf 1107963581577871374) (lf 3416479) (lf 3416479)) (node (lf 783715955829489692) (lf 9003083054849314373668) (lf 783715955829489692) (lf 783715955829489692)))))) (node (node (node (node (node (lf 1335429) (lf 837759151358033948) (lf 1107975676474867748) (lf 1335429)) (node (lf 1433647) (lf 6641602569237720039448) (lf 1433647) (lf 1433647)) (node (lf 1522263958689046594) (lf 630578717978099720) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 3178761) (lf 1044913185855258638) (lf 3178761) (lf 3178761))) (node (node (lf 43432789794827) (lf 963864889196724268) (lf 9002902928456405270596) (lf 43432789794827)) (node (lf 65424633159703) (lf 9371846795140289593372) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626206978131) (lf 882780298319020040) (lf 67626206978131) (lf 67626206978131)) (node (lf 3326251) (lf 130849265991700) (lf 3326251) (lf 3326251))) (node (node (lf 10330428900450345598984) (lf 963872585778118714) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12684992669) (lf 9371783751342576058408) (lf 12684992669) (lf 12684992669)) (node (lf 69826572574767) (lf 5682272791614206427148) (lf 69826572574767) (lf 69826572574767)) (node (lf 3440993) (lf 1071939182068547606) (lf 3440993) (lf 3440993))) (node (node (lf 270365) (lf 6641512492847125954576) (lf 270365) (lf 270365)) (node (lf 14362984647) (lf 7527172402059630149686) (lf 14362984647) (lf 14362984647)) (node (lf 2039929) (lf 9002956940865608237068) (lf 2039929) (lf 2039929)) (node (lf 734172510832263184) (lf 7748515301152875118618) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 1188989885655154697) (lf 756694358199435294) (lf 945864778902454310) (lf 1188989885655154697)) (node (lf 3288719401) (lf 7379517368183718068248) (lf 3288719401) (lf 3288719401)) (node (lf 64327135158341) (lf 9076437670186895654920) (lf 64327135158341) (lf 64327135158341)) (node (lf 3277077) (lf 891790799732785166) (lf 3277077) (lf 3277077))) (node (node (lf 26939175837705) (lf 981880387217866798) (lf 9002956972751445442630) (lf 26939175837705)) (node (lf 3825639465) (lf 6641602572536254922782) (lf 3825639465) (lf 3825639465)) (node (lf 8389369885) (lf 7305793433487435923464) (lf 8389369885) (lf 8389369885)) (node (lf 3473729) (lf 1098986069003108372) (lf 3473729) (lf 3473729))) (node (node (lf 10404369013426366930954) (lf 1080973869248479299) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819325087) (lf 7822203208151649861676) (lf 12819325087) (lf 12819325087)) (node (lf 13577380161132323012656) (lf 7748326142271943819276) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3244399) (lf 9076680872263355498518) (lf 3244399) (lf 3244399))) (node (node (lf 161631296618535) (lf 8043492064049366286352) (lf 161631296618535) (lf 161631296618535)) (node (lf 128106595147913) (lf 7896161338824648720460) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727732002875) (lf 945833992576466958) (lf 68727732002875) (lf 68727732002875)) (node (lf 918813493921603600) (lf 9003083049351756234778) (lf 918813493921603600) (lf 918813493921603600)))) (node (node (node (lf 1812045835) (lf 1080950779504255006) (lf 1108019656671526950) (lf 1812045835)) (node (lf 11879653521) (lf 6198817663272125448220) (lf 11879653521) (lf 11879653521)) (node (lf 47834326425623) (lf 675614713446580232) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293467) (lf 891795194289242132) (lf 3293467) (lf 3293467))) (node (node (lf 29139004497941) (lf 963869282075697204) (lf 1098993765987549266) (lf 29139004497941)) (node (lf 1531963) (lf 7379508364282998194206) (lf 1531963) (lf 1531963)) (node (lf 12987084340327048937504) (lf 9003056017858387312648) (lf 12987084340327048937504) (lf 12987084340327048937504)) (node (lf 3424585) (lf 127551536955412) (lf 3424585) (lf 3424585))) (node (node (lf 51129237069837) (lf 1144027565989544014) (lf 51129237069837) (lf 51129237069837)) (node (lf 96718788214909369626001440) (lf 9371846803936382615596) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1675405039931916340) (lf 76969169698828) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3252619) (lf 1071939182874443798) (lf 3252619) (lf 3252619))) (node (node (lf 128105521160329) (lf 7822320286348798918672) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249052440094493409292) (lf 134148203487252) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 69827243728991) (lf 9076473702282449567758) (lf 69827243728991) (lf 69827243728991)) (node (lf 756694357796782104) (lf 945846087204618276) (lf 756694357796782104) (lf 756694357796782104)))) (node (node (node (lf 112709673787525) (lf 954855490918711336) (lf 1071972167417741362) (lf 112709673787525)) (node (lf 64324987412501) (lf 6641602571436743295004) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 8559982879317617229832) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260709) (lf 84670582833172) (lf 3260709) (lf 3260709))) (node (node (lf 100615582834835) (lf 981884785264377910) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124077) (lf 7379508369780556333096) (lf 4094124077) (lf 4094124077)) (node (lf 136355549880488) (lf 7748272099076415275020) (lf 136355549880488) (lf 136355549880488)) (node (lf 3277139) (lf 693636814174634006) (lf 3277139) (lf 3277139))) (node (node (lf 52228882915343) (lf 1144031961552699459) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459212463857246274) (lf 7379517383576880857140) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1684415537923154006) (lf 76974001635340) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3375485) (lf 891797393312628762) (lf 3375485) (lf 3375485))) (node (node (lf 1342104577880981514) (lf 6346391613663047041048) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 13893165199) (lf 107760797122598) (lf 13893165199) (lf 13893165199)) (node (lf 3187075) (lf 8781388847497343172622) (lf 3187075) (lf 3187075)) (node (lf 1080947480969371672) (lf 9002902910864219226148) (lf 1080947480969371672) (lf 1080947480969371672))))) (node (node (node (node (lf 11074084997) (lf 918823944650850332) (lf 127550328553510) (lf 11074084997)) (node (lf 7449468967) (lf 7822194189957278826520) (lf 7449468967) (lf 7449468967)) (node (lf 120410819158163) (lf 8781280757807751200776) (lf 120410819158163) (lf 120410819158163)) (node (lf 3244301) (lf 78073513263118) (lf 3244301) (lf 3244301))) (node (node (lf 9961593105864873598986) (lf 1144008874291871788) (lf 8781596042767016542276) (lf 9961593105864873598986)) (node (lf 135802505322647) (lf 7896161312436369653788) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357961242) (lf 1071931485487153160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227955) (lf 107756703334420) (lf 3227955) (lf 3227955))) (node (node (lf 12416393367) (lf 1080966172667043898) (lf 12416393367) (lf 12416393367)) (node (lf 4228341815) (lf 9371846801737359360040) (lf 4228341815) (lf 4228341815)) (node (lf 13503521126143666798638) (lf 7231799293808627335180) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3539297) (lf 882787994900512790) (lf 3539297) (lf 3539297))) (node (node (lf 1351717) (lf 7526956208386795044880) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 7600977392753112088630) (lf 44535120453641) (lf 44535120453641)) (node (lf 13872528070710259417144) (lf 9076842996352382992396) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 756694357259911184) (lf 9076680874462378754074) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 92918464454789) (lf 810737553727979550) (lf 108859839004710) (lf 92918464454789)) (node (lf 3288702993) (lf 9371765728147973521432) (lf 3288702993) (lf 3288702993)) (node (lf 12544308438262509879364) (lf 738665108095533064) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3277079) (lf 8781695092272004923406) (lf 3277079) (lf 3277079))) (node (node (lf 82209907429036952849055752) (lf 1116988373153112110) (lf 9076843028238220197958) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 7600833264370896437278) (lf 8120639529) (lf 8120639529)) (node (lf 6376054863) (lf 9076680864566774104072) (lf 6376054863) (lf 6376054863)) (node (lf 3178821) (lf 1044943972181000212) (lf 3178821) (lf 3178821))) (node (node (lf 120407194837147) (lf 1144024267454660680) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325175) (lf 7527082324569524437036) (lf 17114325175) (lf 17114325175)) (node (lf 16175194289) (lf 9076491715581447454732) (lf 16175194289) (lf 16175194289)) (node (lf 3375473) (lf 8781541974282720559126) (lf 3375473) (lf 3375473))) (node (node (lf 26940786663461) (lf 7527028265980833103888) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638012041) (lf 74775448043528) (lf 15638012041) (lf 15638012041)) (node (lf 13946306041455445884986) (lf 1107963581577723918) (lf 13946306041455445884986) (lf 13946306041455445884986)) (node (lf 954842291477438480) (lf 1107970178916728858) (lf 954842291477438480) (lf 954842291477438480)))) (node (node (node (lf 221195) (lf 1144003926154002462) (lf 945863679390810162) (lf 221195)) (node (lf 1378133375436881971) (lf 7526983236581629083676) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 12618104422856248672326) (lf 7748308125674411048968) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3473693) (lf 1107967979624251412) (lf 3473693) (lf 3473693))) (node (node (lf 1243022086335823893) (lf 1116991671687995444) (lf 1071984262851182696) (lf 1243022086335823893)) (node (lf 8254906427) (lf 7379535385880762466334) (lf 8254906427) (lf 8254906427)) (node (lf 1982626) (lf 1071931486293049352) (lf 1982626) (lf 1982626)) (node (lf 3391821) (lf 1108019656671526932) (lf 3391821) (lf 3391821))) (node (node (lf 85837127663781805736280076) (lf 1080980469741125716) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548473) (lf 9371900847131911159852) (lf 1548473) (lf 1548473)) (node (lf 139104933028021) (lf 1044912086343532556) (lf 139104933028021) (lf 139104933028021)) (node (lf 3375481) (lf 738675003834531866) (lf 3375481) (lf 3375481))) (node (node (lf 1044936279962452104) (lf 6198808653873847435288) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13758931085) (lf 882787998994300950) (lf 13758931085) (lf 13758931085)) (node (lf 115457138711701987074490430) (lf 693632411296284686) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (node (lf 810737553325326360) (lf 1107975676205875236) (lf 810737553325326360) (lf 810737553325326360)))) (node (node (node (lf 112710479093893) (lf 1116985077504344104) (lf 1071984262045827122) (lf 112710479093893)) (node (lf 1098981675520925860) (lf 7822230220953321111580) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1761493) (lf 693629117593239560) (lf 1761493) (lf 1761493)) (node (lf 3211559) (lf 891802890870751252) (lf 3211559) (lf 3211559))) (node (node (lf 100615985488019) (lf 1135007172595253302) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074909) (lf 9371756729744811786280) (lf 4094074909) (lf 4094074909)) (node (lf 909419) (lf 693631310173995020) (lf 909419) (lf 909419)) (node (lf 3539285) (lf 7305649325995941199894) (lf 3539285) (lf 3539285))) (node (node (lf 86441664369572614550798350) (lf 1144034160575987779) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 954875284611965060) (lf 9371765743541136310324) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 136905775538391) (lf 8781532961585907662860) (lf 136905775538391) (lf 136905775538391)) (node (lf 3506557) (lf 1098962979258679322) (lf 3506557) (lf 3506557))) (node (node (lf 1342130966965370890) (lf 7379409281792660979736) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 5436465229) (lf 945863679390810145) (lf 5436465229) (lf 5436465229)) (node (lf 3252619) (lf 78068681326606) (lf 3252619) (lf 3252619)) (node (lf 1144003925751349272) (lf 8781596025174830497828) (lf 1144003925751349272) (lf 1144003925751349272))))) (node (node (node (node (lf 13221798021) (lf 954852741669879836) (lf 8187691046) (lf 13221798021)) (node (lf 131404458745999) (lf 7527055291976643887128) (lf 131404458745999) (lf 131404458745999)) (node (lf 1089990970954121427) (lf 6051171642093026263048) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 3244303) (lf 8781532962685419290638) (lf 3244303) (lf 3244303))) (node (node (lf 113811198828687) (lf 837765192699297838) (lf 9076843027138708570180) (lf 113811198828687)) (node (lf 135252279746710) (lf 6420223629252828135454) (lf 135252279746710) (lf 135252279746710)) (node (lf 6241869909) (lf 882780298319118344) (lf 6241869909) (lf 6241869909)) (node (lf 3424565) (lf 130849266090004) (lf 3424565) (lf 3424565))) (node (node (lf 50029859676187) (lf 1144016570873266234) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309039) (lf 7896161319033439420456) (lf 4228309039) (lf 4228309039)) (node (lf 132507191861423) (lf 9002686724887965515788) (lf 132507191861423) (lf 132507191861423)) (node (lf 3260771) (lf 1098960780235522070) (lf 3260771) (lf 3260771))) (node (node (lf 160532187676709) (lf 6346391609265000529936) (lf 160532187676709) (lf 160532187676709)) (node (lf 12101532526851584983048) (lf 7896161326730020814902) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16712130793) (lf 1107962482335334412) (lf 16712130793) (lf 16712130793)) (node (lf 783705504496336912) (lf 9076689881661633511450) (lf 783705504496336912) (lf 783705504496336912)))) (node (node (node (lf 110511187435657) (lf 900809546275553310) (lf 115456908869670) (lf 110511187435657)) (node (lf 7583703057) (lf 7822320290746845429784) (lf 7583703057) (lf 7583703057)) (node (lf 14295916741) (lf 891787497707831304) (lf 14295916741) (lf 14295916741)) (node (lf 3408153) (lf 9076870019049658892302) (lf 3408153) (lf 3408153))) (node (node (lf 79724123619464) (lf 837768497676632116) (lf 1071965571153510470) (lf 79724123619464)) (node (lf 12416639129) (lf 9297933719155262193694) (lf 12416639129) (lf 12416639129)) (node (lf 6375989279) (lf 9002902895471056437256) (lf 6375989279) (lf 6375989279)) (node (lf 3342661) (lf 108859839004692) (lf 3342661) (lf 3342661))) (node (node (lf 120407194820755) (lf 1144026466477916236) (lf 120407194820755) (lf 120407194820755)) (node (lf 9371806279240076607646) (lf 8043591158634331406380) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16443662547) (lf 7231862344203410636812) (lf 16443662547) (lf 16443662547)) (node (lf 3506545) (lf 8560235088593331830806) (lf 3506545) (lf 3506545))) (node (node (lf 57727649128487) (lf 6715389541134645952528) (lf 57727649128487) (lf 57727649128487)) (node (lf 14631420108) (lf 882782497342234636) (lf 14631420108) (lf 14631420108)) (node (lf 68727732084797) (lf 675618011981463566) (lf 68727732084797) (lf 68727732084797)) (node (lf 1080943082922860560) (lf 945846087204519972) (lf 1080943082922860560) (lf 1080943082922860560)))) (node (node (node (lf 24740957921293) (lf 783718698635870248) (lf 1107993268392067122) (lf 24740957921293)) (node (lf 1482805) (lf 9297870667660967264284) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 9076473698983914684424) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3408159) (lf 84665750994964) (lf 3408159) (lf 3408159))) (node (node (lf 1237015) (lf 837769597188259894) (lf 1108016358405095534) (lf 1237015)) (node (lf 8254873627) (lf 6641602578033813061672) (lf 8254873627) (lf 8254873627)) (node (lf 62129453998121) (lf 639588114242846732) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408207) (lf 693636808537489430) (lf 3408207) (lf 3408207))) (node (node (lf 10537353356) (lf 1135023665269669972) (lf 10537353356) (lf 10537353356)) (node (lf 565315) (lf 7822230230848925761582) (lf 565315) (lf 565315)) (node (lf 1117027414004367540) (lf 76974001537036) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 3473785) (lf 7748371185964799000602) (lf 3473785) (lf 3473785))) (node (node (lf 7181033517) (lf 7379400274593406222360) (lf 7181033517) (lf 7181033517)) (node (lf 61028197523471) (lf 90168610930724) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114775742) (lf 9002704740385986658318) (lf 17114775742) (lf 17114775742)) (node (lf 837753098071392280) (lf 8560172045895129923620) (lf 837753098071392280) (lf 837753098071392280)))) (node (node (node (lf 918828891648401540) (lf 810742501865848876) (lf 1108016358136594482) (lf 918828891648401540)) (node (lf 1499191) (lf 7379517370382741323804) (lf 1499191) (lf 1499191)) (node (lf 1745097) (lf 7305649318299359805448) (lf 1745097) (lf 1745097)) (node (lf 3326247) (lf 1098968476816801812) (lf 3326247) (lf 3326247))) (node (node (lf 963870386017198226) (lf 900822190994817082) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107741) (lf 7822239234749645635624) (lf 8389107741) (lf 8389107741)) (node (lf 16174915757) (lf 882782497342128140) (lf 16174915757) (lf 16174915757)) (node (lf 3490135) (lf 9002749780780306956310) (lf 3490135) (lf 3490135))) (node (node (lf 105014032031887) (lf 1144050655733727352) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 9371846808334429126708) (lf 1630279) (lf 1630279)) (node (lf 136905775308983) (lf 7748524300655548481548) (lf 136905775308983) (lf 136905775308983)) (node (lf 3441023) (lf 891797393312727066) (lf 3441023) (lf 3441023))) (node (node (lf 3020201997) (lf 9297870665461944008728) (lf 3020201997) (lf 3020201997)) (node (lf 5436448841) (lf 1098993765584617505) (lf 5436448841) (lf 5436448841)) (node (lf 3318163) (lf 1044913185855160334) (lf 3318163) (lf 3318163)) (node (lf 756694358065217564) (lf 8781695104366632828964) (lf 756694358065217564) (lf 756694358065217564))))) (node (node (node (node (lf 40133852274697) (lf 1116982328255512604) (lf 1071964470836232230) (lf 40133852274697)) (node (lf 1071961176731410574) (lf 7527082313574408159256) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1089990970954113170) (lf 7305550239107557474312) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 3457297) (lf 7748524301755060109326) (lf 3457297) (lf 3457297))) (node (node (lf 113261375897743) (lf 918829986596020270) (lf 1071964471641882692) (lf 113261375897743)) (node (lf 3825655861) (lf 7895963155152276619294) (lf 3825655861) (lf 3825655861)) (node (lf 8389369941) (lf 1071931485487251464) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 891820483057057812) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 954873077803057219) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 6641611587432091074604) (lf 8523341871) (lf 8523341871)) (node (lf 131957436039342) (lf 693631310979350540) (lf 131957436039342) (lf 131957436039342)) (node (lf 3211625) (lf 7748515298953851863062) (lf 3211625) (lf 3211625))) (node (node (lf 774711505958748292) (lf 7379409277394614468624) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128106595147973) (lf 7896161328929044070458) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016057) (lf 78067875872782) (lf 16712016057) (lf 16712016057)) (node (lf 837759150552727568) (lf 9076743924857162055706) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 900812294115631236) (lf 954852741804097566) (lf 127551536955430) (lf 900812294115631236)) (node (lf 16174686383) (lf 9371864807339775852568) (lf 16174686383) (lf 16174686383)) (node (lf 134154714497220) (lf 1107960283042840584) (lf 134154714497220) (lf 134154714497220)) (node (lf 3522841) (lf 738672804676943892) (lf 3522841) (lf 3522841))) (node (node (lf 10403111059) (lf 927840490224205876) (lf 9003056058540317540434) (lf 10403111059)) (node (lf 16711622837) (lf 7527055295275178770462) (lf 16711622837) (lf 16711622837)) (node (lf 761937) (lf 8781596009781667708936) (lf 761937) (lf 761937)) (node (lf 3260743) (lf 115456908869652) (lf 3260743) (lf 3260743))) (node (node (lf 981886983818403986) (lf 1080977167783411779) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 466993) (lf 9371756731943835041836) (lf 466993) (lf 466993)) (node (lf 68727597867061) (lf 8781388846397831544844) (lf 68727597867061) (lf 68727597867061)) (node (lf 3309941) (lf 9076843001849941131286) (lf 3309941) (lf 3309941))) (node (node (lf 89464347826477860678582280) (lf 6715425569931664982032) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1679437) (lf 882783596853862414) (lf 1679437) (lf 1679437)) (node (lf 16980549821) (lf 7748308128972945932302) (lf 16980549821) (lf 16980549821)) (node (lf 734172511369134104) (lf 1107975676205776932) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 9887652997286160605194) (lf 837761894164414504) (lf 1071965570347876402) (lf 9887652997286160605194)) (node (lf 33538661834773) (lf 7527028272577902870556) (lf 33538661834773) (lf 33538661834773)) (node (lf 16577650887) (lf 693629112761401352) (lf 16577650887) (lf 16577650887)) (node (lf 3522847) (lf 1044919782924828692) (lf 3522847) (lf 3522847))) (node (node (lf 47832447049751) (lf 927841589735833654) (lf 47832447049751) (lf 47832447049751)) (node (lf 12617998490) (lf 7895981175048344272936) (lf 12617998490) (lf 12617998490)) (node (lf 136905372803241) (lf 639588115450806284) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539279) (lf 8559982887014198624278) (lf 3539279) (lf 3539279))) (node (node (lf 1302559) (lf 1080981569252753494) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 7822320302841473335342) (lf 46734412161093) (lf 46734412161093)) (node (lf 69827109511255) (lf 1044912086343630860) (lf 69827109511255) (lf 69827109511255)) (node (lf 3219847) (lf 9076536759274302636058) (lf 3219847) (lf 3219847))) (node (node (lf 3959808011) (lf 7895909108658213191704) (lf 3959808011) (lf 3959808011)) (node (lf 12322920488879407095822) (lf 1098968476816801825) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1056893) (lf 7231862345302922264590) (lf 1056893) (lf 1056893)) (node (lf 927825091357073432) (lf 882795695105933348) (lf 927825091357073432) (lf 927825091357073432)))) (node (node (node (lf 25840603766799) (lf 918828892922937388) (lf 135248118464562) (lf 25840603766799)) (node (lf 65424633258023) (lf 9371765730346996776988) (lf 65424633258023) (lf 65424633258023)) (node (lf 1646745) (lf 9002749773083725561864) (lf 1646745) (lf 1646745)) (node (lf 3195179) (lf 107756703236116) (lf 3195179) (lf 3195179))) (node (node (lf 13745439023113) (lf 927843788759089210) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091067) (lf 7822257249148155150376) (lf 16980091067) (lf 16980091067)) (node (lf 16107798700) (lf 1071933684510261260) (lf 16107798700) (lf 16107798700)) (node (lf 3539291) (lf 882787994900414486) (lf 3539291) (lf 3539291))) (node (node (lf 104464276209814) (lf 5829855753602429288464) (lf 104464276209814) (lf 104464276209814)) (node (lf 1468220762757849154) (lf 7896161325630509187124) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1144050661371822294) (lf 9076689873965052117004) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 89620801413150) (lf 1098962979258777626) (lf 89620801413150) (lf 89620801413150))) (node (node (lf 11879686285) (lf 7379454317788934766616) (lf 11879686285) (lf 11879686285)) (node (lf 5436416017) (lf 5534653800828964536328) (lf 5436416017) (lf 5436416017)) (node (lf 3449251) (lf 78073513164814) (lf 3449251) (lf 3449251)) (node (lf 783712101566103580) (lf 9076870031144286797860) (lf 783712101566103580) (lf 783712101566103580)))))))
set_option maxRecDepth 524288 in
private def p35285 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x492c35e448b8916172c37e870d0ef545b61ac916ca2f30d648bc81aaa4971d1c39352498eba19840c952478b8a16ca878c5b321e21d82922c0bf02e603ea921c44d22011a1e34385b30d3e1d92880c3592201490633781a8a47f09f488c45118b8a144291ec173013d1c963af8724a2db45b40d5471b8e36132a911c5650b65445616b9176a1f3132c87c837a8c2f05840478003222a185a31fc1090732488c31f523b803e08bc02b9206a4730c1c0ae452b8bc608d426b852aa46f0c0c0ae5235848602e2919d0e303d148c612580baa45f00340ab45298bc614a22ddc22b0a4d15462a885c085ef0bdc2dd522d898612ec06d922702da48ae32a8634a3eb00448fa43cb86be0fdc1e551fd898e47f40b85229830e0ba408c814ca44f036c08250e784ca09a474841238006439c09152258562187e263861f020919de33b81a88c47188c911c6ad0d99488606484a10bf9487e39b86218e1a1882055c237080202aa1e3c76b0d9e0f1a90ec01107420dc290dc189056204149008590a433129c17b85bd029a1dbc328c70d0ca1485e1ab91cea42b14d4267465f87ce0ef2302c6050cbd1a9e353852aa4270e8401f521185ae07b2906c1872419483e0c382b101924836084864b029947ee17b84a70b72476c2c646a385561a260c380c7020917f60c491fa83fb0d1c35185fd0d1207f2905c347020e1a9431cc7550c7148263528346a37346e41a352078312042405792058c721d5430e469d8c0a1a7234cc7730d31466e8cd814ea4070ac42c6810924031d6431ec70d0c7947fe115852aa3bf14fc8ef51fd8caa1c0a30fc6390eaa1c1a300c6010c3d19563b98654a3f704243258150a3f315ac34687438ebe1d0a8fbd13b04a106860c681a0a3eb0eb41b851d7a3ae06528f9c6050c4547c687c84caa3df1abc1b351ed8e22132a325c64b0ed618da399c6010e6547ae3ab86c98e6a1b228f4c0130015479e006800a8cf7181433d51e5817e002a8f1d10d0d71478611b84010a55477e17885bca3bb0bdc25385910b7a476e3a887698ed61da2219c53d093e164421986ed0ea1476635b866b032d475e33486b58e021ad28eac537099d474e281821ea3a3181431f51cf86c61abe26586af239b1d7438851cb85a644f2373c40b0be3000c373872b0be147260b9813ca38f00a433686078eba181a35dc66f035519de33b86bb06f9471613e9168a387119c1c351c18186002a8dfc269032d46f62f082a5062e158c8ddc3470b1e46e62ff86a4a36f466c0a841318262002a385c30302b110d6263870b086946ce2ee84970b56131c8d985caa36b131c8c291b3a3221c0a8d8c3030ee304cc0ac47678ee21dcc3b351af85fa46b61918354a3570d4c8d4c34b0431469e1d991a588ee0dd2875c4cb21d607aa8c9d193068d468e0c681c8a34314741f6519f84fa3a2a8ced1910c9129162ee85e114892c76302870e8ea717742f08b1c8bff17fc3a9519b898e192c3b58704a33301c40ad470b8e0a1bb63b586ec8c07180c38584c6a32f3fa42238ff28da71c343695195853e15941a3918523271a848c8c7730ee118b63af862c8c871d1c321518f84820c040cc82048d2f1d5434b42d986460b628c6c64523171cac3414671811e19c48c4c7470c2d173e2ee84b10b9d461e36887350c9d46162ee85cea3071dac32551818bc614a4353c3470e661cd4353517f8e8e1d82378c7730de11b563b986d4a2fb19bc0d347138e26132a8bdc6730c5f1cac3175179a2ce0dea360c7010d8145de0279171220545d6026820d03dd45ce891866ca1cf445432145ed8bda439a2fdc5fb0d0d45c62fa8684a2df17ec33b516d8cee0dfc35dc5fb0d8517ae2f583590d760dfa8adc35b22b518563af8614a2d7119c07d5169a26206aa896c27f225a44a28b3c6c10e0219d28b2c01106e117ce34885f322c717c400151618022002a8afc15f01f545761ad844522b70dfc20591598d761d7c371515786ce179e35785e70bcb179400146818d5e1d7434545ef8d02064c2f78664a2ab0d6c21387168cd717ec335515389de43d286ec35b21b9454600a83cf06e910261ad84088cfb065c891867ca29f13bc86e514da21a1b828a5c04700c544160019105032d19060238145024e035432086258eba18928a4c047028a049a8a3c7010dd145161ad85430e2f132c204871722871cac3735141876613ea337c4cb0cde1d7c389513f879a13ea89ec35b0816095489dc6e90e021a4a89cc213035544de0da81a8a26b09fc88cc4cb22320952899c015001544c633785eb0d1a0952897c14501a9093e127912d83564384346512b8bd619bc0d4512984fe0952893c7170995449634591238eba1982890d11f2232132a88fc26504a518363ae860ca23b099c88dc4cb04a6446638b91178e561a4288ac7470bd9444e87681eca22302c404e510f8bda000a886c75d0d5d442e0d590fda1fa19ba2fbc4cb0e3217d62fb85f5000544260ca910780064416330875d0bc9018e0a28062a207013c0f7510186fe43fe35d90fd8bd617a62f48002a1f7132c1bf90f98e2643de3af86baa1eb132c87581eea1e71d1c34050f18bde43be38a84caa1bb4374876c4cb21d71a04874c7470e29439e0278002a1cb06ac871c67f21c31d7c33750df809e083c27781eea1bb013c10781eea1b70ff411a84d70a51) (ReplayFast.packedGroup 6 0x884288535f884e0d929aed12726b7445c12853598d6a0d929abc04d01194d563379138a6a70d642fb535189260eea30cc619011d4d3e8868366a69b0f3c1dc5207803e481a9a5c2d32231483e140920ea693057409d519b830e0bcc02e919aa68f11042055345852603ea9a1c70923d94a0e0069282a68306d40d3533fa2e207aa99ec26903294c869908252a2e706d40c99173034d4b9e0d692e6a67749ec1bf50f9871643e299cc4ef03d54cde1f3931ca66b0e2c27890f88d0f1a1c0f75333877e0d8a998c4ed0bed4cbe10981a6a65b1abc1b2532b90da21c42838854a65322cc28288a8a64f083c0d35325831a133a2f7c5ef03d94c8e10781aa963b0b4c0248b1ca64344ec204512ba256198a98fd0fd035143ae10790eaa63b0f441dc531b8db61de20f5c04903d51c460fb8710a6330e2c35c52b3a3c6473235cd1cd25661ae28e7c38b239d176e28c85daa62f005c1b8531586620602989c38909d14c4687290dea61f0cac986c2b705254c2e11e80bca613161c2b45307888a0dfa94bc2d1252d4c161c48384a607183c8875301810602b297fc0c11e294bf614381a8a5f7110497cc42108354a060f89280a5ef0f541bf52f585020952092d1630c8a0492979c17f013d4b2e0f892cb033d4bc62138548a5df09fc12852ed83d607c40cf92eb835a069a974c4271d114b9e12b81a0a5cb09fc0d492af835a4aba971c7490ce54abe95781a0a5c311d407952df871a319a954c44925514b76222837ca5b7147c125809ca5b3121420452d7880e0e2496ac44107094b4e220837ea5430eb495046818d02094a968d10703254b3e00680408ccb199487981ec874307b4348825285370e841c2429785360d2c14b52cd85a244a2965c1ad22f94b261c58362a58f081c0d552c585024462961c1b903514b061cf8370a57f10ec1ba52bd850e09fc6dc52bb84fe312295cd12325494ade21d841b256b00141ba52b3a21a0d8a958c5e706c54abe12b8250a55b0e241b652ab8856101a30cc6190d094aa614380e4a54f0e7c1c152a58366064a951c21121d54a860088372a53f162426d529d841a4a6e14381aaa53318b4072529784fe1d8294ac65d068d4a4e1ea815f013d0a1610681aa84f30a1413c86aaa5230e7c1c2528fa3e20df2946c48508154a2e14982b701e94a260d9917ca50f08340f5528587160df2941c0b1007d4a060d6819e98c70e4c631527f8b12151a8ffd1ff099549f61be927ba2b2101a93cc62f22c549de2fa869304a149d612880cb080d49ce1338250a4e30c2c0ae47698ea21da42dc526f84ae094a936c38d06f949ae213842b1cd949a67ed84291ced48ee0dd8192a453451c334522584c648928fbc42b04ce47dc2035227840e148c28f522584a244968928196a447098c882521b85a2486612981ed2427095c0f881a2a41f1c4c3a18568a407005c1ba51ffa28e101a8fdc0170345477e2f491dda1ee0df28dbd14d06cd159e2e18566a3671ccc3825195849a065a3b9c31b23291dae0c391b68ebf0c548d9475d87fe48ea3aac5df23f51d1e0c492248e7b177c8ee473b8bc2480a39ac4a1241d1cae0c392188867177c21945bb8bc616ea38fc5e124351c7600892128e1b062491343cb893a0f2a17bc5df05ed1c062f091de8dfb178c8ff46ad856a0a421b3c35706cd16462f085908b1f17842c7458b8bc2162a0a7c187029d05360c3814c8293061c0a4414b830e052a0a8c18702a1172e2ee85ca8b9b17742e6436186ae0d821b2c35706c90d8e1ab83628b1b17842c6437d86b20df2057c18b015d14962f185248213062408441038312040a082c1890209041e0c481068b73177c2dc45bd8bbe16f2293c5e30a4d194e35686528def1c3437e46dd8e1a1bda365c70d0db91a7e38686ca8cbb1c3432e40038d3e000a34ac69f0d2918ce34f86328c571a7c31546478e02191a318c7010c6118a638086288c231c04308460b8e02182a36dc7350db51b4639a86d08de71d5437946c78eaa1b1a34dc7550d351b3e3b586ce8df71dcc37d47198e561cf2322c72b0c89189e39586268c1f1d1c307470f8ebe1c7a304c75f0c111c263ae873a8e0f1d7438e44cb8e32132a263c70f098d1c1638484c68e071c1c26346a98e0a131a2fcc703098d0d1e3548346800717e4001448b8bbe12ac2d184990915101e1ad840688170d6c205416d830a05b20b7c18502dd05ae0c2816a815b062c056437f86b20dfa0b8c18502e114ae1fe852a8157062c05551e1893648a28ccc5e323c1436e2f190da833f06340cf419b831a066a0cec18d0339068e0c681a2a3170c1c8cc46a5837e0d1c35286798eaa19e258ec2550d2207b2355c347098e2c7435547118996492438846a18d420d1a874c3470d5a1aaa3b0c25503de1a468c586908e4f05cc04d471587d60e1a374c4cb22321c6438a87010e8e1ba43b092230815088626590e90e4d087610e834d0441144627685108cef0d6433b5267a1ee198a932c27704a9498e0608294a4c30d648f8525f89da1714878525d801a479287fd0f70d1919c633881aa86f743fc1bd46198e02186292dc44d06fd185e0258616a4b316242b452578db61cd437a525589260ef2929c0c101f51d2639587488ec71cac3b150eda1da45d2928c35906fe493e87b867ea39b0d641bd4661832e132c8e68660a49b)) (q (ReplayFast.packedGroup 6 0x18143ad41ff840607fc1aa54dba6b2447a9dad3b506c95366891910d0e1206541b284d90a8d535e34986b5228e53561b3948f0811534e13282691b411a9618786a4a9a3083c9a054cf89de13c471c54cd85ae437aa65c38d06c953261c494b10709531e22291fea98b0e8ca61c46107095256a4a948b1c5952562139494a983121424c54bf81823662a5ec45d083552ee1bf928d87aa4a341de54b9871652de9598364a60b0d5c26586b529624c12a5ac357296a45f2a59c1b506ae52cca5a81d703c64b42a5ac71b0bee19ac0ea8192a96706d49a0917d0cea19b42fa912303ba064aa58c44123fd4c169828364a95f0e9c1c2536b84ca4daaa56d4850e3552ae223928ea953013c16894a78be6447aa52c1a52695528e0da838b23ad528616984f12241527e2cb857ea773094c9908693090a1ad49dc83baa93b0994a4d5489888e5222a4dc2d509124c82a4cc3e5292f0e0c2388386a92b10b46d3549389e217daa48c23f04314ef61dc83bd077e12149de47178e2e47bca47c485291d4eee22394352775523e1df83baa91b03548df814303e201eaa45c427085236b2a44c4070dc61b8487b910d06ce4e3c1bf521b809e486a8ffc35b23fd4ac61ab92b08ee717743b951b38bc646ca905c18924151a9e0c586a6a37706248dd54138316504a30cc04d0c31466e252919a8d0f13c4343463f831218fa3afc4ab0ebd51a61509468a89b0624a265297809e4a5aa1fc3f1287d4fce0c593f2a90f0d5c88747478bc21d1a39dc1890e7552161ac8002a7f30ad49fc468985521a229bec00d26f91cae2ef872aa4b70d6492d41cf8a9e51c20e6c1cf06a6073217bc4a705ed1ab619586aca8830cb4a20543d860e50f2a41c3350bad520619a8182a8ff0efc1dc527ba5ba111493d547d87260d9290ec3cd243951ee29684e6a8f30d341a98290a8ef10ac38b5475889a0df2a39c4d30b1d51c618285c0a8df08eca36c32b043151ae1a9835104d951a618f80dd0aca0694a33c10705161a6431a54658562163aa31c01b03a111ae2358384a8c313840e8520b8562482a353c23708021a9a8d9c40123664662a2fc6a90d9e0f22875c4ef21d5517687790f3250d516e296851ca8b314e4232841ea8af0fa41de54558b8a15aa24cc3d10775124624c85a90921504e1569412a3770ac48dd47698ed21642a09c01d0466504c08454538d42514634c8288a89f1c0c3798452a89b178415893610b1d4a5e1079296a8970f3c00a934d0776469c1b853eb87060e1c1c4844127d54fee9fd8e3ea4d349ac934544986b60d5c654544783ee064a846c35b06ae4232943c04d250d29360c3818b030a264c01b8a4ca51f0d641c5928ea88b061c0c5804900bd510e10884ef0a1d5106078817ea87f12bc26352cf81724b3c05d543d80e20572a1dc243017950e60258002a86f0f341dd5435809e000a180c30104d950ce18482390409186630c81ee8e1f00441b74663872606ec91d84dd0e1e198aa18c5372649472600291c8a85f13bc265542d873a0dcaa15c46f083950a62148408a84f07dc89781970c4e199a8f7c35723dd1c5e1ad87168bd717ac3715425888e09f48fb5423888e09f489e5421871206b4275541fa2ce4732a0ed12504a5506e1318252a83314e42c25417829a05b432a8648a82b0414a09c6392411504625c832102dd503e30385e4a81b164c275540b86220d1a9acd3590d2550262f98254a80f4434891836501960652a02c3d50135500e18083050a015006009820103454ffe244840aa7fb0e9c1c153fb9b3a058472953f9856606829fbc47100814fd611b84010a5148161588107240a02b29f9c3fb093a1c0a9f8c2b10b194fbe2448408a7db11dc2378384a7d7101c9f4d14d06c915461828550a62f0f341ce9316a7cf0f9c1dc53e587d20ee29f1c447080d4f8619a8180a7bf0e3435c53dd847a025405c45db8666176a9edc32f0bad4f6619485d6a7af005c1ba8477262d4f561c98362a7a70c6c35553d1a0ba0e3482853cf833e0c040d053cd8b0211cc2c253cb871a0d8a9e4c0ff00554f1e1c58364a78b0bf409a8158a7870cb40788182a783090417d8354a77f10b41b253bda76a0d9a9ddc6eb080d4ee61df8366a76f013400153b5a29a10229d9c44722b54ae60d981a7257219b29d8c517047e14ca9d7c38b09ba4734390c6c10e4118ce072837f0c661b0a9a5c4f126954eb600290f70c1243841be802b0352110407e827701ed4eae193813902fd4c7e13e931ea75301d49d3c30702b14e9628d80950a394e8e06084690a72106a118c2310a4d15f6197857d0bad4e861e683b8a73f092c05e539d88e211fc07b539b801a05729ccc46b070d4e5e3258104a72b14b428f539380f601d412180ba85c314b427f42df85a60b5c72b427585be0d24170427384ea0d3c1395391801a04349be524fa49e47329c7c3bf271b0f541dc538b808a17d29c4d28103d14e1e2a48409228e1cfa914d22908114e1634a8252a3af475c1b25383835a06829c0c3570bed4d1e2429346a6ff099c9ae537d816200f29bdc14f0156180432753798562163c9bbc52926eb1ccc3ab53738372069a9b8c017033d4dbe16b81eea6db08ac28384010a52487c056536b84fa09429b4c5fb03d94d9e88392a4a6cb185404646238c460e629b1d12303294d862ff87028443) (ReplayFast.packedGroup 6 0x1224b115657a24e1d24a2a565585a6320ab29d3b71bd5486e342921aaca3559c6cf564f9df602fc7b053cb8a6a591a725ce4b29324f2ab26d3b725ad392ea4c8e4a9d975264765564b8c0a1df29f5c42927d5592678d80bf1f05591e2c98556a5db083c97656458b2615fab21cfa1017e3cf2b18c5030cde58c2b20c48109d5486e349921aac7f00141ab92ca8827104c267563d8be64bd2b1dc713050e4384991563985a63dcab1bc3e727f94e0e9c181a8ac5f160caf1857ea59719bcb1750eb809e083c96590eaac6b0014b19c3572c5958c6ae58fef1f6e3f1c13e93229f3f02fc7cf562f84fa4d7497381a8ac5b43bc38d90f30d2a486a9acc2d526b158ae16992f4ac533b9413e8f70ac4b16d4b12562785024d2a999c3892665589612b8558ac470b5492f5311877e4f9a7c9c2d104fa083c9884f2b84fa442a76ecedd017e03047c94edd9dba030c795562184ce3f9aafdc1b52bf5587e19985190bb158761ab942eac37099c1ab94eaac331b4431d56178422376ab0ac3d50a1d584e75c80c11c954536205914d06c55846a4c9030a5af10a496b560f84fa49dab06d4991ce9582e1438e9aac13013c168960784fa5022b02c20d0c2d580e1ab85f2ac0313bc9c051eb8b1e47ac1cc54d9885a09a41ab94d8abff03fc06955fd8ca61bbaafdd0fd265d55f6abe8254a91f19bc142422189da08828abc6eb22ae523ca1455f986ae455aafbc12901be0952afac645025157ce16890deabe3117ca7b52d78dd61adc96b55ef885257b635a914725ad5326214835729924cb2af5c27d227157a61069168abcf083c8b455e58b06578e19785d8abc30a04a2a55df8746577622f8384abb70d5cab355d987ce525aaebcfc701823baaaeacf0f0182413aae9c42b08115746193817ea5a306d496855cf9e1e02fc7ba55a1ab42030c0608ed8ab9b3a4c0608e429caf3a4c0618e56ab97572c06180c11da9572e7ab80bf1de157267ea80c11dd9571e77680bf1ea5571636a83deab87030c05f8f1eab831b4438255bf9c8a030475055a59c8203047415587ab0e3902771d5a501823b8aadec0bf1f1956ee7c380c11db556e608980c4a2370b4c278911aab6f4a6412a55b59d06030c72a532d88524cb2ad9c04f26a53e6e21491fe9e6f109c8ff4edf9e6e030c0608ede9e6f3e6c05f8f36ab635194ad7d201020d53ee1ac94fa9cbb17fca324e3dab5e39740608e3cab5f044c0618e5ca39f0d648e755ad8092013c69055ab84ce094aad4c42d22ad569e05f8f68ab4b3ce405f8f9cab4701240fb9104ab433c4c05f8f789cbb392405f8e5ca5a70f54969554baa9606d433691232ae5567e69080c31ab956760da9446ab37565c7475599808a372aacbc1f7237d565621393e2ab27011c001559180924d4aac7c6250d15555612380b88edf10a4aaa46f78dee1dbaa91d5232a3d4b668ab8003077e1bac96c83baab1b0b44ac5c1f7283956261f4947eab0f02fc72a5585884e1c5aac1c2631a01560621593e28e73436c0df867b8cf61ce29e3c427278d55fe02385f4aafb04a43238692aaf71a4c129557984ce53ca9acc42d26b155de0ec8002a38b08348e2557586b201342fa512b836644acab9535984ce4d62a46c3bf291955ce1318194aae3098cab7c27d036644ac0ca556d856609b2ab5c04b0bed55a61c592b0aacf01342fb538d877e4e348e65565a312023aab1c2d12709558613f8f8eaabf06d40ca555d9f220b4482c554b836a552aaadc6c1228e4a34a925299a5321a32aacc0b10075555e1ac9438a2b302c403946b98716546435f9143088e4a348ac84850d720eeaaaac4271d85554e050808caaa3000c3759428aa9f390c05f8e56aa9b38fc05f8e52aa9709f40d44e639c9a02fc731554986b25512aa3c0fd014200f2aa2c0032a871b0c37594baaa7754ec7a85159888e4564a8c554181fa034aa9fce4b279702fc73052b3a5664f2aa9ec38b18f554ee05f8eea8d730efc35c55399dea02fc7ad55379f9206e47d852ffa5fe419a9dac4272769046e371913d0c5a046c07251f9850247e29c9c3d10ee300141dd953701764e4c1a88770a2b345642055537800a54dc9d4d3a900ed54de00283bb026601d2a9ac6950ec91c3e1d5870eaa670e349df55318cd64cf2a97c38d239954b68f89524aa57013ca7c5529871a52daa93c23d06a95496223837e9cbf013c72f548d800a09a4a4645eb888e17ac9f1552387aa52da2f3c5e728f94446058911101365486198817eaa3f10a49de551d890a51daa8dc42907160d948f19519888e0df2a8bd4350e355456088847f007d544e0ac8072a5af4b5c1b2551188ce0e12a87c4950779543605d8072aa170e4c0dd91d6a9b353648f6550985f209ba9f4d3e3071a4fa2a83c4f123d954161c5950386ae4cb2933d2672399540689d8406a3b347641b351b1a36201eaa7fd43529fb13bc38d5493809e524aa7dc04f05a2444aa7cc38d256153de1d28384a9eb0bf40ac54f385a2094aa78c2d126b34d6412954ef81ba034aa76c6b706c92dc6198852095872db456180db1431286e5b88ac501b6286aa75c5f304a5539ea738acb01b2288aa74cdb905a236caa73c0df01ba27aaa72c075060e01daa71c3310305538611e80baa9a7534c6d682631c15537e22c94dd87460e129add35b0ccd1d6e19985d88407))) (q (q (ReplayFast.packedGroup 6 0x4abca9c519586ae4b5caec9652a1bf0ad41494ecb86ae07bc8db8ecb04fa4d2ca4c92f11d993b2e0f791b704fa437c1ab8ecb09de083c8ca935d032245f2765c3651d9546de0f7836506ae4c7c13f932d252e53fcaec91b6a6631a4c977532d86ae4d2c728531f83de0d941ab8e651c96545a978c4ef2c75437e0f783651a02437c13e8357269639ea86fd54d1cf20b44966868f21e6437cb0652e7808200f412381caa58b112414091630dce18bc88b80e5023e4bd2923c4ed248d07be680836503de4b142148357225e3efc22484070dd61a54b158fc0a58b07bc1b283571d16589c7464fad89da595a67ed11709de449a0f7ccfd03de34049628fad1f7657bc16884ef0d0a440caec9616a58b4d1c957c4ef299133f667e81efa52e0d941ab95871d0e3a2c277804f05a2588c87795d921e659b40f7529787ca0ef41dc8485077e597a728d6611ca1475e2148357009650e48ab4dbf88520f9c9f383bd077e12146df51b79d9636ac862c2d1218944e627796329b3713bc94b4d0186ae366caec94991a025264b3e8d9aa1db43f489c4e4babb20d942778e4b05a252647658dab218b09fcaf44e2989e213bc8224d9b9b3658fc7144f9d809233aa714d4c91c513b7e1ab92c49c530d5caec96509b3753247148edf2c6a09fc1ab95d9291e366a76fd4c906ca38a4aec83571cca36bc16890ec9c5353241ab80052c5a561a6dfd1b7285136a688b92af263d31a62fa86750d264b9a1b2c36518d20e9ea4c8c6486cb577c634800906ae0d941d392152bb2559c6df43a780120e9c1b2921518d257641ab8005259636a481b4dbf9bc638a4a6c8e2c9b530d5c169871b0d2a4edc12982671c5931a61b28c6927d657641f283571a034b5c27884ef276e38e267ec3e527d5330613182510d2a4b5a634d4c906c9319627884ef21890d961d380d706ca3194adc966709da5264b324c65874e035cadc95d906ca0d5cb338da705a60134a4c85f52cca1a142f3477182c204a2372c2d50912013c1ab948722c61b9c32191172bed1a0663784ed18d1179e10881ee86cb577c1b285e709e257c462045e78012133c29a95d90d010d9600484cf0a6a1b9427883571d8e3b441c9842706ca179c359914308121214aec84991b62011468246e58036002426785352bb24e043728da9008a4e4c67e46e580360d5c1c984cb0e2e1ad4213949506c601141df87711a011a061ab871b0e2e4edca4a443f84fa10fa315c2d3281110fe16995e6874f1a046df846b07124e6421f862b06ae002426785350dca0b5463295d907ca3b7c13182530d261a2c35a912306ca55cc21681b5036642fc1d38cc09dbf584c6d34c65ab4a40cc21694da8dcb0e2481b8ebf218e098c21691d7036a06cc86083a719851a066df846b071202fc21f862b001238f4ad38263242a3e7421691d7036a06cc76f83a718c910fe31583570012133c29a843f276a4e6423592f10dca1a04aec83e51b5a4cc476452f187125764a768fad84c6558a7d3c6f108a91b96213949c887f002426785350c5610fc05f846b07123e9c7d686e526b13eb61c48fad084e09948eb81b503663e941d38c6e9f4f39547b792f11ee510fe0c7835d1f4e4cb4aec935904c610a49f592d7087e09cc1f2866b0d2a55cc128821d034a2d5a996c3571ca244be13192d721d719ac34a81972aee094a7d3cf0d1c821b9613193848d03098c214949a8c5744bc1ab80091b7e02fc23583890c56133c29a86810dca57647d382d506ae13c4a9f804f2c3638b27d3cda71dc713c4a9f46e59d7e431c133842d29e11a0671e8fa11dc6099c216836505a61a02315cdbf08d60e249cc912f06ae002426785352bb20f947d3862b05aa122499690eb085250a4a4d86e50dd6095c3219439229237a4a008ce8a1d70d5c764967f1b5918aea76842921d6099c96b83650c561a5435980d504a6450c08c9428a1d70d5c002900521aa13bc87554ed86ae3b446d88427287253b27d3d5d9017e0d5cb2693591f4e4bc6214826725ae0d9434a86b304a6450c38c94290b524bc27d3cdd71f4e59fe276953eac9b02fc1ab8e672c9a3762ab1d56325ad4e16169938525ad36fe8978357276a3cf4278953f2bb236fab3dc20f21e94ed6adc95d9276a13c400484cf0a6a59bc9ac553f85a643b29dac3571b92593472853599cc6109c38b949909da54fa996c489276944be004967b2cfe4e642358389099e14d489790372b4a4d64819512f87ca4cb4b4092d7085218ac1b286b3228650a49f7848520921264133912f1aad5a0674684ed1d0d4cb61ab932d2b0a3a22b3fd5b92cf5584eb09933180964cc2b3ec4ef09e23b32b3dc009099e14d4b3e95a72b0e3dccb3d8f6eacfb00242678535017e569cac38f091e1a59ee96b82672cf31a54b3bc2d304a559d635a947cace70f9c9cc5671a3721632b37c4290e2d59b61088dfea6df013c9b75629850258a27cfcf9f1e7559ae13e8281206959a60029558a6b74d6cab955a7ab4e3c0a9a3cf07017e3db21dbd347076d599e75f80c31ccd599675c80c31cc1598e75e80c11c9d366e6cc80bf1b35598605f8e66a32b083c877871323da43cc870912303d246540d555f580960584afa9162acbf0e0c1c3838908824532b2ec553060a09b2b2dd1d10ef94b9e0d492e725dd399673280bf1c9d596631780e4ac47) (ReplayFast.packedGroup 6 0x13aa9dac8bb117e0de4462539388de0dca9c8c20d042240c29c6c4291ce94e261078e08a70b0b4c637408f82be023a9c1c3e927794dbe915816e99830d5c08ec27d023a3af4660477389621dca9acc3590be91b9e1ad86e6a367062c8d946a78bc61a9a1bdc35906f52c762788b1ca68f570cadd521189e24842998c4f126dd4ade29b92b68d77083c27786baa547057c0a0526f852e224a8f4c20d009a3caa372c4ef254504762fb960703c23caa08dc6e50d720474372811b06ae4eec2148e84a36f063490a50b79cde003c61b46e98c4e03421f2c18d23d10ed622f92d884b30f941c3412187aa0ed208ec11d0dca046c223835704b2013c37384892095046e1ab811a823b1b941ab90b70a6a013c9dd82d10bea1084349926f2c8d046e223827d0dd2046c090811d2b6d1ba613e844722c61b9c3749606a16f1b9485b8357084e4eea85bc357236e10a4b048e889d9b070c00781a08dcb1b947668113080642dc1f2950ea16f0d5cb04902e9d9b0d5c6d886e5216e013c00192d71d994cb67c98dfea5b30f9c1c352cd87ce0e0a962c3f70ed54a6613194a2a4fb09fc142520f8a5a13928abc6c1271944f61c59072a1730ebc9c84201800a08027cfc4ef03ee19827a0c485285117ce02785f32599392e87b90e1239a392c0d34ecb884e49f2728c5b51ca1396e37586b7084e5352728c1f10a0136c61ab94fe998309f438985f7223243840ef81aa8dd318bc08f80e484b3111c14092c50236048408e929925e9046e223811b0815079e1ab92d88217079c37482591d9633040f386e904b2396c72884292a3e0f54a5c8cc103ce1ba412c8e5b1b62593c72884292c92002400283d5296e0e241c68f41017e3e9463781c3008206849e780fd0216095c13880d3242a18a49988fae9e8300147a08c59038659040204db183ce1ba412c8e51085259241318f9f2cde4aa43358db09f3f33040f386e904b2396c8ab8e509d973c3405f8f729cb73e6405f8f3484b31ba412c8e9d08523304a44906484b3396c12c8429291136c60ee819684b31ba474686e904b239ec002835704fa3e7a12cc6e903ce396c00483571d96109c76892150d723b4c140844704b213bc766954503ca013489e8db1090a515a12cc281088e1c4c2fb935d241e43dc316874304b21644a9280e50ad61d3c0438655282119de1c581b50ced3b2ea448e5b8dd2330472d8feb1d6e10a40048357217240bc13e8ecaa17347fc996844904ce42ec90a90b89cb733043748eb71cb640ba996d1ed23fe4d7431294eea43343cc88b9218a627152c27e52f7841e1a3a919c18724654b2e12b824d270548ce0c480d0a3af1114a8091288d1f475c12b82530d1a1a3c87090f32712069a8ebc1a1034606b40f89233034d46c67aa80bf1ddd44ee2378582a27344eca1440e1830a06240704e65a63a34d2731c4f123fd1ba689c86e89cb709f4214826329ae0942374c4f106ae079c72d91d709961b04aa782d31cc64b2c732844523621ba2965c0092429475e72d844709e20d5caad84ca9cc7079cac28e62a363121497b83bc9dbf0e24a8c4e5b9982079c2788e9105a646c472d8e911dbe3ad28d8ccc109e2002490a95851d65396e72d80bf1c8d079e8eb804f2362079c74e8429270213bc83c951f07d2383caab92a883cf4b2c8d883572626079a98fc445080d4c4e8eb804f22af10a41ab948522ad079e168804f000a39ec746962d2cfa458c2fa91170d0a094c12b81a303e2079c103820d1b620fa428f84f707714bbe1f49394a5970b448d8835725963a34214826327714b2e168804f0012458ca54911704a64b341318ed3242a3b428ebd1b11982419475b842925963fac00283572c5a44bca8f83e923ae389a965c2d104c6509c99094c11b014aa635b86eb29a94a5e1ab9592a52b0fa4a8f519da33a46122d8d1170ec6094cb1285b0a423013c90851b786ae4eea8d8c04f232b13c49c0513989e259ba897c4f109de42da6d4c4f11e6933062018cc08b5b17142d6420189320f4410091b128013306a4c81011981340612380ba99830d5c66084ef1d2e4b5c6df93b71c113306a6483572bb21c6c9db8da0874f13bc2788f4686cb14b427441efaa6a16ca080c3a702020d94b3581ef06ae3304131922504a21a4c34a85f503ba1c6a660d49902020e9c06b80c502260d5c6608fef09de58c2660c1011b520e9c1b2966b29320d5c00292cb198213bc0268d009f3f4b2c765ccc11d7b07940f19168874f36a4080836506ae0e9c75e95171f3d3af613f934b2a2e590a6d4c1ef02020d941ab8da904c63b2cb358ebd04a13b2e08081ef1b52098c1ab95a705a2094c75ec69529fa5842725c1ad262536a66d4810106ca59ac1ab934b206d36a60808da91f6e040400291392c2136a608095a69b4f0d5cabf4d01abb238aa660c357000a36a48b141ef998252646d38d0103dd369e08083572cca13bcaec871b276e369a680c04f05a2580c97a4cc182020d9475e41ef82020d94b318e3d06ae0b44ad28e4b22690406765842903de34041b28357225e035c13e80c5022604046609194820309f422484070dc61bac31690e10e861a5400192a901c64a6c0d4856b25de4bd40c283130202021411385dd2822097c94a5195a25e09f496b869504aa0b4c803512f86ae44bc8ca91b725ae1a5496651b7a932)) (q (ReplayFast.packedGroup 6 0x62c4be8185139a02444e980b513a2074c4ea832d02630d3c16d40b5830e06240c5803312fa02c405a834f0cf502d60c38189006606144e6832d052100ce019832d026202d4019832d131620a4247815502e60a42247c8291316123c019832d0312062c17e829102e61b4c3c1922f00151b4e369848f00660624048922f105920a6369848f016a06240c5897f06a20bf4a3680b9105125fe019898b0da6123c05a832d031225fc1aa939b0336070411e823b0075262e05a834f02b925fe0968154905b066c0e0c1c1001520a64c2898303a6262a369c48f016a00cc19683070cf616ec183939a8cf70d4c102800f27f1123e019832d06dd02d6019832d016a0dbe15b82d981d20a4205ac00d00660cb40c4818b016a02c43c1800b026303bc095817e816b00cc1968131016a0b641aa815317e50b6601981310da601a4006818917e604ac0cd800b235607063e481d30f95066e3ea800a82630034019832d0312062c5fb803b130651bc4c281d30da6262a019c189006606140c5897f033601a44f380b105b200343e181312aae27b20cdc185031200cc0cd923913cd066e0e0800f030a062401987c305b2066c09889ed0cf6558a0cdc1f10382003c9fc818b030a0624019897f0f860b640cd830301c227a40e9813113d907060c2818900661f0c16c81c10a56279c247815d05fa0c2c18189ed13ee27ac0e989e90cf627940c8836f17c519ee8f286ac8a570c1c102448f830a06240c5897f005e279401889ef00220014560939b05fa0c0c4f6814113d6074c0c889e917824f744f8848f13e611bc4fa838106f22f6a247c42909262f720e0c18b030a0624019897f06a2090c11e89e713d2074c4f6939b05b206140c480330f8604c2099c3450682135c295867b03810386195952680670384938847b091e00cc01680e105b211d415b818502ba0d2418382fd10522acc55b8ab1155204cc9318ab5080a16a45fc462b84860812247c0e1246e07c40198037006a00b4070847505b206140cd882d05fa18ac5638acb158a074c55c93dd15920e04247482d81c20572315c1f10336061417e862b15462b540c88bd505a62f8a315c2fd03e2066c0c28277105a20d454c8191176a2f54024862b17c520b60f8819b03a60dbc416819117c520b60c28a9b152e2a7c9ee8381153a123e1bc8bbb03ee2f6a1b7c1f10336061416985a917aa06444138133154100ce070847505b2062c0c289a502ba0c1c17e830b0606265c4ce847b030a062c4cd89a90f16044c261833d1346150c0198133134e16a41b786f70b7104ce099800a806706140c5899b1352268c2a18011001e00cc560899503222f045ef842917ba14dc2ac436f898612f42d48405091d038616c82b708ea267c4d0800d03160614070878b23ca04c4a8a899d0d5a074c4cc40e185b20adc23a899f1342054c0588037016a01ac8d783550656061455e882d001a09dc070847b157d03860c2842106be0dbc5df8aab105647948e080e0955708345f240e1979a2fbc5df835b009a03824d0c00d031606144cb8829156600dc03591c100162aac556813308f62ad4558836f1789267e16c800d08ea062c0c2807100d226843c589a524ba11fc23d899f06de47044d1835f179a2fbc223838517d50b6616c8189031606140ab800d016225fc04c8ad1056e039c356951495a3062c0c2878b00152b3e41f800a957b2b3c0e98abc95832edc0fb8bd8957f2b4c0e98ac0905b2afc0e98ad085b30b648ed8035005a4e9c0ab80b5105a2f2c1a48158a9eb20cc0054bcb856e46bc0c2827706aa0c0c0cd94f503aa074c419883515322f2c56254f5856e0614414800b01ce0a42416d1db02ae02d49d3818502b20d24181882d04322a92416d1db02ae0b6405a815906920adc8d78185105a08640ec8aba905b4e9c16c91db006a00b40cd8157016a061413b834904322a5c415882d15722f2e005819101ce03845e54415882a133a931c419082e14e493151db82ae062c0c2800d274e265ca8994f506920d444ce81d30432266216cc189031606144bf956d031606140c4897f13ce0b644f681d323b627a2abbc23d043155b60349234aaaf06240c295572ac7074c4f4555b80d6056aaabc18b030a06244bf91db847a51b25f9c0b117e52fde01d82b50b752fce1968180978f476c2c84bc586be10145f74bc397862fbc5e2842d17ed2f0e5e38bc308562fca5e3c42708522f1aa5bc30304d949e6077800a8b770c1c1aa82410b751b4e09682d985fa0b622ddc2430075038693c80e0879306240c3818b030a2734016899280ab06d41c59319275e4734a5b86c3093a45bc0d3837b00aa0fe41e486d30e6e083c2dd554f863a05baaa6c0490bd146b615991aca9cf0d6c2fa47298a2217143944ac3a9ce2b0a3b8c04b0ee155168cb8ef8aa7f4fb41f647639eda058478347298b661d8c39455358e4a1442974d2e9203640842158e7ea5d354d49748e82aa6b10b42149032aa2f0f549d0550188da53fe2388382a9e305fc04c54ef85ca53b615386a0a9b7092c05c54078c0e06cca03802aa9b314dc20e54d7865608fc1aa54d589fe13eca5cc3090b8152762388372a93713aca44c4e50492468aa43c59d090203dc07a9427865a0a4aa04c5550b060c0cab6540184ea0b6c193813ca7d70be413653bb856a07229dcc2bb057e) (q (ReplayFast.packedGroup 6 0x3d22a56c78f2923007c430548984c631eaa35c28104fa324aa23c18d288e3142a05c18d2816294ca23cc45036a311aa05c18d27f25004774940783763c12a00c1b3037209fc7fc53f9aa6e06cc0dd900ea7a300843ec53a79cd206e4739539b84c630c292cc18d24b14d6e64b838b19314d560da8c870716322299fc1b518614c3e63b953d18e9496692c8c72a6072194430837910d14ab600e80230f41498e931927524b105261778148a4f30b4c64a5275a7a249a61c883932099498e0c68c731f8a0e447e45259990a06d464e522f831a5954639522b84fa09fc72751fb90b6008c46d4bbf977e22ea8eec18d238e30ac0118c89193230dc63b954b196930ae42d80dd10d12efe46d88611242247406e9167019630ac5df51dba3b6239406c8840a3b7036c06e8830a38f3c747968393189930ae0d98c2aa35f09347214813901620641bc8812a2f7032c0638816a2e302548d551679e023c2c2228f02a2b31f1c0d287ca85e70ba417982ef1655444e58b849d162543f616684b905a20b4c0b6964b0b9541c625984b912c93e862a082ab0b1933f60c6826c998f0b441698fae93eb002413a832513e931fea48851a97f3592c8c24bdf899a00245ef4bf7871a501a14cca57031a0a6410d4bf391ca0de446d4be3847608625efc47708e2106a5eec00901ea4c3c07d497d836625f25edc1f7267d2f6615c829297a7063427081cc979b033406587be979725d44ab854111a12f1e266818d04e60af4b2e4bc58012001c485811729e92f060c681cd08fe0b04a444bbf831a39a47368c2f1ce60e4c0dc8860977b21b443784d310c12eee12091a282ab05540c04bb585fe0b6a592c9170a16225256ad483066a11a40bf4ad3831a0b645654ad1a4d23f547f8842d1ce12b2e0c68fd105a23d82564c5130bb12b1e1348cf4958b1a14560c647024d1cf6158853d0e792af60c6824115792afe0c68abd85f6081255cc2c1000e01ec03a8241006a468a55bc01b03992ad655a826304d241c255acec304ca3a52380c2ab0e0214fc5e34ab39d3a09947684ab180125002557c2d105a6399a556c23904352aae26685591d112aa667e8252954b06340fb8f609547001c8ac4aa180120be4a004a9f953e359c1688d30953f0b5c1698d20953b0634a5b4a9b868e19440a64a99922a244429e8902952f015c02c887e94b309141024a57831a51aa52ace4d1d1209f474c4a53991a332413f8c9c94a30abc26a858e949f293c04980951549293e557809116492936115940a949708dc0564125828a0492524c47b01e9291e0b980f493ef002426749f5827a0bf416d49f3835645ec07249f189da4d524f7c68d0dc649d2343c2d70d0d27b613f824e93d70c2c0ac49e993ce31cc63f8267185d279e4f38ca104d230ca4f3c26504c630f24f2ccc718f6099464e49e18876274a38fcfa105a63de20e0c1c103361c7c48841c193b607040e9871f1119276e3e5871f1159275646f800a93a7527420d49d1834e273e8b3837e939b0f344d4c39d06d9269e1f393a0934b177418d92088eab16943aa49a384ae47ea4d0c411099d267e07f91630c4e033a4cec0df0355199602481f70cca511a4cdc1610b8a2142092c161024926661ab95508dcf111c37349978c8e45224cac409239a1084956499387aa49523e8c0c90fa1169e1ea85a6932348ac0b5498b8366471c0d4497f8bba1aaa0cac1b3032925f61ac8829a1fa069a3f9d17122e91db635f874924b11d9e27894ac8b7316e48ba4731a292190c887471983ee444a369d1dd0d191ace131935a8d3f0d648ef467b879a0dc233cc5170435188e106917c8b9b084411045bd8a72133a2dcd0e30509169e1c4837a898b0d5cad444c3849a06aa25ec0231321123e10681a687c31adc35986b50d2a1c6426582530b4e15221e4c5c50a190d1631295fe868311cc19ec47908350cee23a847b083506660cc855885b30b5c1698f5085330d2c0dfc34904d9055619680f702f904ce07b817e81cf160c2eb4033896216942e587670b7100c601084d90c4602b2017c02f056e00c419682d8806300bc0198187030a0f243f980310016039c19580b5856e0a42018c18700660614017818b132600d452387f3149a0f2405a80310aba002c073829681df0de41f0403182661db40c281870066006c01783c9149a062c4c98035148e03bc52984c509860d0419e847b14a200c41cd835f149e120452a84f314ae14f42de40318d3e1d640184133830a061c019802f079229340c58993006a291c0c381850fe6002c07380b50266157414b41338bfe061c0c283410063163c01840ef830e061452487f3098a0d141a0833b097a135c07781bf041e14a439787370e62464434f85ff0732002c10787f5056e039c0998a590b9a4614278855d053252b419181df149504ce19782990aba15d4a398a5481df19e439890db0a06141caf18a58816b1364018c48114a900be0198189030e06144e6832d016a060c01980b5030e06240c289cd005e1efc93c402f830e06240c5897d00360034017803129b6273c4eb89e109ae48d44e8813303ee13a45de40b5830e062401987c10f7e062c4be8185139a02c404989db016a03bc07881730016277c007803113ae0e041bc8bd317762f6c02781f72606511205ac187031200cc0c289cd065a0a440c381890066) (ReplayFast.packedGroup 6 0xfbc2898b3107e20e641858a67030e21dc1a4846f166a11ec50384af0e06175c26786f30aba15ecacc8b2887df0d242ec40ab86120c14af383ef06120c140558b3b01522cb41858a6705c60efc24d84b9096a12c45538b31166a11bc23a8b33140e577c1af85db165215841b68ea88bb74f0ca208093022626d400f873489370c2418280a9165a0fdc17f8b2b062a02ac59d83990616299c0c382e3098e17e432991910936140c8c2855f0ac22cd4594846f08ea0294aef8aa7029a044ca20449b8bb60c2c184830514ce061c1cc80a9165a02ac59d83f70bf246441df82ff16560c541a8853309a2193c8c2855f0935193e18483050616299c0c3839901522cb41fb87050da21714a2686508bb70c2c184830514ce061c1cc80a9165a02ac59d83f70bf246441df82ff16560c542e5855f166a11bc23a8b332bbe0db41af8eaa87df02ac05483ef241e0fbc268855d06120c140548b2d01562cec1cc830b14ce061c2798b2f07ee176c3278b3509621c14a2686d10ca3281c23d8b33078b0d7c1e2464f86120c140548b2d165e0fdc1858a6708de11d4599836d140e577c1af944d0b923aaa2edc309060a02a45968b2f07ee0bfc595831507320c2c5338187236a12c424dcb3508de11d4599836d2bbe0d7c75243ef8aba0c2417f830516560c540548b2d07320c2c533818706a20d24299850309e62cbc1fb91b5097212d42588aa716622cd423183e9030502ae1cc8309060a02a4596830b14ce061c43b834f07de02ac2df84f3167e12042d08b2f08f211cc50395df099e15c41fb8b35165212c415180dd0c3d0fbe184830507de2cfc26f8ad7073202a45968309060a0c2c533818708e6120459a8479140e577c2588023055a042431c85db0e050fbe1a4814e87330c141848877069217742f08b3f167602ac0a7c5970bad02ae1a785bf099e15b42d040a9860a0c241cc89b50616299c17f8b2b05c60d2423e847108fe053c59d8b35140e0ac4055807d015217f408480590c762cbc3008a4b022102ae055814d0c9a18e4082870d01ae060c55340ab822650fa054c305061211fc503847d16760ac42f08471166a0c2c533814f030e0bfc595834f05c60d441a4807d0156016405380a9165e0fbc0a691e10226045459b8aa702fe035c3a384af07662cc21f7c64d0ca2460c31c83470d521c3418884af154e2c7c04b8b30815711fc503801d15ae006c0a781510c9e1804055946116710e661858309060a299c0c382ff16560b8c1a8834908fe281c23e8471029e2cec59a85e105620e6400d80bd017601440a8864d0ca2194c31c870d154e02440498b1f166229342578b39098e0fbcaf343998562178490685fd02260454028943f154e02f4048817f00722c7c06b8ad70622089c905414f88ee11fcaef403786120c1401b8b310616299c252849b165e0ecc59b40a5965604542f0818705c61aa426391830c0a053405295de806f0c2417f830516560c4c1858a67022a17840c382e306a2053c59a95e3073219248c1865502de01f404089b50176006c2378b330e6a1aa450383f1006e2cb2af1c3050612053c59a830b14ce12842378b3287330c14184814f166a0bfc595830b14ce0454171814d073211d4aef4399860a0c240a7846f1669053e18482ff060a2cac189830b14ce04542f0818706a20e6432a95e30bf20fcc1f7814eabcf13cc59755e386a20c14184830b14ce0bfc595811506260e6432c86f306921284599847b08ee281c59680db06f211542ae855f0bae2cfa1ccc5e1030e05bc0b6807d0102036c4da8a07017600d400d803715ae2cb426c83f106f20e643648705094211ec599543f822a060455345db86120c141fb83fd029f2cbc088c4f3167102965958313022a06141a782e306a205b40b780d700fa0444240847508fe2cec59a8b2d0bc2037c59480a5136a00d405c8ad700a20abc26c814f0c9a194432985ff068e50fc2c78227166215742af8b1f0bb62cfa052c5e100fa2cac1898115030a0b8c03f83ff163e1aa48c1814f014a1aac157946f15ad577eae18a0701922ccaae1c0cd018e283aaddc0d92b730a8c08344a9880a12a4a2755b7864e060aad4c0e902fd47268e491e4ab4f15942e540ef895e03baaccc37901ba1152525c4011495481e0659206ab27036c083520787fe0aa49035537a72237d2a00c52d0a354f469d09437234e19ea956c3cf27ad47c61ac91f125b947e60239598a3bb119ca4c83e70b3b54fc20c4599a3f24bd2162c2c305720b142cc87d308fa47ec15f82b90b3222d4162859d000e063416195368b3f4ab49e887828b3347742ce84cd0012001c0c682c305720b142cc847308fa11e42cf80f700820dcc20d940b2b0e4fe4a0080ff233f0a048cf5587a8d64962ab1c9e911694aeeab192bb18ad24f6450893d0a0e251a416c009000e20b2ab1d46b050e328a8acd1590fa550060c693f90fa61f84a0092e885e30b941788914aaaf40e40dd8fbaaaa3083c4495537808227a28eed1dd057e0b0c42c859d000e0ae4162847308fa0104a9b553d8f1e001c01d88650f8e216c00480f3104e026c06c8081182954de3e38009031a03dc6158c451892099462a55279e22111478951dd80360b0c16287c70012001c15c847308fa11e42cf80f7185621841c2837323ba54561c683911e4152de78c8ef904ca))))) (q (q (q (ReplayFast.packedGroup 6 0x569a52dca1f16fa2bbc5128b6f16ee28ae02e82a10046488250fc4a10bba12c45b291850eea1ddc8c18639143e0324510815100ba2da250fca1f143a0174a964a21819243fa507ca2116f229bc5b58b8116e60624252831b0bba12c45a741f983f2283c53d8a9314c2277454185cf063617740c4919114d208b4a774a0f9786284452f8a6514ba12742ee84b115e22d3a0fcca0f1456033456884a11422296c0fc829f055227f252dcb15160e2bec587877d849a0d7c74741f9830e17742588af1230a1dd43be918321d207e40a84a2b94562c4458c8a031616129402e85dd0962031c9624a2b830e08b415381910e7e290c3b98a2a8e7f031cac78e7b1ce639dc73685450e7e1ad48a3947d08124fbc243920c941f061c52d95df141e2b5c508cad1156a06d49744a0f941228445068a0f14161774258831b2b4f12745a7c3f723692b5e5a29599169d296e56b8ae115b22b7c52d89f92b8656662e7965b21fd563e7388ebb04ca3a4a2e7c31b0b9d1bce3798452ab073504ac18d62aa630d442e0454baa6216842a584ceaa630d3c267854b0b812bc618a831b15e12d9618a831b16c954b61fb8bc328c30f2ca26c49d2b81153e15f854f04dd50fe2388473241d478e96491e32509505e134927f036a54c43a053bf87164efaa07c38b10c1500e1ad91ec8ab716fca01855aa7eb0d6ca96539786b2132a9c3c58126eb0ca42ec5343885609a49c34731808e1cc299cc5350b26118c2c152dfa7260e12969c0c108ba043407b4027a81e009a961c49308314ad69ce8384a4cf14d42c98582a4b7124c20f524fa47a4b4c922524da49a0dfa8efc3590716477a092c049024948ee0af844101f5487e00291d388ca46ce9f6841aa35b13b426551a984c641a42149054a33f4ba40d98ad0a27708b41768346a1ff0a8c06e8104a1b7117c1f64f9585f246b2344c5f90de21142177c0c705de1a24325814c98c711e489d45f18be2101a59fc34906a208622f3c04d0bcd2ce600293d0966f496c87f92f4966b14e422d841a9663050409e82fd02b92cbe1eb924e965b0254a704b2b847646a40e44b29841e4ce258fc27f25852a9e1c892672475299e1e693e48de71bcc3bb4a4f858a0a342c14a4d949a0e2c96f4a4d98c63e52503c13d2b6e04fa4dac4690b051dae23094f68ea31b0435a91cd271e0d8a2a3d3430a8d1d1e1ad804722c51c0e92d844d0d7e1d24af046fd8c960542368c33502fd1aa625895a686271c3418984b301b618d432a816c8ca703a40c1465184920ad41aa464f85d2045406d94168c3f0324250939702990a2e15081a5051503be1f880ee8bb7062425080c90c3d02962a080a48af7024ca404579803e56e2294c473070a0fb210fc34906a2087a292c23d0171131e915919f1c81130619985d68977098c1338f5c819f099c129958f019d126e95a841887df0bfc1aa439980b2031c5fe42c3a7ea487c52542ab8c3a180431c87050686041a088c2c306a902ae25a83f10c0502a61af8434814b0aac2c84037860a0c241858a67014a1284599803708f22cea01bc30905fe0c140548b3f0616299c05284a1166611bc2528b2f098212ec1718351069200dc553847708f6281c08882b1165a2cd42af8b2b062a134ca3991bb0e9e08dc1159191136a2c7c8c2809123a502a618483050616299c05284a5165e1284599847708f211ec5968b3b140e044415883490bb2175c2ae8503097e134c2929472814b0c2418280a5167e0fbc0548b2d01562ce41858a67069e0d441a4849b073211cc2408b35140e577c2ec85d70a0615b42ba8b2901ba0a8c99281050c761ccc0e590db15ad0e661848305014a2cfc0548b2d01562ce41fe83990616299c0c383491676134c26386030eb21cdc2ec85d70a061574294833f0b1d131e184830501522cb40558b391676134c24d80a5167e0fbc1858a6705fe2cac1718349098e2cd423a8a072bbe175c763855d28ca1d4474a918305aa0532263c309060a2cb459d84d30616299c0c3887705c60d2425784b316622a9ca4185d90a322c7c11591bd165215ec267449b86120c140528b3f01522cb40558b3907fa0d24237847908f62cd459d8a0709a617642eb85030aba4de4a26822b095e2c7c28c8b30814b0c2418280ab167202a459680a508f22cec269849a814b0fbc184830501522cb40558b3907fa0e641858a6705fe2cac17183510692131c59d84d3014a12c459a8475140e577c76385c70b925194292d3750a4902960c383510692180c05291b30e6e26d429286fd0a06141458f8a4f043d131e0c3847309022cd450395df09621c0c263876b0c72194c028814d02260454553817f01ae040c00d801f017a26d21f7c309060a02a459680ab16720ff41cc830b14ce0bfc59582e306a20d2426883ef0bb22cfc2728479030e11cc2408b352bbe12c430184c70ed646cc39b865300a226d429286fd029a02e42828115149d126e184830501522cb40558b3907fa11bc59a847b0962157ca268a0687df0c2418280a901562ce41cc850309a20c241828b2d07fa0c2c53381870692483c292859708e61cdc2eb8b350c0612c459f40ab86120c1405480ab167e0fbc289849b06120c145998b31165a21dc17f8b2b069213cc2eb8b2f06da133c1af8579166a0e041bc904d05a6422a24dc309060a02a459680ab167e) (ReplayFast.packedGroup 6 0x511c065946b116909ae07e800708fa010423c837300121334239841b031a15d42ca80f71422193c9749447116a09f492c4043806e06341628341099a0024003804304d603f4239847908fa165420d838506e60104187864f13d2230445d8ad126aa32ac3b78cbc8c9f001c1b9818d0046467c48e430f800e0dcc00484cd083613d442c886710c2032c18784f310c518d606380c911810a7e07e94ad2a7909ae2408037031a0b141a080070f9e1f1c135824b00760a7c4f4847d0b3d09ae01b804309ea133431a93cd0fde15742bb826b09621f8a31ac03709ea1f243e7818d058a0d043e3819100860024003864f0aee0a3c31a80f506aa086417f8091148e11f40cd803b0b3e316c16b8aca8c9f13349e64635808613d4162828f06aa0bfc41643418492072a14fc595008509ae162818d09020a44a3c87cf0fde1f24186832b065a14cc0e585dd05da1f2c3e185030f8e08940c29185054e464a021c4f5058a1334004818d0b0e120423c84730b4211f41a094870a760a5c31a83d52762193c13587e30f9e1f4c3f787c90f9612c42b282ed044a010c3b98be117d2098c5e44043870a001c1b984f5031a148c281853304960924279804284d70a5c1c2800706e613d40c4826b11c222144a588c112b2228c06e82ed044a459c107877284d7062414b838509ea1a6c4b2888711ca231445282ed0546032c112829f098e1a5c135469b83120a5c27a85230d36037445a88f30196177425880a909e6237234dc189052e459c34d8879112622d447982ed044a0c7c15480cb0bba505234dc6990196234c4488565034a3c9c79f93af1e651a669158e428c9f0a5c497891d1176236c3ec8921019603742b28e4e8c6b13cc1dc43938ae24c3c1c9838d1fc517f6113801d260115c663a8fd703723eca2b7d26128e912f661c933f185d02a61fb849d01510a7e2ee831f24110a2e7d98fb907163ed2021c043053e0a2c25e85fd0ade15c451b45fd968a2e245b58191261d15c62b78ba5174651a45af456fa61e4d5464681a5164e06445ab428b8ade15c4145801d0bfa4c3c9aa8c8d195606941af8b2303222d522fec01d0bfa2d4c5908b6101960bb42ee831b282517f61568317034a519c6438c8d1912037426d872125090a2e15681890bfa26e44dd89c113962724176831701ba269434d828a8bfb008c9879355191a32ac0d2835f137915c62b889b7137e270c0c88023261d15c600e857116ce2d045ac8b8d01960bb418f85dd282515c6987935519560d7c5b48191168515be2b78a13143228a44c48a09144e28bc18f82a7093a0fdc0c582ed12fd15be2b78983130e26144c6898f032206941af8fb28adf0a840c5856f143a285451c8a0b146a0c5c2ee82ed093a0fec355456f80424c3c9aa8c8d195606941af8a16853f010c2b7857113f228144fe89fb140227fc4c082ed0bba0c6c14f849d07ee062c35545718bfa15c456c8af515c62bcc02d92068bfb06244d589af136626b4065849d07ee0d7c2ee84348ae30a8c0c485fd07fe15c406e8b1b15be444c57685dd06360bb435545fd8546062456d8ae716122c3c176849d07f617749e9457187fe007c2bc930f0c6a18ec31c86990c0202bc2b88ae100b62c522b8c2a30312177418d89a527e60a2412e8ae88adf2b7458b8af71632280c58589b115d603740c482a30af20bb431c89a4897b15bc25e89c68adf008400e8a368a97377c0d98c1c83f3073caab8c8e839f06cc0da8cc48157432c760842b217900de2a5855d0b0e073c26785350a7215bc2b68571090213cc27a95310a66140c2e082e3069e0bfc185847908fa0db40fc85fd006e02ac32780cd0196277a327c1510c9e09345cc830f1735193e5c9830f171505467498e99084e3a3a055cbc30e7e03340558151061f0d7c7478ea71d423a8c132926b0346003c1c28c3507223a7a0a8c4a102a22d1c51c8b8d00ba1bf487f4151894212c41878b411706017418a919d02a10c3e25085cf0eea1ddc8c1863902a2288402e8a0a8157033418780ab146a56645c3430f947e2e545ce82a921fe0374187824d28a218d2055c4a1019a177425880ab168628a45c282a9062a1d748c291b50c9e27143ba83f1159a460c5c7809302a20144a6d40ab8bba128406685cf0ee61dd43bb877b230618e4055814d144228ec0898a0d14624ec424a822523c22d8a39fc73f0efa2a344ec8a790196566239fca8714ee2a0439f89d68efb12741fb835f0efa278c53f8a8501960934747477d8bba12c48da8315063629d201bcbc306160bfc17180370efa297450f8b7d144a2dbc5bb805d144258641e5477d96f629c45118b75093a017406483cb230e05422fec5030bfa283c5bf45fd8a0617f453d8a8f15262774541873f853e173c18d80dd049a1ddc34d82888bfb140c39f877d018e17f456b477d830e28dc5218a3d14660fdc2ee84b1094a0c548da45fd8a06031c2fe8bab2b322e422fec0c70552129402e94630bf91cfe5a48ba714822e8c5cb8b9f094a017415480c7049a17f474a83931d1d07e61b6830b05c616d40ce81f90efa2d245bf8b17151e290415381910e7d1df618582ff145628445898af914c62c0458680cd0ef928ae18582e3006e2dec5768b6d14e2288c5158b7483f30c2c17f82e30b6a07e401b8a0f1786296c52eca7314da29ac2ee84b116ca)) (q (ReplayFast.packedGroup 6 0x509c07b4ae394522b8668c827d1ac92b7e1128a9a95bb09f451b488d915a24440e9888c95b7085496d4ad984ca39d2254c49709512b5e06484bc8c6b29d431a87ce959b155c53f47f7870e13340048007031a03dc9ce848108f604341b98bc1178e13ac2ab8a1910d2216443088650fee219c1bc80cd140a0542565c55d090227fc4bb4ac795222a5e2cf878f29221f1a54ac18d097a2a4c3ec88bb018e202a549c18d00460e4c39587ce952313ac0c689e9119a216445d88b724b213641688c66951f063493a93f910c12a3645b887703a62242545d2e9120622140e988a28e7b23343e788d111821cf440047ad8fc2219c00e87ac934b269467a4a8984c63ff2543c20d292a3852542c4e7031a2a1443389531146253c26a8ab51f7208346f24a85831a2b449748ab529a606d4541c20d10a92a063e787e10f7e1a5c3f64a7f801203dc266858314fe2a043f487cf0fc21f4c2a08a7514a92a0654088eb116a23842a080cb1d9d2a060c680dd1e161a64a5b8635100129fe00480f712c223944a588c50a822f3452a4a7b9e6652dc9da4a79870e28ac0c68a2901ba3ccc77c8f1914d21a624afc96109aa257a53bc093259d29d65e6917b0fc129ce0c689e901fe12f2538c8c5116a21fe5148a2a8f232694ac18ac71a69073e0fc81cf1f7606e47fb47878f0e1e4443f4a6f836607dc3be4a6d812e0872535c92f124a141c44c49ff865a4c324bbc9ff12ee2582534c263276927fe4ff89650ac22392532c32d21bd28961988a2494c7298c4b884d71251298e26a84d9124926c615889b0839f063463e81cf191d298626a93788383002400381c08ff3007490247a58ff221dc06387c88f231e1c3c887f88f0f1e1c02b87a48f0f1e1c02d880e94bf1e74126879e94bb0e340d990288f4b1e943c8ca9700ba1e4252dc1d30f22007c3e44a4f831a091c01a81c8948713345274a41847e086a51fc007031a0b0401e81cc947b4ddc2c84a3b801203dc3d8879d0f1e1e0c06e8a1c8e73136481e4021846e069415080210e7128e60c6827d1f9e06d48394a37a0c6111c8354a359126037c4154a258476086a3c5ca251b6d020e51a882b01061e2a51ac08b01021e5214fc29f0f8d137e162818d09be0d02519ce31041a224a517cfbf037640f2499cf0b041a371a251c49f094624ca34dc4cd0902160c004833b070a28ac003847b06e606345178f191df23cec34d8f2694630e34430469b8d362f1c2148263118128be003847b06e628bc8448cc120c528be266800906760d64223811d20d528ae8b38a2b205a111c81a4a2b889211348134a2984fe0a1ca934a279e7609fc7894a25841e370a511c21b043a08f404d4a21800e06349734a1da88e288450e49bf937e476c3e14a218366501a50fc82b01b61f2a50ec18d288e3ba40dc8ef2943313342ab800706e6063450c8ad10726247250cc18d097a13342ab800706e6286445d872b13d12866266855724c6275c13188c1119a10b421484d9217d285e0c68a17037206ec6ed4a17831a37940d98df6942b28549c48dee942b0834108901094273b5c13f8ee4942311ec4a54a0f9dd628361878e42941722cc2af88ac9413245c2af8910940b281413182651d652816b108e6e9407043407a4a0191a6157c46649ff8abe158c479497792ee159447549fd840e27ee1f4852093f3037c168890693c7128424e880e93bf13e444749dd8522120407a497386f20fc47d385f8927b24f4994850b0a1225ca422c18d2a1104665e28119022a21122f1c5e30bc225c24eccbc70aad275e0c6839313ae06ec0d9901c93af063465589cba6aa4c3a4dcc9b91be927261ff840107ea2e824e3c18d00da18aa4e2c3230525270e19a809e8edf167ca2344bd897a1dbc9d349c180fe38ba4dfc15f0882476c06f87d2937b091429940a9897202a24ddc59b0a6526e66e68def1b6e046c6f846f38aca1bcc2e749b78942127c54a49b38ae232ac0da8c86936351944d7d201020917361ac83d70b9926b61eb84ed21f526ae892911e83df07bc97a472989da1ca24d2d58304ce0994678498f8aea4f6a4c6c46508fa0e124c4c4ed0bce0844a9a867e930f14e420f4985a686394491491be93070d5c1c591cf22ae132a4c0c013031a0804005473989ae1ce24bfc0b129e1218e11d832b04351df699390e3165114469268510873f0e7c96f47758136548404e476f836606ec742475d9fe2099c7e3469b9c8e1a6c727473f8e7e393479284291e711cfe37e8e49085a3c7a395c1bb15691c8677b8eeb04ce38fa37ec42b084e39121e2c49d0789173e2b285ce8d570de41f883d88d37111472443c587ee0f1234bc543019a1caa021c4b10085193e3278697093e128454546978c9e2a242538ba88c9f127425184a515210e6600f83988b434c940e5454f81224c52187c26304d23c5a021c5dd236900de01b818d008609ae182854e808700dc0c682c5068213d4003804304d611cc23c848108fa1f3c3e487c7070a0dcc3ec80410b4109ae0c682c5068213d4004847308f211f4135885910ce0c3c0658595290e4f6414b885d185646bc42d426b81fa001c23e804108f20dcc2398385031a09ac48e8885118216860c8839284d703f4003847d008211e41b98473070a0024266841b058a09ac2d09487052e193c0118bbe8c9f0a5c0c684bd24b2) (q (ReplayFast.packedGroup 6 0x366c80c49b386b20d5c7c2835b2102117478e845b211211cc70883ed02fa0584a1f884b0efe420c2c491d5210d15c6a4093cc837726cc2b88e49037640727ebc35b22ed3e9e6a48c09037235b27c5c4f122f907568be91ed03aa492226ed373244e137279cd55d1e270b5c1698f749cbb0b4c8e2456b850e4a6c971856a9ca310b48f7472b8e56279a3aec2690eb9372e026804f1b9539260d9857089bb06e426e4e47983608346424e4384c6568a71ac20d26e538c610790e5165138569e480ff07124b540714a3d89a628f26fbc2b1020d379625b83d89a0308ec0e54111848204420dec5ff0c7251940de81088c9b0534906864d037a397266fc00f033d31d6a2b83e9247a12524f9c161041a27ca601cff71ff208847fd4be98096337a5f1d575272d1db6143844d0eda4a125f0c42d282d2f6eaec8ce28c4706d43114bc583560f545e24bcd89e24d4a5e4c20f1add2f16103923c80ab01545534bbf888249125dec3d724a2179a2f8c42b0be12eae278827f05a616e25d4c4452a85039622380e48bbf0d5c87545458bbe17842a24ba784ee457a5d2c1f726cd2e8e21492a887df0c941f746f790aa002a17bc6f705ed2e8603692348d1312bc1bc868896ff0ad45bf4b9f84c6416a5cec3d127c920a6026960e811301341068828810f01242fb408586b202144f980e50c6618bc0449162810b0d6404286c306fe022c043910a810b45bca42808503552e6e1ab94fc97330f5c1bd40d1800a184431480612a8e03425a8c43908b6105a5a6c63113df27bc0714b4b85ae262259ec04f0092349259dc3cf27c92cce5998b3b1696150c5a84b3b8a8214fc5a64b33967a2cec29e8b32972f0e74aee4b9580021c6c5c9c1e503ba50725c8cf8b29323e125c7c6f1089d2e2e0da8b8a971b3c9c05f8f8e9717441cab94691abe61a44abc4b6b84fa2daa5c4c15f01312e1e0269152902f2e1440b8df0970b0834108901e9707164caf28b768a6314c42734b8186f20e520c3c187094217e25bfc23b03912dee0248bda85570624155480f81824772175c2a328cd00ce17580328dcb013437241f983f2203a590c53b164128e61438a3894272dec50946f389621bca4d6c359135914a623e8528854f0a9c89d4687809e1a1a5bed26926b500c61ff803096f7035cb144b7986b2449a5a4c42116911aae25786aa8b5b13b42d645fd87ea17f25a2c32116892dde29a96448ca70cb432945e789de179a5bac32d2b5119e611f8678948f02fc52346a986361aa25b9c3eb07052dc629c921e96df13bc9764b6d817e03d201cc0391a01009e1ab80ff004d17c61ad85f0873f00141cf4b6b8502408a5b4c4730b012d9e1318de696cb042c7524b6386620cac0794a45800e00f451089c10a2e13923edc01b003e008c5968af10f1d1f0e15d826c81532d5c3e187d90fc229143f780a90fb5297615182b111d51ce614b87c30e721f4a4ebc739106d0e4e0c689d714ba0e4a562c04f05a22b148814b61a35609b25afc26d0aad2d6616890f48f9321dc3e480cb11092d5e0c281890f852d5603584fe96932d245e5853d11992d4e1928be2969f177c2f089748e73063450e958701b24fe43f487d9050209f439c4b498a862f2a5a3c8bf0a162242544c26715112d1625c817096870a445a0c46305252c9e13491a885db2214451883f11c21f844a9895905da089418c8561161717848dd4a17801203cc41788b511821f3c06c873e9383025410e48a1831a08ec0e4834b043520ee23a93f690670c2c280408399ea2c2c0414817841e385a0fcca1504ca07e2407c18d0796379a0fcc1f91c69202e98e80b88f5311cc23a858101e654023bec20f1d491d661068c228d9f298c5de463d913222b426c88548a130634a1f81cc8797083c6ed41f9841e37ea0a5c14b000e00fc2738099079607e442a886d0a1221920fcca6303f1020e3be8e7c80ff020c41d87a900fe228231bc8330f3e01fc44a43cb8106084445041cf831a073a0fcca171845052e2748007007e06340a58a6303f23fda0a5c4e90132209c3c78855177a2702052c6370c7a460c3ac814b1002207c05288168207193c31a8a81020618dc8c186cf0296202c40783cb102d2c8e27984e4963711d458d4b2182a210ac216904e963702e405b824727ed2c6613e873f118209344814b1784fe19da58acb0b02a22212589d3b929352c46266818d0aa609ca587c1f718f52c365dd84fc9617063467a81f71cd529d60c68c7103ee3012445c27d04fe56c239bc8eb09b2236a2bcc007007a063427281cd10b621843e3878f177a21b400f9199191a327439b827d0c7a15e2441c88311161414447463594ea18d44004b098662086a583c18d143a167c25e9259181a3014aa58c02960313ac266846f08be116c57dc5571432247442c4af98da22dc40bf4af787a2055a502ca0520c2439c7e24af5831a09cc3f187e90f9e1f643f687dd0a7e0de45029060935f0ac44d793f095e70634a44925895e306348d181cd04921392577c01b0046007c42c8799048e468a2c5c58b056256ba549c335090215d4099491d831a0734139800706e627a45478a0515de2474549886695df0634568919f156a0e444304aed91be224c28588f295d712045e084eb0d362584472892110d2502c26c8a3920792b8e5718a2a95d3062c0c4878295cf) (ReplayFast.packedGroup 6 0xd642df89c9082a12bc1ec86d90dbe1b1c8f9844f124e292c03e93150b9116fe1ab87a30f560fc42df86aa8b930d5c1ac89c9082a12bc04083d9107216fe36c86c7170110561ab835b06b224ec48d893f0f560e5436286cd0de247cc525807d262a20f40b3816108a10b7600d802900c210541c082dc889f0fc45c042dd879a00a4030843106ae0d6484592551f0a2fb45f5850307a21d6c2df83bd209a121416a82dd04ea240216ec2dd04ea23e216ec35706b20fc41ca86c50d921bc42278967129a24242e4832505ba1c1417e82ff136d113e1ad8359099212bc228844f0b8a07ba2dfc35706b235a47c2835b08f23a7c0ab8145102a206c40685bf095e0fc43388394882b00a4030838701a30f441de83cd00520184218925508ee11f45ef841506ae0d648268b3501a1162679c8275121d10c61ab83cd06b600a40308359070e42021e4c06125b10e763d9893b0102210a067c0cf05a20b5c83240cf9eee0b4c7cc402980520ecc1ea806106ae0d6c1ac84c9079a420482683d1019e261c20f84192116422429b842108ee11e48438e9f04ce03445989483073a050c09f82c704a61a3434587250e1249fc841920f09ca421429183c8873b099c06a85bf0c5248dc34988cf118e158c93940d186ae0d6474f9089211635a47c28157028a0b542df93d91011033e1ab83591ad20d6c840904d0182030c74f81571e3a3e140a2881b01a2105c845853705aa421c40480cf2ba2036c3fa40d186ae0d641ad90811d3e030c7c2814501823c741df8001084211dc23d84390f82421c07f80dd24e6329c068869282c7024c01e408d997203fc75a402987660184014808d073a17e2046c3b30052203c030843106ae5264046823102c6537479042318a722634b174163a9ba174ca7b8357212a32ac84b85c5070a11fc3f880ff1d45023604683b30052203c218949900c2184c0b186d706ae3c8c20b85390a6e0e142e98f2708fa3c942e2823082c70d5ca4c8163195a1b5c20b85390a6e3a941c2909d08fa426c07f847f0b121faa36bc4770709058e1f39499070a54fc23f8419082e030c29c817d0ba61b5c24c8162846316244bc416386ae02dc0b182310b8a35ca36bc3571cb2266c754423186ae058c2e28caf014608c20b1c1630fe1184e1d9802900c20f9c1ab949907a2338c294953f0832105c061853902ae368c6e885d31c3605142df408d80c253da014c061070a0e940308385073a1b5c846835b06ae526484783e71c2608441c483d50002512429483d11ad602dc0518797011a1eec9d886130f6e181c26a80288daf0184a6e4671971e1b12218c3cd086117e621b84bf083110c61f3835729320ecc03085f9101e537c29493ed2132106420b80c30a7214dc7c8817d086117e61ad8357212516fe40d88250abe20822d6c26910061f44461456b841e54da2b4c34b039114360c681cc897f00141b944a1841e15aa246c775017a4c2c1a692f2886b0a1c4f9443186ae428c8508f291c3a16240b0884a8823121409043db85ae4cc48c68770878b09d444b423181fe1e1202bc23100ae016444042319022016c3fd418788de27320b4c57d290603ca0b1c95b0196032446a923710490186238846f00c20f341b6406188ea11bc1ab835b00c21164230845f21225264847816302d2061c08990930ba617144ad88510fe24eac0978919104a0ba425080c9086257f40a6418782d2018422c849482d3058c1ad835700c21164230845f21220ef432f83d506b60d5c70994991e3e000480d8817050e19c20b1c35b06ae018422c84612932423c78f847508e2057c0b18499077a197c70981611f0e08c40b487a327ba084444d416980c211641ab835b08c252640b18f1f0cbe384c0b083bd02d20f5422f818684630d5c1ad8d6b0142028ca24803d000a2cc20c3c35b06ae423c5f78bf1212211d423784c90882424c2e985c512b625bc3f8849701b21234a2a86fb0e8a17e492583fd0a19058e1ad835700c211642309499211e3c7c5f78bf108be4244237847102c60f9c1d98e1302d2424c2e985c51272256c49883f7289a0f120b1d4ff00c311d4237847308e20d5c1ad83590882420422e845b1e3a42244718f8511da0ef424284110efe01f41dc83db0a0650fc84185ad108e058c030892b123e246c2c483e3210e1b5c36a85530dda1cbc27984f9085e249c43e84bf046101861ac83571f0a058c1df931d1ad22fb400084350b121fac4aa894301b20f8c1f885690db21b543a586c7030e18441ca801f00c110d61ac8357263a35a47c28bed17d6421c2a984f30b7e056c21a84d307fa25544a1882107ba1b540c3443586ae207449f89510fce051c06483f10869211e1ab8359109620e42c484d3210e211c27985528b5b0d641ab8f851e3a00040af9019209a3ce4143957c87b70d641ab908b06b6420422d908908ba3c745f68beb08ea11bc2388441210a174c2e2894912b624c43f883f107b62144a2088f5050241321edc359096e03641ed94550daa1d142fc917f093e16b23bfc8ed077a238c1ab835906b6420422e817d1f0a3c7470881610efe2682476c9b311c70d5c1ac835b2102116c844845d1e3a11bc239847126a2030c24994d9209a421c140829706ae0d6447688e30b1214f48418b2311e126ce1ab835906b6420422d9089209a3e144d983e9210a)))) (q (q (ReplayFast.packedGroup 6 0xd641ad806121020dac89f852300ba000426493e5214a58549d0421f80520d6c1ac806106ae42041b5913f048a087c28b93a086d70184014835906b6015c122823106ae4204a1982dd802e4f4202bc02900c20d641ad82311aee0b7402b92710002140202bc00100ad0b76014835b06b20184122823127ba0d5c9d09080848b00a4030835906b608c46bb835721020174000889f048a47d416e887500b61e5c9cf84fe85bb00a41ab835906b601848408001048a47d402e889f046235dca1d879700b248e43ff42458002017444f802900c20d641ad82311aee0d5c8408245227e13fc93887ff00b21e5ca1d829b80224f42122c02906ae0d641ad8061210200049eb802900c20d641ad82311aee3f840fb806100520d6c1ac800100ba227c1188d7710ea26f412293e529b61e5c02c852b0ffd08c6014835706b20d6c030944b210101861e482dd04620184948829b06d64c5c0e6436ba93208741b5823100c24a4414d835b005201743cb8857072a00743e6847b13990a6e118806105350e566458cbd036a31e21b5c2310e3a0d6ca4c802900ba000400b920326e24b0410e89bd08f211ec42b8797115622bc3e684d5003a32f216ec231289608c4030829b016d08c6030802906ae0d6c7099499203608c4014835706b6424c1c383d505ba3c7c72e904e85bb0d5c1ad909300ba132405f904f05a618645d391688463087402e83571e720f12014c06100521b5c1b5402986d600a4000836b26a203441ab8f3900020daca4c84590462174c9a895d901a2116402e800106b609d4482889711fa242448c849d262a12c42ee883529be14a41c281852762244c23f82dd0abe1f5c1fc80db289d0dae1ac835706d6422c00093511f0a0e54000935106d610e41ab8359211601747c293310d060b5c03084c9209a0e7429b8417090a16c21cec35706b2422c1cac05d26621a0c88b904d210e55e474f436b80024d440308359256e09d40678437240609cc50288b881f310ec95b847106d9020616a825280bb000407c808100ba0a5689f94b909fd017602e839d01f101761f1829480af015c3d3878900ba1e4a040c3e301020a561ad835907ba409a040c29501f2004400a83e3072a0dac00b80810a06000423883a908fe126c299849306a2056c1ec43e381f20a541ca836b13990e56040850306b60e541c183e7070a11642b543dd841e02021cac0f9010200041ad835906da10dc1ca429581f200041b8829501f10e56107902685bb0d5c2c440f98102140c1ab8817010200041ab835927ce083c80c408181020d5c1ac80f9210a57645c28e16857303048b540f980020d5ca4c835927ca384410690188103000407c82b901024f9416e9203072a0db48a883dd08e24ada1eec0b706b60d6470f8cb31fc235dc05187af06b60d64756847f173e1e143cd80c9246e1e221cac00101f20ae404082dd24060e549a88375002a055c1b6847f07520f660e68359019e09d448288090fae2b5c42f439580020b74901835b06b23f848538cb327ca387ca258ead016e35dc13480a304e61e6a16ec43700024f941ad83591c3e0834813408181f20b741ac839506b6429400092031fca0e74859935122a23ac4139815701010e760008061256d0e56000836d05bb0d641ad843721490ae6000801106e2004414ac0012349058621b870e828f09fc58e40f986b6526407c806125b24e4471540f98002034621b89a8810311fc2d6406781822922014c061070d0006000802900c210c492a83cd06ae019c0408f3904ea0d5c1ac8835112e240404583871c2102060338001005210c492a83cd06ae020413a8f3927c20d5c1ac8919112e240428591c30a424212040c067005210c492a817c80cf0004014809f00fa00040148061086249541e6806701ae05e413a835706b60d6479c88971202242425784510dea1b6c1f185030a16176448c406786ae0d6436882751e72225c48c890112120c7c28584af07c61b2c3bd91850b9e15742af88d912260cb415c8294800300a4030843124aa0f341ab835901a20b747c2908b01020004985809100ce413416a80f9082a24243c0883501be002c0608f1c800302041e6802908620d5c1ac82dd211649547c282070002413416a809b02be4cc43428647025212141de40f9a4aa09d2040c3cd00520184218835706b20b7492a8f8501a23844a70814708fe4c54040878d02c23c7406080f48103018401480d129c20f341ab82dd06b238442189255028e4c541ce8f852116413416a847f010210541ab835904ee037407c8f1c828f00a42189255262a0344a70814681031f1404087de828f00a498e806100520f341ab82dd06b238441ce80d1194e10c492a8f8517da2fac1ad8d6901461e8c3d5878d07e212bc0b084510d121bd40a386db0f121aac0ad8503043d0b760308029070d03460148061070e0b7401480d085bb0b7400d8061005210c492a835706b20f6449d892307e20e5436286d507ba379403e931510850f66030802908620e041ab82dd06b20f34842908b24aa3e141ec8515209a0b5420a827725a63c74140941921111056103800109921d821ecc06100520e041ab82dd06b20f34218908b24aa3e141ec835706b242141039457090a1a1c2e1851a87b30184014843124aa006c16e83cd06ae0d641c08f8507b24c7429243d986ae) (ReplayFast.packedGroup 6 0x4ea40ab818d0012133420d843904e60b7c54f88bd100201643cc43d3831a018c1ce849501060024266841b087209cc23c83e92c5e174c13a80f5052e0d6c4bb82df15863c62041c063001213341ce84950836576413a83b907a611dc47b88ff120e0de421c835680c7069c103839d031a125420680630766020c04f809d15aa148423a845d02fe0d241a5955b04da1052041c39d00c60ecc0d38495081a081c004818d142a148423a8b350bae0d241a5826d0106069a031c4cd073a12542068009000e274c0d384710676116403193e5093613242868a21069e0aec041c1590105132600393f7151e391a041c6350105126ea1f806288a31f2410381d3105a113e48180cb116d020e73e820d1b41018e1ce8495081a00240d38b3508ba0a5c22c84cd06760ee42388473040e09d40c683ed0ba6018c1ca853309d606b41ec8093066e113c4bf81c702ae0d542ad82730105113e1ce81a7092a11cc1dc847100c6081c22e845907da0e5429984eb099a002419d840d031a2c4c0e4834f02b2105631a8e7d041e3a5a1ecc007031a53c401e8568872b0d3412594f080c70e7424a840d0012069c59a85d3077211641f6845d052e133419d847108e6081c13a84e506d2024c19b80630d9e298c286897f1442055c15d80838c6a020c74b406380c609d41ca907320de171448b436989ca001c0c6803d039a1b3c54b8c9c834f069c23983d904ea2444000839d034e125413a83d9112a018c22d845d09820a5c48b88d70ac23e042789176834f0e740d384cd00120cf424a41a784ea0f644838895073a13340048911034e587c3ad8515092a0e1c47f890d083611dc47b84e506f2134c82e41a784ea0f644838895073a018c26680090afe28247c093310cfe1a1487086b5034e125420d843717be0cec9f6905711ee10c489e9062834f40540c68fcf120e0ee41c388ff077e418c1bc81a7268223dc1b181b320e6415c651836925410f6620a83d907a60ee21ecc415073a133400484950836113c23c8415114a0f6403184cd0afe282c16b8f80889f018c1ce83b3000e00242668495083611dc1b88f1327da033c0c6833b08f210e4218827305be0e541c588ba882b0f641ce8063099a00240038441092a10344e98f13082a0f541d9847107c62cd419d845908ba11cc067829708620e549d8838b14c624bc46d892913a210ee2b090148863001c27284eb0a2e22844e0803c882b018c266839d092a0024003840d13a63c4c1ec83b908e20e0c0678415116622642d2838b11620e542398b22882b0e741dc84710706033c1df8063099a12540048007081a274c789844123c6105220bc5611e3110561dc83d1073a11cc238839509ca11d42668495081a055ca1f84f30532154c16f873c87b30e7424a83d9082a116c260441580c613341ce84950012001c1ec840d13a63c4c20a83b908e20e0c0678899071a2b5404f88a305ae0b2c6e7807f163611cc0358475115a1ff439a87ca882b125420683b32c3e11c41f1c89d11460d7c44c43d9873a125403184cd00120f4c1dc961f082e0b5c19d88a50012287c07a8ed887a70e7424a8009099a106c1d984770012133420d93ed019e063421c827305be4ed21cec06304ea0e7448582d704ea0e744858ad307760ef40318f6307f2222427c896b0b4a25b4b0f83e3114e0fa41068dce873b09d4031839d078a0eec1df83bd031a1054278890707b2081cb0f89170b46245427c887b08623de47a8840503ee47bc69083d31ee910c600084f122290f6620a83c5077a018c13a889507b21224806820f041a419c1f48e04882f0cd49f083dd87d217621ecc41504ea22541ce8907078a018c1ee83d91ef23d8c223820d041e3b646e78c751ef910561dd83bd00c62b4c2d585a905ae3d8c1fc84152c3e0f8c1f48dcf041a22c427c8872882b277c4bd43f983ee126454f43e3873a0f142668007031a174c2ec962f06920d2c197833508fa11e42ca848104de0dcc16f8a1687bb1334aec8259070a285410e847d114e2254b1785ab0ba622ca1cec06304ea0f741ec95d92932117c1ce43dd80020ef422083d500c613c487d43d9878a018c13a8f77019e416c1e4c48912150f162668009075b50ac20f439d8ba6285410e88b3114e16ac44a439580c60b5c7bd436b91fe251c2d2894486b3001ca4e42df95a6018c16b835905bd0d6e0c682730012001c45b94f5120e066c06d8a0e86b309a47bf4357831a09cc13a80cf043f281445b4063843e018c6b38495093108e60aa80f4843f00040318d67263a0f5480b8f83043e416411c8e0f2c0a3c6c122c4cd00120cec266800908ba106c0aa8a488473405c0c68fd1099a0024aec8b9d20ca2f7c19d907926fa083c652838d036622644508860843f018ca258d6680c73e0c11c905900c600040038371043e013c80b818d1fa24d9c65283ad20ea441cace4063843e3e0c02783bf00c600042f640638c1e018a11cc001202e06347e8821f1f06013c9b38ca51b4e087c80b818d1fa219a434281932b3a2ca40d6907520f20ebc1b2406380c63a72118c539083a11bc4c3421f831a07dc7e841eb8722507c9b94061800208448a9405d89de015e00085f680530c9410d400180520d5c1ac835b00c242041228057047207c41188d7700ba000426481eb0cfe1c941b5821f27ae08121b5c02906ae)) (q (ReplayFast.packedGroup 6 0x11bc22d83591426410c6d8902282971b4408c84cd2bb24f34236411f80b2047c783814b031a3ba402c815584c639020a5c0011551047e107811e824f1334004800713c1047e0008f4729263b8208cc2750012001c08c815702fa049c0cd94f502aa235c06c811f043a22543c58211041a1d8a08fc11904ea001c00481270336055c08f817d29ea055446b80d9029611c447b84cd08e6091444a91ab2c3e29143ed85812576311a122c275024e047c0a5846f120611cc23880072726526408c80090336055c0be94f502aa235c06c88f700b209142368933078a09fc1d98eff06be23ea122c9110a0613342ae85810a26243411583fc82ab046413a80070012049c0cd811f02ae05f4a7a857d082a0a5c2bb8917112a1574488831f09720ac40aa8503230a1ddc23785ff120616347d0853b153251c445b415582ae0a5c0a590db023d049e08f844102ae052c1ea80590a160b441ab852504fa45b4067949908be0874937411f82ae04640a5805904ea1334004800702aa2d5c122811f08060f1420d8485076611dc1b884d3120e53d447d80db11ee12cc1fb81271e523b6c77f8dbb179e13c41068ac5218a16c2093c001023209d400380090336055c02c81271b663b9c76b804d09e21fca093c001024e36f479a8ee31e01049e000804f07ee0e342fa910f0d26190c09384a5068644a4265861389e23c321a1c4b308a6513c37c834323a2564a2d8c4a5289d134e004811902aa055c2858259082a126c1abc05905a216c208fc245001204640aa815700b209d424a83570ab61054269849b01b6033c2c4844712ba210408f85b08b13162402c40db8012001c06d819a89a7055c0a581190012055412283570ab6105424a83ed04ea142c44a9437000e00240cd855d0a0613342e4857f1222144c2e8890d052208ac15983fd11ee11dc48185570e7d0ff61fe84d326f1172623c85950e7e240a2adc4cd000e06346318583058a11f42cb859506e62884139839d923a285a1abc495048a002408c815502ae016413a829704b2142c48588d7120e284c5158a2704fe12247a64259a3b626fc3f14245801204640aa8157029609d4266800704b20e1410e953f08fa50b420d962f0ba60a5c4bb839d048a066c44a91db1265091610e81570232142c29482110935055e08c800904721184309814b023200241ab80f303020d341a584710b92156c003939314ee0fb4122846f08e6147424a81568c27052c08c800906ae03cc0c0834d069611c40c681cb08c211cc302d20f07d90d5e0a584710b9204642ad8275099a001c122846108c611bc23983ed0a3a0d5c1a982b3056a155c967803b158d0d5e0a58495077611cc2378471000e4e4c13b844102320f5413a84cd031a0a4c1a4834d02ae2e8496781ad04da155c1ab85f9951617de4e781a882af0eec08c8007031a00f40e484eb152e12642798157162217b631a835a8b93046400491ab16c6060407a8b4101e5036e48380db29e916fe0cd88f7003e1e7a2d8c5b10a4904662df93e1099a05f407586530b0a002495a8119000e1724026856b077611ec23f8acb021a0efc1b98f971f1e53e463645bf8b7e04640a58059099a0874b0f851708ea11fc24084e50afe2f7420a8a1311d625dc47488db09a63e8a2dfc11900b217242df85250b6220ac0008059059a2b4c292856b07760fe44538873095a13e445884910dfe18148f4816c8b7f09d444a820d0ad60f144858f6908ea11ec2df45c98232016413a8dd905a615ac1e2890b08ea11ec6e985bf920e101448145b185a608346ec4525ac72016208cc4cd00120cec000805905a2052c13a84cd092a242c23a847b08fe12044838903070a244420283ed0a06149408c88070e1616c42ab85411c5a431c77190328a4b0164168827527c205f4329891701ae14922d8c8b7105e047c46445ad831a2cfc5b0414b829615ac1de45a980b209d426680090b0a03ec28585a911ca284c4fc88408b530164223858985a21c7a2b5c4cd00120cec24a4569801208745b18c7e8ab700249f080f50afa03ca294c05905a20b4c7d545258de6235a285c05905a201641698ee689930b4c7a3449b943e229220ad47928d9052e1de814b09290f4e8ed827d137e28b21cec0591372386c6608dc68733388c71c8e2b1b8637e4169942286b7063425e8c39186e503c61a41a7952e30520a5c24502fa2f7c1dc84cd001206340d38439083611cc2ab855314ae0c14136931d09e60aec8d580b90a3e052a0d3cbdf0706091404180cf00b213340048007031a09cc0d3841b276a11e412682df052e51e42bf832f05220ad402092cf152e27a216fcbf311bd069e0c68273077a09140be83b9081a116c0d38af70c69069e0008297031a09cc02c84c7106222d49fd934b1565020e5ef8383077a016413a8009000e063447b819b11fe020c1398357116e0de4483840d08b6240c14b80cb098e235a041c05904ea1334004843908362cd44818473052e154c46b89eb098e018e064880680b3069c02c8063073a09d42668009031a125420d833b087209140aa827306b60b7c46287cf105e036c77e820d1b7101661ce84cd0012125419d818d00c60e7424a80830012133420d843904e611dc1d98275000e0f4c0b180932752055c02c88fb11ee066c3cf88b70732201a02cc063073a125404183b3000e) (q (ReplayFast.packedGroup 6 0xfa408c415784ea020c09389170aea24442be811900c61c542e884cd0012055c14880f502de027c04c8513149e0cec23d847f021a0d0c42e84e7143105be041855d00c6140c08c82750a32145447f809b121a293c1f9885d14a213549bb4157801209d400394f50106049c48b8575122217842be89070aba018c281811900fa016414e82b705660ad40cd80db116e21740a5831d112a146428a88ff121a0fcc530414b896606140b886590caa18e4350825f0e19049e041855d00c6140c08c807d00b209d42668009000e170c2ee80e9112a085c07689110afe5104a7a818509720c848c287770ef646442ff865d168a035c148829d056e0acc350819b116e09849f840ed810615dc2668009067a046403180eb892a515a074c5c300c627f408c408380c60464041948313f6020c19880e901ae05fa074c2750106046404b88ff01221e7c1fa807d0012001c07489ff284e29940cd82c510ba244411987f881d309d40418119012e23fc0489483122e018c281807d0012235c3ba939d11ee03a448385cf263603ba074c2750106520c48b831b0012001c075814b0335020e13a8083122e130403180e90231020e0318119010603a61f4809e8107002413a800729ea046403e808301d2235c14b80d7168a196431c865d064217740c28063031a0cac5ee82150526437c076834f058a0acc42e819b122222dc6fb82a70d46007443d88070f3e01a410240e984ea15942b0890708e62442041c00904ea001ca7a83210972018c281811900fa01648c2877b0cba2d140b780d7052e235c06c815713f1018e08c805904ea00240318907010605f407485d3122e049c08b88d701f61594509804f074e4e049d08f26824f09d407485d3122e018c483812714121594162942711ad049e000815f01d2174c0be827511fe046402c818d058605e41798fa921ae3ffc02784f12702132c890909d0c8e434c09381290912430a179c917164a1414520890c858703a42e9827502fa23fc0418f4502fe0cc459240e98aba09d40be88ff00c6046403e84cd0012001c0c682ab122e16142bf8117065a047c074819b05e6153c4318a410f3e217401d890d003a14146478c7d036a0b0a179c275023205f4155891700c6241c47f84af00fa2254592831f230a1de4178c6db01de11f447b42ab8bb21d6c4e1417d80c61334004817d055658bc2c285d908fa0cd41c2848108f2106c2ad42ab84ea018c483817d11ae174c48b856505e20aac13a88d70106018c02c84cd0012120423c80f70836284c7a68f3b092a0f22178c30d0636176448b42ab84ea05f448882ab0faa018c48388d70ac60a9408c805900120bc407d8097012622543cf818b05e608a412e88b7068711ec5e342f3831a3efc1078ffe84bb1784132825d2ce10bc6000827500c6241c0be88d70ac6020c02c8a131e163d1402783a72cf50aae000827500c6241c46b856301060164004818d01fa03dc5098ef91e163d147a694cd074e1a0c8909117283626ba0bec08304ea018c483811900b20024003818d02fa025c049832d023e22543cf85d901d208a448b819b0bba0c7c155829321be0b14159885d0076244450488b7003a482c12e8c80855709d40318907000e00240be811f01d2066c08c8097112a0cb42ec8917063e12c4049879f0452020c03e84cd0aba58bc23e88f707fe007c056861b0556464437885cb08a6100c2438495121505f603184cd001205f4175962f058a2772175c00925160a5a0bec27500c6241c004800729ea12cc041811900fa1334186834906960d34197832b02e2225404c86550cba1dec0be829701ea15ac527841f10ba11ec23f8481021a0e142758bc7143105f648b85dd120e12cc0c284cd031a1574b1791850a0e243429984df16ee217413785c1044e22dc17894ec823f0a5c26686d1065a15fc1628290822f027c1958a228107035c13a8059010609f446b829700c61334b1782c509020a4419680da8107018c00484cd01ae020c20d8275120e001c19d8479033658bc06e829711ad020e08c806304ea241c00395d9099a28acb1784790b2a11f4481837325d1018e13a8063112a1d6c48b80590012001c0c6847508e611c40cd891111ee0ac408b88d70636052c04189c114da10c43cf803d29ea4ec400f81cd01b21b3c4458c46810709d4003800908ea066c03188950eb6245c08b88d70636052c26684730b02020ca80411784ea018c44a832b02f9018e08c807d04ea00240038207023e15f4a208917013253d423a846f08e6066c4818911056205f41a48117052e035c22e8b45092a19641dd86392ab6018c0824117823e0464103944102fa0d2c1a48275000e002423a819b08e62444158846f120653d40c2857d122e0c7c2ee8099031a116c24a83bb1216556c4e38497100e21ec136811701920bcc56f417d88e611d4238800702fa0a5c14882b3056a09169fb8b0082fb11cc237847508e209d400394c308c6117414990df05664fdc42e84eb1431047e13a811f02af11d43ea411f84ea235c18b8119001203f408f80f302f2176448b814b81ae016413a846108c61174237847308e212541ac891111ee242c2b0814b02fa055c7c790a3091242420becf9721761224854415785460e341c5888a82970bac811838d2059047e13a88d700b20024003811f01b209f414094f50296) (ReplayFast.packedGroup 6 0x452041c06d00c604641558083047e2904584834906960cac04d853301da03a42758115874611c45ef85a9019d03a6036818500c6046402c80091142293c00d80f30162142c0ad827d04b220143e988eb106211bc17481150e6a2382041c06d01d2288c1a6834b02320aac0318529030a01640c682d105a62b4c08b81cb1f4a06d4041411780c62b4c03680e914460d2c08c809b022e14a40c280590012046c4508a4f01e602c42858a9f04fa07dc718411b81da139a074c1190556018c294806d030a01641988a25155a05fc441808305a20b4c5698aa5036a06cc54f8fa5217231ba041c86d10e21414432406d80c60464041806d0a3e14a4155893c80db0004031816f0a5213bc02c82c915a60b44074811f0b12046c08c807d092a2dec1dd83f9153e0efc43983cf00da462c79c87950ffa47bc211937a823f0004031811f019e0f540418119099a001c0c683c507d22f7c1d983711e72049c1f18899081a10e423c838b04e61394b178c03156a2242093c06302320fa4294820f0309047eaec81188237020c45480e9830a020c0318119041e055c294408380c604642668083023e142c074809f02f206f408d852101ce2dd4093848318ea018c1c380cf00b2063421c8273276a0b441698ad309762aca093c11900c6047c28582150237061403180e9037a046404e824b0142027c08f850b01061334004818d0a520aac299857f046a13ac1c4939d08ee0ebc13b94270566155c08d812713d108d60048a6501ee043c52741bd823203a404e824b00c6047c285809f02f2020c02c847108de118ca2094830a4214a42998aed09d6093408d82bb06aa066e1828b1082372d1c46940e980c6047c28581190106066c04c811b08ba03a20cdc11907d204640498063023e142c0418275099a0024003818d033658bc0de841b06762f7c21c80f704e600f45328ac6837b1334b17806304ea002400381bd13fe043c23f847b021a0d0c95a8af109d60dcc2ab8a19019e3ce45188a90837b1334b1780630a520f540c2800901ee09dca138a6506a614cca6e84eb019e0e2410791788337061403185290232024c1ea811f0a16020c13a8007088211d4238939308c211740b18f39019e162424a83bb2a864cec27b916f084e10a40cd8a97245e53440e0419b80c614a40c2817d835a4c9a08fc11900c605f41ea811f2bb2033a0bec18500b209f406b80630232027c57c86d102fe14a41968aec823f061402c827d01ae046403184cd0012001c0be8441088e162419d8bdf0336027c08f89d48337046406b8395010613341f4962f0a660a5c275825901260f620bec18506ee016413e80d70232020c03184cd0012001c0be8633035a057c04f8099023603a422d833b17be4e4c14b804109d63ce446d82d114990616031805905a214920bec27d0bed046e08c8083013e0264074806308e2001c9c98f3902fa11d402c80090b120614079850b08da046c5b985251426554429441858232020c04f83d5013203a40318471000e4e4c79c817d092a11bc220824b04ea133413b82972986033c1f483bb0a6613dc27984eb0aa606b42fc417d80c60164231845b0a16162408d8cc10a4903a626680e90a2658bc2e940e980c61334004857f01d20cec07a850b02e30a5c12c40e9899a15fc08c849528ae03a2093c98b15a503a624a824b00c6002429994dd019e16a424c829714064e7a041c001024e018c07484df058a01642668009000e063423c8473090211f4041837308360e140208f390b121254067817d088e142c0b880f70a66509c1258595152e0b4491789e90d020fe4330417d80c60e14067805912ba259449085ab071a0b446374171858a002423984810b2e2b9a093c0e902320264125853301db018c266800908f211cc24085970ba6537420d80f5019e0a5c2d440e982321334004847908e6106c075408388e60024549948280c7046413a84cd0012018c04180e901da17440938171121a144c04f86d108c62a4c073417180c60464093852302af0fa428f41278106018c07685d101d21334004812701ce2a4c13a806301da146447f8127120e12bc04184cd01d2174407388d70a06046403e8009000e53d418c80df02e20bc432d412784ea018c076851911fe145448683f3010603a446b855d0a06046403e8009000e15cc48882a5024e53d425b847111ee51ccae2874e824f03b4031851915aa543a076c0e9099a4f3404140e9810615740318503023201f402c82750012001c0938339067e03b448881570afa510448b94f501d212e444a9185042e1ddc3bd85ff0cba2d1406b82910d5a0adc159885d033622dc0de826727e1055e093808300c609d426685870afe055cb0f8513112a08ac48641578106018c26685870afe1744093811904ea055c08f8291013e0ad428a885d046a24320abc27511fe020c03184cd0b0e15fc48381270aba140c08c807d0012035c146818511ee05f40ab823788fe03d20bec223031a225428f822710ba13840e5415780c6046413a85150122243411b879e824f020c2ae80630a0609d40048007031a049c48b857d0aea241c488815716ea1b440cd828d02fa146428a88ff121a0fcc9bc84d109aa340442e417d8da2035c04180630aba140c08c807d04ea05f447f818511ee08565ef8c74830b12bc1bc80ef24ae11520bec06302df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7140b1801d00120d540bf82fd030b04f4098c493026102a63f08b49015105fe0468475000e010451081c506aa13440b1801b08de11cc02c820700fa00740898009027616ec181830b0262100c4168a5d030a045c47588b511c205fc47741858012001c424882f159e21340bfc0cb086504c6aec846c811b00740048007069e020c04684750237058c9be9348811b04c41628475011a1fa43e980830faa0d2c02c8207099a175c3f7856108de1f8408d82bb0f9e155c126854120f5046e0c684eb22b21f1c5178c92811b020c162811b09d604c40468171831a12f442e885b02ae0462046c11b026211d40039393011904c6162834b099a0f742c0408d8002023416284eb01060d2c2eb813102de235c42d8119023a28720b7d2bb28d6311a098c2c509d6020c54b91fb01fe024c50e882710ba21bc438856121f9023616284eb069613340c6808d02b616040b793f923f604c4437416fa576496442d415b858a13ac1a585d915920fac3678a8f193904c604685d7257621c407f84168237020c162834f06960164266850d057613442728ac90b0211bc2ab85c1023604cc95d8157026203fc10785091e29055e915960b0d3104ce1a782c5099a155c2e08083053a23ac46b88b511e6238447782e50a82169424f87688263113c09888b511a6234413e827f0b4a3d32098c24d0196238208dc08d0232235c45b89030196131a08cc08d24f20b4c78680ff1d19023677e8c8501fe39f202cc4cd011a226402c811908ea1f2c098889302361434099834b058a0aec04188ad09ca224444a8ac9049a22cc2c0843a823711cc08d4133831a07241a68351048e0b6c3ca8895003e49e46424131831a0a5ca3c85772776046e44c8009000e1bdc275863d0046323208cc08d00fa00740898007003611d40b187cb1056045c08d8892822f0c6406c89912b75016602c844107aa001c4e881ad107611041ea805913a206b48b6808d113211d43e58117012620ac23980d909d6287208bc02303120a8403e801d01321e540bb83ff046602b430e86210c72041c13e8283194a2ec41a382e305960b6c44a408d80b211041ea84cd000e587c04a808d22da274413b81ad007e11d42cf8b69257502360318485012a016422083d5003a023423a80e9152e124c8ad8c8a81d30634286823b08620b140e4405981d2023402c80e907d2576404a84751912228454b4063812e00740048063028103a602c889901d2045c44984750f9604641f5845f08e6174c45688b30ac23a2c78580ff192504667808c8901b2007c41580930f2903a623a8059000e06340b1937d0f9620acaec900b1e0240bc7da8d4b01b207dc58e405980b2006c08c807d003a044c003808d112a226423a87cb02c620ac239846f115a228c158808314421344a1f93751166504432c85ff0c721b1c2c88109085a0e5a046c007012a11d401e4059abb20162041c34b0261018e04b89f480b311bc23a8473022e0464031889511ae025402c406388de020c23a8473000e4e4c08b818d00c607340468095064a03a2046c8990f96224c8e382870119018e266818d00c5020e237847508e6001c9c981170232133422f85812c3e225444c8893270e020c28984e5238d045e14b845f022e049e19182db023f0d3c1484119858e576408c8117823651e414b857708ea15f4237811f024e045c195843101d32a5c33c80e8824f0a5c2ae801d113222b43e580990f2a0ac40bb83ff003e0a448f582b50c79047e03e801d0226002404a8093017a2264459882b114604ec028806b282222741f1865707ee12741e3411ba8f20a5c2bb84750aba15f403e801d0226001c0c6816300821ab415a81cb115a1f2c459882b09a20ac4a0882030b1d046623a95d900da001c0c6847308de020c44988db0fa60254218803d0f3a4ec40e6801f01d31b3c65a408380b2025404987cb01b220aa036cf1105a63cd202cc4cd000e063401e8059152e1434031cb13086222442ab8a0480b3326413e8c4c803b001c02c811900c60614036820701060f5404a811b0a1609f408f801d088245b4067845f08ea0a5c01e879d11b61f4c00f80e8803b047c0c2805900c6046c285827d023201b40418095012e0f5410384cd00120e14067916d088e162420d847b003a1ab412c411f830a0164031811b0a1609f403681190106025c1ea8207099a0e242389179019e0fac23e847f2c5e05c208dc06d0232020c04b8009023611c411b411b823201b4041809507aa046c103818500c6001ca6180cf023e11044e881ad036600fc074411f823201b404180972c3e133400480f517ba03b6240857e8107046c0368207030a018c02c808301da06d49a0866d224655cc557411b95a6018a076c06300b20b441698fa4803b001c01d80e9152e018c23b8bdf0f5a162424a840510d61f9400e87b481d3018c02c82d12709020e074806d0232020c10b80ed0a5a045208bc4cd0afe160423186ac822b146c0a784e481db13340c6847d09c20ebc238851b16fe039a074c0e9058a13ac5ef950e81d3020c0748af900da046410b800901da13ac239859709020a4c09940ed899a002423e939d08e2139ca1385150afd03a603681190106085c00480e905260a44231859701ea11fc27540e980da0614031805901d211cc2cb848117ba0f4c28540e980da018c27384eb0a2a) (ReplayFast.packedGroup 6 0x49c031800700820e14266818d07660fa41b8962f0b2e16540b5827313d221644e588ba80c7001c0208385003a1334004818d152e024c05e813b02a60fa4b1782c50b2e11e42ca826d123a22ec57787ce8043029403e8007008200c41c2801d02261334010809304b2018c50e87c710b6209c08b80ad0b0602642ad40ad806221a44308385015a158c437809910fd02b679f83911e65018e01880a50042024c12c8b57012a01f40038041070a0074089818d09d6165c0318235013202a45159159144e28a41518bd11e663c647a68ef9088609ec16981b310c22154413838f041247f40a5922d090e109499040a990d21f8c011892081331334004833c80c709646268c4722b2311c00e811302de315c42d889311ca20c422582ad04164dbcac94021814a001c020803107aa133454b802109d613a4054809904b2081cb0f80630a2e312462c8585090a314c169872918ad02a600e84cd031a05dc564821480432a5c052807d000e0104018801d099a063451d80a9013205dc05685830b0a2b242ec85030b2a09cc4f488b510b222ec4488021119502b654b8ae9000e01040b7948310b6224c46d88f30fa6496411382ad07fe177418f80ad0c420d1c17182db0592235a054c0a5000e010401884cd2c3e025c9d8858504b205bc0bf8c50814b001c0208031099a04cc54b80a5043a587c20a85170b0a13a40b7817f015102960008007008204cc54b8031014a06fc275826104b2312462c8c471dc63052130c4cd031a520410ac5850b3605bc1399562837f0294003804102662a5c0188385031a02a4084821502de216c39b88db08f20dcc4e54109952e001c020876f188e2a0c60a40a58212001c0208133152e00c41c284cd031a0a5c09383ed0a2615fc162859708f2165414880a906e609cc4f4832d037e286c42c889103a6029210ac4cd0b0a520412c41bf952e001c020876f189a503c6254109800e01040998a9709d202a40848031070a133400483ed08f2147420d9481131e156c0b7817e826700c41c2801d00122cb405d9231069a0d44a3c82db07da060c28e81410bae124c2ad408d899a0fb4073851c806300742668009000e00c4046847308ea11bc0208133017648c41a6835114ae060c16d8557028217048a04133806202340038475008211cc2759393152e04249d880a90c7a04cc60c8c95190e04f6026919482670004723820d023a3052054cc23191a02a464e4109952e001c02084eb06d21b3c6118c8d0153332c72e8c50814b4964000818d097a0294054827d036a4d2c64140a98002063460c8c71009a488a052c001184632345798828811b11d40df846f08e6023401880072726007408984cd001206340998af10036288401e8a4509a22c6c02880a92b6e060c1a4826d0aae170409e8a070c6a0ecc32780a502122a0209ec4cd0aae0074004812f2ada01ac20e846d15160ddc09e81c588a220b445180cb112104f60ab882d11b6237452e83f70c7d02a600081bf08e604cc5788a2109ca06f40038031007a2c6c02881c509a2291400d846f011a4e4c2668009031a07e41638215069209b42ab85c101524f14ab6841d142e0bb439f8ad125d22c9ca69804d2c0e0542054c46f08e600740898009027a18d41d9864f01520294084ca5d0211085600e8009000e0d549e082fd027a0ecc03d41f9803a002409d8337042904ce0df846f08e60234018800727260d2c1a991ab01060aec0c185d704c202ec28684d109ca04cc0b782a70a5a11bc23984cd0aae0fb40fc8459142d0a9e44c87cb003e1e520fcc1f9142a093431b4261869e11bc23984cd0576155c2e08009003a020c09d815d000e00f4ab6824580d614020dfc473011a00c4003801d099a00240c6845f0b020fb42b8851309ca0734510803d01062c6c0c2813a811b00c40c6829728f215dc15a81cb08be1812018c01d0012001c0c6803128f2049c23a808d056a0724148816326fa0982046c031052e15dc23a818d00b20acc0df829080b3001c1224031800e016441d8059006200742668009000e023426f858108ea144c564816326fa4e1c130c349269108de416873b1119023602c808d08e611d42728a2080b311cc02c417f91b6216c26b88e882d7323464e8ccb18a2036621f8cc480b311d4018855d011a016410384cd0b022bc427580d902621b3c6468c9d19963144104915904fa10fc46d88eb07fa23a2098c5130a660d3456441058002496464694a5199503660468af109d611d40188059040e001c9c98a97046a024c22f81050262218441380d92a2a471a098c023143a036441b410589d61f643f491590f8e136480e838d205100c6046805900fa11cc23a846f02fe2bc42758031026208cc11a8317020a1ce43e3410595e208d4275801d0226063452e823710ce209c06c816b0cb218e408280cb27d6216211bc02313ad08d68fd87d284670004275816f10b61cdc92c934b199500c6046847302fe2bc423a805900fa001c9c98093152e08cc1bb816f10b6089c018416fa57605bc642403191b623ac42d80310f3908ce2398af109d611bc23a801d099a00240c6846d083a04bc1ad8635042f066c1364131803a00240988140842b054c1aa418580d22d520bfc475000e058c0c2817e837b144c2e94185869211d49be801d001205740c2417f88ea001c020808d1442)) (q (ReplayFast.packedGroup 6 0x16e010801f08e2170c021847d12ee014e23f895d099a170c2c288e500a6241c2d5907f209609f47a6405392ba12ac26685c30b0a239418d801d022604b412c89f510823c2c0b688a5041e2fe2021c01d0012063409f8ab101060d44018c1c9075e072a010c4cd003e11c42e1858511ca11f44bb847f08ee1f8c4a580211032032474d922b1d15008626685c30b0a007409a812f120e096442090fd1e31007e00e81130062007c010808d0582293c05a804300a62af4076811712421ec44b28935110e0fec2ee805b027204d4420881920e2466a02dc2c1149e1ec449a805b0bba0fec0c5895d095651845084117957a13342c282c1149e0e14004811711e624dc49787bd111e0fdc02d8131083e2b8a098c01d022604e409a884f104612cc06f8bb32335045e55e84cd0b0a0b04527801d022e15941dd81350f0e2b846aa41178962177446d879d11ba21e41fb818b00b65184099405380a603b605a801f011a0b0452780210062120423d897707662f1c34d89210f6225944b0894b118a25741ff818b0bba3e8424b84ab26c1014e021801f011a007455c81350775010e05a801f011a0b04527802100621334003818d00a6010ca72807719fa090423d84810aae072c4bb85c109a21a6c4b18961118a128c3804053816a007c04682c1149e008401884cd0012001c240833b08f625dc1d98373178e1a6c4ae855712421ec44b2890712962f0c1ff875e808700842668031016a161400f808d0582293c1c28009000e0dc407681310842106c5158117093a052c02987a10f3a0fdc1af856506362fd4021414b945623cc4978a2906be415c13e8f2680a713342c283850012108420d8a2b00a6235c47b831b0295014e0c583fb093a177425886030ef613342c283850012108420d8a2b062a052c46d86a905a6014a0a5c3fb03161274266858506be12044bb8043a0ae177425886030ef6010c2e5843f1e4d045e0108031016a007c46e8117126d04c600f8021026211ec4ac4131816a007c098813388f62382098c0ed006202d400f81178aca1a6a029c0010aca3594831907f00a61d9a076c021099a00c405a8585003e02341608a4f11ca25944838a1101d31ec449083ff126a001c1b8801d0226063424e835f01d2221c120918f040a14ac18488c510321a5c4b140e98bba062c02d822f05ce35cc6a48d750b8e09e205ac01f004200c426680a581da0a5a046c0210062007c031c4cd0012001c0c68481067611ec275857f06e60a5c4bb869b10d22584490894b178e13642ab88c51ff22c9c7624021803e00c4010834906960cbc19a832919fa120423d8009003a050426683b30b0606f42ab85c109f500862668481016a039a00fc031031a008400f808d048e072c074806306520292031c0e90062007c010818d011a091c0e5838500c60fb45a9945a80c700040748127099a00c42c282c7003e00840c6808d048e072c0e48063000e4df40b18259023625dc7a68ef91a320124278871881d3007c010818d011a091c0e581c900620074004800701d204c414b811706aa04cc0b1814102760ecc2dd8832823704c414b8259000e063423c859b06e609cc08d4133848e060caaa821903f104c6266949e822f03a4046801f0042063412381cb039200c41c2801d052e045c52284e5066e05dc29683ec822f0a5c1a480e9011a007c010818d048e072c0318031070a001c26f84790b360dcc1378117012a538c12c811b942e1cfca5b894b11c215944ac4117803a0cdc28e817707d903a6046801f0042063412381cb00c600c41c2801d0012001cb0f857b028204ec1d98371014a0d24197855b04b206f42e984e507d211e42cd956d04de1cfc5458a171296238451494b6814b1334148814f01cd023600f8021000e00f42868af10b2e007c0108007007a468c1a6835105b651e412482230a1a13445dd80e90062175c0468a5701590236003803d001202340b782a70b7e001c01e816f15d20b9452d892f124224942838772811b2ba444988db0fa6235c479879d11d20ffc154831105ca141c8c0401f804200c4266800706960b1415a80830576160c2eb8977011a19e4052803d147e1344056801f02de328c66a82d311ad007e153811711b61f4c00f879c822f2ba408b87e30f061fa43ea82290235045e2668583022e007c1148921125223dc08dc2e52379045e3d88a5f01ba3c62056c007007a22d445d87cf0f32007c0b740a5804200c416282b50696020c26685830bae25dc15d8353031a02940e380bb012609647278f191e9a3be413180ac814b023401882c50042120c21082b5069613342c185d712ee0d4c1c28007031a14cc1f4818304b219ec7278f271e7e3ccc7858f1925323be2046c031058a008415a834b070a063427281cd147e45c40468083069e007400480070235018e0048031099a107c249801c804300c400e84cd0012001c02080a500420a5ca3c812700c6045c54b8093017a026409d84eb0afe01a4035813109fd045e0318031013213ac0188009099a018c20d8021024e0a5c052800700820634b17857f0ba204c421b843905221b3c0ad827313d2332c056c2d3116d018e010812728f20a5c0528007008200c41c283d5003a13340048063015a05040bb8291058a13ac2bf813109061b3c2108cb518a217ac65e40ad80620294010829728f2) (q (ReplayFast.packedGroup 6 0x216455a8ad0808702ac04a8021003e0f5400e8a4716da057c02140ab800200840038075012a00fc36784e5003e11d42318369152e332c529934a812b007c0048095015611d423181688157025400f800901564f6ca4180fa815700841c280952c3e01d400f801d099a002400385832c5e0a3c1f480ab00824b3c5b680b706a2090c16d8131076601ac09f4131803a001c1dd812f00f502ae27284cd0012001c086833b08f60d0c1b9855714322a1442c4095803e133404a84630afd0256000802100ea1b3c272801f003a0024003813101264e9404a94c30156010452380f308824e4c13b8133265629ac1c98ccb1f5a3322099c1cf198a425451890ac81571b3c27284cd0012043419d847b068628642ab8867265602aa098c021003e04c423a810d070a2cb48d04131803e008403a811709ca002451092cf165a0d3428e829307da118407b411786a6043c96740758042139400f801d0012001c0c681cd021a1dac01e8a2122e20ad407980f702e6118c1f694830a39010e2728007007a0da428686cf152e32346658c230eb213c4169861880730d341a882da804311c400f80d7003a044c2668009000e11fc23b939d148e2db40ba805300420ad486f80390aba15fc5748ac900861fa44a98117076604e4097807513c604cc40f918f05de2332021c01d003e11c423f8a470042035c23b8b6d00124e7415a803902ea437c2ae84cd0afe2b240298007031a052c02183b3027201d409883af0396090452b81330f0e155c4608635134904c623b847f0a1a468c5dd813109a2295c3f086351361052e2f1847708fe00740c6812d025e0eeca1e8133129e240c45187e1110a08ac18882e72376482c2688ab6826711dc23f84cd031a04c400d83af03960d4452b85570b822d240e28236826311dc23f84cd0a1a468c268835114ae155c2e08b49038a070208bc5e312c2254c4b889690f7210042544021803e00249ce8477031a008404bc2b3042d023617c82da804311c4004801f273a007423f8a4716da05d402984cd0042020c16d89c505f60bfc2bf8ac909f9014e266961f235615fc149402188ee13342ab801f003a11c423f8b6d02ea00249ce8277148e0084564857f284e0d3c2e080318062014c02dcb49179614fc4a94053899a15fc2ab805b0066014c50588a480b713342bf8557120e28243ea844f1d9d014e0e98053202608347054053831a0b4c80292251da100ce83d82d321b100c646288b71182224450088d311a22d24188849f0065008623b84cd0aae11fc00e801f08e2291c5ef80d70bc6139c0108031150a2244460818d15a24ba40da8a86806311dc004800708fe00740c691a707560dd409f84bd287a0712010c85d10ce21b43e3885510b208ac0c482a906220b940659414803f133400f847100420a5c093855d08fa15fcb17847f08ee587c19785130522178c14e82b5056600c442e886f10ce21b43e3885510b208ac0c4831105ca46e47d0403180420a5c266801f08e2049c23e857f065e0a441a784770566155c2e0847f2c5e144cb0f80310c6a05740e2807109f500c60188021052e133400f8471024e11f42bf832f05220d3c23b82b30aae1704004800708fe58bc28982b509ce587c2ae801d031a12f400d803b0af604ec24d80db02ba074c0348b33046d00c60108297099a007c238812708fa15fc1978291069e11dc15985570b82001c23f962f0a260ad4273829d17be0074089818d006228741d5803b0e7e15ec481883f11821f84390830f0626252a018c4cd0aae219c3e388591692032c7264021803e11c4266802108fa160a010c01f08e200740048007006206b4010847f08fa25dc2eb81bd0ba6520c19484e704b204ec0a08a1d07660fa401d956d09fd008600f847d0062008400f8471031a014c5ef805b016a53741d28a39145e05ba02dc18d1e163be404681b5075e3cfa029c053006206b4010801f07120f54003847f17be0ebc1d2803b1456025c02d91791e65025e0108a2b0062007c238818d137e465c04981b529c628ca029c03111d60abc2f08021003e11c400e811300a61f4c0c4847717be238404689bf290623cc04b88d7062a045c47383b3025e278c40280c905d2193454d41178b5610148644097803a133409c812d15422b32046c18d1e163be40d98c5680a711fc00f4031803e11c4029885b08fa02344bb811711e60084475818d08fe2f7c01887d3137e062452e818300fa024c04b879d112608a418f813100360ebc1d28a2b232e28dc12e88b504a20aec346834121c223a489b936c826308a42868bd309a223a4283840126f1023601885d680a7008400f8471011a520c0298131022f016c08b413197be11fc0c680dd0f8e02d4a6e83a5039902d656e8a2a811b008400f8471011a02d4b0f8053022e11fc12c41179e163d3427880ed800245f205ac001146a11f445685631e163e2c7a6408d8042007c238847d08fe26fc02d89770ac6175c018886e80b73c2c499820f07d23d12018c18d06960d340184021803e11c4266818d11ca00844b2961f08fa229423f858301ce1f8c0de948306960d348ed805b006221a202dc1ad034a257c2738f048043007c23885c30042014e23e89768043007c238805b10d2008426685c30b0a014c4ae801d0012063409f8aa11562231417d82ff110e258c0c885a3200d) (ReplayFast.packedGroup 6 0x66c00f8007031a09b41dc93d1057613e427984e70a360ec414c801b127a08dc7a290c3213a42d4a8d90cc81d31704a38830b14fd00d64bb84cd0b020634049847f0b82018c575869b06a20d3c1858309039600d4551890711ca252c4b28b2301d1052e0988009099a106c02a8021003e03dc1a187f70aae0c2c2e0413180aa0024237813108f603da098c055004211bc4bb8551099a160404b8bb5031a052c7a68f1905a622dc09894b682970154010846f12ee007c1c38551099a160404b8bb5031a04c423b8115022e4ed40a590151f7e0994823414b831a055c13e907b04d23f3a09fc01f070e28ac80a904b05a6241a098c01f070e10840048477087211ec07b8115022e4ed40988f1920d641fc51b8e628263007c1c3818d098e09341319545120d045e799902d04fa418a08ac01f070e063445a82df1d6a418c1318fe880ab02b404b8bb50042007c00e84cd000e09dc08a834f056a0adc15981050b821084237857f052e035c0b98569087a11dc21c8041022e2a5c02a4115899a0a4c14880f10afd0416266834f0566155c2e040ad812e2ed4010801d099a002409d830b0b8202b42378557020a0acc5a14105801200745da813b0616170426680ad003e040e92a87a8819724442b08916815b14ec00f801d0226133400480070afe0bac07d8977012609647a68f191e160b4c48887d5120e235ca7a88ff27e212bc13d820302d9026645988ad0ac2224a04bc01f263a025c04c801d015a11bc5b68349069a0d2c010801f099a00240ae813b07de0c8c194809f18c609644bb80b900fe371a056c3490b820d2c01084cd031a2d7a04cc3490b820d2c01084cd031a02b400f8099003a05dc04b834d000e202c01e409986920cd400e832d004205d40bb80970b820d341a580bb031a07242668581013202b623b8b5e81332a5c1194097869217040108093899a11ec4ec402188fa1204010403796ce36aa010c0210b3600da029c01f070605bc16f8c4c806f02640c6826b001200842a68053012e05741628a2108e6143401b94870126061414b80ad152e05bc47080cb0fa502662ca8020812f00842ca818d04d600842a6863501270024162801f099a0634239859b290e106c510850d097a0a5c43487c714f2216a029c0210a9a063413582c5003a002418582ff027611f423984810b2a166c31a9487284e288428684bd02e21f1a010c18d04d60b1400f84cd0012001c2e0834906a20c2c17f830908fa11cc240847908360dcc31a83b9263a13cc58a8021022a165c2ea821b127a2a3456c8ec88043007c1c18a210a1a02f4081401f803a002400f8021058a024c029809708e602641c28a4716da03dc2e083ed167e509c2ba945b006e147204cc021003e00242398595290d025e04b809300a60084162801f003a0024003818d013211cc23c8385148e2db407b837302ea509c18081ff0b2e18d491a8a210a1a040e54b835a8133025c049805300420b1400f801d022600240c6847308f20e145b680f70132509c2cb85951442143448e827311761f3c43b88d11002230442c8635055a008c17a849f2419025e04b84730041025e049805300420b1400f801d099a0024003818d070a2db407b812d025e509c2ba841f0aba165c23c859506e6025c510891d04de170428688c5117622dc46888c9118221644699263059a10142454097800e024c010801d003e014c5b6812f08f20b1400480f7284e16542cb84cd083e04b4523838506a2054c1838303167e02e401e891d1519024e23e802080a7120401040438a3a13a44308a6b039d00fe19182da8043008401f8475070a010a01fc0530042007c06b801d0226133400480070126006c020803f069e0ad415d80f301ee05cc2378b1b0aae01441e884990b8204bc081403f803e024c3b580070042010401f8053049600740c681cb012e05cc30240af9692016c46040ab93b636b41068e88812f014c00f80070042024c020818d148a06b43b583d5003a13340048b6d01e611049c9846f08c6117413b90df138a0d2409d8cfd0aae05740348a8b151a17dc502409380a600fc010801f003a00240c692310126530c52380f308de117404a809700e9025615a8af080a7008400f801d0012001c029847508c200f404a8af1056a03cc0b9850907d90256000801f00a6118c22e803f037a00840038475007a118423793930882035c1ea818d09d62a5c9d88075033602540dd80af015631dc99a8c82815f323465a8a53020a45b2055c001031a49644e581b5125224bc64a8c930ac24d2a04aca9709d6001c01e818d10c221bc3e3878f10aa21c43a9930f1bee0ffc114831f0c76482c30080af00a207ec52c885280eb13ac2668afa80a700fc010801f01ae00742668009000e0e14021803d148e2db407b848307da05d413b80530842144c2bf8a65284e2a5c04182b327a2496c02ac4eb099a15fc1c28055191a332c64e8cb5199232f416991d680ab063431e8e4700aa305c1068c7080ab13ac1c2818d00aa272c0da927911ed0156434886f0f8e216443886b304ca157c4d740438042007c1ea84cd0012001c0c6810d067611ec1a18bc106e6155c2758a1910de219c42c8ad125d228142a089e9164e2ad402a8ea6807f00842668009000e063427280750d9e025401f80ab070a010c19d847b06860dcc2ab8a1910ce)))) (q (q (ReplayFast.packedGroup 6 0xec010801d099a01a4242812f00ea155402d858318c6116c22080af0c6a3b4452a8e9923963aea02dc075007601a400e812f27560084a4180ad08de18d402d40ad899a155400f838712ee29fc23b8af500e2045406e890712c2258c462853f006501d601d8069003a04bc9d58021003e13340c68273162214ec21e8439084211bc9f68c63290625dc09f8075015a289c9de8f26815b04fc05a827d120e258c4b285a520fd01d63e988eb11de23cc46b880514ba1d52034c01f077901660c6830700d218aa01dc01f077a008400f801d099a001c0c68485007611bca4e84710aa60e0c13980af015a036c31a813500b2118c22e83b9287a039c19590df008201d2073c18d04e6071202cc18d099a008401d846f0aa609cc2428007293a11c405780ad01b618d400f829728f201643568095013e00f41dc806b0171036e13b801f070611040c68eb31d123b4473b8e991d4e19dc27882d323963b0c2dc8ebb09d636b422e86ad013d02b6000803b08de00840c684cd0aa609cc057800901e602b47448e4d023a3a62056c021007611bc05684cd0aa60634139801f003a18d409a83b9287a07143ad851509f902b600484cd003e040c00e409985a6404a036c44f0fa9016e2668581031a154c139805b02ae23ac47788d711e622d429f85a51da1016e26685531d1239f474682d3153100ee0008021003a13340c68b6d007601b404c82590b0602b44bb805b1c9e346478c8ef9058e012413194ea815b13342c1801d00124f6409d80e70692057204cc01d099a002404c406d804200ec00e8b6d003e0e1c2668009000e06340368127052e51e409d857f2812054c197847704e62bd41aa82b509d6010404b8a1d097a036c53980ff023248bc9da8cb52a96496204bc18d04e6007c1c3885926062812036c021007600745b6801f070e1334004818d04b2160c036813b01064f644bb8f331c9e3c6477c847704c64fac9da406d899a160c12c8021007600745b6801f070e063409a815300b611dc073834b04da155404b806d043d025e00f818d05be4ed43908a0d061e131a038c01f070e063453d405b899a160c12c801d16da007c1c3802112ee3ccc7a68f1908ee0b4c1b588f706f2241a01dc01d16da007c2668009031a154c20d82730076016c12c8583012e01c44bb8f3b296e3d249a686fd118101c60c68273003e13041dc934d013e01ac50b807f29a61c8202dc18d099a154c1398009003e0074093829728f204ec2bf8153065e0d541dc807100d6026c8d5807f151a016ca698de8807700745b684cd001200ec04cc127052e04ec2bf815d065e047a01dc01d16da133412c8583012e057409a8349060e00ea04bc4cd0b060634139801d001204ec53f93d912ed00ee01d85d712ed01f60c68bfb1836305c6148c19184607dc02481b509e20b4c2f74055803e02dc985809e807706347a68f191df2346416981f710f500d60c68c0d18f632ac0fb91d88043008404b80350bae00245da801d00aa04ec06585d90a06157400f84cd000e0634056855118c611bc23b803b030651e4148807d069e0a7415a85c128f6010429d8099097a0ee45ce84f909e602f458387a50d9e2a5c587403b812e00d4056847727da11bc26685d718c615440108009176a007402a813b019600ec1ae85d9003e063452181730772483c98e84f3144202dc04a8a9706d21b3c1ad8cb514d231ea056c021012e00d42eb8009176a007402a813b0bb2007c26680e908c6290c0b983b901de155c2e08b3f015903be0c6821681d300040108097006a175c0048bb5003a015409d80cb0bb2007c2668007031a060c56d80ef069e04142e080e7287e155c238825701d20ee45ce93f709e602f43678a97181a568c63d40ef8bb2175c266835505220c1407384710261032e266847506de160a04cc01f10ca21bc43088690b1a03bc36d87568077008404b80350bae176404c801d099a00ec1a8834f060a032c0b9829101ce11c423a813180b250fc2d040cb80760d4400f83b9012e00d42ec8219015b13cc28f403b812e00d42ec9499003e0ee401085d70132133400385c127a213cc28f803b03060864abb91ab08c6295c11d85310b06155c3298477144202b201dc01f012e00d42ec851f0b8200842eb8099003a1334003817315b602441aa803b0aae318c23b847b0d5a483c01e80ad952e1b3c655403b800e063415d82bd0566139c01d83b1037615e204ccbb5003a002409d80558616007c98e815c806b025c5da8021003e007426680ad00aa1604098803508820d6423884750706052c06b81730ad2148404c80cb20ae386c84490a3213a0b4c5de40cb899a008402a8581003e00d40568475003a025c0988471029605cc2b4852106b22ed406b8099019638dc09e90d68197133401080550b0200d422080ad02620d6400f84710706007404b8475029605cc2b48521176a035c04c80cb127a13cc10783e28197412c8168dfd135a410a04cc01f0a42026450a8817029e032c13f82d32cda41120a7c01f11be1f4c47588f311c2236c57683f114ba178425a85db06be201446e830b09f213cc2e0887911d214ec1128a3c8297007c2668581003a4954a8040e9831a066c3e1403582960154010897702620024266841b003e0e1c2c080ad012e2ed40c18035090603a429d814f0aad056e09783bc829f) (ReplayFast.packedGroup 6 0x2f743938f950afe293c2aa851509d20cec23d810d006b286404b4031890200be010818d005e0b1401a803b09be00e40e481cb09c600c49be8abf09f900c60178473007a007c017803b09be00d45a9851f058a063401c81cb006200741948327064624f45b682590b363d0a01ec035005e0b1401d84df00424f0427e403b806a00c401782c50042007c00e8007007a0e0c020847308f200ec1b9804300a62db404f8127007e16542cb88450739014e02180070082007419289f5011a04d402d4043800e010400e812d02722a8402d403f801200bc2398035058a271407b84790076001c01e8041003e0e0cadb825900a62a5c0548235017628ac11e915914ae29e201ec47d005d00d600f83bd006200bc1628021003e00740c68473006a04bc23e8479007600f43fb94270b2a165c1398a210a1a016a01ec01d006a04bc003802f08f211f423980310042016402194e301220a64512803d152e00fa021c021005e00c42398035003a04bc02c800708f211f4162801f031a010c51080410b36165c26f8273290618d449e8ec880870084017803108e600d400e812f00b20b1402184df1619010e003847908fa0dcc00f8387058a063402d827314ae0c042ca859b0a66520c14b893d008620b409981cf16fa30ac264885c80b713340c685590c6a00fc04b8e89036639da02cc00708f211f41b9801f070e063402c85210a3e520c26f85950b2e01041398097152a17b202cc00708f211f41b982c5003e063419894e301220a4456d803d03922a5c01f82730b2a166c0b7835b0fa623840648804807f13342ac8635187900d602c802f08e600745b682c5006a0a4412c8031003e11f423c803b007e175c290851b0236137c11f8a21143a4c7405e829e80b300bc239801d16da0b1401a829104b2002409d801f1446027c2ec847d08f200ec08d83b914421434084806b016d00d600e80090276007c0108349006a026c02c824502b900d61a6801d005e11cc5b68031003e001c01a832f0666096423e8479007600fc2e9851f09be4b3c020807f034d00fe003847d08f20dcc2ca85c91e960b4c78b4035869a0074017847316da007c1c380350656087428d802f09be1334003858504b211f49678041152e014a01ac34d0012007409d8021003e00d403f956d048a02e201ac01f0a420d34018802f006a382c70489bb127900d600f8521069a1214017801d092611f42398b6d02360e64299893c806300bc23c80350a7600bc010801d0226063401d827300d223443e788c1093e016c75f8e831d2616dc16988b700da00fc400814d0c921bc403a8031054609f430f4075803e22fc1628473024e271446280d70aba12bc229403f831a09cc00e812d05fa00fc50b405b831a14ec13988c1003e109c02d93a11d1d016e0c6853b04e623042138075000e016c755407580025284000818d1cf6446c7354069805e00ec0c68007006a0084034807500b639b203ac00704ca016c74740698a760634ac7801f084e255c0348ab309e251fc8f74069831a39ec2788069090a451201ac53b005e007c0c6827308f200ec01a88c104ce09a47e3806d277a3f0a036c00700b711f41b94035805e14ec23c803b031a09cc216842b0eba00bc01a803b899a0024239841a806b007c003847d08e60e0c1b993b5210100c645a88ef0a862382017c021003e1334003818d0076016c13b832d005e049c14b82910aba0d3c15a82b30aaa00c401a80af08de11dc9f684eb0082025c57a84bd143a03fc53988cd1176136403a4035899a15542ae801f000e01b401a846f08ee4fb42758041012e2bd450e80ff14e64ed465b406d831a3a647448ed11cee0b4c48887d510ba06cc39d4035803a1334004863500da04bc0ae841d00fa00d42388b0080fb001caac4035806a01f404a912b05a6334a04ac01f070e3c5c83090691942111c07f87e2806b06347e682d3200900c614b84cd278652042bf402f80b600ec010801f003a13340b98031051a00bc2a980ef015e00d40ad863480fb026482440359d323a240008ed11dc636b2017c03b00b60cb400e84cd01e200c42bf85d9051a157400f817301ae00845a7818d084211dc055827314ae16b454e83010a7610f428f83b9077e00d400d802f1442134404a858b0fc61f743ec87ed00fa1efa04acb4f003e250440f8961125225d403ec4af094e25ca01acf9504ae001c04a8b132462543454b807d006a18f4723820d14ea49e443d40ab80b600c4146855d003a00ec00f80f1070e05cc1968021099a001c0c6855515ea02ac59f957729ae51bc01e8a970d9e27a403a40ab803e016c01d80f1070e0084266855515ea0cb400e80310afe17640b980d7000e063428f80ab0082025c91882ad0b3e041c4f4863b117e22443cc86010bf902ae00f805b007603c41c38021099a155457a8031051a157400e817301ae0cb40898007031a025432882490682006c01e84d1017201440a98075140a0aa44098107018e192c0a44075803e4ed445f88cd11760ac41f891ea8063007401d805b01e205cc13b8021003e1334003948314ca509c2b4835301060acc2908555006211dc2758041012e14cc49e81ce80b700ec010801f003a002402d80d702e603dc220846f08c611841ac94830ad2056c0c684cd0aa609cc057863515563acc73b8e991d4e3b3c58b80aa80b7)) (q (ReplayFast.packedGroup 6 0xc5e75681011d4105460a88b21085241a20ebc31303ad0c5602481c6862706cc00081e303ba4ae20edc3112702026c08e81db2af50c462ef8b9483ff110493641d783ae015a052c0030149075e0ff81d712f90c3e13289aa806b49ec98f844507121b8c99d874307aa00d2185c04d0443088493e40a5823a074c35b80a4860f0e34001869f0d6e110497c94ca8603370c704954b1c5d0bfe6cc8dc11b8e2f846e242fda1e657ca052c1ad01490bee13b923a85f3088458f42f582c63fca179c4ef010d0bc60248d0681a30f340684185a7be3112037c0e900de0612177c38d059906c6277820f009a04cc17181050112039c098803d03ea0c6439681b10c2a510c353935685db3ddca4c8f7c85d7521416442e98216571a173c0bf02e10b960fb812685c70134106956501b90b7e277905285b7012466d42cd8852548a164c6eb0d860a9a162c2671cf10b0e6f094991bcd0b06023804b19b90af69cb82bba28e1b0422294ba856f0e343a842b587aa4fd2159d3c71f9e0ac60178fcc855f0e34a7c938f06f50ab6277812c85574eb435842a9822e2e8a153c3cd286e4e8424283d513290a8ea1b93a1090a0f548ae429f84fe060a146c20f05190a762088408853352145d442939c1a57cc71b4291821a08e2146c4ef0311079e21481e684f728141294279841e13bc076411f83ee047a137c3cd23e909b6082814e84d7013c16881d484c3539c084425d8032002a0e6c4ef041e073212cc04f00ad092e0d98221265d09261319676848f09fc0e74245845654ba121c281015509069ac8108847f11044c3423d87aa0e2401a423b85a605fa11bc09b0d2508d629b806284670efc170409d835a0272117c27700b108ae87b80b88453098c1698227813655ea112c4291ca5088e13182508443026c33a421f80061ada10dc20f02fd075610781a6800300040ea4007800e104a10bc0011c85085600090f8840b000438840878002021a101c0010c4507fe000936683f70004a8341f980022e2a044c0010111074e0009108839f0004a4741cd80024a220e5c0010cdd071e0008ba4838b00045ac41c1800e16f20dfc0010e6106f6000899e837700048d641a78002454a0cdc0012c79063600090f0831700044f8418980022dea092c0010249061600391c88307000493b417f800243d20bbc0011f3d05d600094a682e3001c8b0416f80020f820b6c0012a9905ae000957e82d300049c54163800217ca0aec0012be9056e0008f2a82af000491f4153800247a20a7c00129f905360008fac82970004b0341498002582209fc0012c5904e6000914e826b0004978413380025172098c0012bf504be0008ee2825b0004ab5412780021b92091c00126fd047e00092d0823b0004882411b8002568a08cc0012951045e0009434822b0004a1c4109800250ba083c00724b9041600093b68207000411040f18002497a077c007238103a600391e481cf00042f440e18002179206ec001221d036e00091628197000438d40c98002449a063c00123d902f600090ee8177000426540b980021c4a001c001000502de0008616816b000409140af80024472056c0072265002e003800a8157000488c40a9800244d2021c743008502960f8809d86ca4ccc1704095800e025204dc0010be902660009120812f04047bc4043a612010a04acc5f23ce348203ec3bf00f9024e23380c1236502460da8068810706b4041408d836601a2041c38906c901fe1a286e080fb07c417040758b6a16ba038c0012acd01b6000811c80d7000413f8c6880d300049204063800e133a02dc0010d5e54ca02cc00126b90156210950280a7000435d4043a1ee43841be9421035100fe0008546807b0004876403b80024d2a01cc53923a500d690794010b0e159a019c00723cd00c61ea84dc805f001c90a4021842200045c3401f835219d430586311c2900762cb83af09c9002689881a8800f00bc01a810d0072007c0198387006200bc00e84cd0012001c0c684810b0600ec01e94810bae0cec23d847f012600841a48329178e0dcc538813b077228140ae943d00d60b7c545807f257900f60198039005e12044bb80218066133401c802f0902160c010847b08fe024c5e380af00e20454823827d20f500ee01984cd007200bc24085830062008400480070b5a11ec19d855508fe02bc260806306e625dc5a9813f022a2c6483d4039806600bc2668039014a00bc0868034807300bc15b8035065e04341484035805e11ec017847f00660024266841b003e0e1c017802109020d0c5e084eb0aa600d2019c475005d00c60178475005e11fc0178481006200bc00f801d099a002401985830afe0adc197829102e648f4393813b01c2054c08680548067007c00e8039006605dc04f403380720cac1998032807300bc2eb8033056e509c175403392ee008400e9245007200c401784cd0076241c4b0847b0aa6252c29e803280770074922869b005d00e600f8387128a258c49688ef007a25d2018c031007600e201ec3790ac6045a018c031010600bc00f809f013a0c9c527803d0196520a01ec083003a13342bf89c5248a018a01cc039003e0c945848a228077007c00e803b02720ef201dc01f099a00c401d81270b064f64041802f0136293c031403b806200e4041801f070e00bc010801d099a00249228173247a) (q (ReplayFast.packedGroup 6 0xf62e28598800f0344a4c803d000e018429c809302f50186003803d06ee049423380c100c204c47c18f811ec60bb4106815d020609dc1ea80f708fe0e02098c061293204c40a68fa907263eba0a6d27d175645bc0a78faa82633dc47b983971ed9049611b8ee51dce3b645d58ed680c3124c1a04007a932087401e840306ee044c13a819b000e157423285390126054c0308efd1e2a3c6c10683a7299a0b5c5ad8abb0b7219fc0b3816521c2115c99786f905421a7414440618a72024ca4c83a700c208340e240619e1a3c1c09881b0800f012ca4c8061000e405483b907f041a0532003c23b00c2012ca4c815b041a0494030823b0336001c06083e51ace526483c81692c39056e808815b202d018611d84670336044c13a9499043a00f4201837705a20184136820d2bd22d6c13b82b929062d7425884570dba1dec09786a884db0b44821824b8bce04c62fd8b9a80c30b4402590c50262526403090448477012ca4c803d04763bf478d820d074e0de211dc04b05a208ec78581d51e8908ee16890c5068d066e0258113007a526440b8f39033614e404983a702fd066e089819b0476414c1ca9058847708ec851812f204508ee862902502b6407a0cdceff1e4e4314787417b846e3b9c76c83931dc100f60e0803c82a74f840bd832d0b0900f611b9499007a054c7b88fa91f5e10fc7c04153807a52640a99077202a02dc83f41538096526404d867502a60f24af590d682a70ab4821403d86ee08dc11d81531ec600f4176415382a6066c7b9423ba932012c04d867504764a748088399202d08ee02583a2846f526424980c308b2167492a421389e2026c1a741cf89e208ea003c0d1000d00e6060803883970b4c278809883630b5c2f3414d85ae069a01ec04d007904c6025812d89e2015a003d499000d023613e803a806f08dc12a4007800e0014046812d1c1e00dc6e7804f065d04b60468007029a04c40968f148263001c0028037029a023400381b109da04b40988ed8836304b478d414d811a001c136814c82bb13c40e7414d800a41e41bb803705da13c416b808702ba53046b04131809604c2046c007011a05340d8812d1b8506c60038b71011a053471b8281007638e20a6c08d000e05340d88b71025a3d145d58f468363001c046814d025a3c1a01bc493006e525a0a6c153011a001c0a68b71208505360cd9045011b001c136808d029a04b46da414d96e237ac140803b1bd9023613680070362084c5b8824b04fe072c276814d011a11045b88005025a46cc6dd8c150a6e52bc17f424b825a371a109c12d1b6d072e0968dc8836301b4136800716e237f41408dff09da053402c80ab0882099416a8005070a46cc29b84772586375a0c5c2d501e104b6002803988ce54441a0849306a900dea9f84590831001e2018007006e3f2c808803925fe002a092c4f106f100e670483770016030c1768039038241da01cc04b013619d4143843525fa44dc22081b320de52bc64f4037800e00dc7078ddd1bde00e41d88db8807300e40e08e0c816f0b5c09c403989da072c1ac4037800e100c01b8fd11f6200e4aeb800a8073084c01c80c31cd63d4405b83d51cca0ef42428124807300e47a8849328b204b201cc213007204b60c58fce8073516424283da806f001c201803709da00e40d8800b025a56820d8c18b0016030c1cc81c11f0100e601c8036826308441bc40398016030c1cc8f62806f405c01b83b11e3500de01b80ef1f0500de109804b016e092c09883d5194a4ff483a400786ee001c01b82c320023eec0d88ef5018200e45d58ffe83630ddc72e82c2806f00dc6ed8ded087e0f1201bc393006d056e1b88b4a806f3f04109800b018603047b0815b1df5001e0d8800b01820e1c6fc80371b56370cab78301184a001ca5743878182030c1c3812f1d0e0e947b64387a08a3eac1c38f468793012c16a814a870f012c06d911726d608d486a41b18016030c06081b1070e13b41e480cb0d2a10fca5f8db304c602021e4c4ed1b6e373416a8243038237f21c3c0c1018637fc6ec8f931b9106c6005839301860f241e98465070e0f540d843d9888210620adc04b02b50f4e27782ad1ee6091c7d743c9855a3dca1e3c47d09cd0e567878f39072a415a1e2cdb5076303040054395872a470a0cdc2d3009a066a1d2c26300960b5411343a385a2066a0c5c28703150e762788070873313b40964397a3860b4c1cac3d513110e4e1698020871f099c7de43839cd209947444293819617ec064911705a24bd41498dfc86f30b5c0bf437187aa470a1b7c27f00750dae16980a886d3026c1afc6750d0a2dba1adc133250202221acc287029a023489b8441183652bc703403d850e00f21abd67501750d5623f8238869f1a4c34282d303da094c0f889a2868f00847834345801e002a1a1c60d01c105461ae8150812f042c04b4295879a0a521a0c80f23850ba617495ca867f0f34280433d8a722d4219cc4ef25ed0cde2158984854b0a9444541c5809e071219ac2631cfd0cbe1978e0886670b5c078433184c62aca197c09b03750cae35f90f70c5e27ba194c469274603dc2109540804b03fc01243279ab200cc64b43258c0e0382191cd5b00663262190ccc90066363a18fc04f063b0b4418dc263044d078e0da800103ba078c8b9411f8092047a18cc1b50409) (ReplayFast.packedGroup 6 0x9860438d3e805b00a40168033072a34ea016c02d005205f413084ef00ba0124158844700663e6c67842b180660e02130ceed088e00cc69b80492a9100b6016802900660bcc69d406580ca0902127c04d00923372115c3d7220100b601680290066089602e8065809e0de2016c065005200cc0168d351cd6012421480030dd64c7c7e78e5b056100b6005803300ba01340248cdd19e205cc2148d4505a634cc107916904ee49140798441005a501499d406582fa00a4019824e805305f40328fd918fa3fbc0148ef5271a4fa2014c06500523d6c027811500ad00a60328c7d00520f540be8fd92a5e43dc112402980ca3f2c80082d3022a3eec0978de7247a00a410383851a7d089608a80b880cb01940be82251eae3f1c02780dd21e657cc7db4225845608946d88c5a844b13bc1128441088a09840278f4f1ea23d7c1078f611ca60b6405b805b22d23d647ae827724cd08961c6837d0d3e1afc0279143044a101a115cf53009e539c3428fc32be63eca032c17d00ca08aa127c4ef010e34da115c24f04563f1c7db8ef1087e3fd2115c22b18e6320c638843f188908ae277838d04560bfc71f422b871a08aca8c437185a600f2127ceed1f863f7c21f8fb2845f05cc970924480cb05f4032822e848b1b040844165816609140b2838d06e2376c6f68cdd041e0b4c1c342459906305c1c98c72845f02cc27780711bc6305c6ce8215871a0bfa0b2cc731a6a37741c68049173102ce7e18fdf0726377a032c17d074a00a41ea806515a213bc0b283a309de4cec059844118e627a4117924482cb2b447ea8fb31f863f6c7368fdf2676083c13382d308820594127406587aa13bc0328fc71faa31e47fa8fb7042a0e34169820f1fda45e4896827726723fca032c3d500ca02cc6398c2f18e25954214820f22d24cec09dc277177d02ce277824480cb0f547d98fdf041e00bc1d0402981d205cc04f872700ca02cc014813a874b006407443a398f23fc402d8e7087430e842888fdc85fb05cc17e809e87433f542228fdc873311a44c340a381464d94073435986b202ea1c8c0af1b390cb616a832c854712248a4417d82fa0a8c7dd8fcb022a40041698b7902ae450cac88d3f079e00548a880ad257e1084a9c93ef1fdd0a8e151817d01f23edca25832f1a650a8e0be8391005e03e480382a31fe90e4610784ef02fa00bc07c944b07220b4c8b4817f04fe01246a143919f9e0a8c7e343878092069a1c2c04902fd05f60be83991f950ae616980ae82fb05f47d880931f820f3416982530d1a1a4c87b914701360a9c0278fb726a23d3a0bec20f09de05f49d0829528960f5429183a11a8905f61d18385041e13bc169817d070e018c29c944b05723f5c0d38379809234720bec39107460b4c1e6820f09de4d449d09437052a2ce41ea84850a461ca428783790e5a0ea42cb916f02fa13aa1c2c20f09de4014169843f070a0e940e28f5c874b02fc0d38049015a35021d1c20f09de4e8414a944b07aa148c69a83a18a1e1c940b643999cea2a2408a9001072f59e40654395868e04221c8c295071f14cc4de83510b820cfa1c3c3871cf2366c7294387841e1a4413389ed1ebd0e1671f80af1ded0e0e13e9519088e0caa1c0c0871a110ae615c8f5686f33fcc19780ad1a850dc61eb804d06f50d6666e834780924d621a0d5b31eb50cbe02482ea81f30f3407c42b389e23faa0b4c4f11f81014e02984f11fa105861e68160822b13c4277900080a73f1402981151f9205a47e1838b280647c488682b282d33f247d881691cd500c61c8803082d33f440b4834105ae00bca9d832f1f9905a6065916f28061c1c0b48ddd07d205c4639839109b905a605d8169015a34d21a0c0bb05763f3a197c48928ed0cb624481be85af02ec8a38447251a4fd208acfc7022a0b5c7e441158176032c08a8ddd28ae2cec2498d3502d63d4208ac32d01860452196c6c1065a045608a8f50865b124c92a83d5086e0f641bf4301890a06fa156c485025100c601891cc80a7014c7d88fcb1ea20ab47e842b9809e0de205bc0bd04f243cc0dc94cd18b5014e7d880b71f8a3f247e5820f05723f0c94794ab042a014c2208eeb07ae09dc9228ddc85730ae414d8c7285ff10a4a8142fda6161c9a05bc0b71f8e3f147e48493286e0b5e4c18fc28573545c0f540b79f623f447a880b71f950ab605e90f329990a4e3a880ba851307dc1d0426d80e2380211dc10525ad08de10681ce843b083434741bd83ee07b20d8c2fd0179066e2148e8c82f7098c75f4167932e486a0b2c27724890576133864082b7013c04d4153828a06f20a7d65901b50536098808682931714250413189de13c4a4c909e824b4da4065410385a60b4477340d1a72a1304a0040938706098c1c74061a026351c73e95971f6100e699e8e8e800f576401c8007293208dc0308dd91b9a373c6d9843f1ba90186003949900c237e46e181491c110186030853908ca08dc0a982752932087400380931bde36e470794cd05ae083c33f8abb16b643844ce4093800e018411b80931b6e53a409c4093a65a10fc5cb8db11be101860308007293208dc6ea8061000e08dc6e78061000e08dc6e68a1300a5018600380611c1a37bc95e80072932014c7044061800e52640308df90292370a030c00700c2371c6cd8db680c3001ca4c84ef0525))))) (q (q (q (ReplayFast.packedGroup 6 0x45e2047c00700a6013406380bb0e0e1b041238fc11f7e0a2c7dc808f039e473429b820707aa147c7de8523253d091e026820d048e073c803408f81961a5400380531f823ecc7df828b05a64bd477480c1011d0fbe77880071ddd0fb608a807087d704b486443e3825a42aa1f0c057030b13bc0c243dd89de13c47d543a581760e9406443db889a1b4c97a43d9873a3fd211ec6c30e9a08f21ebc2630bbd0f4e0438d58879f13c474e43cb825a41621e4c59328f50a76001837b0dd60a721e3d4d3032d0b6e02782da878b021c67043bd89e2359a1d6c4f120e90e96360874904790a9e3609147054d0e8e2789093055e330a120c04d04810b2608282c8874313c4667417d875205f211ec445260e08f496e4399871a49549a883d5077e4aca1c3c4f1070d0b8617083ec843f087c9af439593ce065a183c9f7060d06f627881bc858702cc16142ff89260bfa094c645222e04a21c3c1bd03ee19f2114c04d04510c5e278839685f70c5c0858e9e858f0b1c0404129a2860b5424493ff04aa0bec094438585be015a144d499000e0a221c0ce05021638021b8c4410be10d060598e74867f445ca794303800e3ada0d8c4ef03610b1e88b84f101910b0627784f121a908fe22380bb23fe1b0411f42bb85762e3215ad5bd1e490ac60168fc48327064c3958196855b0cfc4de913e852700b40598fe4851302cc7f7425981663f62125c0b3200108fe2108edf097d08ee16984f1037508c60248bcc837b0b4c0de422fa1624f5465d422b805a3f82112c4f1010d0846224837083ff012414441bb809206ea039c0730606544a0a7c44d24864a4c0a741ef8192450c05c90f7054d06f602481bc837707dc09241b189e241e20d3c4f1219d06361e384e8830b13c484f417d887a0db20b9c03b1d7d059602486e68167140c0594149a9624b620a0c449029104260608398816700b405980071f6a3fac2768fc502ca083c21f81c51dde46c40378f5481670504084817301663f1c7358fd11bba3d44025848900061bac9f79429084227347e140b3816605ceaec8141805a3f840848f551fd63f1416a84ed21ba3ed2084c109028105967e28feb1f6a04bc6f04141805a05040b980b31f8e39ac7e1823b1bb902ce0a0802d02e605f405983931bc605946ce417d9fea37b47ef823b1cf505ce7e28feb1fa63784169824a828300b40a0816fa7da27320a0cfc51fd60e4c6f0410982125764089802d1fd63ed40a0820f1fa63f146608eef1fd60b4c8b48277045d059621495ed0375042659c810882833f147da843f236104260168109134e3f147da82d3041e069c02480ad1a7104264d38fea816f11e42bf406788d24e8c0b980668147030c05b4055858247e468e403d87da4e8201bc045014500b6014817d022a00f40618341018605bc016853913ed00b606080c3006e0b6412c82e9005a3d7a01bcefb200e3d84140804f05a200da01ec02902fa00f47ec810b1fdd00f60be8029022a00f412c810b1f8e3fd4174843f1f6d00f60be8fc3007a09ac7d9403d82fa00a47ea81152b8e01740248d37056a4c72016c44d007900a602a811500522f8c6f3402982fa01540148115005a4d4c0278f5b016f124c118402d9fb23ffc02b804f005a3d6c63e806f071a15bc77a40af871a023e05c90f706fa4beca81406f80de0592032c537087252f202ac0b7015e00a402a80651b965802032c493021206341eb804d04220614032898708822ef41bf82c70d7a05048c4808e830b3f440c2822b047e401a0c6c4931bda08c4032410989263bec7758db500ca0b4c158898680cb019411285cd089a0dc46ee40659df217346da4055805202dc0578055021200cc0324109821205be7e88f5105b204e47d8410982de0b640d881090a720a4a084c16f036213bc0f784850526015c01d8109031a013c13b86c10b86316c0ff8584852713bc12c8f5e83df13bc20e842100ae540c027838d18b506c627785c5036212141dd83bd077e0f543818c452a563b520d8c1ef0b663b5408b876482df13bc77d8c831ec20e3402781c505a203741bd869f040e190c1ea8441089a027c803815f055a261a02ac0b7015e13bc0148055006605bc0438d3482df06c4249816f04620a4a0b7c3790a6e49549a883d5077e1c0c71f8ef70e4210b40b7836686f3124c1d641b189263bec7e88d45009206141189006830b4d6434992f50502113416392a3029d01560148493016e02bc27781b1030a31cc775838d0ade01547e74185805202dc057818503820a4e77c843f1f7d061692a935107aa0efc3818184848b0e3414941b189263bec641838d09de06c480380558a72015420e41b1848a51d205bc0b7036200cc127805c844b3f3c1c98dea836302dc0198029044a05962498173166102de057802902fa02dc0b2825d03620b641bc8c731ea237747d8838d165e53321bccdcb09de0e4c1e5817e84bb124c24c421b841e44b20d8c1b11fa105960b280b789de097403780b71fa23d447d882d9009e086a05bc4ef03620b6402e804f1e9e316c729820f22d202dc02d912d04ee3d647ae8f5f0a6e164c4da41b189de3f040d88f60815f00a40be8fc309de3f7c169805d009e3d4c2498e6d015e3f6c17fc43929b10ac62208bbc80df124c0379350805b01240198d3e805300b401480331a7e0124a4281150195) (ReplayFast.packedGroup 6 0x26c33a80030e461b0c0f5805709e2422c018909883d7026c33a8063039e082409781eb0106422a0e7c06307d24bbca008207098215b40e742099c3a368c70c82d304ce089a0a0c48108fe483a004c0ab00120824003820b002e088402495ad1ace35740749499172e34346b081411ac908860558009041252640d88056841704c41e9420985ba05320fed6731ae505360a68d75025e2f6a0f5c12f0616428a0b6cd0f087e35ba004c2dd001105269a9905e82770b7c1e94009801202ac82c8009015613c41e94009815604ec16e818f1aea33dc5db8bb91ad213c4169812f19c605240278d2302da3e9c6b680091a1e0bf41ea83e9179207aa0b6c02f1ae644b4103820f25de35ba0a4c17f044e0494104820b04b6097c0fe413b846a0124055812d00ae026c33a86930276052401790a305d643220a4c02f217502ae055816d04420ef467a8d5b000e3574214814900e233820a4c00702923572110c22129320bbc68283a519fe330416983e7041e33b49cc912d1a050bbea4c800705de362c9578d9285df13c4a64812f05a652640038ce71b0a0f9c107843f1a2644b49cc8d888443360427882d3025e33941108d7b041e10fc0e291691a2234948968277248a118c6bf422199f204bc67282d328ae4f9424283bf02c635f401794311afe35dc89c912882db02ac0b6421f88d208820b6c16d042a52640d88086842b0894832416d809205b40039499042a000c04392d718c90856a4c967d010d05b6024821502da026c87086930382015c278813b2175085602483e30092000c5d1812d1d6d058e0fd842d269d02ae0558215043e301c609812f17f60bbc600816303823042177c49300de515c5ff843f181d087e10a80ab009256442788ca50382026c66a86750d2604ea10ac0ab07da09141cc84f1077a34c40b181e18382365a055c0ab0216087c0f08d8b19f613c410a41e182160d7402483a32b2104ee13f912903c206aa055c0ab0276087e83684f107b104ee055835d027613c46c58049074504ee055813b042b08546618c0b05a604bc0248c21029605fc6278207041e31d465f421580b656446c58d8705a604bc673802f1b12058c693838d04fe44a41ed868d07f6344a09dd59119f502ae055813b09e20bba09dc0ab07ea0854ac88c0682530fa406840ab815604a4278833f0276099c27882cd071a31bc6698163005e335209dce67188234140238163071a3b4c10f802f1da104a6055813b19820854ac88c13180204a45ff413b998256446778d0519da04a6027812901b502ae05584f107e610a416692a9071a0b0c60940ab848a0ff42148cc12b22304c5ff82d3025e02ac5fd813b23fd0ff6ac88bfc87f743dc8708bc52a5d0cfe278833f05df0f3c1778ca4867f13c419f82ef182631bc1688049044d0cfe7338d05067e1d1a1fcc04f044d0fd6ac88cf487e713c46828c4107db012415743d9ab2235721d2ccd7025e34121cec49328ad0e460d6827886d314e49924365800e0704799400984fa00221acc02f21450ca606d80dd05a6486216cc0492ad10a2e145904c859f00cc65a42cba932423a164c04d00923362162c04d0092338a161c04929090a2e7089089218a3e12127c04906d108160d9820484970d6c701424786b6381211bd05f299a3dda116c01b1c91088629a8b82812f001c04b406f817e01ba080c0070201071e0608328830f011c0e340758cea4b1a02ac055030e01d411a8de2830f01546f68de909e23774169839080eb01540c38ddf021601d46f08ded09e208841278033048a305a110c05509e201d49a98de0830f01546f684f100ea3784a25835880eb01541bb82c280ab015403a8fb5016652647dd407580ea01547e2949907d904f6a4c8187052a4a441c7407580aa01d4a4c812f049501d60978fea80ab015403a813d1f6e3f1c7fa802f17563fca09ec13d073a3f0209ec07506ee04f41108053005a018c7e88fcf09e214b411e916f0bf6123c94381ad03e24c4ca3d4221809a088411b9006827b00bc03ac05500ea08b4123828b1f6604f47e0428b80ea091c016804d025e3f7c802800304421adc80393c71ff6020c031424780ea0154164822d9f6e04bc7fa4083a6b219d404183d528024e542b68207039f4baca3d408381ce14b41bd83891c96483c103856d28b501d602a80830aba01d47e38fb11f862f5c5ea8fcd1fa2083402684f10176032c076817f0266451c8b782cb059e08b4aca82850542514a047c1ed00a5020e1bb8053005a01d402a808f1f7e3f74803820d09e2020a047c02d07b208f48b783a5011e073c0b48445005a3b2c1c48365035a123a0e7c4f12009023e2788fde810702ec07680830ea101d61bb805303da00b202ac055000e3fac7da807503823fa203ac007011d01561238075289603e41e681c126a201549ac8693039e08847de8e692af23d3a0e7c1cf1ebd091e0168075000e014c031853703db14b414a41cfa00e400c162808080eb001c14981c1000e01d47f48feb000e3ed4047cbab1f8901d6047823500ea13c47e090071fa2401413f927d0ce6445c9398e7a80eb14b402680bd017243cc03a820d048e45d47258fd113260b6203ac0bd22fe43cc2968fc11f620b4c0e781ed040e07c4a2d84fd0b8601d2047c00700a6023c2788fc11fbe401c7fd820d04fe43141c58f611326)) (q (ReplayFast.packedGroup 6 0xa413680710052512c1e240298052048c01c8b39209a052402795cf009235640eb808f192d05260a48f39037635645ce81d520a505260898149090a515c1c24039805200e459c904e82931b9cae741238052002459c8fc2805300a4091904d03ae021c1934123824605c464c81b3062a09e46ad8b3b20bd048e0b880ad010e075c6034029807200247e38fc31f8a00a40b88b3b28ae03ac69a848502ca3baa047c001017206b487b8edf250501d621e93a10b4e0db201cc403038200e4061808f20ae4134aea8f75009e01d2047c0c3044a56b40478005044a0304061945707d2103c091408f80ba052201cc235007101d6143935900ea053a01cc009011e3f0c82a80cb0cd6065419381b300710656004959b1f85023e0b8808f044a0652047c009011e0ac20cac0cb0cd606540fb92a5072906560048c070f220652102c2051ab108860148fd283070064004c981001105361f4911081572d9475c406b89260cf2004c06b030602aca4c80090362001c007949906b6070caec814c830702aca4c8009243a003c11090528157060ca1880aa8387070c8334221849e356210ac04902cd07f60448e2682db011c1a1914a824705b424640ab824602ac0038981001201ac007921d1d26070c747412381562604004806b001e048c0fe810b068907f600381512932419c27791ef2622091a091c98100d602ac004921d001e526416f835b024505361278ce08247001c827905503fa3802055c98103062604004800f00d602ac7488cf50246093c74b412393020024091806b1d1e3a64201800f0a06070410a8e9b0eda573400540ab8156260403580090362003c1104123801e4f42055c981001201ac14d82311302002403580ab001e048c830906509e2058cac4824a8247048c27883bd075a053483e42319302356402483ca80b7099c02d4225886e4542110c05701de56b2091c0cb0586260c6af405b885a031c091803f2a06016c312838b054a034a10ec0c107c9085674a80ab1d2d07f6a8e865e81d707ac07541fb809a3e720f0d2471875071e278816303f63cdc8aa95030c4a1c24221848707ee48cc2a2945e80ff10ac03f9580836f013c19240b788de02da0c1c06b0012003c0c18d5d077a356c005810b1ab206dcad682e7047e34320c1c06b0092060c10a81b7a6a613c4175906c83070024035818300d60024a4286eb036e4d4c27881b1079e4164166842907164c7c1d6803120fd06de5e6906c8307003c82681c320b505b61d58372826306140858c6480d70b74004806b030604c4a4c800f06b605b40748f39036e35bc6718d231b3607f20dbc0e9026252640038049036e486c32381e11b36071c9cc83e71c3a368c1518e1283c3001c84f82cb05463a920e3d09121460a8c75441b786ee2e446e8820f07ce1d849cc956082db52640b6806d025a3ca20c1c00900d6003c080800a826f0b441fc40e182163b72035c009001e01ac07081371aea13c4077813f1a4504de070806b0012003c0db8137038e036c04d8183222e19d4965912903c1071e02780ef1a61060e682806d01b6060c14f8d1b0c4e09dc0e38d96826f002400784f1026e059c027898301de34a209bc009001e0b4c19c8167009e04dc0778d2a836f003c6c080ef167a04b2070c06b00120384024800f036e036c04d91170cea4b940e090a2836f0124007816681c30024007804900da100c07082c3049e059c06d80dd01361c8c88b860f0cea4b9410e8221071655a48ef837b07820f0c25784530dea1b6c39983df011206b40db8cdf0a4e07c426d94450bc2513a110c1c121a10876004800f0092059c127836921ae04dea1880aa81c30024007806d044a0ec479a406b8012003c03580e11aea13c41698339043a1a3c6b78ce3040e059c027800b28ae0fa46918137013d03860358009001e038411884f10442070c4c18d828463070c6c5422180123b3412b831681c3002400781c31aed01ae03580490012003c110948501c2026c0b386eb0e82189433a869321263aac97290a3005e4284133842b2ba64aac2a49579044e035422182f7092100c601880aa84430124096908a80d70024007824f0012003c03581c38216002a0b3c4f1065104f61139213024901ae004806b02ce02ac09e4167809204b48558ebf2182431c0a6c2c30d6e4efa09ecc652b224292035c06b009200bc1f540ab801e070c76693cf04e20afca3d406b8092003c035403183860f22004c009015600c464b8017027a526464f84ef06b6576460d413d801200c46038c9904623292018c00901560b74018413b805e334a01bc4f1069d00c66048cb100920b4c018809b0d2644a40e08cae806330240248cb105a6052c6258c3509e232a40188ca7006e03a4630848902cd00de6588c0900920b4c0a58c4b09e20014a4c8cad041e1d8413b827f195e4e74235403180920b4c0a58c4b025e30742789485013605fc19686c30d26081c6309265249d002600480310276269c01b804d0092338201bd499002e026c33a835f1ac2382410680371c6a0f54953906e827700c4a4c8009015604ea004c031001202ac09e814c82db01240b68d748417013416d4209809e01246914031806202ac104804905ba3562104c0ab00620b741e541eb87d20bf2018c2dd001202ac01880491aea33dc6b884f1057100c600480ab07c2) (q (ReplayFast.packedGroup 6 0x1dc052d00100aa03b45ce93e501aa35141df82d91ff501de27884ef00ee029471c967d04d2046c6c9800d07a203bc05893a8814b13c427780a507aa49547d58119036102960268007225e4d6433a828504ee0b8c880815f0882037c92983a680ef001c27880770382035406883d5014a01340f281dd061e383a052c52d01ce02941328e0f20ca083472540d5838204a203bc4f129660354719820d009a039c30a812d023604746c881f1001a4c741e8807707aa554a096c26520e903565ce93e51b220efc76380490989020e02184f1008a00240a78c83035e13c465282650329010e29d803509e201140048043029e320c6588c4103da04b41348ccb03c6074a021c4f102c200247ef80432146028c7c8811920b1010e278816100123f7c82c826517260a7a01ac4f1008a002406a803500860a6c7ef4043806a13c4277804309e200d4a4c817b01060f34a25801123ea45940fd8375071210840d38e33023e33aa0d3c09b0cea13c4106934121820a74858408389e205eca4c8e1d2126422c041931d07a212641ea848522ba0d6485083371d55020e02684f11aea041408f909900c608f404190a282f72e7414d8d75023e012484c809b0cea073a021c29b213d00d61ae84f109de002401a8115036204c40198d93042e59f201ac4f10012070c0d380350216010a01ac00909e2070c0d38035008741b40bd8194806b018ca4c804308524a5401a8263032900d627890651c1e00d4026808320fd010ea4c84f11d6e0f3c0ca8ab3006600bc6828ed3009209fc222804301cd070e7fa8055252a39ea0d3c4f1034e41b41d6810b023e00cc1de41a789e2069c08590c103c607e475f41a789e200cc0d38d9103c607e468241a7823e085c76340d589e20114004814f1906330c65281a701aa06be665812d023e02246098b9d1851069e0048c8319623104a2582171825035627880091906526465d819504ca334c01780d519a906565c980a482e313bc0d3414f89de0e82022c4f11c5201140a79499192a40dc8178f7302c2495424980c326a240941ea83bf263240fc0a8c52d287e0ebc27284790831053e2788e2902a213c464a810b006613c46ab8049293240bc0a7829902cb00bc825414f89e241240a7806b1bfd053e1ae8403020a4ba49544045829e011427882a91d190116022816389e24092022ce29029238a41e693e5029e512c14d8c05008a30620a8cc95053640920a7c4f1206e13c411a9049202e04dc1338e8c829352640a3c4f1205d050e2789036826b0964059839f1fed04ce2eb945a825b06d40d98cca813b07dc0a3809c824713c48324045808a0baa090c4f106d60272076c0090565035613f8ba91d7a000a069c1e302590276278803e812b02cc7dd40879e02021c04e8ee929323c1ca258d0b05ca025204ec2dd010f3bfc0438f00812b57646db4087810e5264783408789de5764aed8db680fb12541dd407180e237340228d1e80e3011c5f4405388722cd201fc029007e01c408580532992021c03e8cf5006630ca038c0530052001ca4c9067051a357403893371c0901f60d994b4807f00fc1368029266e00fc0298d5903ee01f40998e0080fb00fc01480531ab20c64828807d2c6e325a03ec053040a00fea25803f134e00a203dc3e7254d014e014800900a601eca4c94c9068101ee004949900f6512c12c407ba9320024059826080a700241444029805201ec0858053007201f482f828d039a0c8a03ec02900a602ec35a8039010e0254701820d0266080c07681f1013a417203dc03920b6419406585fb00f6356c03e825d046d01f601c905b0052014c065866b046a01f204acb9d1ab501f6830906500122814748955f032e058c03e905c80f7014c06585fb007241940fb828d0266484482f82ed073a380a035c4272705014e0048fc5007300a4029803900d601ec01f835d00e2075c9c083811c0a078c0918da080f74e0400081ad00f602ec04a928307121d4204ac1d7193659bc619407b810e4e046ae81e30002357c0d68cf50852540ca638389281a3592035c029007201ac03d80d3270101ee29b80bb0d82030c24994d9083e108422091ef00f60dfa035c02900a600e40eb80d500d601440eb80cb2702045c00081ad012a317cb34847f250501ae03580c300de2e740198c9f189204d465140d5805200e429b84030196021c9c081172b5a567c1bc40d3809a013c6e7407b877e048201cc02900a600e402880bb0d6a18a40a480d303e205940a891ef29960efc0a7800d00f601c40a18da129a603520b2c0530052052406981f10072032c98e83d113064d4417081171ef5052601c805101761ad40a4815123de540ca6583bf07124f940a7800d25060e440e1414f82a2326c6198ca5038e32820a4c039018e448c05d8629019609740eb814f0066052408b8f831efe10b4a468162829f045c62f41498216045c72b4039807200fa069c0c7224604cc1e3403f80e20f1201cc03f0072021c0a88d671ac633d40e38d5c807f56b49c0403981724384063912301761ad43148009092601bca2b80871ac633d43c88d0d1ac24cf49df842d237e00fc0698135264606bc0fa803880a700240168055017243840e78052824702ec8a3805708520004a81931f035a0e24091940d0066309a091c0331845023e026804f1bb100e61418b0a8053) (ReplayFast.packedGroup 6 0x6220a3c02b0cc9050e015817e828300aca82413f8056055a098c02b027d04b601591ce825300aca7d40fb805647ba02cc02b00b102660158098819300ac8ff40c78056032205ec02b017902ee01581e8815300ac0544071879a03e405d84d100e20ab42e08351061214cc27f407180560f349a8944b27ca01c205dc0fb00560f349a880f90a0607b49e88f6b002a02ec0b58d4f03da354202bc02b0132031c02b912303b246fa065c02b0195048e03c811d809a00d2034c02b00d1046e0159304822b08d401c410f858a012a07ac02b270102e60159216811f00ac05c407980f2023a076c429011101e601580791bea05bc0f78df2811f023c6f840e7809200d2038c07100ad037e89180b18056031a052c02b0175023e03c8df51b3e10a401580790e2e37d2044c02b0e2d02060158982807f00ac01f407d809e059a01cce3b00fa00ac01c8dfb1b5a015401f82d304c607fca258ce8807300ac70c80391c4a001c716948b260900e66fd802b0012015471d83770072534c1cb407d801237ea03cc0810056030c03e805505fe0b749a880791bf5020601580071be602ec03e8055130201c49ac407d805637fc03185371bde37ec13280cb0d2a02046e6849326a250dc03cc3bf1be239446cf404b80564d4a01ec04f006b015c015c04b005601f401a803d05ba01e4157816280fb00f403e402b807a00ac03ed4991c5100ae0158079807a051a015c07d0112023c01e802b09e23c347e080791aae085c746408f807a13c47b94089807a046a03ec03d023600f40158613007a0b440b4803d01361a4c0ba92f509e20594824404b807a38a4278804d00962e746ff4079807a4c741e8849907aa4d4424293b30285012e01e84f10092355a01ec07d009613c475b803d00f101f601a807903665264aec8089299d012e025807980f20024278806d1fa101e6004802b09e23bea025c02b006a012c1d3949903ae36a2025c04b006a06c4a4c81d70245012eab88034807b075c01a402b806a006c01e804b00564f945ce80eb079a058c0c183b08057012c06f8035003601f4060808f00560f4400580190012058a015c0df00fa11740608239006a006c03e803d01820cec29b94d52462037c025808f1e72050407e94990016029427a89eb0b820c1403c8349041600640c080e7013603b40ce86090d2609dc0d6802b04aa49d2052c3b9007a01f4060833b0a6e535429780df0096023c79c82750a720504240847b021e0f54a4c850103e2058c01a801b001208b414581d100aa09cc57f8afd16062c145538ae5093a1c02047c0c108ba0d54052407d81be01f40478055009600f4a4c83cd029e058a047c04b00120b740b1404b807a012c05880df27ca526408a898100aa03d4278808e81eb053c07a4115807a012c9f280df293202c410580f50012053c02a40f58286079c2788e8c816300f402593e50162260402a845d018200d4a4c80df003608e40a0833b021e14e429b811529aa0d24291923102b201e40f881930cc619a433383ad156a0adc88b80cf04a502c6025803d080652649f280df023a02c401e804b27ca037c10580f4823b00f402593e501be082c01a8009055e052208ac1812689012e01a835d007a037c00d83bf07a2045407583b100960e341b186b7003200242788d57252e3dca025c115007a00d400d83d101d603541df949901be012c35b8b3d000504561e883bf007a526406f820b022a047409480c100064ac4afc86b707121084025920f274611cc20c83b301a102c602a803509e202c47cc8187205d04a627890aa823b0f4406f820b077e53e401a4115807a0efc06f8035080604549ef83d52a1d04561e8820b2932079c2788eb6809700d400d84f1045d00f606f8035022a533c01e912f02de06141ee804b00061adc08e83bf27aa04b208ec03d225e001c094403d822a0ddc08e803d0309047601a80df023a0ee41ea952f02a21b0a08ec035071a037c0b8411581be00d408e8185022a001c897838d026205c61df83630d6e054627784f1022e3eaa098c035022a001c89780c1023a06141dc83d52a521174210841b0a6e0b04216967c822b04740c280df006a04c40058129077e38a400481150366054489784950cbd054601a838d05560d8a094c0df00f9047606f83cd00fa03ee1e680f9086e0a541b683a9071d03ce22e93a317b2120a076c0f308ea03ea06fc0ed0252047402a949909e2054492a849326a20f54a1b83bf029e037a0a8c03509e2053c81b8dff205e013415782eb2049053e01a81b309e2075c0fe412989e213bc076814f200206140948e28829f38a401a80ed022a075ca59912f025b53140b8412989e213bc01a944b062a364a08ec03500362e740f5411b89e2405a07ac2af006903b60768981006a006c0f5949900120b7427881fb204a0abc81740ed801238a206fc035204a4f7c81740b19b02001c6c540a5879a10dc1b64083818211741484077a062042c80f404588ba03d2021c0c30926054201ac4f1006a010c0228077196203e4669407789e2058411a90a0808b010c01a8045046a0b02022c045006a010c2788077038208d483e8e3b0616436203bc077173a4f94a2b80d5077e124c041406581820192041c4f1296636447d281f702da3b1a03bc00709e213bc00480a4808700d400384f109de011400480430106)))) (q (q (ReplayFast.packedGroup 6 0x99c8fb807f16d600c46434041804a042c0118e7f008e3ecc02082d3063601f40268b9d00f10106012810b204a008e0428b3900be011c02d827d0356083c0118047004a100c17d94990155008e023805b04fa02140d581a9014a06b4103805b004a111c023827d02160014360863106fa549407280e307120f540af808b01fa008c04f804118390216870808e80bf011c02d827d004a0284223805f0cea43845a6405f80120284268808500b60094023942502162ce47ed805504fa111c195837f07aa0e0c1c4840301ae031402f8377035606a410381ad013e5034095829708da025c0668a7c810b011c012805b070609f4223832b06fe0fc420180d7018a0214089810b0446029c3468693073618b487091470d8a03940d5840b0caa12b4aa740a19672011c02d827d001213440c480a0814f011c131956f00b50286012810b1fa6024ea4c813480e70154a2b829280bf016c0648024808f0094201803f034d0096012803f004a01b402d402799a203e4657402582b6040401295b5026239a2012c15b01d204040618007004a009c1498c711f8201547a7805b01ae0b540a69457060234ca013c1311302030c0c0402582b603a408080c3004a03e40018267004e4ab409b8f4e804f055c07c800304ce04dc06180ff009500960ad80e90202055c0618005004a01cc013805f01fe059c7b9402782ae0e3402d80c31e9e01546998047028a0b440a78027016a081c0508b8880e7055c1c6805b0186035c00280731e9e0154027814f0252009c10381f10142544c1a494f080e7017c1c6805b000a01cc12b81a1035a060a039c0c30271017e049838d00b600140cf81ad02a500960ad805b01d204040ab80c3000a3ecc7b28be717ca017c6a48093034601cc0cf80a1035a06dc012407381860014039409383e204a202fc15b00b603a400280470126051406e825704ce096c12f80ad0c1e068c0d0817b084207c429b819902da017c2ab8309093a029c088842f061a43a4377415b82b603a20abc0072016030c0038f6705a2016c0e0815720590406074810102b70294061815b1ec5040607480c3020239541318139862e3dca080c04f009603a4168804f000e0c6c74040e9827200fc074813900b609f40b940e980b604e413e818900b60404074813982023edc060ce83201a098c060410180124034002903702ce01241008d4c81d302347fa40e1a6c602c2060c317206d02fe131809780b609f402c405b830e030409c8b3901d2002402d95d503264d1a02dc13900b600f471e405b81d2002459c8139030e030404b82e91f8e04047f0806300b63fc429a82f4812f03a401f8263026e04e40c380bf01823de404b826301c20c440254193ab7e572413182c7212503a60c380c10272569459c80e9017e3da40c9831f1f6d064e0c380c1027202fc7b48131201904e659c819d007e061c05f810b033a3ce400481932932096409c8e5904c60474ac58dd1266e348a09cc187021606740c99499017e3ce4004825901961a54129826302723a920cec10b033a3ecc0c380c101d202fc0988f64833b061c06080e9021639fc05f831f1ec9064e0c9810b030e02fc0ce81b10216064c0ce81af1672013c804831d1cfd06be0c9819d021606bc02a802d14ce3eca0d7c193033a042c0c380bf035e06c659c8f64835f04c40ce81870182069e59c80e8833b2ce401f80090216061c05f803d1cb23d4c13180571e72094c15a8693005e0aea0c9c10b032600240cacb392031064e08581930026061c060819516720bea0cac2d1009e042c59c831b1fa5064e0c380bf16723e120a1c207028504ce0e48b2b069a04ca0c3cb39030d0626131805882b305646844187830e39147878eff00123bb413183171e51061e01e81870312030c773418982163cf20c3c03d0216061c17480091dae030c7814187821638f4ad0818584c60c5a098c0050261060e9e48609011d060607f803482ff00f47b24153836e4f2209fc34b06a60864099413d809e09747b340ff8092347a077c421028103a6806810b2011032622380c881b73a04131900a815b03fc37480da8127011c0a9407d9f6605ac6a44013807e402a006cd61027e3452001d04920260b4c0bd800d2082526481580ef2042024c648838d0026354c0248003024a1adc0f8808125d240ec1198360802700348209499205605ec81982d3012632440779021071a02b47de8013027a01f40268f6f00f203a49f294571e120efc24284472299024e049817b819605ec08b8f6e82f705ec7848007205649540e0901307aa411c82482d3166d05ee0568fbd02f6324400780e882f7001c81580ef07324082056c0ad1922003482080ef204252640b4902a81df0034820811d14ce01e2056c00d2082024c05280cb0c22041403c8b9d28ae4f946a98493077e3a240fb914b1edd024e049829b2041024e8198123001a41041f4951f1d11003601e80ad20423dbc049817b2066001c815816919220034077417b815a408420192e9011102b6a25809385e6354a015cfbd015a354c049958a805300ac01441758056561202dc02b00b504f6015813c82e300ac15e4125805604920b5c02b037505a6015824482cb00ac1ab416380560b5a0acc02b2b2102be01580ae812300ac04841578056090a0a8c02b2a0500060158000829f00ac0e241498056) (ReplayFast.packedGroup 6 0x3e24694815100662932020ca9f013236340698d94805700349d18041086e00aa020c027001a4e8c2108041028201bc7b54041804e00349d184210a72013c0208141014d01061688027001a4e8c2108141001a042424293a308420194742815d000500ae0068109090a01047b2802b001a0874041802c80570b44015404180de0032002c00d27460104002806f1ed9001600693a30082026c16880bf203e03e400b8005013200b205fc00d2746010401380ef2071026e1d8800c808300240168421004e01041318057062e435486780f92946427a020c027001200b40eb80e71d82034c66780331b25009e006802700820024016804b019600f4000831122de17ec1eb8191013602fc1079323049a02ea05fc06f1cc1026e0208009005a009c025831104ca032c1eb916f023a003401c821f1b5e09fc09093231c710166026800c80830034020802d009b013401a4041804e05a4020805900663544024809a80b3029412080790066016204dc033008e0b4c18b812504c607dc6794059801a026c027806f01fd01062688bad175e4e6c06586950cd6065c070805904a607d40f982a10d49009e05f802d0082009c041c00d0106000c07c806f02fd020e1328317008d009e0068041010602fc016802701f2512c06182d3007a02640b5806f1a59030e006833100de030c08c958d1b29030e6378d3114de3eaa013c00d0082009c84f820f029e01bc7c84027817e00340208083005a0b4c01e8099004e087c0338f8c804f0b4c04c81d7195a086c0134041810602fc01680c3023a031460e8817008200044be40c581f200e4a69805703ae0c5c62040c380e201e480f8393008d020e061800d0106030c14d800d020e043a061c033001a0a6c025806f041102fe004800d017e01360268049009e01e44c0806f1a3d02fe05a80090426011a05ac0091302039c6a440af85ba082201bc05528ae00b2006c037001902b605f8054801b003405680af008e0704052803b05020d1c6aa40af806626040578047015a02d403c8055289605a41148e7e816b02b405a80bf973a00b205ac0af015a01c402380c702d2445c1248e7e815f260402382d318e230c418d804f04ba3172056c007015a04f401a40ad801a001c6a58007015a0b4c0438fb50092026c34992f506d240b2056c007205d021e003816b05a640ba01bc031001b003401b80550012048a01bc037001a02ba01bc00d015a003407c944b0592026c04382d3006e0494113805503ee099468b4087801a04746e4400d810e02fc004800d046a02d41f492550186040c0628f2501323bb2062c0b507d249540068b3b091902fe0068087016a0fa492a80bf018705a40658117188502d611a8087001a02d40618009005a05a462c81cb18a9030e0b48c46816b02d405fc0711dfd02d6043800d001200b405a8c59039a3d1a05ac23505a602640b58f25044a345a043c087001a001c626840300120fbc055c1b30087000401a400d846a00340038f3100863cb40068403019619ac05583ef04ca557c04340ab8012021a021c0ab000e0034797804306ca033c0548086801b058405a80ab017e3c1c7a382d301ce00cc00640bf817e3ba401980471a1605541c340bf817e01540578f29004a36ea05fc0cb0066515c249804b022e0bc2055c0ab016b003c00540ab800e02ac20183ef0066344411d8f34815f03d4026831104c63662056c11d1b7502ae28180330016003c008802d0156098c0bb81db1a1d02ae720828d19d9029e6a78033060e3232050c03f2011023e003801280bf023c87b925526a2124c1ea83bf06fe03ec220842100bd027e13f8188812f0f340be4019a5a60062049c02f1971023606f91be811700cc6aa40859a96051480582d515820292015cd49037e39fa002c00500550116002804480ff00141674053800a014a03ec005044101de00280ae80db00141904069800a0cea030c00501ed017e002841880b705d40018171005e4052023c04701ce355a023c05b205e011ca25902480b7512c812803302d23252019c0050065011e00390370236001c0cd9036808300242a5403180da00fa012c12f007d007e01f80608017002c002c005003e5764091402381b60c5a00fc005004600940858194800b010402d8047000a552c011801f001202347f54005808e01040118005003e002405f8fe2803f01040028031003e017c0538ccb008e016c020805f014e007c01880052932036202fc01f001200940858092803f00c4020804700b60024aa580b3003e06e4a4c8c7c803f0024020805b008e552c059803104fa526400f8c7c80830104023805b04fa01a2018d21d0061010601880090046001425e8041036a487475740418012008c7379499068100c6018804700b609f40028025021601040488ea2808300c40048025021639b2018c0470012010413180308083025c0234031804600940858fd329320962011c05b02c60092002cb39004600940859025008e00c481182d3000a3ecc04c802f000500160118025021640940238005042a08046a44031804600940859025080600c403b80470422016a018c023004a042c0189499203100c6012810b0046011c02d8005088e010481280312396059c242804d28ae01e2018c03100820094023810b00b646dc5b5403180b6009422380410216008c73f80470006)) (q (ReplayFast.packedGroup 6 0x12400d8003012a39a47db805506e21c5200dc02f0013001c0048013002e015403d80090026005c003944b0166006c7dd8d3f1ffe3fdc024801d243a31f200ec2f9007d006e00494990025005e16e80068013002400b801b00a9002600b80090246006e5338006802f001c16e802c800f001c05a8007003600140048981002d006e04480070852260400480e719e5001e0038fb3000a3edc0768e68800f00140038fd5000a0a24009801b006605a463c401b800a0a24115803f1fea0b4c02a8d3b0092052c00e8ef0800f0154aec8005007e006c7ef82d300aa004c03e8037000e121469b942300923bb400ec14318e9006e02a801f003601540198013052601cc04083e9090a007469e8e730092266200ec52d003a034200fc005007e330402a801b002600b4003808107d201ac0758ef700463bca00dc0c722860f9c966838901720efc1db92d8801b003400f801b02de402401080791b7e39f2010c01b003e00340108d4703ee52640939010804305bc80493371cfa01e40828ba28037006c169804680370034a4c80cb0d2a094c1318e870042576403c40198096004a006c047004e004c00f80250032032c2ef82650006095c01e811d00f2006c05291470d821a54169803b04ee39540068e41248a1104a5d400d80261ae4a8c93e325ea3a141c684212796003200cc019008d009e01280a10026016c00f402580260094013944b079a351c02481f7011a01d400140279cfa0096009801f289600941978cf2804b011c169941b054e1a4a00fc0050181006e13181da802f039c6a640138026039c00b4013800a004ca25802a802f352c009c013002e00140048fe1018e039c8a18d3928963f4c7378f4100e5005e055803f19760b4c04c8cb70152024a009c013002e002400d803f004a3f8c03f801e804b0014004801b004a034c02a829b00163f4c85b829307d2547c7f0402580123fac08f8033004d005e00b829b2031005e0028017204d004e0098123002600fc004805504de009406583d70051009684580251c2100a608e8da48027004c002826f005200ae8138017203100a60028009006609bc00f8fe11fa60a4c03583e91fce008e01780d0803f039c6c0818519f10036073800c802f03b4740400f834a02ea006c08b1925001e4c080ac800b003c047800d000a00240264005801e005c003801f000a422c8418fd301a64062002c01f001e023c0038005005200ac011902e805700ac02090b080570b4c06980a9215d0016003801f001e023c00693a3084200147f58fe30076059413b92d318ed0016007808f000e0014015823b216206d405180cf028d00ae043808e800b003c047800d274610840038027000a40a400380331912036ca854005800e003c0478027001a4e8c2108005216200cc1818cbb04c6542a002c00f011e00340848007004a034c71080530009009e6a58d8101a635e200fc1c1001e001c00f808f004e00a67da8feb06de3fa2013c007001e023c013902f0476352a013c00f011e001c0738d8106de35fa00fc235001e023c006801f000a126200fc0270382006c02a8007001e00a400f80ca805314b409f81330319009e0078007023a00cc60f401f820a01e40e68e22801f007c007802700aa00240918027801a0144a2b80650009007e0078017000e00a47d89009019626046a3805f252e3d8a007c00f007e007c006800f004e00ac01c8045819603d48b785df03be130a01cc0171e7204740378e1c805702a404c802700c6070429b90d8804f0b4c01280990382045406a82d301a605ac05481d700d9007e007801f01a6003c00b801f005652cc08e8e1c803f009c015801f023a38ca00fc02b05a602640128114801f08d400b800f2012032c335818f02d23214019801e801f011c0078019866a0c5a007c2d30132000c29b807701960c5c2fd8263037a003c67940178536005c00c8045009e03e4003811d0072015c6d2404f808a006400b8071023a031200cc019008b00fc0384019801a03e40029436802f001c03883cd001201549f28292801f00cc6184005890a001400793e514ce03541df808f007e4024096900e801f1214002806f001e005c01f9016802f00fc7b1901106664052007c45d0a724e8c0348061051e176405b4005800a003c0048058801f4f941df80d514ce2e74005801904ee01bc05280cb0d6a1a54007825504a23ce40b492c906ce02e44f284210712043407981790089003e0038016800b003c0378007000a005e06780cb0d2a09ea007c00500de001c0048981167a011c7b380851d010016037800b004e0014027802d1302005c007805d00ce3ce46568caf01e232c2033c0a5017a032c35a917f0d2a019c04182d12b5631040f08c3e8107319c9df8c2c80cf33346688c6b0316334a02ec169015e00d2028c04f005a00ac02c404f8056009c006804700de00f41698f6b0132020400180f91ec900ae006806f005501060f180348057009c004802d00560014020804f00a2032c058866b22de01740da9341010255cc3be405d9d8a425c5fb806c809f09fc01a8091013e397a020c0350412010404f80811cbd010602780491a5d00ae0138005001200b400580f92896004402080c3013a331c0b54005804e00140158009005a019c00693a3084210dc135805c80cf019c006405d800e083c0a4805d03c6) (q (ReplayFast.packedGroup 3 0x140058003000a00340008033001100360018005001a0c4c620400d800a001c001800d03c6098c02b8311001e434486c80972145003e0038003013e0012006c00d0066000c00280430013001c001800501ce032c2fd8695006a003c022831100120952007c00700060a6c6ba824919ed00360028007000600d40068001001e06cc02b8c40801f000c0028001036604ea006c0070006001401a800b85a6032c0008317007617ec004c191001d001e01f8005801a000e00b8005000e0154001800b002a00440048013052603ac00c400980aa0ed4004401980620562001c00b000e005469980490032001400380151a66) (ReplayFast.packedGroup 0 0x1a80070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35285 : (runProg 6 (evenMask 217) (s35285,get4 s35285 0) p35285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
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
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h69 h74 h83 h85 h89 h101 h108 h114 h115 h118 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u44 := (R u108 Z2242 108)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u108 Z2473 108) 112)
  have u110 := (R u112 (R u108 Z2477 108) 112)
  have u104 := (R u112 (R u108 Z2481 108) 112)
  have u128 := (R u112 (R u108 Z2482 108) 112)
  have u80 := (R u112 (R u108 Z2483 108) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u118 (R u113 (R u101 Z2713 101) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s35285 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4138,(R Z7563 u125 125),(R u1 Z14 1)⟩,⟨(R u118 Z1140 118),Z4943,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2050 48),Z6716,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3335,(R Z7118 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z309,Z4335,Z7734,Z309⟩,⟨Z1376,Z5138,Z1376,Z1376⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6804,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3521,(R (R Z7218 u74 74) u83 83),Z3521,Z3521⟩⟩,⟨⟨Z568,Z4523,Z568,Z568⟩,⟨(R u96 Z1556 96),Z5367,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z6914 u74 74),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,⟨Z3756,(R Z7323 u83 83),Z3756,Z3756⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4735,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5637,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R Z3047 u115 115),(R Z7008 u125 125),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z3931,(R Z7442 u89 89),Z3931,Z3931⟩⟩⟩,⟨⟨⟨Z160,Z4179,(R Z7594 u83 83),Z160⟩,⟨(R (R Z1200 u83 83) u85 85),Z4984,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2136,Z6741,Z2136,Z2136⟩,⟨Z3397,Z7139,Z3397,Z3397⟩⟩,⟨⟨Z353,Z4390,(R Z7767 u125 125),Z353⟩,⟨(R u32 Z1418 32),Z5203,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2361 48),(R Z6836 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3614,(R Z7250 u74 74),Z3614,Z3614⟩⟩,⟨⟨Z638,Z4566,Z638,Z638⟩,⟨(R u32 Z1582 32),Z5421,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6935 u89 89),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3799,Z7356,Z3799,Z3799⟩⟩,⟨⟨(R Z933 u114 114),Z4775,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1848,Z5764,Z1848,Z1848⟩,⟨(R Z3100 u128 128),(R (R Z7042 u74 74) u89 89),(R Z3100 u128 128),(R Z3100 u128 128)⟩,⟨Z4010,(R Z7473 u125 125),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4230,(R Z7627 u83 83),(R Z191 u67 67)⟩,⟨(R u96 Z1238 96),Z5036,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2189,(R (R Z6763 u74 74) u125 125),Z2189,Z2189⟩,⟨Z3441,(R (R Z7175 u74 74) u83 83),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z447 65),Z4442,(R Z7822 u125 125),(R u65 Z447 65)⟩,⟨(R u96 Z1456 96),Z5228,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2463 48),Z6866,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3649,(R Z7279 u74 74),Z3649,Z3649⟩⟩,⟨⟨(R Z670 u69 69),Z4638,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1637 32),Z5444,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2962,Z6956,Z2962,Z2962⟩,⟨Z3849,(R Z7387 u125 125),Z3849,Z3849⟩⟩,⟨⟨Z1015,Z4828,Z1015,Z1015⟩,⟨Z1937,(R Z6177 u74 74),Z1937,Z1937⟩,⟨(R (R (R Z3207 u110 110) u125 125) u128 128),Z7062,(R (R (R Z3207 u110 110) u125 125) u128 128),(R (R (R Z3207 u110 110) u125 125) u128 128)⟩,⟨Z4051,(R (R Z7500 u83 83) u125 125),Z4051,Z4051⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4274,(R Z7702 u89 89),(R Z269 u2 2)⟩,⟨Z1314,Z5081,Z1314,Z1314⟩,⟨(R u108 Z2224 108),Z6783,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3488,(R Z7198 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4486,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5326,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨Z2673,(R Z6890 u89 89),Z2673,Z2673⟩,⟨Z3697,Z7303,Z3697,Z3697⟩⟩,⟨⟨Z735,Z4682,Z735,Z735⟩,⟨(R Z1734 u2 2),Z5550,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z3006,(R Z6988 u89 89),Z3006,Z3006⟩,⟨Z3869,(R Z7410 u125 125),Z3869,Z3869⟩⟩,⟨⟨(R u21 Z1057 21),Z4917,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2002,Z6393,Z2002,Z2002⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7086,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,⟨Z4094,Z7532,Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R (R Z7578 u83 83) u89 89),(R u65 Z31 65)⟩,⟨(R u21 Z1149 21),Z4954,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6721,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3352,(R Z7124 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z316,Z4350,Z7739,Z316⟩,⟨Z1383,Z5158,Z1383,Z1383⟩,⟨Z2314,(R Z6809 u83 83),Z2314,Z2314⟩,⟨Z3528,(R (R Z7224 u74 74) u83 83),Z3528,Z3528⟩⟩,⟨⟨(R Z591 u44 44),Z4531,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 Z1560 96),Z5373,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2797,Z6918,Z2797,Z2797⟩,⟨Z3761,(R Z7329 u83 83),Z3761,Z3761⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4739,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,Z5665,Z1818,Z1818⟩,⟨Z3054,Z7020,Z3054,Z3054⟩,⟨Z3979,Z7447,Z3979,Z3979⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4194,(R Z7599 u83 83),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1209 32),Z4993,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2145,(R Z6747 u125 125),Z2145,Z2145⟩,⟨Z3418,Z7152,Z3418,Z3418⟩⟩,⟨⟨Z366,Z4406,Z7780,Z366⟩,⟨(R u32 Z1425 32),Z5211,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2402 48),Z6841,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3618,(R Z7255 u74 74),Z3618,Z3618⟩⟩,⟨⟨(R Z644 u9 9),Z4578,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1602 96),Z5431,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2865,Z6940,Z2865,Z2865⟩,⟨Z3822,(R Z7361 u125 125),Z3822,Z3822⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4782,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u108 Z1858 108),Z5800,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z3115,(R Z7047 u74 74),Z3115,Z3115⟩,⟨Z4018,Z7484,Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4242,(R (R Z7631 u83 83) u125 125),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1245 96),Z5059,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2205,(R Z6768 u89 89),Z2205,Z2205⟩,⟨Z3451,(R Z7181 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z472,Z4450,(R Z7832 u125 125),Z472⟩,⟨(R u21 Z1471 21),Z5239,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u49 Z2500 49),Z6872,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3656,(R Z7287 u74 74),Z3656,Z3656⟩⟩,⟨⟨Z692,Z4647,Z692,Z692⟩,⟨(R u96 Z1643 96),Z5488,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6961 u83 83),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3855,Z7395,Z3855,Z3855⟩⟩,⟨⟨(R Z1036 u83 83),Z4862,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R (R Z1948 u37 37) u54 54),(R Z6225 u74 74),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z3225,(R Z7067 u125 125),Z3225,Z3225⟩,⟨Z4062,(R Z7516 u89 89),Z4062,Z4062⟩⟩⟩,⟨⟨⟨Z287,Z4290,(R Z7715 u89 89),Z287⟩,⟨Z1327,Z5095,Z1327,Z1327⟩,⟨Z2231,Z6789,Z2231,Z2231⟩,⟨Z3495,(R (R Z7202 u74 74) u83 83),Z3495,Z3495⟩⟩,⟨⟨Z544,Z4498,Z544,Z544⟩,⟨(R u32 Z1522 32),Z5343,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2677 u114 114) u115 115),Z6898,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3704,(R Z7307 u83 83),Z3704,Z3704⟩⟩,⟨⟨Z742,Z4698,Z742,Z742⟩,⟨Z1749,Z5589,Z1749,Z1749⟩,⟨(R (R Z3023 u51 51) u57 57),Z6992,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3874,(R Z7416 u83 83),Z3874,Z3874⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4923,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u101 Z2019 101),(R Z6525 u89 89),(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z3319,Z7092,Z3319,Z3319⟩,⟨Z4110,Z7537,Z4110,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4155,(R (R Z7584 u83 83) u89 89),(R u65 Z65 65)⟩,⟨(R u21 Z1164 21),Z4965,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2121,Z6729,Z2121,Z2121⟩,⟨Z3378,Z7128,Z3378,Z3378⟩⟩,⟨⟨Z334,Z4370,Z7752,Z334⟩,⟨(R (R Z1407 u83 83) u89 89),Z5176,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R Z2319 u37 37),(R Z6815 u83 83),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3559,(R (R Z7239 u74 74) u89 89),Z3559,Z3559⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4542,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u32 Z1574 32),Z5383,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2813 u51 51),Z6923,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3765,(R Z7344 u89 89),Z3765,Z3765⟩⟩,⟨⟨Z894,Z4744,Z894,Z894⟩,⟨Z1828,Z5673,Z1828,Z1828⟩,⟨(R Z3078 u44 44),(R Z7026 u125 125),(R Z3078 u44 44),(R Z3078 u44 44)⟩,⟨Z3990,(R Z7452 u125 125),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z180,Z4206,(R Z7614 u83 83),Z180⟩,⟨(R u32 Z1216 32),Z5003,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2158 u44 44),(R (R Z6751 u74 74) u83 83),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3428,Z7161,Z3428,Z3428⟩⟩,⟨⟨Z380,Z4414,(R Z7786 u125 125),Z380⟩,⟨(R u32 Z1432 32),Z5215,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2407 48),(R Z6847 u125 125),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3633,(R Z7261 u74 74),Z3633,Z3633⟩⟩,⟨⟨Z650,Z4587,Z650,Z650⟩,⟨(R u96 Z1606 96),Z5435,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2873,(R Z6945 u125 125),Z2873,Z2873⟩,⟨Z3828,Z7367,Z3828,Z3828⟩⟩,⟨⟨Z991,Z4792,Z991,Z991⟩,⟨(R Z1867 u104 104),(R Z5987 u89 89),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z3130 u57 57),(R (R Z7052 u74 74) u125 125),(R Z3130 u57 57),(R Z3130 u57 57)⟩,⟨Z4026,(R (R Z7490 u83 83) u89 89),Z4026,Z4026⟩⟩⟩,⟨⟨⟨Z247,Z4251,(R Z7691 u89 89),Z247⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5066,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2211 u44 44),Z6773,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3456,(R (R Z7187 u74 74) u125 125),Z3456,Z3456⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4462,(R Z7842 u125 125),(R (R Z481 u2 2) u9 9)⟩,⟨(R u21 Z1483 21),Z5259,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2628,Z6881,Z2628,Z2628⟩,⟨Z3675,(R (R Z7291 u74 74) u125 125),Z3675,Z3675⟩⟩,⟨⟨Z697,Z4659,Z697,Z697⟩,⟨(R u96 Z1649 96),Z5506,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2991,(R Z6967 u83 83),Z2991,Z2991⟩,⟨Z3859,(R Z7400 u89 89),Z3859,Z3859⟩⟩,⟨⟨(R Z1040 u83 83),Z4906,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u118 (R u101 Z1960 101) 118),Z6287,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨Z3255,Z7072,Z3255,Z3255⟩,⟨Z4071,(R (R Z7521 u89 89) u125 125),Z4071,Z4071⟩⟩⟩,⟨⟨⟨Z293,Z4310,(R Z7720 u89 89),Z293⟩,⟨(R (R Z1356 u74 74) u89 89),Z5121,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z6793 u83 83),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3501,(R Z7208 u74 74),Z3501,Z3501⟩⟩,⟨⟨Z557,Z4507,Z557,Z557⟩,⟨(R u32 Z1532 32),Z5352,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z6903 u74 74),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3716,Z7313,Z3716,Z3716⟩⟩,⟨⟨Z749,Z4710,Z749,Z749⟩,⟨(R (R Z1761 u97 97) u114 114),Z5602,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z3029,Z6998,Z3029,Z3029⟩,⟨Z3880,(R Z7421 u83 83),Z3880,Z3880⟩⟩,⟨⟨Z1095,Z4929,Z1095,Z1095⟩,⟨(R u48 Z2035 48),Z6543,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3323,(R Z7097 u83 83),Z3323,Z3323⟩,⟨Z4119,Z7549,Z4119,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4166,(R Z7588 u83 83),(R Z87 u74 74)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4979,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z2131 u97 97),(R Z6735 u83 83),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3388,Z7134,Z3388,Z3388⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4382,(R Z7758 u125 125),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1411 u83 83),Z5197,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u48 Z2351 48),(R Z6830 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3572,(R (R Z7245 u74 74) u89 89),Z3572,Z3572⟩⟩,⟨⟨Z628,Z4551,Z628,Z628⟩,⟨(R u32 Z1578 32),Z5402,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2833,Z6930,Z2833,Z2833⟩,⟨Z3773,(R Z7351 u89 89),Z3773,Z3773⟩⟩,⟨⟨Z920,Z4770,Z920,Z920⟩,⟨(R Z1843 u44 44),Z5711,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u108 Z3088 108),(R Z7037 u74 74),(R u108 Z3088 108),(R u108 Z3088 108)⟩,⟨Z3998,(R Z7460 u125 125),Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z186,Z4215,(R Z7619 u83 83),Z186⟩,⟨(R u96 Z1229 96),Z5020,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u108 Z2165 108),(R Z6758 u74 74),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3434,(R Z7169 u125 125),Z3434,Z3434⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4427,(R Z7795 u125 125),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1446 96),Z5222,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2411 48),Z6854,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3642,(R Z7274 u74 74),Z3642,Z3642⟩⟩,⟨⟨Z660,Z4619,Z660,Z660⟩,⟨(R u32 Z1629 32),Z5439,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2933 113),Z6950,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3832,Z7380,Z3832,Z3832⟩⟩,⟨⟨Z999,Z4803,Z999,Z999⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6063,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z3181,(R Z7057 u89 89),Z3181,Z3181⟩,⟨Z4038,(R Z7495 u83 83),Z4038,Z4038⟩⟩⟩,⟨⟨⟨Z262,Z4262,(R (R Z7696 u89 89) u125 125),Z262⟩,⟨Z1309,Z5072,Z1309,Z1309⟩,⟨(R u108 Z2217 108),(R Z6778 u125 125),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3463,(R Z7192 u74 74),Z3463,Z3463⟩⟩,⟨⟨Z518,Z4471,(R Z7852 u125 125),Z518⟩,⟨(R (R Z1513 u85 85) u89 89),Z5315,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2648,Z6885,Z2648,Z2648⟩,⟨Z3683,(R Z7296 u89 89),Z3683,Z3683⟩⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z4670,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5522,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2997 u114 114),(R Z6982 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3863,Z7405,Z3863,Z3863⟩⟩,⟨⟨(R u21 Z1050 21),Z4912,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R Z1998 u37 37),Z6361,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z7081 u125 125),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨Z4082,Z7527,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4322,(R (R Z7729 u89 89) u125 125),(R Z297 u69 69)⟩,⟨Z1369,Z5129,Z1369,Z1369⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6799,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3510,(R Z7213 u74 74),Z3510,Z3510⟩⟩,⟨⟨(R Z563 u67 67),Z4515,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1546 96),Z5357,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u118 Z2780 118),(R Z6908 u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3724,Z7318,Z3724,Z3724⟩⟩,⟨⟨Z767,Z4727,Z767,Z767⟩,⟨Z1770,Z5618,Z1770,Z1770⟩,⟨Z3037,Z7003,Z3037,Z3037⟩,⟨Z3884,(R Z7437 u89 89),Z3884,Z3884⟩⟩,⟨⟨Z1107,Z4937,Z1107,Z1107⟩,⟨(R u48 Z2044 48),(R Z6649 u125 125),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3327,(R Z7103 u83 83),Z3327,Z3327⟩,⟨Z4130,Z7555,Z4130,Z4130⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4139,Z7564,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u118 Z1141 118),Z4945,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2083,Z6717,Z2083,Z2083⟩,⟨Z3337,(R Z7119 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z310,Z4338,Z7735,Z310⟩,⟨Z1377,Z5141,Z1377,Z1377⟩,⟨(R u108 Z2292 108),(R Z6805 u125 125),(R u108 Z2292 108),(R u108 Z2292 108)⟩,⟨Z3522,(R (R Z7220 u74 74) u83 83),Z3522,Z3522⟩⟩,⟨⟨(R Z587 u44 44),Z4526,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u96 Z1557 96),Z5370,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2787,(R Z6915 u74 74),Z2787,Z2787⟩,⟨Z3758,(R Z7325 u83 83),Z3758,Z3758⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4736,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5653,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R Z3049 u115 115),Z7016,(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z3974,(R (R Z7443 u89 89) u125 125),Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z161,Z4186,(R Z7595 u83 83),Z161⟩,⟨Z1201,Z4985,Z1201,Z1201⟩,⟨Z2141,Z6742,Z2141,Z2141⟩,⟨Z3399,Z7141,Z3399,Z3399⟩⟩,⟨⟨Z354,Z4394,(R Z7768 u125 125),Z354⟩,⟨(R u32 Z1419 32),Z5206,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2362 48),(R Z6837 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3615,(R Z7251 u74 74),Z3615,Z3615⟩⟩,⟨⟨(R Z639 u9 9),Z4567,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1599 96),Z5422,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2840,Z6936,Z2840,Z2840⟩,⟨Z3800,Z7358,Z3800,Z3800⟩⟩,⟨⟨(R Z934 u114 114),Z4777,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R u108 Z1852 108),Z5768,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z3108,(R Z7043 u74 74),Z3108,Z3108⟩,⟨Z4011,Z7477,Z4011,Z4011⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4231,(R Z7628 u83 83),(R Z192 u67 67)⟩,⟨(R u96 Z1241 96),Z5041,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2200,Z6764,Z2200,Z2200⟩,⟨Z3445,(R (R Z7177 u74 74) u89 89),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z450 65),Z4443,Z7828,(R u65 Z450 65)⟩,⟨(R u96 Z1457 96),Z5235,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2464 48),(R Z6868 u125 125),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3651,(R Z7280 u74 74),Z3651,Z3651⟩⟩,⟨⟨Z671,Z4639,Z671,Z671⟩,⟨(R u32 Z1638 32),Z5445,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2965,Z6957,Z2965,Z2965⟩,⟨Z3852,Z7392,Z3852,Z3852⟩⟩,⟨⟨Z1031,Z4839,Z1031,Z1031⟩,⟨Z1942,(R Z6193 u74 74),Z1942,Z1942⟩,⟨Z3211,Z7064,Z3211,Z3211⟩,⟨Z4054,(R Z7512 u89 89),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4278,(R Z7703 u89 89),(R Z272 u2 2)⟩,⟨Z1315,Z5082,Z1315,Z1315⟩,⟨(R u108 Z2225 108),Z6784,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3489,(R Z7199 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4487,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1519,Z5340,Z1519,Z1519⟩,⟨Z2674,Z6891,Z2674,Z2674⟩,⟨Z3699,Z7304,Z3699,Z3699⟩⟩,⟨⟨Z737,Z4686,Z737,Z737⟩,⟨(R (R Z1735 u2 2) u50 50),Z5554,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z3009,(R Z6989 u89 89),Z3009,Z3009⟩,⟨Z3870,(R (R Z7412 u83 83) u89 89),Z3870,Z3870⟩⟩,⟨⟨(R u21 Z1058 21),Z4920,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R Z2003 u37 37),(R Z6397 u125 125),(R Z2003 u37 37),(R Z2003 u37 37)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7088,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,⟨Z4098,Z7533,Z4098,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4150,(R (R Z7579 u83 83) u89 89),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u21 Z1159 21),Z4956,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6724,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3357,(R Z7125 u89 89),Z3357,Z3357⟩⟩,⟨⟨Z320,Z4354,(R Z7740 u125 125),Z320⟩,⟨Z1385,Z5163,Z1385,Z1385⟩,⟨(R Z2316 u37 37),(R Z6811 u83 83),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3553,(R (R Z7225 u74 74) u83 83),Z3553,Z3553⟩⟩,⟨⟨Z599,Z4534,Z599,Z599⟩,⟨(R u96 Z1561 96),Z5375,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2807,(R Z6919 u83 83),Z2807,Z2807⟩,⟨Z3762,(R Z7330 u83 83),Z3762,Z3762⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4740,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1821,Z5666,Z1821,Z1821⟩,⟨(R Z3073 u44 44),(R Z7021 u125 125),(R Z3073 u44 44),(R Z3073 u44 44)⟩,⟨Z3982,Z7449,Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4198,(R Z7602 u83 83),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1210 32),Z4995,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2146,(R Z6748 u74 74),Z2146,Z2146⟩,⟨Z3420,Z7154,Z3420,Z3420⟩⟩,⟨⟨Z377,Z4407,(R Z7781 u125 125),Z377⟩,⟨(R u32 Z1426 32),Z5212,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2404 48),Z6842,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3619,(R (R Z7256 u74 74) u125 125),Z3619,Z3619⟩⟩,⟨⟨Z645,Z4579,Z645,Z645⟩,⟨(R u96 Z1603 96),Z5432,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2866 u54 54),Z6942,(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3823,Z7363,Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4786,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u108 Z1859 108),Z5801,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z3121,(R Z7049 u74 74),Z3121,Z3121⟩,⟨Z4019,(R Z7485 u125 125),Z4019,Z4019⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4243,(R (R Z7632 u83 83) u125 125),(R u1 Z205 1)⟩,⟨(R u96 Z1247 96),Z5062,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2206,Z6769,Z2206,Z2206⟩,⟨Z3452,(R Z7184 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z475,Z4454,Z7837,Z475⟩,⟨(R u21 Z1475 21),Z5241,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z6873 u125 125),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3658,(R Z7288 u74 74),Z3658,Z3658⟩⟩,⟨⟨Z693,Z4650,Z693,Z693⟩,⟨(R u96 Z1644 96),Z5491,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2973,(R Z6962 u83 83),Z2973,Z2973⟩,⟨Z3856,(R Z7396 u125 125),Z3856,Z3856⟩⟩,⟨⟨(R Z1037 u83 83),Z4867,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R Z1950 u54 54),Z6237,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z3234,Z7068,Z3234,Z3234⟩,⟨Z4066,(R Z7518 u89 89),Z4066,Z4066⟩⟩⟩,⟨⟨⟨Z288,Z4294,(R Z7716 u89 89),Z288⟩,⟨Z1330,Z5117,Z1330,Z1330⟩,⟨Z2235,Z6790,Z2235,Z2235⟩,⟨Z3496,(R (R Z7204 u74 74) u89 89),Z3496,Z3496⟩⟩,⟨⟨Z545,Z4502,Z545,Z545⟩,⟨(R u32 Z1523 32),Z5345,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6900 u125 125),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3706,(R Z7309 u89 89),Z3706,Z3706⟩⟩,⟨⟨Z745,Z4702,Z745,Z745⟩,⟨Z1753,Z5591,Z1753,Z1753⟩,⟨(R (R Z3025 u51 51) u57 57),Z6994,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3875,(R Z7417 u83 83),Z3875,Z3875⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z4924,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z2022,Z6533,Z2022,Z2022⟩,⟨Z3320,Z7093,Z3320,Z3320⟩,⟨Z4111,(R Z7538 u125 125),Z4111,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4158,(R (R Z7585 u83 83) u89 89),(R u65 Z67 65)⟩,⟨Z1167,Z4967,Z1167,Z1167⟩,⟨Z2125,(R Z6730 u125 125),Z2125,Z2125⟩,⟨Z3382,Z7130,Z3382,Z3382⟩⟩,⟨⟨Z335,Z4374,(R Z7753 u125 125),Z335⟩,⟨(R (R Z1408 u83 83) u89 89),Z5177,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u101 Z2339 101),(R Z6816 u83 83),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3560,(R (R Z7241 u74 74) u89 89),Z3560,Z3560⟩⟩,⟨⟨Z618,Z4543,Z618,Z618⟩,⟨(R u32 Z1575 32),Z5384,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2821,Z6925,Z2821,Z2821⟩,⟨Z3767,(R Z7346 u89 89),Z3767,Z3767⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4751,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1834,Z5674,Z1834,Z1834⟩,⟨Z3080,(R Z7033 u125 125),Z3080,Z3080⟩,⟨Z3991,Z7454,Z3991,Z3991⟩⟩⟩,⟨⟨⟨Z181,Z4210,(R Z7615 u83 83),Z181⟩,⟨(R u32 Z1218 32),Z5005,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2159 u44 44),(R (R Z6753 u74 74) u89 89),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3430,(R Z7162 u125 125),Z3430,Z3430⟩⟩,⟨⟨Z382,Z4418,Z7791,Z382⟩,⟨(R u96 Z1440 96),Z5216,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2408 48),Z6849,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3637,(R Z7262 u74 74),Z3637,Z3637⟩⟩,⟨⟨Z651,Z4594,Z651,Z651⟩,⟨(R u96 Z1607 96),Z5436,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z6946 u83 83),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩,⟨Z3829,Z7368,Z3829,Z3829⟩⟩,⟨⟨Z992,Z4798,Z992,Z992⟩,⟨(R u101 Z1899 101),Z6039,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z3131 u57 57),Z7053,(R Z3131 u57 57),(R Z3131 u57 57)⟩,⟨Z4027,(R Z7491 u83 83),Z4027,Z4027⟩⟩⟩,⟨⟨⟨Z251,Z4254,(R Z7693 u89 89),Z251⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5069,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2212 u44 44),Z6775,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3458,(R Z7188 u74 74),Z3458,Z3458⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4466,Z7849,(R (R Z483 u2 2) u9 9)⟩,⟨(R u21 Z1484 21),Z5261,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2645,(R Z6882 u125 125),Z2645,Z2645⟩,⟨Z3677,(R (R Z7292 u74 74) u125 125),Z3677,Z3677⟩⟩,⟨⟨Z705,Z4662,Z705,Z705⟩,⟨(R u96 Z1652 96),Z5511,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2993 u114 114),(R Z6968 u83 83),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3860,Z7401,Z3860,Z3860⟩⟩,⟨⟨(R u21 Z1044 21),Z4907,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u118 Z1969 118),Z6313,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7075,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨Z4074,Z7522,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4314,(R Z7721 u89 89),(R Z294 u69 69)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5126,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6795 u89 89),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3503,(R Z7209 u74 74),Z3503,Z3503⟩⟩,⟨⟨(R Z559 u67 67),Z4510,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1533 32),Z5353,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u118 Z2774 118),(R (R Z6904 u74 74) u83 83),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3719,Z7314,Z3719,Z3719⟩⟩,⟨⟨Z761,Z4718,Z761,Z761⟩,⟨(R (R Z1762 u97 97) u114 114),Z5610,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z3031,Z6999,Z3031,Z3031⟩,⟨Z3881,(R (R Z7422 u83 83) u125 125),Z3881,Z3881⟩⟩,⟨⟨(R u21 Z1096 21),Z4930,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u48 Z2038 48),Z6557,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3324,(R Z7098 u83 83),Z3324,Z3324⟩,⟨Z4122,Z7550,Z4122,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4167,(R Z7590 u83 83),Z141⟩,⟨(R (R Z1196 u83 83) u85 85),Z4980,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R Z2133 u97 97),(R Z6737 u89 89),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3392,Z7135,Z3392,Z3392⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4383,Z7763,(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5198,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2352 48),(R Z6832 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3575,(R (R Z7246 u74 74) u89 89),Z3575,Z3575⟩⟩,⟨⟨Z632,Z4559,Z632,Z632⟩,⟨(R u32 Z1579 32),Z5407,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z6931 u125 125),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3774,(R (R Z7352 u89 89) u125 125),Z3774,Z3774⟩⟩,⟨⟨Z930,Z4771,Z930,Z930⟩,⟨(R Z1844 u44 44),Z5719,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u108 Z3092 108),(R Z7038 u74 74),(R u108 Z3092 108),(R u108 Z3092 108)⟩,⟨Z3999,Z7468,Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4222,(R Z7620 u83 83),(R Z188 u67 67)⟩,⟨(R u96 Z1232 96),Z5021,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2170,(R Z6760 u74 74),Z2170,Z2170⟩,⟨Z3436,(R Z7171 u125 125),Z3436,Z3436⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4430,(R Z7796 u125 125),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1450 96),Z5224,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2456 48),(R Z6855 u125 125),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3644,(R Z7275 u74 74),Z3644,Z3644⟩⟩,⟨⟨(R Z665 u69 69),Z4627,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1630 32),Z5440,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2946,Z6952,Z2946,Z2946⟩,⟨Z3842,Z7381,Z3842,Z3842⟩⟩,⟨⟨Z1005,Z4816,Z1005,Z1005⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6065,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R Z3182 u54 54),Z7058,(R Z3182 u54 54),(R Z3182 u54 54)⟩,⟨Z4039,(R Z7497 u83 83),Z4039,Z4039⟩⟩⟩,⟨⟨⟨Z263,Z4266,(R Z7698 u89 89),Z263⟩,⟨Z1310,Z5073,Z1310,Z1310⟩,⟨(R u108 Z2218 108),Z6779,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3464,(R Z7193 u74 74),Z3464,Z3464⟩⟩,⟨⟨Z519,Z4474,Z519,Z519⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5317,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6886,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3684,Z7297,Z3684,Z3684⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4671,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5536,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2998 u114 114),(R Z6983 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z3864,Z7407,Z3864,Z3864⟩⟩,⟨⟨(R u21 Z1051 21),Z4913,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z1999 u37 37),Z6365,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7082 u83 83),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩,⟨Z4086,Z7528,Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4326,(R Z7730 u89 89),(R Z298 u69 69)⟩,⟨Z1371,Z5131,Z1371,Z1371⟩,⟨(R u112 (R u108 Z2281 108) 112),Z6800,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3515,(R (R Z7214 u74 74) u125 125),Z3515,Z3515⟩⟩,⟨⟨(R Z564 u67 67),Z4518,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1547 96),Z5362,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z6910 u74 74),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,⟨Z3733,(R Z7319 u125 125),Z3733,Z3733⟩⟩,⟨⟨(R Z771 u80 80),Z4730,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5619,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z3038,Z7005,Z3038,Z3038⟩,⟨Z3885,(R Z7438 u89 89),Z3885,Z3885⟩⟩,⟨⟨Z1112,Z4939,Z1112,Z1112⟩,⟨(R u48 Z2045 48),Z6713,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3328,(R Z7104 u83 83),Z3328,Z3328⟩,⟨Z4131,(R Z7556 u125 125),Z4131,Z4131⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4142,(R Z7565 u125 125),(R u65 Z21 65)⟩,⟨(R Z1142 u85 85),Z4951,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2084,(R Z6718 u83 83),Z2084,Z2084⟩,⟨Z3339,(R Z7121 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z314,Z4342,Z7737,Z314⟩,⟨Z1378,Z5147,Z1378,Z1378⟩,⟨Z2295,(R (R Z6807 u83 83) u89 89),Z2295,Z2295⟩,⟨Z3524,(R (R Z7221 u74 74) u83 83),Z3524,Z3524⟩⟩,⟨⟨(R Z588 u44 44),Z4527,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1558 96),Z5371,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2795,(R (R Z6916 u74 74) u125 125),Z2795,Z2795⟩,⟨Z3759,(R Z7326 u83 83),Z3759,Z3759⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4737,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5654,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R Z3051 u115 115),Z7018,(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z3975,Z7444,Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4187,(R (R Z7596 u83 83) u125 125),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1203 32),Z4990,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2143,Z6744,Z2143,Z2143⟩,⟨Z3412,Z7142,Z3412,Z3412⟩⟩,⟨⟨Z356,Z4398,Z7778,Z356⟩,⟨(R u32 Z1420 32),Z5208,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2363 48),(R (R Z6838 u89 89) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3616,(R Z7253 u74 74),Z3616,Z3616⟩⟩,⟨⟨(R Z640 u9 9),Z4574,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1600 96),Z5423,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2861 u54 54),Z6937,(R Z2861 u54 54),(R Z2861 u54 54)⟩,⟨Z3820,Z7359,Z3820,Z3820⟩⟩,⟨⟨Z941,Z4778,Z941,Z941⟩,⟨(R u108 Z1853 108),Z5773,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z3109,(R Z7044 u74 74),Z3109,Z3109⟩,⟨Z4014,(R Z7478 u125 125),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4234,(R (R Z7629 u83 83) u125 125),(R u1 Z195 1)⟩,⟨(R u96 Z1242 96),Z5055,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2203,Z6765,Z2203,Z2203⟩,⟨Z3446,(R Z7178 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4446,(R Z7829 u125 125),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1458 96),Z5236,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2469 48),Z6870,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3652,(R Z7281 u74 74),Z3652,Z3652⟩⟩,⟨⟨Z676,Z4642,Z676,Z676⟩,⟨(R u32 Z1639 32),Z5447,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6958 u125 125),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3853,Z7393,Z3853,Z3853⟩⟩,⟨⟨Z1034,Z4840,Z1034,Z1034⟩,⟨(R (R Z1945 u37 37) u54 54),(R Z6205 u74 74),(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨Z3222,Z7065,Z3222,Z3222⟩,⟨Z4055,(R Z7513 u89 89),Z4055,Z4055⟩⟩⟩,⟨⟨⟨Z284,Z4282,(R (R Z7704 u89 89) u125 125),Z284⟩,⟨Z1316,Z5087,Z1316,Z1316⟩,⟨Z2229,Z6786,Z2229,Z2229⟩,⟨Z3491,(R Z7200 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4490,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5341,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2675 u114 114) u115 115),Z6892,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3701,Z7305,Z3701,Z3701⟩⟩,⟨⟨Z738,Z4690,Z738,Z738⟩,⟨(R (R Z1736 u2 2) u50 50),Z5587,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z3018,(R Z6990 u89 89),Z3018,Z3018⟩,⟨Z3872,(R Z7413 u83 83),Z3872,Z3872⟩⟩,⟨⟨(R u21 Z1062 21),Z4921,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R u101 Z2015 101),(R Z6409 u83 83),(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z3317,Z7089,Z3317,Z3317⟩,⟨Z4102,Z7535,Z4102,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4151,(R (R Z7581 u83 83) u89 89),(R u65 Z62 65)⟩,⟨(R u21 Z1160 21),Z4957,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2110,Z6725,Z2110,Z2110⟩,⟨Z3372,(R Z7126 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R Z323 u3 3),Z4358,Z7748,(R Z323 u3 3)⟩,⟨Z1396,Z5164,Z1396,Z1396⟩,⟨(R Z2317 u37 37),(R Z6812 u83 83),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3555,(R (R (R Z7226 u74 74) u83 83) u125 125),Z3555,Z3555⟩⟩,⟨⟨(R u108 Z600 108),Z4538,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1572,Z5376,Z1572,Z1572⟩,⟨(R Z2808 u51 51),(R Z6921 u89 89),(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3763,(R (R Z7331 u83 83) u125 125),Z3763,Z3763⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4741,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,Z5671,Z1822,Z1822⟩,⟨(R Z3075 u44 44),Z7024,(R Z3075 u44 44),(R Z3075 u44 44)⟩,⟨Z3983,Z7450,Z3983,Z3983⟩⟩⟩,⟨⟨⟨Z178,Z4199,(R Z7603 u83 83),Z178⟩,⟨(R u32 Z1212 32),Z4996,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2156,(R Z6749 u74 74),Z2156,Z2156⟩,⟨Z3424,Z7155,Z3424,Z3424⟩⟩,⟨⟨Z378,Z4410,Z7783,Z378⟩,⟨(R u32 Z1430 32),Z5213,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2405 48),Z6844,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3620,(R Z7258 u74 74),Z3620,Z3620⟩⟩,⟨⟨Z647,Z4582,Z647,Z647⟩,⟨(R u96 Z1604 96),Z5433,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u118 Z2867 118),Z6943,(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3825,Z7364,Z3825,Z3825⟩⟩,⟨⟨Z989,Z4789,Z989,Z989⟩,⟨Z1860,(R Z5977 u83 83),Z1860,Z1860⟩,⟨(R Z3126 u57 57),(R Z7050 u74 74),(R Z3126 u57 57),(R Z3126 u57 57)⟩,⟨Z4022,(R Z7487 u125 125),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4246,(R Z7688 u89 89),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1255,Z5063,Z1255,Z1255⟩,⟨Z2209,Z6770,Z2209,Z2209⟩,⟨Z3454,(R Z7185 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z478,Z4458,Z7838,Z478⟩,⟨(R u21 Z1477 21),Z5249,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u113 Z2519 113),Z6878,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3660,(R (R Z7289 u74 74) u125 125),Z3660,Z3660⟩⟩,⟨⟨Z694,Z4651,Z694,Z694⟩,⟨(R u96 Z1645 96),Z5492,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2984,(R Z6964 u83 83),Z2984,Z2984⟩,⟨Z3857,(R Z7397 u125 125),Z3857,Z3857⟩⟩,⟨⟨(R Z1038 u83 83),Z4904,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R u118 (R u101 Z1956 101) 118),Z6253,(R u118 (R u101 Z1956 101) 118),(R u118 (R u101 Z1956 101) 118)⟩,⟨Z3235,(R Z7069 u83 83),Z3235,Z3235⟩,⟨Z4067,(R Z7519 u89 89),Z4067,Z4067⟩⟩⟩,⟨⟨⟨Z289,Z4298,(R (R Z7717 u89 89) u125 125),Z289⟩,⟨(R (R Z1354 u74 74) u89 89),Z5118,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2241 u111 111),Z6791,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3498,(R Z7205 u74 74),Z3498,Z3498⟩⟩,⟨⟨Z548,Z4503,Z548,Z548⟩,⟨(R u32 Z1530 32),Z5346,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u49 Z2692 49),(R Z6901 u74 74),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3708,Z7310,Z3708,Z3708⟩⟩,⟨⟨Z747,Z4706,Z747,Z747⟩,⟨(R (R Z1759 u97 97) u114 114),Z5592,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z3026,Z6995,Z3026,Z3026⟩,⟨Z3876,(R Z7419 u83 83),Z3876,Z3876⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z4926,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6535,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3321,(R Z7094 u125 125),Z3321,Z3321⟩,⟨Z4114,Z7546,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4159,(R (R Z7586 u83 83) u89 89),(R u65 Z68 65)⟩,⟨Z1184,Z4969,Z1184,Z1184⟩,⟨Z2128,Z6732,Z2128,Z2128⟩,⟨Z3384,Z7131,Z3384,Z3384⟩⟩,⟨⟨Z336,Z4378,Z7755,Z336⟩,⟨(R Z1409 u89 89),Z5181,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R Z6817 u83 83) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3561,(R (R Z7242 u74 74) u89 89),Z3561,Z3561⟩⟩,⟨⟨Z621,Z4546,Z621,Z621⟩,⟨(R u32 Z1576 32),Z5389,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2822,Z6928,Z2822,Z2822⟩,⟨Z3769,(R Z7349 u89 89),Z3769,Z3769⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4768,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1840 u44 44),Z5679,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u108 Z3081 108),(R Z7035 u125 125),(R u108 Z3081 108),(R u108 Z3081 108)⟩,⟨Z3994,Z7455,Z3994,Z3994⟩⟩⟩,⟨⟨⟨Z184,Z4211,(R Z7616 u83 83),Z184⟩,⟨(R u32 Z1219 32),Z5012,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2162 u44 44),(R Z6754 u74 74),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3432,Z7167,Z3432,Z3432⟩⟩,⟨⟨Z391,Z4422,Z7792,Z391⟩,⟨(R u96 Z1444 96),Z5217,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2409 48),Z6850,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3639,(R Z7263 u74 74),Z3639,Z3639⟩⟩,⟨⟨Z654,Z4598,Z654,Z654⟩,⟨(R u96 Z1608 96),Z5437,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2921 113),(R Z6948 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3830,(R Z7369 u125 125),Z3830,Z3830⟩⟩,⟨⟨Z993,Z4800,Z993,Z993⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z6045,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z3158,Z7054,Z3158,Z3158⟩,⟨Z4030,(R Z7492 u83 83),Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z257,Z4258,(R Z7694 u89 89),Z257⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5070,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2214 u44 44),Z6776,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3460,(R (R Z7189 u74 74) u83 83),Z3460,Z3460⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4467,(R Z7850 u125 125),(R (R Z484 u2 2) u9 9)⟩,⟨Z1485,Z5266,Z1485,Z1485⟩,⟨Z2646,(R Z6883 u125 125),Z2646,Z2646⟩,⟨Z3680,Z7293,Z3680,Z3680⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4663,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5512,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2994 u114 114),(R Z6969 u83 83),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3861,Z7402,Z3861,Z3861⟩⟩,⟨⟨(R u21 Z1045 21),Z4910,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1977,(R Z6357 u89 89),Z1977,Z1977⟩,⟨(R (R Z3259 u125 125) u128 128),Z7078,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,⟨Z4078,Z7524,Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4315,(R (R Z7722 u89 89) u125 125),(R Z295 u69 69)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5127,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6796,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3505,(R Z7211 u74 74),Z3505,Z3505⟩⟩,⟨⟨(R Z560 u67 67),Z4511,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1534 32),Z5354,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u118 Z2775 118),(R (R Z6906 u74 74) u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3721,Z7316,Z3721,Z3721⟩⟩,⟨⟨Z762,Z4722,Z762,Z762⟩,⟨(R (R Z1763 u97 97) u114 114),Z5611,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z3032,(R Z7000 u125 125),Z3032,Z3032⟩,⟨Z3882,(R Z7434 u89 89),Z3882,Z3882⟩⟩,⟨⟨(R u21 Z1100 21),Z4931,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u48 Z2039 48),Z6561,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3325,(R Z7100 u83 83),Z3325,Z3325⟩,⟨Z4123,(R Z7551 u125 125),Z4123,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4175,(R Z7591 u83 83),Z158⟩,⟨(R (R Z1197 u83 83) u85 85),Z4981,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R Z2134 u97 97),Z6738,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3394,(R Z7136 u125 125),Z3394,Z3394⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4386,Z7764,(R (R Z349 u67 67) u69 69)⟩,⟨Z1413,Z5200,Z1413,Z1413⟩,⟨(R u48 Z2359 48),(R Z6833 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3579,(R (R (R Z7247 u74 74) u89 89) u125 125),Z3579,Z3579⟩⟩,⟨⟨Z633,Z4562,Z633,Z633⟩,⟨(R u32 Z1580 32),Z5416,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2835 u115 115) u117 117),Z6932,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3793,Z7353,Z3793,Z3793⟩⟩,⟨⟨(R Z931 u114 114),Z4773,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u108 Z1846 108),Z5724,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u108 Z3094 108),(R Z7039 u74 74),(R u108 Z3094 108),(R u108 Z3094 108)⟩,⟨Z4002,Z7471,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4223,(R Z7621 u83 83),(R Z189 u67 67)⟩,⟨(R u96 Z1235 96),Z5022,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u108 Z2176 108),(R Z6761 u74 74),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3437,(R Z7173 u74 74),Z3437,Z3437⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4434,Z7819,(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1451 96),Z5225,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2460 48),Z6863,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3645,(R Z7276 u74 74),Z3645,Z3645⟩⟩,⟨⟨(R Z666 u69 69),Z4634,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1634 32),Z5441,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2958,Z6953,Z2958,Z2958⟩,⟨Z3847,(R Z7382 u125 125),Z3847,Z3847⟩⟩,⟨⟨Z1008,Z4817,Z1008,Z1008⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6077,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R Z3184 u54 54),Z7059,(R Z3184 u54 54),(R Z3184 u54 54)⟩,⟨Z4046,(R Z7498 u83 83),Z4046,Z4046⟩⟩⟩,⟨⟨⟨Z267,Z4270,(R Z7699 u89 89),Z267⟩,⟨Z1312,Z5078,Z1312,Z1312⟩,⟨(R u108 Z2219 108),(R Z6780 u83 83),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3465,(R Z7195 u74 74),Z3465,Z3465⟩⟩,⟨⟨Z522,Z4478,Z522,Z522⟩,⟨(R (R Z1515 u89 89) u125 125),Z5320,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6887,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3686,Z7298,Z3686,Z3686⟩⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z4674,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨Z1712,Z5541,Z1712,Z1712⟩,⟨Z2999,(R Z6985 u89 89),Z2999,Z2999⟩,⟨Z3866,Z7408,Z3866,Z3866⟩⟩,⟨⟨(R u21 Z1052 21),Z4914,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R Z2000 u37 37),Z6373,(R Z2000 u37 37),(R Z2000 u37 37)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7084 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,⟨Z4090,Z7529,Z4090,Z4090⟩⟩⟩,⟨⟨⟨Z300,Z4331,(R (R Z7731 u89 89) u125 125),Z300⟩,⟨Z1374,Z5132,Z1374,Z1374⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6802,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3517,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3517,Z3517⟩⟩,⟨⟨Z565,Z4519,Z565,Z565⟩,⟨(R u96 Z1548 96),Z5364,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z6911 u74 74),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨Z3739,(R (R Z7321 u83 83) u89 89),Z3739,Z3739⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4733,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5624,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z3044,Z7006,Z3044,Z3044⟩,⟨Z3886,(R Z7440 u89 89),Z3886,Z3886⟩⟩,⟨⟨(R Z1121 u54 54),Z4940,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2047 48),(R Z6714 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3331,(R Z7105 u83 83),Z3331,Z3331⟩,⟨Z4134,Z7561,Z4134,Z4134⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4146,(R Z7566 u125 125),(R u65 Z22 65)⟩,⟨Z1148,Z4953,Z1148,Z1148⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6720 u89 89),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3351,(R Z7122 u89 89),Z3351,Z3351⟩⟩,⟨⟨Z315,Z4346,Z7738,Z315⟩,⟨Z1380,Z5156,Z1380,Z1380⟩,⟨Z2301,(R Z6808 u83 83),Z2301,Z2301⟩,⟨Z3525,(R (R Z7223 u74 74) u83 83),Z3525,Z3525⟩⟩,⟨⟨(R Z590 u44 44),Z4530,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 Z1559 96),Z5372,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2796,Z6917,Z2796,Z2796⟩,⟨Z3760,(R Z7328 u83 83),Z3760,Z3760⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4738,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5663,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z3052,Z7019,Z3052,Z3052⟩,⟨Z3978,Z7446,Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4190,(R Z7598 u83 83),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1206 32),Z4992,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2144,Z6746,Z2144,Z2144⟩,⟨Z3417,(R Z7144 u125 125),Z3417,Z3417⟩⟩,⟨⟨Z365,Z4402,Z7779,Z365⟩,⟨(R u32 Z1424 32),Z5209,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2364 48),Z6839,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3617,(R Z7254 u74 74),Z3617,Z3617⟩⟩,⟨⟨(R Z643 u9 9),Z4575,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1601 96),Z5424,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2864 u54 54),Z6939,(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3821,Z7360,Z3821,Z3821⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4779,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1854,Z5796,Z1854,Z1854⟩,⟨Z3114,(R Z7046 u74 74),Z3114,Z3114⟩,⟨Z4015,Z7483,Z4015,Z4015⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4239,(R Z7630 u83 83),(R u1 Z199 1)⟩,⟨(R u96 Z1244 96),Z5057,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2204,(R Z6766 u83 83),Z2204,Z2204⟩,⟨Z3447,(R Z7179 u74 74),Z3447,Z3447⟩⟩,⟨⟨Z471,Z4447,(R Z7831 u125 125),Z471⟩,⟨Z1466,Z5237,Z1466,Z1466⟩,⟨(R u48 (R Z2471 u44 44) 48),Z6871,(R u48 (R Z2471 u44 44) 48),(R u48 (R Z2471 u44 44) 48)⟩,⟨Z3654,(R (R Z7282 u74 74) u125 125),Z3654,Z3654⟩⟩,⟨⟨Z680,Z4646,Z680,Z680⟩,⟨(R u32 Z1642 32),Z5472,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6960 u83 83) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3854,(R Z7394 u125 125),Z3854,Z3854⟩⟩,⟨⟨Z1035,Z4861,Z1035,Z1035⟩,⟨(R Z1946 u37 37),(R Z6221 u74 74),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z3223,Z7066,Z3223,Z3223⟩,⟨Z4058,(R Z7515 u89 89),Z4058,Z4058⟩⟩⟩,⟨⟨⟨Z286,Z4286,(R Z7714 u89 89),Z286⟩,⟨Z1317,Z5089,Z1317,Z1317⟩,⟨Z2230,Z6787,Z2230,Z2230⟩,⟨Z3493,(R (R Z7201 u74 74) u125 125),Z3493,Z3493⟩⟩,⟨⟨Z541,Z4494,Z541,Z541⟩,⟨(R u32 Z1521 32),Z5342,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2676 u114 114) u115 115),Z6894,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3703,(R Z7306 u125 125),Z3703,Z3703⟩⟩,⟨⟨Z739,Z4691,Z739,Z739⟩,⟨(R (R Z1737 u2 2) u50 50),Z5588,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6991 u89 89) u125 125),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3873,(R Z7414 u83 83),Z3873,Z3873⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4922,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u101 Z2016 101),(R Z6411 u83 83),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z3318,Z7091,Z3318,Z3318⟩,⟨Z4107,Z7536,Z4107,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4154,(R (R Z7582 u83 83) u89 89),(R u65 Z64 65)⟩,⟨(R u21 Z1161 21),Z4959,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2116,Z6727,Z2116,Z2116⟩,⟨Z3375,(R (R Z7127 u89 89) u125 125),Z3375,Z3375⟩⟩,⟨⟨(R Z326 u3 3),Z4366,Z7750,(R Z326 u3 3)⟩,⟨Z1405,Z5172,Z1405,Z1405⟩,⟨Z2318,(R Z6814 u83 83),Z2318,Z2318⟩,⟨Z3557,(R (R Z7238 u74 74) u89 89),Z3557,Z3557⟩⟩,⟨⟨(R u108 Z601 108),Z4539,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u32 Z1573 32),Z5381,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2810 u51 51),Z6922,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3764,(R Z7343 u89 89),Z3764,Z3764⟩⟩,⟨⟨Z883,Z4742,Z883,Z883⟩,⟨Z1825,Z5672,Z1825,Z1825⟩,⟨(R Z3077 u44 44),Z7025,(R Z3077 u44 44),(R Z3077 u44 44)⟩,⟨Z3986,Z7451,Z3986,Z3986⟩⟩⟩,⟨⟨⟨Z179,Z4202,(R (R Z7604 u83 83) u125 125),Z179⟩,⟨(R u32 Z1215 32),Z5001,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2157 u44 44),(R Z6750 u74 74),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3427,Z7159,Z3427,Z3427⟩⟩,⟨⟨Z379,Z4411,Z7785,Z379⟩,⟨(R u32 Z1431 32),Z5214,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2406 48),Z6846,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3632,(R Z7259 u74 74),Z3632,Z3632⟩⟩,⟨⟨Z648,Z4586,Z648,Z648⟩,⟨(R u96 Z1605 96),Z5434,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u118 Z2870 118),Z6944,(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z3826,Z7366,Z3826,Z3826⟩⟩,⟨⟨Z990,Z4790,Z990,Z990⟩,⟨(R u108 Z1864 108),(R Z5979 u83 83),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z3127 u57 57),(R Z7051 u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩,⟨Z4023,(R Z7488 u125 125),Z4023,Z4023⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4250,(R Z7690 u89 89),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5064,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2210 u44 44),Z6772,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3455,(R Z7186 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4459,(R Z7839 u125 125),(R (R Z480 u2 2) u9 9)⟩,⟨(R u21 Z1481 21),Z5258,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R Z6880 u125 125),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,⟨Z3672,(R Z7290 u74 74),Z3672,Z3672⟩⟩,⟨⟨Z695,Z4658,Z695,Z695⟩,⟨(R u96 Z1648 96),Z5493,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2985,(R Z6965 u83 83),Z2985,Z2985⟩,⟨Z3858,(R Z7398 u83 83),Z3858,Z3858⟩⟩,⟨⟨(R Z1039 u83 83),Z4905,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R u101 Z1957 101),Z6255,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z3236,(R Z7071 u89 89),Z3236,Z3236⟩,⟨Z4070,(R Z7520 u89 89),Z4070,Z4070⟩⟩⟩,⟨⟨⟨Z291,Z4302,(R Z7719 u89 89),Z291⟩,⟨(R Z1355 u89 89),Z5120,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z6792 u125 125),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3500,(R Z7206 u74 74),Z3500,Z3500⟩⟩,⟨⟨Z550,Z4506,Z550,Z550⟩,⟨(R u32 Z1531 32),Z5351,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z6902 u74 74),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3715,Z7311,Z3715,Z3715⟩⟩,⟨⟨Z748,Z4707,Z748,Z748⟩,⟨(R Z1760 u97 97),Z5597,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z3028,Z6997,Z3028,Z3028⟩,⟨Z3878,(R Z7420 u83 83),Z3878,Z3878⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z4927,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u48 Z2032 48),Z6541,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3322,(R (R Z7096 u83 83) u89 89),Z3322,Z3322⟩,⟨Z4118,Z7548,Z4118,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4162,(R (R (R Z7587 u83 83) u89 89) u125 125),(R u65 Z71 65)⟩,⟨Z1194,Z4970,Z1194,Z1194⟩,⟨(R Z2130 u97 97),Z6734,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3385,Z7133,Z3385,Z3385⟩⟩,⟨⟨Z346,Z4379,Z7757,Z346⟩,⟨(R (R Z1410 u83 83) u89 89),Z5194,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2349 48),(R Z6829 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3566,(R (R Z7244 u74 74) u89 89),Z3566,Z3566⟩⟩,⟨⟨Z622,Z4550,Z622,Z622⟩,⟨(R u32 Z1577 32),Z5397,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2823,Z6929,Z2823,Z2823⟩,⟨Z3771,(R Z7350 u89 89),Z3771,Z3771⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4769,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1842 u44 44),Z5687,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u108 Z3086 108),(R Z7036 u125 125),(R u108 Z3086 108),(R u108 Z3086 108)⟩,⟨Z3995,Z7459,Z3995,Z3995⟩⟩⟩,⟨⟨⟨Z185,Z4214,(R (R Z7617 u83 83) u125 125),Z185⟩,⟨(R u32 Z1221 32),Z5014,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u108 Z2164 108),(R Z6755 u74 74),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3433,Z7168,Z3433,Z3433⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4426,(R Z7793 u125 125),(R (R Z401 u80 80) u104 104)⟩,⟨(R u96 Z1445 96),Z5220,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2410 48),Z6853,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3641,(R (R Z7264 u74 74) u125 125),Z3641,Z3641⟩⟩,⟨⟨Z657,Z4618,Z657,Z657⟩,⟨Z1624,Z5438,Z1624,Z1624⟩,⟨(R u113 Z2927 113),Z6949,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3831,Z7377,Z3831,Z3831⟩⟩,⟨⟨Z996,Z4801,Z996,Z996⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6061,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z3165,(R Z7055 u83 83),Z3165,Z3165⟩,⟨Z4035,(R Z7494 u83 83),Z4035,Z4035⟩⟩⟩,⟨⟨⟨Z261,Z4259,(R Z7695 u89 89),Z261⟩,⟨Z1307,Z5071,Z1307,Z1307⟩,⟨Z2215,Z6777,Z2215,Z2215⟩,⟨Z3462,(R (R Z7191 u74 74) u89 89),Z3462,Z3462⟩⟩,⟨⟨Z512,Z4470,(R Z7851 u125 125),Z512⟩,⟨(R u21 Z1486 21),Z5314,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2647,(R Z6884 u74 74),Z2647,Z2647⟩,⟨Z3682,(R Z7294 u83 83),Z3682,Z3682⟩⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z4666,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5514,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2996 u114 114),(R (R Z6970 u83 83) u125 125),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3862,Z7404,Z3862,Z3862⟩⟩,⟨⟨(R u21 Z1046 21),Z4911,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1996,(R Z6359 u89 89),Z1996,Z1996⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7079,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨Z4079,Z7525,Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4318,(R Z7728 u89 89),(R Z296 u69 69)⟩,⟨Z1360,Z5128,Z1360,Z1360⟩,⟨(R u112 (R u108 Z2279 108) 112),Z6797,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3506,(R Z7212 u74 74),Z3506,Z3506⟩⟩,⟨⟨(R Z562 u67 67),Z4514,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1535 32),Z5356,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u118 Z2776 118),(R Z6907 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3722,Z7317,Z3722,Z3722⟩⟩,⟨⟨Z764,Z4726,Z764,Z764⟩,⟨Z1765,Z5616,Z1765,Z1765⟩,⟨Z3035,Z7002,Z3035,Z3035⟩,⟨Z3883,(R Z7435 u89 89),Z3883,Z3883⟩⟩,⟨⟨(R u21 Z1101 21),Z4935,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2041 48),Z6641,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3326,(R Z7101 u83 83),Z3326,Z3326⟩,⟨Z4126,Z7553,Z4126,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4178,(R Z7593 u83 83),Z159⟩,⟨(R Z1198 u85 85),Z4982,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2135 u97 97),Z6739,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3395,Z7138,Z3395,Z3395⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4387,(R Z7765 u125 125),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1414 32),Z5202,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2360 48),(R Z6835 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3613,(R Z7248 u74 74),Z3613,Z3613⟩⟩,⟨⟨Z634,Z4563,Z634,Z634⟩,⟨(R u32 Z1581 32),Z5418,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6933 u83 83),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3794,Z7355,Z3794,Z3794⟩⟩,⟨⟨(R Z932 u114 114),Z4774,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1847,Z5732,Z1847,Z1847⟩,⟨(R u108 Z3098 108),(R (R Z7040 u74 74) u83 83),(R u108 Z3098 108),(R u108 Z3098 108)⟩,⟨Z4006,Z7472,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4226,(R (R Z7622 u83 83) u125 125),(R Z190 u67 67)⟩,⟨(R u96 Z1236 96),Z5028,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6762 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3439,(R Z7174 u74 74),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z443 65),Z4438,Z7820,(R u65 Z443 65)⟩,⟨(R u96 Z1452 96),Z5226,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2462 48),Z6865,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3647,(R (R Z7277 u74 74) u125 125),Z3647,Z3647⟩⟩,⟨⟨(R Z669 u69 69),Z4635,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1636 32),Z5442,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2959,Z6955,Z2959,Z2959⟩,⟨Z3848,Z7386,Z3848,Z3848⟩⟩,⟨⟨Z1014,Z4826,Z1014,Z1014⟩,⟨Z1924,Z6129,Z1924,Z1924⟩,⟨(R u118 Z3202 118),Z7061,(R u118 Z3202 118),(R u118 Z3202 118)⟩,⟨Z4050,(R Z7499 u83 83),Z4050,Z4050⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4271,(R Z7701 u89 89),(R Z268 u2 2)⟩,⟨Z1313,Z5079,Z1313,Z1313⟩,⟨(R u108 Z2223 108),(R Z6782 u89 89),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3467,(R Z7196 u74 74),Z3467,Z3467⟩⟩,⟨⟨Z531,Z4482,Z531,Z531⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5321,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨Z2672,(R Z6888 u83 83),Z2672,Z2672⟩,⟨Z3688,Z7301,Z3688,Z3688⟩⟩,⟨⟨Z724,Z4678,Z724,Z724⟩,⟨Z1723,Z5544,Z1723,Z1723⟩,⟨Z3005,(R Z6986 u89 89),Z3005,Z3005⟩,⟨Z3868,Z7409,Z3868,Z3868⟩⟩,⟨⟨(R u21 Z1056 21),Z4915,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R Z2001 u37 37),Z6389,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7085,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,⟨Z4091,(R Z7530 u125 125),Z4091,Z4091⟩⟩⟩,⟨⟨⟨Z308,Z4334,(R (R Z7732 u89 89) u125 125),Z308⟩,⟨Z1375,Z5137,Z1375,Z1375⟩,⟨(R u112 (R u108 Z2286 108) 112),Z6803,(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,⟨Z3519,(R (R Z7217 u74 74) u83 83),Z3519,Z3519⟩⟩,⟨⟨Z567,Z4522,Z567,Z567⟩,⟨(R u96 Z1549 96),Z5366,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z6913 u74 74),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,⟨Z3741,(R Z7322 u83 83),Z3741,Z3741⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4734,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5632,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R Z3046 u115 115),Z7007,(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z3907,(R Z7441 u89 89),Z3907,Z3907⟩⟩,⟨⟨(R u118 Z1137 118),Z4942,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2048 48),Z6715,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3333,(R (R Z7106 u83 83) u125 125),Z3333,Z3333⟩,⟨Z4135,Z7562,Z4135,Z4135⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35285 ok35285)
