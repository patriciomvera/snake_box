import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30311 : Store4 := (node (node (node (node (node (node (lf 17314627618) (lf 783709901133471768) (lf 9002902910864219226148) (lf 17314627618)) (node (lf 16174686377) (lf 9150404802561591132190) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771155) (lf 891801246435426318) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641238713) (lf 13556596744) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 26939175854093) (lf 963865983540813870) (lf 945866977925742642) (lf 26939175854093)) (node (lf 4094009373) (lf 7822338316140471222316) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 1044925284308811812) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 9076689873965052117004) (lf 3227907) (lf 3227907))) (node (node (lf 14832345243) (lf 1144050653250650179) (lf 127556637229126) (lf 14832345243)) (node (lf 1459208065542299714) (lf 8043735281518988918842) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1777873) (lf 141303753916484) (lf 1777873) (lf 1777873)) (node (lf 3326259) (lf 111060204470286) (lf 3326259) (lf 3326259))) (node (node (lf 100617059360903) (lf 7600977376260437671960) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912724082829) (lf 141303619682337) (lf 114912724082829) (lf 114912724082829)) (node (lf 140753663492272) (lf 78069889089544) (lf 140753663492272) (lf 140753663492272)) (node (lf 3309933) (lf 1126010965704917014) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1188989886728896521) (lf 918820090991108124) (lf 137449960325156) (lf 1188989886728896521)) (node (lf 1499191) (lf 8855355976573503766558) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 91270269943830) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139105067229371) (lf 16778215432) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 14295474309) (lf 1144014369366499382) (lf 16375513138) (lf 14295474309)) (node (lf 4228341791) (lf 7896134300734210031662) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 909818394999078950) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 9224479999337111142412) (lf 3293449) (lf 3293449))) (node (node (lf 122608365592731) (lf 8855148803294062952464) (lf 9076843030437243453514) (lf 122608365592731)) (node (lf 127008023109831) (lf 9371909869724328706120) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547813) (lf 111061479817290) (lf 16443547813) (lf 16443547813)) (node (lf 3293509) (lf 1125977980356362254) (lf 3293509) (lf 3293509))) (node (node (lf 128104447402149) (lf 9297870667660967264284) (lf 128104447402149) (lf 128104447402149)) (node (lf 122609439694991) (lf 141300532297736) (lf 122609439694991) (lf 122609439694991)) (node (lf 1675405039931916340) (lf 180232) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3277175) (lf 1108019656671526934) (lf 3277175) (lf 3277175)))) (node (node (node (lf 112711552835717) (lf 981871586225709086) (lf 111061815083046) (lf 112711552835717)) (node (lf 8120639543) (lf 7379481348182792060968) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 141303619682326) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658288700) (lf 1098955282677153804) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 1080976068271767587) (lf 1098989367538040900) (lf 1253401)) (node (lf 17114325151) (lf 9371864822732938641460) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 10805084210) (lf 6376087583) (lf 6376087583)) (node (lf 3424537) (lf 8560027918612425900046) (lf 3424537) (lf 3424537))) (node (node (lf 319523) (lf 7600959357463881646096) (lf 137453047332946) (lf 319523)) (node (lf 99135754491495030974873608) (lf 9372026965513663807564) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 132506789404873) (lf 1157562557281550418) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162451) (lf 1098968476816801814) (lf 3162451) (lf 3162451))) (node (node (lf 1417261) (lf 8855274910680699322396) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 725157614727577612) (lf 5436416017) (lf 5436416017)) (node (lf 9298276040562678857908) (lf 11006148616) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3416479) (lf 8560181047596826542106) (lf 3416479) (lf 3416479)))) (node (node (node (lf 96216999387271) (lf 1080956277062393896) (lf 9224480013630762303526) (lf 96216999387271)) (node (lf 1531963) (lf 9371864816135868874792) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1157552657918656538) (lf 1794139) (lf 1794139)) (node (lf 9445881521099733975230) (lf 909804095509250060) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 120409073885339) (lf 1144030862041055299) (lf 16778215492) (lf 120409073885339)) (node (lf 2105529) (lf 9371873831031705026614) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 137449758998578) (lf 17114587295) (lf 17114587295)) (node (lf 3227941) (lf 891790796243107854) (lf 3227941) (lf 3227941))) (node (node (lf 1026919682631073957) (lf 7526983234382605828120) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12175328513094859710530) (lf 9298140915524447191126) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 68727060930667) (lf 16778535034) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473761) (lf 134148203773974) (lf 3473761) (lf 3473761))) (node (node (lf 105015105872015) (lf 6862945487022662680606) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410953392339) (lf 88520082161676) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310323383) (lf 137447141163016) (lf 140204310323383) (lf 140204310323383)) (node (lf 774698303698001936) (lf 8560036937906308562980) (lf 774698303698001936) (lf 774698303698001936))))) (node (node (node (node (lf 13020217476) (lf 918817891967852568) (lf 909817291930681380) (lf 13020217476)) (node (lf 1378133375302656034) (lf 7527109338470707314718) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16443416787) (lf 1157540562485264398) (lf 16443416787) (lf 16443416787)) (node (lf 9445854496202495295672) (lf 115455969345544) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 82209907429036952849072136) (lf 1144009971319988270) (lf 1098989367538040882) (lf 82209907429036952849072136)) (node (lf 12685107373) (lf 9371864818334892130348) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855771) (lf 11007172644) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293443) (lf 9002920912068589207564) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939724) (lf 7526956208386795044880) (lf 1107994367904022598) (lf 8117414157133615939724)) (node (lf 47834058006599) (lf 8855419042361449857082) (lf 47834058006599) (lf 47834058006599)) (node (lf 1712289) (lf 1157536168196784198) (lf 1712289) (lf 1712289)) (node (lf 3350935) (lf 8560235084195285319694) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981531660455) (lf 9372062965723380514840) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 990906280989769868) (lf 141296639508488) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846332147) (lf 1044913185854963720) (lf 16846332147) (lf 16846332147)) (node (lf 3408241) (lf 127550597431318) (lf 3408241) (lf 3408241)))) (node (node (node (lf 42333143965709) (lf 783713199668355102) (lf 91264028917798) (lf 42333143965709)) (node (lf 65424633258007) (lf 9371873817837565493278) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976631495) (lf 10805084182) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144052860663513306) (lf 7748272099076415275020) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 116558702772356) (lf 981891933633462330) (lf 909835981346619460) (lf 116558702772356)) (node (lf 8523341879) (lf 9371909855430677545006) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 1157552658723962918) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 1044913185855029262) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140627843104910) (lf 7895963147455695224848) (lf 1107996566927278154) (lf 8191210140627843104910)) (node (lf 7896134315035445444742) (lf 9372081006510169096264) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257831) (lf 1157559258209747018) (lf 15638257831) (lf 15638257831)) (node (lf 3260743) (lf 9076897040647423164430) (lf 3260743) (lf 3260743))) (node (node (lf 128105521160357) (lf 9371702679952213475356) (lf 128105521160357) (lf 128105521160357)) (node (lf 936862535504150670) (lf 141301337702408) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104933028053) (lf 84665750994952) (lf 139104933028053) (lf 139104933028053)) (node (lf 3408249) (lf 84666959151130) (lf 3408249) (lf 3408249)))) (node (node (node (lf 918828892453732493) (lf 1116979577060089886) (lf 1044926380263669798) (lf 918828892453732493)) (node (lf 8120639529) (lf 7527091329569755938856) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 141304022384662) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345000124) (lf 7305604284502109274124) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118759605141657) (lf 1135019264605519939) (lf 1108000964973576260) (lf 118759605141657)) (node (lf 96718788214909369626001440) (lf 8855337975369133785142) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 141300800766002) (lf 8523604047) (lf 8523604047)) (node (lf 3162395) (lf 7453232281387094294542) (lf 3162395) (lf 3162395))) (node (node (lf 1315075283132653602) (lf 9371873810140984098832) (lf 135255500439656) (lf 1315075283132653602)) (node (lf 118761216090310) (lf 8043744299713359953998) (lf 118761216090310) (lf 118761216090310)) (node (lf 136905372803273) (lf 1157559260223012968) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293523) (lf 111055640870934) (lf 3293523) (lf 3293523))) (node (node (lf 12684992677) (lf 8043681221830785957916) (lf 12684992677) (lf 12684992677)) (node (lf 16174948559) (lf 725164211797442572) (lf 16174948559) (lf 16174948559)) (node (lf 66528440148023) (lf 91266713174024) (lf 66528440148023) (lf 66528440148023)) (node (lf 3359103) (lf 9224263834251578359834) (lf 3359103) (lf 3359103)))) (node (node (node (lf 113811198713999) (lf 1134999473396146216) (lf 127550328700978) (lf 113811198713999)) (node (lf 16845873339) (lf 9298113868637915480104) (lf 16845873339) (lf 16845873339)) (node (lf 50033349713947) (lf 1098966830100152346) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056895) (lf 9395650572) (lf 1056895) (lf 1056895))) (node (node (lf 981886983952629915) (lf 1135024762163740739) (lf 909835983628353606) (lf 981886983952629915)) (node (lf 9445588753034933305504) (lf 9150548930943806783542) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056857) (lf 111061479538756) (lf 1056857) (lf 1056857)) (node (lf 3162407) (lf 1098956382189158414) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 7527028270378879615000) (lf 1368103) (lf 1368103)) (node (lf 113263389532354) (lf 9372026971011221946454) (lf 113263389532354) (lf 113263389532354)) (node (lf 68727060930605) (lf 1126034058066739316) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162467) (lf 945864778902454294) (lf 3162467) (lf 3162467))) (node (node (lf 7583703085) (lf 6862963501421172195358) (lf 7583703085) (lf 7583703085)) (node (lf 981902380739748034) (lf 1157559254048997388) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9150697582724241866934) (lf 127550328700936) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 900799095143424016) (lf 9076545771971115532324) (lf 900799095143424016) (lf 900799095143424016))))) (node (node (node (node (lf 11208351879) (lf 1116976278525206552) (lf 115459727441956) (lf 11208351879)) (node (lf 64324987412517) (lf 8855274911780210950174) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587207) (lf 141296774512654) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827377979451) (lf 127550597431304) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7674638256168252850316) (lf 927841584031490102) (lf 115455969345586) (lf 7674638256168252850316)) (node (lf 12685058205) (lf 9372080991117006307372) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675162) (lf 1125990077601628196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 1044912086612508684) (lf 3416479) (lf 3416479))) (node (node (lf 52228882915351) (lf 8043483056850111528976) (lf 9076897071433748742214) (lf 52228882915351)) (node (lf 1468220762355195970) (lf 9298239979323086733370) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1990885) (lf 1157552660871446598) (lf 1990885) (lf 1990885)) (node (lf 3473729) (lf 9224317870850037137422) (lf 3473729) (lf 3473729))) (node (node (lf 1384489) (lf 6715326497336932417564) (lf 1384489) (lf 1384489)) (node (lf 44535523139655) (lf 17247158280) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 90162369576968) (lf 16846315731) (lf 16846315731)) (node (lf 3506545) (lf 1126027458379579414) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1207006484530069517) (lf 878304192522305566) (lf 891803990382641190) (lf 1207006484530069517)) (node (lf 135802505322663) (lf 8855419026968287068190) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568621101266) (lf 141300800765974) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1144052310303523002) (lf 738667307118805004) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 30238650343447) (lf 1080973869248479299) (lf 13288128580) (lf 30238650343447)) (node (lf 12819325111) (lf 9372062977818008420398) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 17248337958) (lf 14832804045) (lf 14832804045)) (node (lf 3440913) (lf 1107963581577740302) (lf 3440913) (lf 3440913))) (node (node (lf 270365) (lf 7379517363785671557136) (lf 9076897073632771997770) (lf 270365)) (node (lf 1646665) (lf 9371900864724097204300) (lf 1646665) (lf 1646665)) (node (lf 1108013067185733798) (lf 1157552661676752978) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3457353) (lf 1044919782924828694) (lf 3457353) (lf 3457353))) (node (node (lf 1044936279962468516) (lf 8043591149838238384156) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1712209) (lf 17247862792) (lf 1712209) (lf 1712209)) (node (lf 139104664461493) (lf 84669643309064) (lf 139104664461493) (lf 139104664461493)) (node (lf 3539321) (lf 1098962979258777626) (lf 3539321) (lf 3539321)))) (node (node (node (lf 25840603766799) (lf 774711499381112872) (lf 11140956198) (lf 25840603766799)) (node (lf 12416639129) (lf 9150404808059149271080) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 88521021210650) (lf 16711885015) (lf 16711885015)) (node (lf 69827243728991) (lf 6125057699778824273932) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 50031738724379) (lf 963883575726948387) (lf 1108013059601662020) (lf 50031738724379)) (node (lf 1564833) (lf 7896125297933001785398) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 141302814277682) (lf 14967070927) (lf 14967070927)) (node (lf 3293467) (lf 9076545759876487626766) (lf 3293467) (lf 3293467))) (node (node (lf 95119098552453) (lf 9372080975723843518480) (lf 16778215532) (lf 95119098552453)) (node (lf 127557846040777) (lf 9150666037728258162766) (lf 127557846040777) (lf 127557846040777)) (node (lf 9150666052579048063176) (lf 2105452) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473749) (lf 134148203626518) (lf 3473749) (lf 3473749))) (node (node (lf 846773498580074636) (lf 8043735265026314502172) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432081) (lf 88520081686540) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672243) (lf 4563812360) (lf 140204444672243) (lf 140204444672243)) (node (lf 3539327) (lf 127553684439066) (lf 3539327) (lf 3539327)))) (node (node (node (lf 113811198828687) (lf 918828887084392492) (lf 137447141310514) (lf 113811198828687)) (node (lf 1126004373065261210) (lf 9372026945722454507560) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003542139091) (lf 747687708901818404) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105599) (lf 1098955282677530636) (lf 2105599) (lf 2105599))) (node (node (lf 33537051025421) (lf 1135039055815114787) (lf 9224281872839343685702) (lf 33537051025421)) (node (lf 614467) (lf 9372026953419035902006) (lf 614467) (lf 614467)) (node (lf 1827033) (lf 141302814277700) (lf 1827033) (lf 1827033)) (node (lf 3326247) (lf 8560181040999756775438) (lf 3326247) (lf 3326247))) (node (node (lf 1324083581899038754) (lf 7527055291976643887128) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 44535388921925) (lf 9372026973210245202010) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429788193594314407980) (lf 693631310173929480) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3309923) (lf 1098987168514752534) (lf 3309923) (lf 3309923))) (node (node (lf 11879702701) (lf 8043564129339985739806) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 88520215674894) (lf 1744981) (lf 1744981)) (node (lf 66528440393833) (lf 135247849619464) (lf 66528440393833) (lf 66528440393833)) (node (lf 927820693310562320) (lf 11006263332) (lf 927820693310562320) (lf 927820693310562320))))) (node (node (node (node (lf 22541666230281) (lf 756690503801831452) (lf 1098968476817391652) (lf 22541666230281)) (node (lf 134702591025317) (lf 7896107270340352737310) (lf 134702591025317) (lf 134702591025317)) (node (lf 47834326425623) (lf 1157560353694859278) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243630683) (lf 134148204101640) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 14295474329) (lf 1116992771199623222) (lf 1099005860212703282) (lf 14295474329)) (node (lf 16980091037) (lf 8043618181331607306286) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 91270270189606) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 134149814779916) (lf 3547567) (lf 3547567))) (node (node (lf 34636696838159) (lf 7379409277394614468624) (lf 9002956974950468698186) (lf 34636696838159)) (node (lf 113812943986823) (lf 8855365006862502707272) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990851) (lf 1098987171535028294) (lf 1990851) (lf 1990851)) (node (lf 3178821) (lf 9076842997451894620174) (lf 3178821) (lf 3178821))) (node (node (lf 57727112224777) (lf 7895918118056491204636) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858300559) (lf 10804936712) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867061) (lf 111055640641544) (lf 68727597867061) (lf 68727597867061)) (node (lf 3309941) (lf 137447141638166) (lf 3309941) (lf 3309941)))) (node (node (node (lf 112710479126669) (lf 927828389891956766) (lf 108862791794726) (lf 112710479126669)) (node (lf 135252279746726) (lf 9150666011339979096094) (lf 135252279746726) (lf 135252279746726)) (node (lf 1777753) (lf 141302814277654) (lf 1777753) (lf 1777753)) (node (lf 68727732019261) (lf 945832893064855564) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1252030385236410391) (lf 1144024264971190339) (lf 945866977925742660) (lf 1252030385236410391)) (node (lf 12819292335) (lf 7600977391653600460852) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 1157560355305472038) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 738668407570071566) (lf 3277079) (lf 3277079))) (node (node (lf 1319069) (lf 9371765723749927010320) (lf 14093746258) (lf 1319069)) (node (lf 57729259986953) (lf 9298140910026889052236) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 14093918290) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244363) (lf 909817289648668694) (lf 3244363) (lf 3244363))) (node (node (lf 12483674284) (lf 9371765730346996776988) (lf 12483674284) (lf 12483674284)) (node (lf 5436448841) (lf 134149076582408) (lf 5436448841) (lf 5436448841)) (node (lf 9298276040563618513076) (lf 747687700647411720) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3309947) (lf 84669643653146) (lf 3309947) (lf 3309947)))) (node (node (node (lf 1215997190170869775) (lf 918826688060915747) (lf 135251071254566) (lf 1215997190170869775)) (node (lf 16711622837) (lf 7896107275837910876200) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 909815645750247450) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893577273406) (lf 9002758782482003574796) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1270064576834273307) (lf 1144027563506122819) (lf 135247849947204) (lf 1270064576834273307)) (node (lf 1548449) (lf 8043708257722201391158) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 2105394) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 1044913185855258638) (lf 3490077) (lf 3490077))) (node (node (lf 125905424130181) (lf 8043483061248158040088) (lf 137455329034356) (lf 125905424130181)) (node (lf 58829979623499) (lf 9298239993616737894484) (lf 58829979623499) (lf 58829979623499)) (node (lf 9150666052578913616040) (lf 137449758998636) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3318163) (lf 115454224400406) (lf 3318163) (lf 3318163))) (node (node (lf 11879702671) (lf 9371927859933582409756) (lf 11879702671) (lf 11879702671)) (node (lf 50033618231379) (lf 909815644810723340) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775308983) (lf 127550328553480) (lf 136905775308983) (lf 136905775308983)) (node (lf 711647908310794256) (lf 135250265948186) (lf 711647908310794256) (lf 711647908310794256)))) (node (node (node (lf 927837191354318991) (lf 1144008871808360492) (lf 108858899480626) (lf 927837191354318991)) (node (lf 8389107771) (lf 7527082324569524437036) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 891802896977936420) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 8560181039900245147660) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 1144046255204073539) (lf 9002956972751445442630) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 8043681238323460374586) (lf 1728707) (lf 1728707)) (node (lf 1810649) (lf 2105412) (lf 1810649) (lf 1810649)) (node (lf 3162419) (lf 9076689875064563744782) (lf 3162419) (lf 3162419))) (node (node (lf 96218610196615) (lf 8043618169236979400728) (lf 96218610196615) (lf 96218610196615)) (node (lf 42336231399437) (lf 9372081028500401651824) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132188794928) (lf 78066802081800) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3309929) (lf 111057922768918) (lf 3309929) (lf 3309929))) (node (node (lf 11879686313) (lf 7379517371482252951582) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632900) (lf 747686058359308302) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775554793) (lf 108858899480584) (lf 136905775554793) (lf 136905775554793)) (node (lf 1116971880478433296) (lf 11006410788) (lf 1116971880478433296) (lf 1116971880478433296)))))) (node (node (node (node (node (lf 1106053) (lf 783709902542848024) (lf 9224263839749136498724) (lf 1106053)) (node (lf 32439284441139) (lf 9297978755151535980574) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564368595) (lf 909815644944941070) (lf 14564368595) (lf 14564368595)) (node (lf 9445854497302812360888) (lf 1098989367538040840) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 44531361882121) (lf 1080959575597105187) (lf 1044946171204288562) (lf 44531361882121)) (node (lf 8389107757) (lf 8043699245025388494892) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356763) (lf 1157552658589745188) (lf 138003676356763) (lf 138003676356763)) (node (lf 3252619) (lf 7748542315054057996300) (lf 3252619) (lf 3252619))) (node (node (lf 121508719730843) (lf 1144052852273938499) (lf 9003056051943247773766) (lf 121508719730843)) (node (lf 1459212463588810818) (lf 8043744288718243676218) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 2105561) (lf 137449758998596) (lf 2105561) (lf 2105561)) (node (lf 3391797) (lf 9002920913168100835342) (lf 3391797) (lf 3391797))) (node (node (lf 127005875364007) (lf 9371864807339775852568) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849485) (lf 141303753916449) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753663295664) (lf 891790796242665480) (lf 140753663295664) (lf 140753663295664)) (node (lf 3342701) (lf 1044950569250865174) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1188989886728962057) (lf 981891931620196380) (lf 9076897052742051069988) (lf 1188989886728962057)) (node (lf 34638307680295) (lf 9371864810638310735902) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748167) (lf 141298384551958) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067032763) (lf 1108019656671526920) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14295670941) (lf 1144021519950659638) (lf 16509747250) (lf 14295670941)) (node (lf 8523341883) (lf 9150512897748741242926) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 945847192018108454) (lf 8389369933) (lf 8389369933)) (node (lf 3326217) (lf 78068681195534) (lf 3326217) (lf 3326217))) (node (node (lf 855771900802187406) (lf 6715371526736136437776) (lf 9224416983027188301898) (lf 855771900802187406)) (node (lf 118211393151111) (lf 9298239987019668127816) (lf 118211393151111) (lf 118211393151111)) (node (lf 134155989721252) (lf 141300801044554) (lf 134155989721252) (lf 134155989721252)) (node (lf 3342661) (lf 134149948997646) (lf 3342661) (lf 3342661))) (node (node (lf 128104984289447) (lf 9371657643955939688476) (lf 128104984289447) (lf 128104984289447)) (node (lf 122609439662223) (lf 111061479538696) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675407238955171892) (lf 134148203397128) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3309943) (lf 1126035154961088534) (lf 3309943) (lf 3309943)))) (node (node (node (lf 112711552966797) (lf 981891931754414110) (lf 9002920926362240368678) (lf 112711552966797)) (node (lf 3825639449) (lf 8855220874082240544808) (lf 3825639449) (lf 3825639449)) (node (lf 8120901717) (lf 135250735710230) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672121417788) (lf 1107962482066112524) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330573028833030774806) (lf 1080976068271767619) (lf 1107996566926999620) (lf 10330573028833030774806)) (node (lf 516153) (lf 9372026952319524274228) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 17247535154) (lf 6376054863) (lf 6376054863)) (node (lf 3473689) (lf 738668411462385678) (lf 3473689) (lf 3473689))) (node (node (lf 417827) (lf 9371864802941729341456) (lf 15570141288) (lf 417827)) (node (lf 128107132035271) (lf 9298276018015710412876) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915945) (lf 127554154233960) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195219) (lf 909818389160312854) (lf 3195219) (lf 3195219))) (node (node (lf 59926403915789) (lf 9150422815860589019164) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965201) (lf 639588121557712908) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 1098968476816801800) (lf 2023543) (lf 2023543)) (node (lf 3473789) (lf 108861986488346) (lf 3473789) (lf 3473789)))) (node (node (node (lf 113809185431687) (lf 1116985074618007587) (lf 108856349327410) (lf 113809185431687)) (node (lf 33539064487963) (lf 7896134297435675148328) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626341195859) (lf 141297579819034) (lf 67626341195859) (lf 67626341195859)) (node (lf 1153061709118423230) (lf 945832893065084940) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 120409073901723) (lf 1080981565829988419) (lf 1108019656671526980) (lf 120409073901723)) (node (lf 1450145) (lf 9150539923744552026166) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 141304022384690) (lf 778329) (lf 778329)) (node (lf 3260709) (lf 909805195021025294) (lf 3260709) (lf 3260709))) (node (node (lf 1026915284316102788) (lf 8043492068447412797464) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12175328519691929477186) (lf 9371927891819419615318) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 62129722712141) (lf 17249026170) (lf 62129722712141) (lf 62129722712141)) (node (lf 3490145) (lf 135247849619478) (lf 3490145) (lf 3490145))) (node (node (lf 855780697969049742) (lf 7379454321087469649950) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 133605361361107) (lf 141296640294924) (lf 133605361361107) (lf 133605361361107)) (node (lf 9372063017957968363734) (lf 108856349327368) (lf 9372063017957968363734) (lf 9372063017957968363734)) (node (lf 783705503086960656) (lf 747687705345048612) (lf 783705503086960656) (lf 783705503086960656))))) (node (node (node (node (lf 1155205) (lf 918817891968114712) (lf 111061680865316) (lf 1155205)) (node (lf 1378133375436873762) (lf 7822257243650597011486) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16443449557) (lf 1044923633766301710) (lf 16443449557) (lf 16443449557)) (node (lf 2056315) (lf 14093533192) (lf 2056315) (lf 2056315))) (node (node (lf 82209907429036952849055752) (lf 819754092724666420) (lf 1107996566926999602) (lf 82209907429036952849055752)) (node (lf 12685107357) (lf 8855419034664868462636) (lf 12685107357) (lf 12685107357)) (node (lf 138003407790235) (lf 17248321572) (lf 138003407790235) (lf 138003407790235)) (node (lf 3318163) (lf 9076707888363561631756) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 9371630615761105649680) (lf 134153707094086) (lf 1302559)) (node (lf 12027664488512367419458) (lf 9150566947541339553850) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 9445732885817342951584) (lf 945864784204152902) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375425) (lf 945833994321805326) (lf 3375425) (lf 3375425))) (node (node (lf 1035923583082487942) (lf 9372080980121890029592) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120960038027404) (lf 88520215609352) (lf 120960038027404) (lf 120960038027404)) (node (lf 16443662547) (lf 78072573444104) (lf 16443662547) (lf 16443662547)) (node (lf 3441009) (lf 15570108438) (lf 3441009) (lf 3441009)))) (node (node (node (lf 42334217707533) (lf 783713201077731358) (lf 909818389160411174) (lf 42334217707533)) (node (lf 65424633159703) (lf 8043735266125826129950) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 17247535126) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052860663513274) (lf 8559928838321111941132) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 116560313417880) (lf 1116994970222878778) (lf 945864778902454340) (lf 116560313417880)) (node (lf 4228243487) (lf 9150666020136072118318) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 91270270517286) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 78072573509646) (lf 3211535) (lf 3211535))) (node (node (lf 999903581619609742) (lf 7527046280379342618640) (lf 134153975529546) (lf 999903581619609742)) (node (lf 8486430125394151096454) (lf 7896161338824648720460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 1107996569813041226) (lf 16577781959) (lf 16577781959)) (node (lf 3293511) (lf 9224480000436622770190) (lf 3293511) (lf 3293511))) (node (node (lf 828759099802173604) (lf 7527046286976412385308) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 999913480378728590) (lf 127554154201096) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104933028021) (lf 84666958954504) (lf 139104933028021) (lf 139104933028021)) (node (lf 3424633) (lf 891797393312727066) (lf 3424633) (lf 3424633)))) (node (node (node (lf 918828892453707908) (lf 1134993975837745182) (lf 127554489745446) (lf 918828892453707908)) (node (lf 8120639513) (lf 7600878305864728363048) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 1157515274522755098) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606779068) (lf 7748326142271943819276) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1269787) (lf 1144026463994478627) (lf 127550597431364) (lf 1269787)) (node (lf 1564861) (lf 9150485880549023481910) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 115459526115378) (lf 6375989279) (lf 6375989279)) (node (lf 3195163) (lf 7748380186566983991310) (lf 3195163) (lf 3195163))) (node (node (lf 1315079681179164706) (lf 9150666003643397701648) (lf 137454523727976) (lf 1315079681179164706)) (node (lf 127557309112518) (lf 9150548944137946316878) (lf 127557309112518) (lf 127557309112518)) (node (lf 136905372803241) (lf 1157560359734657128) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342675) (lf 127550328553494) (lf 3342675) (lf 3342675))) (node (node (lf 11611185293) (lf 9371846795140289593372) (lf 11611185293) (lf 11611185293)) (node (lf 14027448465) (lf 1157509776025010188) (lf 14027448465) (lf 14027448465)) (node (lf 69826975031351) (lf 11140382728) (lf 69826975031351) (lf 69826975031351)) (node (lf 3383707) (lf 111061009776666) (lf 3383707) (lf 3383707)))) (node (node (node (lf 96217938911367) (lf 1144006672785104936) (lf 7248314418) (lf 96217938911367)) (node (lf 12819325083) (lf 8855401018067335692328) (lf 12819325083) (lf 12819325083)) (node (lf 67626072694811) (lf 1157559254988521498) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056893) (lf 891789696731480076) (lf 1056893) (lf 1056893))) (node (node (lf 119859250954395) (lf 1144031961552699459) (lf 111063962566726) (lf 119859250954395)) (node (lf 1597507) (lf 9298122883533751631926) (lf 1597507) (lf 1597507)) (node (lf 729121) (lf 115459526115396) (lf 729121) (lf 729121)) (node (lf 3211559) (lf 1107963581578117134) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 7895963151853741735960) (lf 30239724216359) (lf 30239724216359)) (node (lf 119860459299010) (lf 9298276023513268551766) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129722466349) (lf 1157562559563251828) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195235) (lf 1044943972181000214) (lf 3195235) (lf 3195235))) (node (node (lf 3288670225) (lf 7527046288075924013086) (lf 3288670225) (lf 3288670225)) (node (lf 1089988771796639938) (lf 1107974028415385612) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9372063017957162926262) (lf 7248314376) (lf 9372063017957162926262) (lf 9372063017957162926262)) (node (lf 900799095143686160) (lf 9224119724561060380708) (lf 900799095143686160) (lf 900799095143686160))))) (node (node (node (node (lf 13355835527) (lf 1143997876692082712) (lf 1044925280752042020) (lf 13355835527)) (node (lf 93091568025198314593337380) (lf 9150422816960100646942) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587159) (lf 17248141326) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727732002907) (lf 15570108424) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 936845490254913678) (lf 954863182198366262) (lf 14093533234) (lf 936845490254913678)) (node (lf 16980091061) (lf 7600878309163263246382) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029609626) (lf 1157562554194542628) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3449251) (lf 127552744914956) (lf 3449251) (lf 3449251))) (node (node (lf 34636696870927) (lf 6198817656675055681552) (lf 9224471024023693590598) (lf 34636696870927)) (node (lf 1468220762757849154) (lf 8855355999663247949896) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1876163) (lf 108862456561734) (lf 1876163) (lf 1876163)) (node (lf 3506497) (lf 1044913186124136462) (lf 3506497) (lf 3506497))) (node (node (lf 22542605918217) (lf 6862900449926877265948) (lf 22542605918217) (lf 22542605918217)) (node (lf 43435743043599) (lf 88521021014024) (lf 43435743043599) (lf 43435743043599)) (node (lf 1126035163149394130) (lf 3355623432) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3539313) (lf 884758) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1207006484530167821) (lf 900806791725080606) (lf 909818389160558630) (lf 1207006484530167821)) (node (lf 104465954168998) (lf 9150566932148176764958) (lf 104465954168998) (lf 104465954168998)) (node (lf 1108004270019068102) (lf 115459526115350) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2072701) (lf 76969169567756) (lf 2072701) (lf 2072701))) (node (node (lf 47830836387863) (lf 1117002666804314179) (lf 1098987168514752580) (lf 47830836387863)) (node (lf 12819325103) (lf 9372080992216517935150) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 1098969579348983846) (lf 16980353237) (lf 16980353237)) (node (lf 3457297) (lf 1125977980355657742) (lf 3457297) (lf 3457297))) (node (node (lf 270361) (lf 7896026197850478526480) (lf 9224480033421971603530) (lf 270361)) (node (lf 44535120453701) (lf 8855401037858544992332) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 115459526328402) (lf 1908841) (lf 1908841)) (node (lf 3490121) (lf 10334978070) (lf 3490121) (lf 3490121))) (node (node (lf 1044936280432255142) (lf 6863008536317934354460) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5436465229) (lf 1318920) (lf 5436465229) (lf 5436465229)) (node (lf 139104664330421) (lf 10334978056) (lf 139104664330421) (lf 139104664330421)) (node (lf 3187075) (lf 1107970178647736346) (lf 3187075) (lf 3187075)))) (node (node (node (lf 43432789811215) (lf 783718697226534947) (lf 1098969576329019430) (lf 43432789811215)) (node (lf 16711622839) (lf 9371765736944066543656) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 141297579343898) (lf 14564384921) (lf 14564384921)) (node (lf 69827243728959) (lf 738667311950757900) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 50031738740763) (lf 963883575726948419) (lf 1126027458379579460) (lf 50031738740763)) (node (lf 2105535) (lf 9150503894947532996662) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 10805411890) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 78069889384462) (lf 3391773) (lf 3391773))) (node (node (lf 125905692598437) (lf 5829873772398985314328) (lf 1108019656671527020) (lf 125905692598437)) (node (lf 1663051) (lf 9372026966613175435342) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 141303619682412) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490133) (lf 137447141163030) (lf 3490133) (lf 3490133))) (node (node (lf 1433647) (lf 8855419025868775440412) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 141296639819788) (lf 16174948553) (lf 16174948553)) (node (lf 136905775538391) (lf 108856349179912) (lf 136905775538391) (lf 136905775538391)) (node (lf 684626310546522128) (lf 10335649818) (lf 684626310546522128) (lf 684626310546522128)))) (node (node (node (lf 783713206245908614) (lf 927836086473351212) (lf 909835981346619442) (lf 783713206245908614)) (node (lf 4094124085) (lf 9298275998224501112872) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439131) (lf 90170758414372) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105597) (lf 1107962482066489356) (lf 2105597) (lf 2105597))) (node (node (lf 51129237069837) (lf 1135039055815114819) (lf 8560235114981610897478) (lf 51129237069837)) (node (lf 680003) (lf 9298276005921082507318) (lf 680003) (lf 680003)) (node (lf 1827025) (lf 10805411908) (lf 1827025) (lf 1827025)) (node (lf 3424553) (lf 891790798793261070) (lf 3424553) (lf 3424553))) (node (node (lf 1324087979945549858) (lf 7379517368183718068248) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 59928820162635) (lf 9298276025712291807322) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429734148749316948012) (lf 76969169485832) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3342691) (lf 1107994367903711254) (lf 3342691) (lf 3342691))) (node (node (lf 11879702697) (lf 6862999530218191224862) (lf 11879702697) (lf 11879702697)) (node (lf 48933972369477) (lf 141296773808142) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950812216) (lf 909835981346619400) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 963849490866135056) (lf 891802890871013412) (lf 963849490866135056) (lf 963849490866135056))))) (node (node (node (node (lf 40133852274697) (lf 774704900767768604) (lf 1107975676206350372) (lf 40133852274697)) (node (lf 12685058213) (lf 8043681222930297585694) (lf 12685058213) (lf 12685058213)) (node (lf 65426781003799) (lf 1125988427059118094) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243630651) (lf 135247849947144) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 14295441541) (lf 1135007169977434147) (lf 884786) (lf 14295441541)) (node (lf 1564735) (lf 8855337970971087274030) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 141298384797734) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 137448349712396) (lf 3383707) (lf 3383707))) (node (node (lf 52228882882575) (lf 7526983229984559317008) (lf 1044946171472969802) (lf 52228882882575)) (node (lf 127008023060679) (lf 9150512912042392404040) (lf 127008023060679) (lf 127008023060679)) (node (lf 133056343867586) (lf 1107994370789785670) (lf 133056343867586) (lf 133056343867586)) (node (lf 3195205) (lf 9530343438) (lf 3195205) (lf 3195205))) (node (node (lf 89462576903014139050622984) (lf 8043492070646436053020) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 114912858267791) (lf 10805084168) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528305913909) (lf 115454224023560) (lf 66528305913909) (lf 66528305913909)) (node (lf 3342709) (lf 16375513110) (lf 3342709) (lf 3342709)))) (node (node (node (lf 112711552868493) (lf 954849988058832926) (lf 9002902911963730853926) (lf 112711552868493)) (node (lf 1107989974287311014) (lf 9298239963929923944478) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401685) (lf 17247862806) (lf 5973401685) (lf 5973401685)) (node (lf 68727329366109) (lf 1044912086343401484) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1252047977422454807) (lf 954875276826345539) (lf 1044946171204288580) (lf 1252047977422454807)) (node (lf 17114325175) (lf 8855355988668131672116) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 1125991174495322145) (lf 16980353181) (lf 16980353181)) (node (lf 3293463) (lf 738668408778031118) (lf 3293463) (lf 3293463))) (node (node (lf 1319065) (lf 7896044212248988041232) (lf 1098993765584830546) (lf 1319065)) (node (lf 57730333745221) (lf 9371927886321861476428) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500509225) (lf 17248698450) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293515) (lf 1044925280483049494) (lf 3293515) (lf 3293515))) (node (node (lf 1425580) (lf 7822257242551085383708) (lf 1425580) (lf 1425580)) (node (lf 7583965261) (lf 141303619682312) (lf 7583965261) (lf 7583965261)) (node (lf 9298276040563618382004) (lf 90163309215752) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3342715) (lf 10335322138) (lf 3342715) (lf 3342715)))) (node (node (node (lf 1216014782356914191) (lf 927833887450095656) (lf 137450094542886) (lf 1216014782356914191)) (node (lf 12416524441) (lf 9371846801737359360040) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 1157536165243994138) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893308837950) (lf 9076545758776975998988) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1270064576834289691) (lf 963886874261880899) (lf 137447141638212) (lf 1270064576834289691)) (node (lf 2105533) (lf 8855364996966898057270) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 141303619682354) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 78072573739022) (lf 3359007) (lf 3359007))) (node (node (lf 125906229502117) (lf 6198817661073102192664) (lf 137455463252086) (lf 125906229502117)) (node (lf 58829979639883) (lf 9372026969911710318676) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255283307) (lf 141304022384748) (lf 8255283307) (lf 8255283307)) (node (lf 3375457) (lf 127550328700950) (lf 3375457) (lf 3375457))) (node (node (lf 12819226791) (lf 9298239962830412316700) (lf 12819226791) (lf 12819226791)) (node (lf 1522263958689046594) (lf 945844441829752844) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 140204310421719) (lf 7248166920) (lf 140204310421719) (lf 140204310421719)) (node (lf 711647910458277904) (lf 137449289236506) (lf 711647910458277904) (lf 711647910458277904)))) (node (node (node (lf 927837191354310790) (lf 819750794189783086) (lf 13288128562) (lf 927837191354310790)) (node (lf 4094074925) (lf 9371765739143089799212) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 909817295487451172) (lf 138003676356819) (lf 138003676356819)) (node (lf 3187075) (lf 891789699281633292) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020239958028) (lf 1144046259834699888) (lf 9076743949046417866822) (lf 10478164998020239958028)) (node (lf 46734412161093) (lf 9371864826031473524794) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810641) (lf 134151224066116) (lf 1810641) (lf 1810641)) (node (lf 3195187) (lf 7748542316153569624078) (lf 3195187) (lf 3195187))) (node (node (lf 127005338443943) (lf 7527172385566955733016) (lf 127005338443943) (lf 127005338443943)) (node (lf 59929625469003) (lf 9372081032898448162936) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161131920359472) (lf 693632409685573640) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3342697) (lf 13556596758) (lf 3342697) (lf 3342697))) (node (node (lf 11879686289) (lf 7896026205547059920926) (lf 11879686289) (lf 11879686289)) (node (lf 12544200349672429731908) (lf 88520215904270) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775456473) (lf 13288128520) (lf 136905775456473) (lf 136905775456473)) (node (lf 1134986279256350736) (lf 1107975676206022692) (lf 1134986279256350736) (lf 1134986279256350736)))))) (node (node (node (node (node (lf 1597573) (lf 837753098071392280) (lf 7748542328248197529636) (lf 1597573)) (node (lf 11289668611578937106466) (lf 9371765731446508404766) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 134705007206611) (lf 1157536164438687758) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445854497302812229816) (lf 1107996566926999560) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 44533509398537) (lf 1116988373153112110) (lf 111057922768946) (lf 44533509398537)) (node (lf 8389107741) (lf 9150503889449974857772) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855819) (lf 90170758889508) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260675) (lf 8560199054298754662412) (lf 3260675) (lf 3260675))) (node (node (lf 14832345229) (lf 1144052856904466556) (lf 13288439878) (lf 14832345229)) (node (lf 1459212463857246274) (lf 9298122885732774887482) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1777825) (lf 141304022384708) (lf 1777825) (lf 1777825)) (node (lf 3424565) (lf 9076707889463073259534) (lf 3424565) (lf 3424565))) (node (node (lf 127005338427527) (lf 9371909843336049639448) (lf 127005338427527) (lf 127005338427527)) (node (lf 120960239378634) (lf 141304022384673) (lf 120960239378634) (lf 120960239378634)) (node (lf 1153054011328954544) (lf 909805195020582920) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3285391) (lf 115455969345558) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155085) (lf 756691601501478942) (lf 9224471005331995918372) (lf 1155085)) (node (lf 30239992635415) (lf 7896134291938117009438) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415315) (lf 10804936726) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578660539) (lf 1126034055449444360) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14295670917) (lf 963872580610580538) (lf 16778215474) (lf 14295670917)) (node (lf 4228309039) (lf 9371873826633658515502) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1157540564095877158) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 78069889155086) (lf 3178765) (lf 3178765))) (node (node (lf 999887088878043278) (lf 7379454313390888255504) (lf 13556875338) (lf 999887088878043278)) (node (lf 127008023044231) (lf 9372026963314640552008) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 17248632906) (lf 16577798375) (lf 16577798375)) (node (lf 3162439) (lf 135249460641806) (lf 3162439) (lf 3162439))) (node (node (lf 128105521160359) (lf 6862945485923151052828) (lf 128105521160359) (lf 128105521160359)) (node (lf 999913480378728646) (lf 141300800765960) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 139104664576213) (lf 135247849242632) (lf 139104664576213) (lf 139104664576213)) (node (lf 3342711) (lf 90170288537626) (lf 3342711) (lf 3342711)))) (node (node (node (lf 774704907479523460) (lf 1080950779503992862) (lf 9076707902657212792870) (lf 774704907479523460)) (node (lf 8120639541) (lf 9150368779262130241576) (lf 8120639541) (lf 8120639541)) (node (lf 5973385241) (lf 141303753916438) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792886373586534460) (lf 6051225687487578062860) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84628054252200188107210760) (lf 1117004865827602467) (lf 115455969345604) (lf 84628054252200188107210760)) (node (lf 516145) (lf 8043618185729653817398) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 108862456250418) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 90169483231246) (lf 3490073) (lf 3490073))) (node (node (lf 1351717) (lf 7896134284241535614992) (lf 1099005860212736104) (lf 1351717)) (node (lf 128107668906183) (lf 9372062994310682837068) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608430249) (lf 141302814310504) (lf 128108608430249) (lf 128108608430249)) (node (lf 3227987) (lf 11140382742) (lf 3227987) (lf 3227987))) (node (node (lf 11879686309) (lf 9297996768450533867548) (lf 11879686309) (lf 11879686309)) (node (lf 14027448525) (lf 1157503178955145228) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511255) (lf 91262820859912) (lf 69827109511255) (lf 69827109511255)) (node (lf 3506557) (lf 9002902905366661087258) (lf 3506557) (lf 3506557)))) (node (node (node (lf 96217938927759) (lf 1116985074618228776) (lf 111055641018418) (lf 96217938927759)) (node (lf 67623924949019) (lf 8855364989270316662824) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909905947) (lf 10805788698) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153061708849987774) (lf 1044912086343630860) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 102265185861787) (lf 1117010363385823299) (lf 7748542346939895201862) (lf 102265185861787)) (node (lf 2105521) (lf 9371900852629469298742) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 108862456250436) (lf 761945) (lf 761945)) (node (lf 3309861) (lf 1044913185855406094) (lf 3309861) (lf 3309861))) (node (node (lf 1026919682362613892) (lf 6715371531134182948888) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12175328519692063694914) (lf 9150666042126304673878) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129722712109) (lf 1108019659557224564) (lf 62129722712109) (lf 62129722712109)) (node (lf 3514795) (lf 137447141310486) (lf 3514795) (lf 3514795))) (node (node (lf 7583703087) (lf 7895963155152276619294) (lf 7583703087) (lf 7583703087)) (node (lf 133605361377491) (lf 10805673996) (lf 133605361377491) (lf 133605361377491)) (node (lf 9372063017957968363702) (lf 111055641018376) (lf 9372063017957968363702) (lf 9372063017957968363702)) (node (lf 783705504496336912) (lf 91270471270436) (lf 783705504496336912) (lf 783705504496336912))))) (node (node (node (node (lf 11074117765) (lf 954846689523949592) (lf 9002920925262728740900) (lf 11074117765)) (node (lf 1482805) (lf 7896044219945569435678) (lf 1482805) (lf 1482805)) (node (lf 1098999269854716114) (lf 1157552657113350158) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827377979499) (lf 1098993765584617480) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 97316511015053) (lf 1116991671687995444) (lf 1126010965704917042) (lf 97316511015053)) (node (lf 16980091067) (lf 9298140892434703007788) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 1098968479837356068) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 945832894810177548) (lf 3326211) (lf 3326211))) (node (node (lf 17044242358287) (lf 5829873768000938803216) (lf 135253218738246) (lf 17044242358287)) (node (lf 12027664488512367419458) (lf 9298140900131284402234) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 194620672196642) (lf 1157540566243360838) (lf 194620672196642) (lf 194620672196642)) (node (lf 3408193) (lf 115458251046926) (lf 3408193) (lf 3408193))) (node (node (lf 1035927981128999046) (lf 6346391615862070296604) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 120960239378572) (lf 141296773742600) (lf 120960239378572) (lf 120960239378572)) (node (lf 16846348531) (lf 9529573384) (lf 16846348531) (lf 16846348531)) (node (lf 3457393) (lf 1099005860212703254) (lf 3457393) (lf 3457393)))) (node (node (node (lf 42334217805837) (lf 819741997224189982) (lf 91266713272358) (lf 42334217805837)) (node (lf 93696104730989123407757334) (lf 8043744273325080887326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 108862456250390) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144052860663316666) (lf 78074720927756) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 116560313385092) (lf 1144016568389754938) (lf 1044943972181000260) (lf 116560313385092)) (node (lf 8523341871) (lf 9372026949020989390894) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 141298385125414) (lf 16980353243) (lf 16980353243)) (node (lf 3244303) (lf 9529638926) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 7895990169053459496976) (lf 135253487173706) (lf 1318945)) (node (lf 8486466154191170060422) (lf 8855392030659290234956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 1157560357721391178) (lf 16577781927) (lf 16577781927)) (node (lf 3342663) (lf 84666958954518) (lf 3342663) (lf 3342663))) (node (node (lf 8560118009301034123428) (lf 8043555121041219354652) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 999913480378695822) (lf 141302814277640) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136905641074869) (lf 891797393312530440) (lf 136905641074869) (lf 136905641074869)) (node (lf 3449251) (lf 1044919782925025306) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7527046286980976582788) (lf 1134993975838007326) (lf 9003056034351061729318) (lf 7527046286980976582788)) (node (lf 12416639157) (lf 7896026211044618059816) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 747686059164614682) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609204125884) (lf 8559982881516640485388) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 32437673631771) (lf 1144026463994478659) (lf 15570108484) (lf 32437673631771)) (node (lf 1564857) (lf 9371846809433940754486) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 141301337702450) (lf 8523603999) (lf 8523603999)) (node (lf 3244315) (lf 91268994875406) (lf 3244315) (lf 3244315))) (node (node (lf 1315079681447600162) (lf 9372026932528314974224) (lf 16375513196) (lf 1315079681447600162)) (node (lf 127557845983430) (lf 9298122896727891165262) (lf 127557845983430) (lf 127557845983430)) (node (lf 132506789159081) (lf 1126027460996972648) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391829) (lf 7248166934) (lf 3391829) (lf 3391829))) (node (node (lf 12684992653) (lf 8855355975473992138780) (lf 12684992653) (lf 12684992653)) (node (lf 14027432137) (lf 1157515273583230988) (lf 14027432137) (lf 14027432137)) (node (lf 1684412239320891446) (lf 1098969576328445960) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3408255) (lf 115459056353306) (lf 3408255) (lf 3408255)))) (node (node (node (lf 113810124955783) (lf 900814488306475052) (lf 557106) (lf 113810124955783)) (node (lf 16845889723) (lf 9150548923247225389096) (lf 16845889723) (lf 16845889723)) (node (lf 67626072629275) (lf 1157560354500165658) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056889) (lf 1044912086343778316) (lf 1056889) (lf 1056889))) (node (node (lf 119859250970779) (lf 1144034160575987779) (lf 9002920943954426413126) (lf 119859250970779)) (node (lf 565315) (lf 9371909859828724056118) (lf 565315) (lf 565315)) (node (lf 106390194915959185433296928) (lf 141301337702468) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260711) (lf 7453376396575170412558) (lf 3260711) (lf 3260711))) (node (node (lf 10846928735012546469922) (lf 9371702677753190219800) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 119860593516738) (lf 9372081014206750490710) (lf 119860593516738) (lf 119860593516738)) (node (lf 68726792233005) (lf 1126035157578367094) (lf 68726792233005) (lf 68726792233005)) (node (lf 3228003) (lf 108858899480598) (lf 3228003) (lf 3228003))) (node (node (lf 7583703081) (lf 8043555122140730982430) (lf 7583703081) (lf 7583703081)) (node (lf 1089990970819895490) (lf 1125988426924900364) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 9372058511608756486326) (lf 557064) (lf 9372058511608756486326) (lf 9372058511608756486326)) (node (lf 918813493921341456) (lf 1044925280483164196) (lf 918813493921341456) (lf 918813493921341456))))) (node (node (node (node (lf 13356032135) (lf 711654505380560924) (lf 127554355527716) (lf 13356032135)) (node (lf 11363716799950966136868) (lf 9297996769550045495326) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 52232641470487) (lf 1098966829294845966) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727732002875) (lf 1126027458379579400) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 936845490254913676) (lf 963870381587324982) (lf 127550597431346) (lf 936845490254913676)) (node (lf 12684992669) (lf 7896026214343152943150) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 91270270042150) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 9396125708) (lf 3482023) (lf 3482023))) (node (node (lf 52228882915343) (lf 6346391609265000529936) (lf 8560235117180634153034) (lf 52228882915343)) (node (lf 118211393167559) (lf 9298077857433082495048) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990887) (lf 141300532609094) (lf 1990887) (lf 1990887)) (node (lf 3522881) (lf 127552879132686) (lf 3522881) (lf 3522881))) (node (node (lf 57727112241189) (lf 7526983236581629083676) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322848423588720623686) (lf 90170758299656) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 2007157) (lf 4563582984) (lf 2007157) (lf 2007157)) (node (lf 3178869) (lf 134148204101654) (lf 3178869) (lf 3178869)))) (node (node (node (lf 95117487743109) (lf 918821190502998046) (lf 1044926379994939430) (lf 95117487743109)) (node (lf 1107989974287311014) (lf 9298140884738121613342) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568621101254) (lf 141301337702422) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727732084845) (lf 891789696731103244) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 47832447000599) (lf 1135017065582231587) (lf 1107994367903711300) (lf 47832447000599)) (node (lf 12819325087) (lf 9371765743541136310324) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 1157559255793827878) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 7305604285601620901902) (lf 3490065) (lf 3490065))) (node (node (lf 270353) (lf 8043600150440423374864) (lf 1044950569519480914) (lf 270353)) (node (lf 57729259987013) (lf 9371909871923351961676) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 141301337915474) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162443) (lf 90163309215766) (lf 3162443) (lf 3162443))) (node (node (lf 1044936280432255140) (lf 7896026204447548293148) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7583965263) (lf 2105352) (lf 7583965263) (lf 7583965263)) (node (lf 134705544077493) (lf 1098962979258581000) (lf 134705544077493) (lf 134705544077493)) (node (lf 3219847) (lf 891797393312874522) (lf 3219847) (lf 3219847)))) (node (node (node (lf 43433863553039) (lf 819747495654899752) (lf 1107976775717978150) (lf 43433863553039)) (node (lf 12416622761) (lf 8043618178033072422952) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 88521021358106) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002893577470014) (lf 90169349013516) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1270046982769180699) (lf 1135020364117164067) (lf 884804) (lf 1270046982769180699)) (node (lf 1548473) (lf 9371864823832450269238) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 17247862834) (lf 14967070879) (lf 14967070879)) (node (lf 3440925) (lf 909805195020877838) (lf 3440925) (lf 3440925))) (node (node (lf 99517145063557) (lf 6862891440528599253016) (lf 1126035154961088620) (lf 99517145063557)) (node (lf 50033081294923) (lf 9372062995410194464846) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150634525732254580904) (lf 135250735710316) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3539285) (lf 108856349327382) (lf 3539285) (lf 3539285))) (node (node (lf 1360121175547961358) (lf 9150566931048665137180) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14027399313) (lf 88520081833996) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672215) (lf 111055640870920) (lf 140204444672215) (lf 140204444672215)) (node (lf 684626312694005776) (lf 1098962979259252762) (lf 684626312694005776) (lf 684626312694005776)))) (node (node (node (lf 927828394321764486) (lf 1080958476085649452) (lf 945864778902454322) (lf 927828394321764486)) (node (lf 4094124077) (lf 9372062974519473537064) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139083) (lf 141298250432548) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105593) (lf 7453376395475658784780) (lf 2105593) (lf 2105593))) (node (node (lf 10478020867438799962124) (lf 1135039060579942512) (lf 945864780647383110) (lf 10478020867438799962124)) (node (lf 1630403) (lf 9372062982216054931510) (lf 1630403) (lf 1630403)) (node (lf 2105567) (lf 17247862852) (lf 2105567) (lf 2105567)) (node (lf 3457321) (lf 108861181181966) (lf 3457321) (lf 3457321))) (node (node (lf 1324087980348203042) (lf 7896026202248525037592) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 51132458688581) (lf 9298276037806919712880) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788191944845393964) (lf 891789696731021320) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3178857) (lf 1126008766681628694) (lf 3178857) (lf 3178857))) (node (node (lf 11879702673) (lf 8043591150937750011934) (lf 11879702673) (lf 11879702673)) (node (lf 51132995625029) (lf 725164211931660302) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445145505848) (lf 945864778902454280) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 1080943082922598416) (lf 1044925280483311652) (lf 1080943082922598416) (lf 1080943082922598416))))) (node (node (node (node (lf 40134926016521) (lf 783712100156727324) (lf 134151425392676) (lf 40134926016521)) (node (lf 16443154597) (lf 7822338308443889827870) (lf 16443154597) (lf 16443154597)) (node (lf 65426780905495) (lf 141297579147286) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243499579) (lf 16375513096) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14295670937) (lf 1135007169977540662) (lf 134148204101682) (lf 14295670937)) (node (lf 4228341815) (lf 9150485876150976970798) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 891803996489564198) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 9076897039547911536652) (lf 3178761) (lf 3178761))) (node (node (lf 52231030431767) (lf 7895918111459421437968) (lf 127556905664586) (lf 52231030431767)) (node (lf 118210990497927) (lf 8855401035659521736776) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 1157560357452955718) (lf 16443580645) (lf 16443580645)) (node (lf 3227973) (lf 1098956382189486094) (lf 3227973) (lf 3227973))) (node (node (lf 89464347826477860678565896) (lf 8855148809891132719132) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 122609439695047) (lf 17247535112) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727329169461) (lf 127550328324104) (lf 68727329169461) (lf 68727329169461)) (node (lf 3211639) (lf 16509747222) (lf 3211639) (lf 3211639)))) (node (node (node (lf 95118293049477) (lf 963857187447529502) (lf 8560199068592405823526) (lf 95118293049477)) (node (lf 135252682399910) (lf 9372026940224896368670) (lf 135252682399910) (lf 135252682399910)) (node (lf 8120901719) (lf 1318934) (lf 8120901719) (lf 8120901719)) (node (lf 68727329235005) (lf 76973061881868) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1252047979033067543) (lf 963882476215304259) (lf 111057922768964) (lf 1252047979033067543)) (node (lf 12819226783) (lf 9150503893848021368884) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 1125991177113255974) (lf 6376087639) (lf 6376087639)) (node (lf 3326231) (lf 7453223274187839537166) (lf 3326231) (lf 3326231))) (node (node (lf 1319057) (lf 8043618164838932889616) (lf 134154512400466) (lf 1319057)) (node (lf 57729259970569) (lf 9150666036628746534988) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621357445551554600) (lf 1157559258746617938) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3342667) (lf 90167201529878) (lf 3342667) (lf 3342667))) (node (node (lf 1523884) (lf 7896044218846057807900) (lf 1523884) (lf 1523884)) (node (lf 5436448785) (lf 141303753916424) (lf 5436448785) (lf 5436448785)) (node (lf 9150688575524852891828) (lf 90164517175304) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3375485) (lf 7453376403172240179226) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1216014783430656015) (lf 954855485616971816) (lf 9076897053841562697766) (lf 1216014783430656015)) (node (lf 16711622825) (lf 9150503887250951602216) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 945844442769276954) (lf 14564270233) (lf 14564270233)) (node (lf 140204578889919) (lf 9224119711366920847372) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 102815008792731) (lf 1117009263874179139) (lf 16375513156) (lf 102815008792731)) (node (lf 1515697) (lf 9150512902146787754038) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 135250735710258) (lf 17114587343) (lf 17114587343)) (node (lf 3178789) (lf 9529868302) (lf 3178789) (lf 3178789))) (node (node (lf 125905692565637) (lf 6862900447727854010392) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385855918146) (lf 9298276022413756923988) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742795) (lf 17248977012) (lf 7315742795) (lf 7315742795)) (node (lf 3408225) (lf 7248314390) (lf 3408225) (lf 3408225))) (node (node (lf 11745419407) (lf 9372026939125384740892) (lf 11745419407) (lf 11745419407)) (node (lf 1522266157712302146) (lf 1157540562351046668) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 135805995245751) (lf 409608) (lf 135805995245751) (lf 135805995245751)) (node (lf 756683904920084496) (lf 747687702660694052) (lf 756683904920084496) (lf 756683904920084496)))) (node (node (node (lf 1187857) (lf 927837185984806947) (lf 1098987168514752562) (lf 1187857)) (node (lf 4094074909) (lf 8043618180232095678508) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 945846092506480676) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 108861046964236) (lf 3195139) (lf 3195139))) (node (node (lf 10537361549) (lf 1135043453861691427) (lf 9224317901636362715206) (lf 10537361549)) (node (lf 11953868503918762827842) (lf 7896134307331279798330) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 2105565) (lf 141303619682372) (lf 2105565) (lf 2105565)) (node (lf 3277107) (lf 8560199055398266290190) (lf 3277107) (lf 3277107))) (node (node (lf 100616656707719) (lf 7896107267041817853976) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551710733) (lf 141302814277665) (lf 59928551710733) (lf 59928551710733)) (node (lf 111225898279994892218925104) (lf 738668406630367240) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3178861) (lf 1098989367538040854) (lf 3178861) (lf 3178861))) (node (node (lf 16174686381) (lf 8043600158137004769310) (lf 16174686381) (lf 16174686381)) (node (lf 12544308438262711230546) (lf 141296774037518) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905775325369) (lf 945866977925742600) (lf 136905775325369) (lf 136905775325369)) (node (lf 1143993478645571600) (lf 8560181053094384680996) (lf 1143993478645571600) (lf 1143993478645571600)))))) (node (node (node (node (node (lf 1597575) (lf 900803493190197272) (lf 8560199067492894195748) (lf 1597575)) (node (lf 1378131176279400482) (lf 7379535385880762466334) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14832804051) (lf 945844441963970574) (lf 14832804051) (lf 14832804051)) (node (lf 9445854497302006923448) (lf 1126010965704917000) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 82209907429036952849072140) (lf 1135002771930857507) (lf 13556596786) (lf 82209907429036952849072140)) (node (lf 12685107381) (lf 9298077842039919706156) (lf 12685107381) (lf 12685107381)) (node (lf 120410684874907) (lf 141298250907684) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 111060070252556) (lf 3285391) (lf 3285391))) (node (node (lf 14832607389) (lf 6198790635077291409424) (lf 1098987168515063878) (lf 14832607389)) (node (lf 1630279) (lf 9371909862027747311674) (lf 1630279) (lf 1630279)) (node (lf 2105553) (lf 909835987185123398) (lf 2105553) (lf 2105553)) (node (lf 3506487) (lf 9224281842053018107918) (lf 3506487) (lf 3506487))) (node (node (lf 819750800968704134) (lf 9372026936926361485336) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114362968260748) (lf 88520081375240) (lf 114362968260748) (lf 114362968260748)) (node (lf 16577896691) (lf 945833992576417800) (lf 16577896691) (lf 16577896691)) (node (lf 3375473) (lf 14093533206) (lf 3375473) (lf 3375473)))) (node (node (node (lf 24740957921293) (lf 756691603313459230) (lf 9224480012531250675748) (lf 24740957921293)) (node (lf 65424633258023) (lf 9150512888952648220702) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 17247387670) (lf 135804250415303) (lf 135804250415303)) (node (lf 138005018534075) (lf 1126035154961088520) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 98966516727940) (lf 981886979388497978) (lf 1108019656671526962) (lf 98966516727940)) (node (lf 4228309023) (lf 9150548926545760272430) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 1044926383820439590) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 909805195020648462) (lf 3244301) (lf 3244301))) (node (node (lf 999903581619609754) (lf 7527028265980833103888) (lf 1098989367538319434) (lf 999903581619609754)) (node (lf 8486466157489772093634) (lf 9372062992111659581512) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257863) (lf 1098989370558283850) (lf 15638257863) (lf 15638257863)) (node (lf 3211591) (lf 137448483930126) (lf 3211591) (lf 3211591))) (node (node (lf 128104984289445) (lf 8043537106642709839900) (lf 128104984289445) (lf 128104984289445)) (node (lf 8191291231262545068174) (lf 115459526115336) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 134706483601589) (lf 738675003700232200) (lf 134706483601589) (lf 134706483601589)) (node (lf 3375481) (lf 91269800181786) (lf 3375481) (lf 3375481)))) (node (node (node (lf 918820095555379332) (lf 1116979577059827742) (lf 115459861659686) (lf 918820095555379332)) (node (lf 3825541145) (lf 7379517376979811090472) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 137449758998550) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245757) (lf 693631312992616460) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10330573028833030774792) (lf 1117004865827602499) (lf 14093533252) (lf 10330573028833030774792)) (node (lf 499761) (lf 7896107283534492270646) (lf 499761) (lf 499761)) (node (lf 6376054815) (lf 111061479538738) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 9002749776382260445198) (lf 3522841) (lf 3522841))) (node (node (lf 29140078370853) (lf 9150512881256066826256) (lf 134155988795496) (lf 29140078370853)) (node (lf 1044953874766045382) (lf 9372081008709192351820) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 128108474212521) (lf 17248878696) (lf 128108474212521) (lf 128108474212521)) (node (lf 3277139) (lf 4563812374) (lf 3277139) (lf 3277139))) (node (node (lf 11879686285) (lf 9371783744745506291740) (lf 11879686285) (lf 11879686285)) (node (lf 14027448521) (lf 88520081457164) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511223) (lf 91264028819464) (lf 69827109511223) (lf 69827109511223)) (node (lf 3539325) (lf 9076689881661633511450) (lf 3539325) (lf 3539325)))) (node (node (node (lf 113810124972175) (lf 1134999473395925027) (lf 115454224400434) (lf 113810124972175)) (node (lf 12685107355) (lf 9150512894450206359592) (lf 12685107355) (lf 12685107355)) (node (lf 67626072694859) (lf 17248239642) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105473) (lf 76973062111244) (lf 2105473) (lf 2105473))) (node (node (lf 119857371906203) (lf 1135024762163740707) (lf 8560199086184591867974) (lf 119857371906203)) (node (lf 2105505) (lf 8855401025763917086774) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 141300532297796) (lf 761937) (lf 761937)) (node (lf 3326245) (lf 9530015758) (lf 3326245) (lf 3326245))) (node (node (lf 1026919682631049348) (lf 7379454317788934766616) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 120410416455883) (lf 9298239994716249522262) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930637) (lf 1157560360539963508) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539297) (lf 909835981346619414) (lf 3539297) (lf 3539297))) (node (node (lf 3288702993) (lf 8043537107742221467678) (lf 3288702993) (lf 3288702993)) (node (lf 8929206034056162730178) (lf 17248124940) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9372063017957968232630) (lf 115454224400392) (lf 9372063017957968232630) (lf 9372063017957968232630)) (node (lf 819734300642795536) (lf 9002758795676143108132) (lf 819734300642795536) (lf 819734300642795536))))) (node (node (node (node (lf 1351813) (lf 1116976278524944408) (lf 9076707901557701165092) (lf 1351813)) (node (lf 31339638579237) (lf 8043618172535514284062) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 88520216379406) (lf 1761367) (lf 1761367)) (node (lf 69827377979483) (lf 1108000964973576200) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 792721505079378060) (lf 927841584031383587) (lf 1044950569250865202) (lf 792721505079378060)) (node (lf 12685058221) (lf 9372026947921477763116) (lf 12685058221) (lf 12685058221)) (node (lf 8191345281055680184474) (lf 1157559255659610148) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3350935) (lf 115458116829196) (lf 3350935) (lf 3350935))) (node (node (lf 34636696870935) (lf 6862891436130552741904) (lf 137452242026566) (lf 34636696870935)) (node (lf 1468216364308684866) (lf 9371927876426256826426) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1892581) (lf 1044943976006484038) (lf 1892581) (lf 1892581)) (node (lf 3440961) (lf 9002956941965119864846) (lf 3440961) (lf 3440961))) (node (node (lf 1035927981531652230) (lf 6641539521041959993372) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 10804707336) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 1098956382188716040) (lf 16577880275) (lf 16577880275)) (node (lf 3482023) (lf 1108013059601661974) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1206988891270283277) (lf 837756396606275614) (lf 11140481062) (lf 1206988891270283277)) (node (lf 135802102669479) (lf 9371909846634584522782) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917878962176198) (lf 141300532297750) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1135045111048782010) (lf 9224011624975863758860) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 116560313417860) (lf 963880277192015939) (lf 108858899480644) (lf 116560313417860)) (node (lf 8523341855) (lf 9298276001523035996206) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 11141390374) (lf 14832853149) (lf 14832853149)) (node (lf 3408145) (lf 1098956382188781582) (lf 3408145) (lf 3408145))) (node (node (lf 270367) (lf 7527082309176361648144) (lf 137452510462026) (lf 270367)) (node (lf 8486466157489704943750) (lf 9298113888429124780108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 1157562556744679498) (lf 15503777959) (lf 15503777959)) (node (lf 3408201) (lf 891797393312530454) (lf 3408201) (lf 3408201))) (node (node (lf 1044931881915957412) (lf 6862972507520915324956) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 999912930287337614) (lf 10805411848) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104664461525) (lf 1044919782924828680) (lf 139104664461525) (lf 139104664461525)) (node (lf 3506553) (lf 10335174682) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1171471) (lf 1144001175226966046) (lf 9076843010646034153510) (lf 1171471)) (node (lf 12416639145) (lf 8855256902879259574312) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 1157516374034399258) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 84671790792716) (lf 2089087) (lf 2089087))) (node (node (lf 50029859676187) (lf 1144026468625399884) (lf 1099005860212703300) (lf 50029859676187)) (node (lf 1564849) (lf 7822338321638029361206) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 127554154201138) (lf 14967070935) (lf 14967070935)) (node (lf 3277083) (lf 9002758783581515202574) (lf 3277083) (lf 3277083))) (node (node (lf 99517413531813) (lf 9298275985030361579536) (lf 16509747308) (lf 99517413531813)) (node (lf 1044953874766045382) (lf 9371909873022863589454) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136904835670185) (lf 1157562558757945448) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424597) (lf 409622) (lf 3424597) (lf 3424597))) (node (node (lf 103915460010125) (lf 9371864809538799108124) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948557) (lf 747686058225090572) (lf 16174948557) (lf 16174948557)) (node (lf 1684415537855774774) (lf 1107976775717404680) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3506559) (lf 1044919783193903130) (lf 3506559) (lf 3506559)))) (node (node (node (lf 113811198697607) (lf 918828887084204067) (lf 134148203774002) (lf 113811198697607)) (node (lf 16845856923) (lf 9298239969427482083368) (lf 16845856923) (lf 16845856923)) (node (lf 121510733439179) (lf 1125988427864424474) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056881) (lf 9395798028) (lf 1056881) (lf 1056881))) (node (node (lf 1286173) (lf 1117024657037197379) (lf 9076707920249398837318) (lf 1286173)) (node (lf 581699) (lf 9150666024534118629430) (lf 581699) (lf 581699)) (node (lf 1827037) (lf 127554154201156) (lf 1827037) (lf 1827037)) (node (lf 3309863) (lf 7748524301755060109326) (lf 3309863) (lf 3309863))) (node (node (lf 10846928735012546469922) (lf 7527046284777389129752) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1679437) (lf 9298239996915272777818) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314408012) (lf 1157562559697469558) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3260771) (lf 13288128534) (lf 3260771) (lf 3260771))) (node (node (lf 7583703057) (lf 7895990176750040891422) (lf 7583703057) (lf 7583703057)) (node (lf 1089990970954113218) (lf 1157562552583929868) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 134148203773960) (lf 2039929) (lf 2039929)) (node (lf 927820693310300176) (lf 90167201644580) (lf 927820693310300176) (lf 927820693310300176))))) (node (node (node (node (lf 108862792384647) (lf 878288799225069596) (lf 11006738468) (lf 108862792384647)) (node (lf 12416622757) (lf 9371783745845017919518) (lf 12416622757) (lf 12416622757)) (node (lf 65426781003847) (lf 1157559254183215118) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727731871803) (lf 884744) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12147990681) (lf 1116992771199516707) (lf 15570108466) (lf 12147990681)) (node (lf 16980091053) (lf 9150404811357684154414) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 141298384650278) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 1098955282677858316) (lf 3514795) (lf 3514795))) (node (node (lf 52231030431771) (lf 6862900443329807499280) (lf 115462277578826) (lf 52231030431771)) (node (lf 127007486189767) (lf 9371864833728054919240) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892547) (lf 17248600134) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 9003056021156922195982) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241161) (lf 7822131141761518780444) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858300615) (lf 91270269943816) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867093) (lf 108856348950536) (lf 68727597867093) (lf 68727597867093)) (node (lf 3277173) (lf 135247849947158) (lf 3277173) (lf 3277173)))) (node (node (node (lf 95118293082253) (lf 927828389891694622) (lf 11140628518) (lf 95118293082253)) (node (lf 135252682408119) (lf 9371927861033094037534) (lf 135252682408119) (lf 135252682408119)) (node (lf 1108007568553951430) (lf 127554154201110) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727732019293) (lf 909804095509020684) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 47832447049751) (lf 1135017065582231619) (lf 1126008766681628740) (lf 47832447049751)) (node (lf 17114325179) (lf 8043618184630142189620) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 1107976778603741222) (lf 16980353229) (lf 16980353229)) (node (lf 3211543) (lf 84671925010446) (lf 3211543) (lf 3211543))) (node (node (lf 1319071) (lf 9150404794865009737744) (lf 127557442535506) (lf 1319071)) (node (lf 40136939708425) (lf 8855419052257054507084) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 14093533217) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195211) (lf 90164517175318) (lf 3195211) (lf 3195211))) (node (node (lf 12550791341) (lf 8043600157037493141532) (lf 12550791341) (lf 12550791341)) (node (lf 5436465169) (lf 134148203487240) (lf 5436465169) (lf 5436465169)) (node (lf 9298276040563618513108) (lf 1107970178647539720) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3277179) (lf 1044919782925172762) (lf 3277179) (lf 3277179)))) (node (node (node (lf 43433863667727) (lf 900812289283219496) (lf 134151559610406) (lf 43433863667727)) (node (lf 12416622745) (lf 7600959370658021179432) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 891801247240732698) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634616894) (lf 7453232280287582666764) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1270064574955225115) (lf 1135020364117164099) (lf 134148204101700) (lf 1270064574955225115)) (node (lf 1548465) (lf 7896134305132256542774) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 1318962) (lf 14967038159) (lf 14967038159)) (node (lf 3473693) (lf 945833992576712718) (lf 3473693) (lf 3473693))) (node (node (lf 125906229469349) (lf 7526974227183351070744) (lf 135256305746036) (lf 125906229469349)) (node (lf 58829174317131) (lf 9372081009808703979598) (lf 58829174317131) (lf 58829174317131)) (node (lf 9150666052579047833768) (lf 141303753916524) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424599) (lf 111055641018390) (lf 3424599) (lf 3424599))) (node (node (lf 11879702695) (lf 9298140883638609985564) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 891801246301208588) (lf 1728595) (lf 1728595)) (node (lf 140204444672183) (lf 115454224252936) (lf 140204444672183) (lf 140204444672183)) (node (lf 702640709056036880) (lf 134150754304026) (lf 702640709056036880) (lf 702640709056036880)))) (node (node (node (lf 927837190414786694) (lf 1135001672419401772) (lf 1044943972181000242) (lf 927837190414786694)) (node (lf 4094124061) (lf 9372080988917983051816) (lf 4094124061) (lf 4094124061)) (node (lf 121510733373595) (lf 90170758561828) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105585) (lf 7748524300655548481548) (lf 2105585) (lf 2105585))) (node (node (lf 10478164998020239958042) (lf 1144046255204073507) (lf 115462009143366) (lf 10478164998020239958042)) (node (lf 1663171) (lf 9372080996614564446262) (lf 1663171) (lf 1663171)) (node (lf 1826977) (lf 1318980) (lf 1826977) (lf 1826977)) (node (lf 3359023) (lf 9002902898769591320590) (lf 3359023) (lf 3359023))) (node (node (lf 100617059377319) (lf 9371765728147973521432) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710789) (lf 9372063014101892137072) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 9395339272) (lf 1974385) (lf 1974385)) (node (lf 3211625) (lf 1044946171204288534) (lf 3211625) (lf 3211625))) (node (node (lf 16174686383) (lf 6863008537417445982238) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158341) (lf 738678859104550926) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955257345633878072) (lf 1044943972181000200) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 1080943082922860560) (lf 90167201792036) (lf 1080943082922860560) (lf 1080943082922860560))))) (node (node (node (node (lf 40134926082057) (lf 878304192388087836) (lf 135250937036836) (lf 40134926082057)) (node (lf 1098981675520925860) (lf 7896125284738862252062) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 103367511432038939215151174) (lf 90170758299670) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13946297033705294348346) (lf 16509747208) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 12147990661) (lf 1144014369366392867) (lf 135247849947186) (lf 12147990661)) (node (lf 4228341807) (lf 9371864819434403758126) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 1157533967026012198) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 9224470992137856385036) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614550765582) (lf 8043492064049366286352) (lf 9003056054142271029322) (lf 86441664369572614550765582)) (node (lf 127007083520135) (lf 9150548940839411433544) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241445) (lf 1157540566511796298) (lf 15638241445) (lf 15638241445)) (node (lf 3260741) (lf 1107963581578444814) (lf 3260741) (lf 3260741))) (node (node (lf 101716168335525) (lf 9150296715071022415900) (lf 101716168335525) (lf 101716168335525)) (node (lf 113813078204559) (lf 108862456250376) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675407239156768820) (lf 7247937544) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3252619) (lf 16778215446) (lf 3252619) (lf 3252619)))) (node (node (node (lf 112710479093893) (lf 963857187447791646) (lf 909818391442309158) (lf 112710479093893)) (node (lf 3825655833) (lf 9372080983420424912926) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 2105366) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419772) (lf 9395421196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1252047979033116695) (lf 981896874993221667) (lf 13556596804) (lf 1252047979033116695)) (node (lf 17114325167) (lf 9298077846437966217268) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 1157562554328760358) (lf 8523604059) (lf 8523604059)) (node (lf 3408153) (lf 7748371179367729233934) (lf 3408153) (lf 3408153))) (node (node (lf 303139) (lf 7527172381168909221904) (lf 135254024044626) (lf 303139)) (node (lf 99135754527527676485877828) (lf 9298239989218691383372) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1621361843598065704) (lf 1157560358258262098) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3359055) (lf 11006148630) (lf 3359055) (lf 3359055))) (node (node (lf 1523886) (lf 8043618171436002656284) (lf 1523886) (lf 1523886)) (node (lf 7583965257) (lf 137449758998536) (lf 7583965257) (lf 7583965257)) (node (lf 9298262528114529304756) (lf 90167201529864) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3391869) (lf 7748524308352129875994) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1216014783430770703) (lf 963862685005930536) (lf 9224471006431507546150) (lf 1216014783430770703)) (node (lf 16711622809) (lf 9298077839840896450600) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 1157540563290570778) (lf 16711884953) (lf 16711884953)) (node (lf 1153061709118619870) (lf 891789696731332620) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 120407194837147) (lf 1135023662652096579) (lf 16509747268) (lf 120407194837147)) (node (lf 1515681) (lf 9298086854736732602422) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 141303753916466) (lf 14966972575) (lf 14966972575)) (node (lf 3195173) (lf 1098956382189010958) (lf 3195173) (lf 3195173))) (node (node (lf 810742502202318980) (lf 7379409281792660979736) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12175256455500821782594) (lf 9150566962934502342742) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 8255266891) (lf 17248993398) (lf 8255266891) (lf 8255266891)) (node (lf 3440993) (lf 557078) (lf 3440993) (lf 3440993))) (node (node (lf 12819226767) (lf 6715371534432717832222) (lf 12819226767) (lf 12819226767)) (node (lf 1522266157846519874) (lf 1044923633632083980) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 140204310323415) (lf 134148203626504) (lf 140204310323415) (lf 140204310323415)) (node (lf 756683906732064784) (lf 7453232293481722200100) (lf 756683906732064784) (lf 756683906732064784)))) (node (node (node (lf 9346855575561) (lf 927837185984978990) (lf 1126008766681628722) (lf 9346855575561)) (node (lf 8389107765) (lf 7527172396562072010796) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 1157540563961659428) (lf 138003676356811) (lf 138003676356811)) (node (lf 3219847) (lf 9002902897670079692812) (lf 3219847) (lf 3219847))) (node (node (lf 12684861595) (lf 1135043453861691459) (lf 1044943972449714246) (lf 12684861595)) (node (lf 11953868503918762827842) (lf 8043708259921224646714) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1810593) (lf 135250735710276) (lf 1810593) (lf 1810593)) (node (lf 3309875) (lf 909805197302775822) (lf 3309875) (lf 3309875))) (node (node (lf 127004935774343) (lf 9371846792941266337816) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928551661581) (lf 17247862817) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753663492304) (lf 78068681129992) (lf 140753663492304) (lf 140753663492304)) (node (lf 3244397) (lf 1107996566926999574) (lf 3244397) (lf 3244397))) (node (node (lf 11879653521) (lf 8855256897381701435422) (lf 11879653521) (lf 11879653521)) (node (lf 12544308438262711230532) (lf 88520216051726) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905641238745) (lf 1044946171204288520) (lf 136905641238745) (lf 136905641238745)) (node (lf 756688304778575896) (lf 108862657576996) (lf 756688304778575896) (lf 756688304778575896)))))))
set_option maxRecDepth 524288 in
private def p30311 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c92f8a04a53714cc1a84ae381161ac434986c1018d0476339867115ee199c27a82e705a6129c14284ed01f20b2408e80cb15c54a66338867715e219cc57b850709fa2ec42b4856714f62b541c680250076010c49c89b9026a07bc2538285251e1abc34886d301f54a5e338867515ea140c1709295849648444bb528f804a00ec49c8135251d4a4e8be8724a523159c5d8528f8786022a68fc46d1a3d4a360f783c30af94a2e14284a70bee1914944c7a90f831f043df52878a0e0b9c1729286a35746ac2a9528780760252942c5970886127c2fb928387fa1d343d451958b164652940c6e50d8f1d6439046998d321b1a93fc21d0b7149f625380faa4f7143438c92798f661da293bd1a903a149d616d82d30e9209c2939c2f106c149c61ef926f80021d1c3c28684a4db141c28183508d3b1ecc34e526b8dd605d28f7c0a101cd1bc637891ef062149a611291b0a48b07e40a781aa854b10f43368241054a172416485f5248a1c3a933c2f5065d49961e68348a4c7487c07d526189ea0eb292fc2d309ea04a291fc4ed247e0ffa91dc4ed0cae48ec3ad47c98e0608523dec7c90f961ef292ec51f02c9496e27a84f705d1161633b8584a4b31c34164525782f206ca92ac1ab036a14a40c7470b8e160b22929c17903c549460a781b4a49f0bd418c8008a49b07cc0dc520fa41e178a2f3c5e70a2a17aa925c58d0bc5492634c8766a48f05dc11952458d261eaa90fc4ed0da61f043ae40f5a43e03d2921c1390972010c084524189da0fec91fc75d0e9b1f043a647638d2e1d8c276469b89da1d6c34d87c90cb548f618c80168e171c2c91dc7cb0f9148e636586b78f6a1ada91bc1b3002a0d3a90ac01524291b363cf86cca46b00541a45233829e0742918c54f0c1148be15881be9923324464982e8a45b04ec908850305d148ae07d82150daa1eb438252298b1a146a913c5890a3548960a7828f043d488e294851aa44311541e68350a43f1b6416486970e25487600a8008a437085c0cf8164a433029c90991aca42f157480b52158a5e063a909c459242304ec0644123826e0ad4091520f8a2e14b4295920d802e00223a2c7390e89482e12d80c8a4131e7c356520785ee0db2193c2f5064d196e334865aa40b19ac25382c901f61c34901c7c10da54806164878d0f1e1c428ffc1cb008947f6290851a8e7f1e1c3e5873e8efb1ecc3be51fb843a059a556c6eb02e11dae3b5850c8d731e1435c4a9f8cee19cc3388ab3155a159c54f51f98a0e0b9c172803b012146d62c791b4a3ef1d6439551f5a33a1ba28f9d1890d99478e33b867523c547c600086898d161a22347c68f0de147be347872ca3db1c9c18951eb85e647828f4c10d01b6017c36586ab8f6a1aaa44ac2ef072622528d8c141236205d28f3c4191889479639587590ddd30be20d8c2ea35f46bc3934aef8cee19d429c853b15dd478e29c853b16c9478618983df23bf1c9c3da8742912b15748c247398f3e1ce23a4c6730ce22254316862904c216242c685910e91477618291db8e3219ec33cc679000147660e58166a34705048d151d78456309a664ccc908d2314a571c12714091d260b482d305c208d40a08cd91abe089c10586ff0d161d2457151d5883630fa571cd3b05e6357433a86710a0613f42068cf907ee0f6c57185c515c9474e34391a08dcf1a3c37351cd85e60f728c5d17d0e81225644a8cd8a2eb00048ba814c912b462c23081410ce619c444a850f0a2a18ac13091d30cea19cc69d8d5d05e616dc2dc83f1041a47328e9c46104c234ec1798141239e0f743a4868b0dfe082c8e8c225187d473e1fb8cf8a39b08248df83dca3971d643a451c980562f8a8e2d1c50a19471e28683dd238b1dbc8e1c7850e8d46ce0078166912b462c44a85890b1a189c69d8d5d237605a416982e1046a050423091b30d0e1bb40df81d302e946ce17986750ce61bf43a3820723660f72375c50d0dd61ed43b54895a316118433986710c56098444a51c185e60f7c10591bf8e921d6437f51bd9ace0fdc680489582d2050433a86710a0613d417082d3046617948dd8431112a082c37f868b0e9234ec1ef8c3f1133106c6af48958cea19c41798899114222542e28d3ea377089c8d251b98aba35428dbc141044e46462869191041546d633a867105c20b4c11985e4a31712148c551b38b36167457951b18dd646be33f86fb041546b600780aea357143c33b86750a0e140c29383490ab146a60078008a34f458c37d51a5844a31128d1c227041546863b7850ca33f1be48cec7b30db9466e8cc91910a1946661088208a317462c69246a58f661a928cbc2f10aba46028b2d1650e71465633a8673081216da8c9c20923231dbc8c7c7850df9462e6a884612315463600781d08d031a04000518b8aba0bc40a08cf906ee46028c4c79f0d01461e2928d5e9563172c5584b558b922d528c2c68306c91cee3ac873aa3070bc41bb8362a3031a0c1b1517f80260022341c6830e711cde8b787368e6b1cd48bec7b30e3145ee33a86710856178a8bcc2f10a1945de00091758dba1ecc33c51738a1a0c4c8b8c76b22df1ed4393516d98ce34942348d3a8d071a0c8b5c76d0a1945a621785e2a2cf15ac2b68b6ea2cb1e7c3b651638f6a1baa684c2ef05e234228b0c14102e9457e0a18206a2bb0efc0f685390af5) (q (ReplayFast.packedGroup 6 0x1d246714747840e19dc28f86750aa605545298cda82ab19c4109821d158101363388213158219cc5a386771682141c17382e5029e05545448095009a250a31cc51f0cee19d429481a10aa5084e103851f0cea19c45a28673168e19dc17082d3041a16641098d530b72335428a85870aa6355c0d089771959084e33a86710ce62d1c10682070a3e232c46686771682141c17382e505c20b4c2b082130b7214542c3858b0aa615440d08095046a250c08e813503de1434198820d0ce619d42dd83f10ce219dc5a08b470ad22a2413f88cd168a1da43b7867b0d0e1c643a382fd0c72080c57d81b7153e0a941ed8cec8c730fc466f89b91999084e3388677168219cc5a385610cea2d14122827f0b320834103851f028a232c466866714f6084c38186910f5217dc2238b17001e14340b285450c7129ee10386750ce22d143398b470b3219dc5a085611196233452986390a19294e17082d30a52149465a8d6712ef08d4113811c8c731da433d87190cea19c45a28673168e1664103851f119a19dc2a88331060233f2103c6750ce22d143398b470cee2d046a285691512081c290815b1a92166456042078ce219dc5a08673168e35142b088cb119a19d45a286391a92166431a85971a9e25dc2c8858d1a6233446a591d30dfa1d1c10389b98b920f6a4bbc6730ce218ac130850d2326334231cc6730cea18e493f49398ed2143231cc5950ce219cc5a38d45028a233433a8b450b12162c6a7821d0c722b042dd83f1048a34c43338cf1060a085438c87030cf61a443a087a907b610f42fb43618a1a45941b048a3a50205223e4c6950f191e2600880928e63112c945404d81de07042b48027009a2f8a2acc5590a1e155a33fcba1173a0cd45d645c18f1e1cc22ddc5c10a2216ea322c2e502db0b840d9411d8cee19d433986710cce2bdc5788af502da2b341df84470a6a1f244bb81330496228c53d81e90ad215f43c586930d82031c08e80250ce21f244bb816d159a141c17382e50036025449c411d8ce219dc578816d159a0efc33a8af50a6a19cc57b88a314f615a433381e90afa1e3434a87610e221e2c34986c10f121a4436986451aa6166455a87c912ee092c099867f088e028c061811d1371228e33887c912ee19fc33b8af10cea2bd40b68acd0a6a19cc57b88a30a0e0b9c17282e105b62bb42cc8ab515ca2b542b38d45251e074405280a3250e0024023801f0126294c0089244a51f19dc33a815b029e1562943c6710cee2bc4339929115ed2b96338867515ea1f244bb824b026605b456684470cee2bc41df8ae524a20094021803b137224e40f7928f0d5e1ac435986910d261a5436986c10e221d8408e80c4a4a3141c27e838c95db19c43e489770c8a19dc578867315ee141c27e8d530ace2b54572929507192b9633887c912ee05b4566801b250e24e23e4c67f0ce219dc578867515ea05b45668535088e19cc57b866705ca0b6c5768ae5013a026455a89b904fe09142fb92510f52074434881450f912b9633f86710cea2bd43398ae515ed2bb6322867f0ce219dc578867515ea19cc57b8a7b0ad2354c572c59915c9191633f86710cee2bc433a8af502da2b3429a83bf0ce62bdc333859515da14742a885150b724a5c53d81e90ad20a0c2be87890d221efc32284a7014626e294bcaed0a3a19d4339867702da154428a85b90a5215641709244a52b0094338867715e219d457a816d159a14d422383bf0cce092c2fb87ab0d26494409986b1137200dc49c81ef0115494601286710cee2bc433a8af502da2b3429a84470ce62bdc333928b253a159c49c803b15a92bb62ca867f0ce219dc578867515ea05b45668535088e19cc57b850709fa35142b4856714f62b541c680250076010c49c89b9253a092c122897715cb027455a467f8ce619c457b867515ea2b942cb867715e205b456685350a0e140c27e82e10cfe2b541c6802515da227c6a9856914f600ec021893913724a5494f4aed89fa141c338867315ee19dc578816d159a19fc56a838d004a19d457a853505ca0b846a2856914f600ec021893913724a7c124824514a6494455a489f8cee19d4339851d0b6e14542a8467f8ace0bec67a416d8ce219dc578867315ee05b456a85671aa105b694c86711146141c28184fd05ce0b9417082db05a605b45299265071a002c0048013012648b449c801912ed05b6283850325362bb494b8d5306de141c27e8d450a8e19fc0b6838c8cff0cc4338889f114219d433985c1041a335410386f90cf61c641808cf482db2bb40c8836f066219c4450850307e2499467a82ff0e321c6c33d867f0dd21a7c0b6867111462b86005800882db4a641988671113e004c00a8319004230446568ae100aa05b294bc6710cea2bd43398af71146141c28184fd05ce0b9417085970b322b9455a926501460e34005800900260054049924500892bb6338867515ea19dc578867315ee228c283850309fa0b842b4929714f64a1c49c838d06a20d240128041008614cc4dc8aed253a166455a921d24892bb6338867515ea228c21e8aed063a002294ec6730ce22bdc14284a70cee2bc41e181ef026a19d457a866705ce4a7294fc6730ce22bdc14284a70cee2bc41e181ef026a19d457a866705ce165c221929d8bee1ea43d586910d261b4c358875f01f2021c27680cb022a) (ReplayFast.packedGroup 6 0x4c00a8093025648444a88a3f1316227c31e923d063a2d5c5b6805301662fca44fc6730ce219d45bd867716f2141c2818351165214d400d8bac8f1b19cc338867516f619dc5bc85070a060d2431e878916511c4633a86730ce22dec2e48b6c8e0719d433985b9014616da120c56b1521088e120800305c2088c10e92188447000c0268223008e16d2111c6730ce219d45bd867716f2141c28182e705ca088c0498a77002614dc1a485591a8d16d633986710cee2de428382e705ca0b6c04a81d112a22a44015856b17c5090600182e505c20b6c1698241245a02a2120c0030482169c05340f58cee19c407a45a785ca0b8416d82d32459090620480030b2a013433a86710a0613d417282e105a608742da809d0b4e1c0c00a8011085e483c11b811d0482118c0da42418a06141c1a486770cea19c433385590d5e159c39882410f12296c4e5871112fd1e2629a867f19e21da619b8d108e6319dc33a85030a0e0d242ac8671164e262453a801f0cfd1c0e33b86750a0e140c17282e103561c0c8d583508e070b8417281ab0cee19d433885590d5e159c3818b27131229d429c81ec8e070b8417281ab0d5e19dc33a85590ce2199c3818a5b139625fc12487118a6e1cc2381c2e105ca06ac3388667088e14d46418ca9175a064c4d4896d04964a2a357c6770cea15643388b77130e29c4592853b03db007c5d6411b99be469465c40f58ace15b4547404d8cee19d433888cf009a03d40f6876f0236147400491ab0a0e140c17282e10446011c31e9235035518f628e86770cea19cc44f855101461aba231c6770cea141c28182e505c206ac1a485290aa110f617082d3046d088e28382e705ca0b843c481aa823719dc3388b410ce62d1c08d856901ea14cc02688cb119a19d45a2866705c20b6c10f8ac10b3209146478223032210f41eb928519fa228c182443d8cea19c45a28673168e013417082db043e2b042cc8b81048a09fc3b7802501ea14cc333850309fa13d469e8463166a10f42fb87a90d221b4c3df840d1662127c1ec80fb0c822cec4e7860b01fa1242231c40f0cea19c45a28673168e013417082db043e2b042cc8d3d044606445c08c8f048a09fc33b8b41023615a407a853311962334333850309fa33f42068b310292110c24f86dd0dca17dc33d868b0f521eac3a087210d221a4c1ef83010f7e1d7c1df864108c613b2111c671009a0b8416d821f158219d45a28673168e166433b80f50ab20cc44668b41023633f418087190cf61da42b088cb0a19046e08d81ed0ce21c0a08dc2230022046a111cbb1009a321c33882e505c2088a08dc0f50a6619dc3388b410a0e0b941738093128607bc33383c30afa1e3434a87610e221e2c34987ab18222dfc33a8b450ce62d1c27a82e105b60b4c61d922d0256260c511844b0496046c08c85f709da18f4164476f83da013433b8671168219cc5a382db05ca0744544856902aa250c467800917c6321c1708bb100fe30440088223835632b40c98a60842b07740c541ed809a19c43398b470cee2d0417282db03da002c0e88a890ad22ec20f6c00b05c20b94026867103da29840d580030ce62d1c33b8b410a0e13f417382db03a2025454489430ad22f8c013807f139e304408481dd0372037403941ed809a19c43398b470cee2d0428382e705ca0b6c00581d1012a2a244a18569190e2f8c0a380271582027c4e740f5809a085433888cf05b60b940e8800b001219d45a2867716821dbc530853716fa07b412480250ce62d1c333850705ce25dc06580fd139e011c14280f50f12334417082d31952088c4dcc233023925de33a8671168a19dc5a0876f14c214dc6688c6112ee32a43a492751a9e099457d49778cea19c45a2867716821dbc530853718c213d417382d3002230e40938c0d021a288a3b7c04d0e8f0b9417081b48e07233c0044215809a19c433a8b450ce62d1c33b8b4105ca0b8454485691a8a14dc0da8a60809b19c433a8b450ce62d1c33b8b41009a003410a8a610a6e1c0c54481630ad2147c6a2430b86161c168b8850c8e07072c02646af8a2a16e210ac04d001a19c433a8b450ce62d1c10a85990b2e2b04598814f0146012a10ac04d001a00940a286750ce22d143398b47042a250c35789cf0096129c142814f15820914098922a8d5f013400686710ce62d1c33b8b41006e2a242b48d530a4247ea10ac6710ce62d1c33b8b41042a053c5448569043a354a10ac6770ce22d041e181ef026a013401281450cea2d143398b470cce2b0413f82450e8e260c10a87030e0a1a4434986af0e1a1b5404382c90ede49f44e7476f809e19d4339867105ce03f404c925f0b76288c0898c6a8e8f19d43388b45089609143398b4704fe19dc5a083c303de04d40268025028a199c27a82e705a6085438186910d5e1afc386808701860b2402781190256288a026c04d0cea19c45a28677168214d458b853324d9084e283850305ca0b8491b42078a4208748d941558a0e0b9c1728094809b19d43388b450ce62d1c33b8b4104262b040aa8207029e013454489cf0ad2354c05185971661081e10386390ce2147c46588cd0cea2d143398b470cee2d042ac8553066214943a382e105a608d408e876f12ee32b41138d5692ef165c2b086350a1a1da433d871905fa326c11387491add1dbe66a8c970c6a))) (q (q (ReplayFast.packedGroup 6 0xe45618a8f129a16640f383b324be28f408c85f70a6618f400d8019164a084c538463d82662b8a265c6c10f5a1ac208cc1330f561ebc34986970d621c3c36280870592046406143b38ce619c433b8b790cea2ddc0518ac30b32261c2818013002249941aa8b250c7a006c5dd40978ce219d433b8b770b4e261c125844b0cce025c009801106aa14cc1d985f50bee170c2ca811513110ece33886750cee2ddc2d389870496112c09980250ce62de427a82e705c20b4c3d487af0d221a5c36986c50ed2030c4ee80fd024e28f405889b8874f2d6c0518ac286ab141c28182e505c206cc1a786ae822b19dc338850309ea0b84169843504762da405a811c812f19c433a867716ee169c4c3844b0266009433385070a0613f427a82e705a604ac51e8115012e132c0598b6913520e9c2178b530f7e260c1f08b71070a01341aa83b31a46301493180f500a6277401b894c9307000c2d386730ce219dc5bc867516ee2d6c054859701fa31ac0868c168f7f141c27e83850131132e33886750cee2ddc2d389870496112c09980250ce62de433384fd09ea30c406189890d7e165434886d30f7e1da432089dd0c1603f42498c1d08da2dc204bc6710cee13d416982e7025628f433a8b770b4e261c125844b026619cc5bc8667012e132c5b480b317e6030c35f86c10d221a4c4c1870f13ba03f40218039183a2a3c4a6811303ce0b22265c6710cee13d416982e7025628f433a8b770b4e261c125844b0cce140c4d4842f086a0f5c2e184cb0b2a10242f9928316b51d4e34b8752899713d433886770b4e261c16982e7025628f44d485070996498490349a98cee19c428382e705ca0c8c18e8b5301262c944a6801b00a62e3204bc6710cee13d416982e7025628f42d3898711f6025c4c480b316d20da4338867711f60c8c265836a931319c433a867716ee169c4c3824b089604cc012867316f2310406185970b321afc5ad8ac30d22028c369876913b9132e338867709ea0b4c173812b147a19cc5bc867516ee140c21783e1090e2d6c2cb8c6b182e043462041158ce219dc27a82d305ce04ac51e867316f219d45bb85070a06130426584c716e22d4c5b48323085e0e9c1f0848706ce2d6c04b859718d6045460b498591f6002204ec6730ce219dc5bc867516ee165c2cc8b5b013a2b0a07cd21f01f1260e28384fd0da61da44bfc025071925de20c8b6892db1d943624943802200223b4c28501f50ece33b867107760ecc5a9467f8ed219fc673833919e1232e34b81330d8a031a381c6770ce2232c29a8702919719dc33888cb16491d6e36d875a8f3b141c17382e500c60242359c6c10f5a1d7a34ac6950d651b6e3e586da8f1b1ed43ce468b84ca4642120c13f028631d20bec68500010266026817d0d161e343b485030a0e0d24120868b0cea19cc17282e1013206d410e85210b7616e4204858712851da633f833d0ed1250e27a8503085a19c41208b211a2a34d420b8d568f1b05f434585030a0e0d240268b9d19ce33c419c824119e91a2e2818507069219dc33a86730a3a15642a884630a2a49fa120c6770ce619c45948567164905f633b86750ce60bd40be851d0a4e154c2a883310f1a1a2c12085b90b0e340421e811d045230aa120c04d012e05f428e85270cee19d42a9855106620bd43c6868b19ea08744a140f58cee19cc33880f504822de2345c51d012e19d4339868b0b7216dc451c0a500111a2e0c88097009a1a2c106821d1146250e570890b85ca0b6c0e880f50b69228e0a182e505b6321c0a586dd0cf61be41048261001206f4390c00b03a11a2e2c5858905da064404b86750ce616ec1f8868b1a6a356c18187190cf61d041ee846108ce0dac691468b85da050c02686770ce619c41bf890b06061c8434586e511460522485cae123522f323c6c78d1985233e00680088f1b025c3c6804c914715ac2b68b788f1b33541bf8ae117a51cc604a894c82fb025c02682e505c20b6c169922d02f90266283850306a219dc33a8671013235145bb8b250e0714ec53842238a4205920f6d1a9036905f6283850306a20bd433a867309ea0b94170817d036a06cc10e85210a5e16ec2dc832d0812161c218417d8a0e140c1a886750ce619c435780990ace2dec594898b14ee14d40f640998a0e140c1a886750ce2351467a8bb1067a232c5934097809a19c4283850305ca0b84111878d0e060d4404b8099002a06cc35785671a8a33d45d88cad032e0cf452d40998446025c381878d009a0b9417080990e6208740da4099800e1c0c111809701321e3402686750ce6141c28184f505ce0b9417082d30b76102439881b5036605fc0be85210022146c930811d085e04ac2c383691146355c3c4cd0106ee34b2398c5070a060d4433886af0e62159c3c48d45119714dc52d40998a0e140c1a888cb119d025e33a86730132025c2dd48cf8a0e140c1a886770cea19c44c389890f1225fa465c6750ce2141c28182e705ca0b840098015012606cc908890b0d5e25b44c4897f0a6e00745d6470384461e3402686750ce2141c28184f505ce0b84169851d0c7a1c0c1a4831d0b0e004c00a823b0256484408e811b114626242e48984914719dc33888cb145e2da405888a2919719dc33a86710b9202d45bb88a38ace30ea3c6c6730ce2141c28184f505ce0b9417082d30f1a) (ReplayFast.packedGroup 6 0x19cc3388b571566015460946878ce619c45ab85a712a20b9c27a82d3025628fc0298c128d0b1d9435a467b8a0e13d418c83ac8b4f0b9c28382e5012515f60f783c3010d07b6339867105c20b4c11b81ec888719cc33883fd920a00220f6c1ed15ed0f762c3851d0a4a146a04dc09b009907b633986710e2207b45b643a78eca1b621aac5870a350cbe17a85070a060cbc19482058a4e0d420f6c0b51889045608a851a807300e44ec89c701a6268a01cc039142e033c587411585ca0b6c07ac52103a1027e29781e2813b0bd41cf836c813314dc12492010af900e606880cd146d00de01b84fd0072141c1c640978cea19cc04f80a10b7500e633886770a0e0b941738037012a253401c850305c202645dd809714e200644c140398ce219dc01c89dd0ce62de433a8b770b2e16641d340978ce219dc28382e505ce00dc04a894d013a19cc5bc867516ee025c5618599006e02645f4804d1aa60dfc67e409d809a00dc33b8671151e03d48e44039806e19cc338867716f219d45bb850705ce0b9417082db05a60254916894d130e00e4026802917120064538809917d216645618097013703d45f1409785ca0b6c91940398a0e00dc01c84fd0711020e3498204807319dc3388083012e2d6c17282d305b60b843b4922d01362dc424388fb0cea00e42888515013a1abc1aa855103d9027633b86710106032c04b8b5b007219d45bb82e505a60b6c170922d130e092c225809b16e2121c245867316f20a1425381310cce03dc36986910f5249b429985f70bea16542e18592812f19c433a867716ee0b9416982db05c248b44c3824b0896141c1738037012a25343398b790262199c28185970f1e1a4435f87a9018e17dc00d853306a22c9201cc6710cee0b9416982db05c21da491689870a0e0b9c01b8095129a020c04d8b71090e23ec28184f5022a00241aa8039003229c410980970a8a10bc04e8b69016628f201cc6710cee141c17282e7006e02544a68503171200e401492650edd0d56338867705ca0b4c16d82e1245a261c28382e7006e02544a6850309ea2c94357801b012e2ea42178977174104561f886710cee0b9416982db05c248b44c3850705ce00dc04a894d0106026c5b8848711f20454592801b17122ea401483dd0e8219ec5ce87190609045633a86730a0e140c27e8351081a029428e85b88137118404d409d89ea0b4c173812b0cee19d433885030b4e004c0088987085e178c08a409b810603bc01b86770ce223ec27a82e705ca0b6c169920701ce04ac038806d24ee06ea042c2e105a608cc2968236810700dc33b867109ea0b9c1698127147a02145b880cf09822f2c04d89870ce219d433b8b770496112c3398b79050a129c09880370cce141c17382e501ee1b4c34886bf0eba031c27680830e61026e338867705a613d41738127147a033c01b850709fa0272042c6710cee00dc28384fd010a026c4c3809d813a0d54635409b810a19c433b82d309ea1da41738127147a19cc5bc867516ee140c27e80b301622da408e83fd01362d6c1f0849108621774315409b8496112c14284a70262199c17082d30b2e03dc369809b046d0ff63b486710cee0b4c27a82e7024e28f405880b30cea2ddc225808508c219cc5bc8285094e04c447b826108862d6c2cb80f70daa314c34991c1040b1d3c1fe40858ce219dc47d8085040a0022221c6710cee0b4c27a876905ce049c51e867316f219d45bb86670a0613f4225824b01662da41f084310922170c30584430b2a1032221c285094e190494485f281371a442e187a90be50216338867705a613d43b482e7024e28f4088810f01362d6c33886750cee2ddc221867316f20a142538131006e199c28382e705ca0b8416d82d3012a48b43c7894d130e1a4412586bf0e1a1d7406382c9010a13b204dc6710cee0b4c27a82e7024e28f401b85070a0613f404d898701662da41f0840d06ab0e3404c42058ce219dc16984f50ed20b9c0938a3d021a00dc47d82e505c20b6c1028985009a0da43ce894d00522f14008922d171206ac3df8986840b1da428182e106aa484433b867111f223dc3b4810d00021a1434386fd000603340778987014e02c4106820517f90d5633b867111f60b9417082db05a6004c008922d130e0d5405980b1022a147c5b4811d0a4a177428d4985806e49424c1d211130d1efe00c8a708f1f19c433b850705ca0b9c01b80950f1e25323b4c6710cee141c17282e7006e02544a687690d221e3e369867316f20a1425384fd0f1e00a41c6876e8f1f04c407d47698ce219dc098867516ee1afc2d389870896092c06146f58266129c3b446c598c217c463646978f1e1bd2273c00b0396058a1d9c58b0b6d0b1e3d686c082331c3c1644037801600dc33886771309028e17282d324a5025e00186770ce219d427a82e705ca0b841698013002a04ac0d981ab147a149c28f89a90aa22da492780b316a6014c5f94039800619dc33884f505ce0b4c927801316a62e340958053147900de33886750cee2ddc2d389870496112c012867316f20b8416d8039058e0a1413f828313ba2b0c54780fd248600dc026894d077a18f400d8019164a29c41099245029e151c00a8462807319c433a867716ee169c4c3824b089600943398b790cce0b9c04b84e7094e127c25189dd16b6013407e80a30086)) (q (ReplayFast.packedGroup 6 0x497c3d5851709ea141c04c804f075a0da42948503123a05ec6a383470e1924b66af8a3d19b1247604c804f037624b48fc891d144a01444a248d1920a14b43d5890511a206fc0bd850309ea14b4216852912ed23ee47d8b4e91a3241429687ab0a0613d4482852d085a14a4468817b12ef1b543868d4691a30b6c169827104c2140c27a89050a5a10b42838099009e0eb428b81bb11a21ea41b4836d23f2038c496891d80aa015c48e48d18cea19cc3388b4f11a22d2c5a68d5f19b234ec6b185c712ed260e2e28d5e920b24144c1479d8cea1e720b5c4f50a0e026402783ad0a4a145c6a3875b02d61c643d4805500ae0da41b691f901c6244a38cc6770cea1c624c1c9d91305290693a8cb0930713d4281842d1306345a398c6770cea1cc2517c48b0c5127be5178cb8925b013c173850705ca2a844f78053012624b23d4ca431a2d1e763ce87a9148a14d45204a2f993e105c652470d8cea1c345174a4f926601444fd47bf89ea141c02783ad1ac6345c69287110726273a388c7bf1a2d1c3633a871123c61c32521c3931a4928fe0a1820a861f0bbc1874a3d845230fa04cc2d3013214b417082370132304c0ee81bb0a2e0044004852905ca0b840c38a3782a206d2517c711163e14dc52c4a23829a1b7628692790db9262e16982e1046a262a197c317065d0c6e29582d305c208d4293831b1317046c4c540998132149c93680990a560b84169823b0a4e32c46af8d47187e1914115875a942f0e7c60949dd93ba347c62f49dd88d6119c62d4099813227663a48cb0806b00d40e849cf8ce619c45a68b4f0c1e2d2237ec6730ce21bf430b8b070c1e2c124e5cd3b083230fa4d4d1630e351bf633986710dfa2c0a04cc9a90131271e0a19190937334ec6a883df0ab647124dac38f240d241633a86710a0613d448249a98a4a191436a80851346262a3cec6770cea1e724d1ccb123a233624c5c75b1a8d2626177814124d505d60ba868980021a24377498799c60894624468b82861a2a04ccc130a0613d468b8099130b10b44c1c2d305c208d43398d631962357c66c8d3b0282089c20b811d15d618444bbc60f2381026668b850309ea02640e9843512a30b4c1708235023604743398d631962336444f8aeb0c2246c20aac1d302a9253628680010d121dc20aacd631962357c66c8c67044e09948d8409985a60b8411a85170a2a141c28184f505ca0b6c0dd81bf04e210d408d878f07de0e9407180e100f205540e5803b0356026468b889f9abe107461f4099823a19dc33a86730cce2bac56b8a9515d22b9c4fd89b515a229341da82ad03ca04bc142856701311eae3d5889f1a391eae3df87aa9217074c8d84905810a10bc2f348fb95ae171c5a548f78cee19d45b285c715cd227e6178d0c8f7f105c20e8c348e2319dc388476d8b8e470208dc76d1846046c1148c968db319dc33a86730db11eae8f38d3e8e2329ac8f18b1c8e0719d433880370e061c4429c8b268f5314dc29c8a9c8f3b2aac521853b15351e3e28b8515090e0fba3c5c40f22e51dce17783130c37000439387b50cf9185630a861b01351dbe8e283de8eb719dc33a875b15de2b2429b8aca8edb046c3b4c22723ad1d6e33b8675149e294429a8a468e9f1bac0b9473195ce293429b8ae88e332994533853514ad1c4633a86710e0629d21a6c6750ce20d3438885c70b8a2a52388c6710cea0d3408e85c915511c3629a8a6c8dfb2d843088b628de31dcc28646d996ea29bc29d8b228dab141c281834e8c2f187430b809a8da72f9c1be8d508d8329f43088a8c8d7f1db48bc46b582822ab2359cb39166e15a454146ad821a017c00091890d591ac60988247018d16962d285af0a3502460fd8090869b2a5c5588aa686970d2c280834c8d5f0f34255850a8d2719bc2bd467f8ce609642d586048c870a1432144a585ba0b3404f444389da1d6c08f43fd801e497207dc1350052129407d40d5800247cc06a41ed8b160be420483ec8193092c22584ed0d66030a04dc6710ce6141c17282e703da02544a881350cea2dec28182e10192262c125844b01361eb436083fd1652006c06343fd8ce219cc17382e10a0603244c5809b0f5a1b0428382e503da02544a8867516f6112c125813507fa29dc00c80c687fb19c4339850705ca0b9c0f6809512a20b8428180c91316227c1a4852707fa004c33a8b7b0cce112c125853301361eb43d585f50b8624148d4801305ca0b8416981ab03ba08dc0c7409b8ce219cc28382e505ce07b404a8951113e14cc01b83c303de04d41fe804f0cce140c27e86b10f160224946801b00322ca453b838d06922d1c04d80131216054422141ed8ce619c4482800b00120ff433986710cee19d417385070a0613d417282e1002600441a480c91652262c33f85590356147c2a88525086a07b2348c58d0c55026e3388673168e2a44015809a8d0f1bc40b9467b83ba06fa2dac52b0b690926124819c8b6b163c8bd43fd87fa19ec00785070ce619c427e838d0b6a2d1a33dc67b0ce619c44828ae087fb19cc33883fd0cf719cc338867b16520b9c283850309ea0b9417082d3012625443438015019204ac4c58a3f00362e3402881e315651a1e34386710ce6141c17282e70126254433d86770cea13d41698559075a494c34846878ce219cc33d867f165119ee33d86868d23) (ReplayFast.packedGroup 6 0x358c16982e1046a32c43c7811d0ca6013c333816b12a2227c1c888f703ca15ec0ea87870f961bda105c51b0a3e155a04cc0850cea19c428184f5085a186468b85cb05ee0bf423186390482026428384f519b234ec3d5820b075a0db42309270841702144a4867b044209848e0820b08c21bec90387b5071e47b2388d16f0dbd172e23187110859118e4ec842d9a2e10b42e582fd0c72021433b86750ce2140c27a842f0bc6144423185528edb07440dd45cb8b9610b63c5876d085a1efc6b1489580160e323dfc2fd0c720bdc27a8507075a0db4230872b0482026469d87ab0edd10b627e84f5091a140c2168d5f0f7e304a3c5c9b90edb140c27a898485fb0bf468b46fd84c2184e0e081bc8bd70be404282e70a0e0b9417081dd0022062c03b8009036a003404a42fd8c2617ac33a8671010a163c2f1840f0ce60b9c28384f505a60bf43488629236a09841378461090a049c1d2864505de30fc6338c130f52043418980db0e4e1ed4365464583ba004403d42fd8bd6021430991b50b1e0be428d86750ce2178c20785e504420bbc28384f51a8e358c66c82fd0cf60eb460986450d07050c17c890518ce099448c464582860bbc69289210f524644341861706c90bf66b18cd902860bbc16d82d304c209c48c88921090e0bf2309c5eb010a19d4338850309ea184c30cc58d22d118560a191c08c2713d42f58503085e336469d81431ac60bbc33a86710bce088430989cb0c2e18543b7461385de358c66c8d3b1396050c8e091910c32184c04d45eb8ce619c43b685eb0c8a164448e46458dfa358a2f5c76d05ee17ac1b6846105de351c69d87ab07be1d0c3da872706220ce45da45eb89ea141c1d6838f1372191465485eb192d1db632286fd196219cc3388d631a4a33640a187110b2218a423089b9182622546a847119abe0bbc33986710e2234ec4dc8c130f524784230870322d905ae0b586750ce223ea37ec50309ea10d43228cb10dfa1db430582db05a61e2c13881bf03ba06f417c84f50a0e0eb41b491f905ce04a46098cd918ce099444f8a0d15fa014c49d478b85f2141c27a890513720eb23b6cd251242141c27a83a519b2050c17789b918261ea43c5889f0ed91a0e17786828edb0bbc4e7831308c21db24dcc08505c20b4c11b89488edb1cdc1b246fd8a0613d421682ef0c8a32c469d8cd91abe1eac0a1876d13de1bf423089b893df0b84169823704c20bdc66c8143010a141c27a8949075a0db4230892d23811db60a18d3b0c1619d433884fd09ea123469286fd08ce09845af876d16c5261e0e88977808200224a4c1dd0022063a4a3c2f70a3524de13781be85fb0bbc2898511240e0dac1f6838f06de0fc418982fd19f124862af8d248c8b05a40428645236a172a48cc72b2321223e13786918ce619c434846d585f2146a322c1690c8a1b544c5415582aa06fa3c7d1bb19b11cae2ad8d508e1b45bc37d45cb810a19d4338850309ea0b8416982330b95060e28184f50a22060a381c26f0c5917ae65c8143193e0bbc33986710a0613d42168ca513de0c4c39387b50df61d0c1ef83db08c217ac10482610c2e18b465f45eb87e219d4339820d0b7632d42f8859d16d5172e21785ea8aaf021433b86750a0e140c17282e103560d242ab42fd866a1c948be82fc868f1074189409985de0bcc686408581320b84297808505ca1c3204cc099010a05ec0bf85290a2e0b9417081bb146e00220b6c987197d02661a38099009e145c28384f505ca0b4c1d681e3037e05b43d48cb1120a49d20b6c099009e0b4c27a8507075a0d1c28b82e702da24644828d091a2e461c095809905a60b842928235009e0b940f18085032219d433882e70a0e1e3c0b583130e561d6437780930e06172c2e3888f02e632c248cc2d30132013c17281e3148206fa3cec9fb00a624ca386c527036505b6172816d01091c0e51480511291172e5138051128d060e21a83ee82d719d4338816b16aa04720b5c5c50b962b72042c0850a5a357c04285291a8e021449b852f09ea14b4281870302d6060c3ad85cb086a1c320b5c2e70132013c28b8347010a14bc27a8507075a05ac3d4890524be0da433b81bb0f3a47e402a80571242246429c8912926f14bc29486d4810b026402782e505a6078c04247199402014c49b431b8be217320b5c6770e3205ac29d8537163105ae33b867516a214e458d4085863602142958d5e810b021418d91870daa25da042ccb1063606fc0dd9187010a336468b82ef0a6249d40a082610cea19c40b585e70662103c18889a3235d25de3ce8d46920b121c1b6478f952619d43388aa50b8e2a8a18dc1bf063632c42e182d305c208d433a86770ab20cc4293826124ea345c66c82ef044e1e3c207890506211e3e08e834709ea141c04c804f075a19d43c787a915ae171456e432f8a0e13f418fc1cb07190c6e4bb8cb10b860b4c17082350636351c66c82270eb60c7c19749778b8614c24a2c6730ce224762428628920b1c9c3da86fb2345234617783130b9a1ca43d0c7850f41053609f814c8f6f1e143db4347868e23442958d5f23aa34ea468c3470a5e0b9429382e103660d1c295850309ea10c41a3852f05a614ac29382e11abe32c46a3823519b2089c39843478a0613d4482852d085a026402785150ce619c417384fd11a218ac314826f091e)))) (q (q (q (ReplayFast.packedGroup 6 0x2bae1f8846107d92ba6110818c95cf089c0b94ae5845605ca571c40f15bf0fc41f54ad9881e0fc41f34ad589122962566c229147d2b2e093807a95930a3c0f882e895230bc45484a7b8c6218ac2568a7a95872f745ed82e89583317c62e82e8957f0fdc2d14ab9844e457a2cfc5f10b3d2ad617886b4956707f42c14ab1841a0592522c22702e6064452281648e1714a43854aad866e36ba555c41706212aa61e4832a8e1706840c546598e161962553c33d0f552a9639c836295471e5c3ae4219835208641114aa187e22a7e23091cc81230f440484a9d87b62a6e198840f06592a5e293832a952b49540c34a9386ee0c12548c68114ae1ce43b84a8fa31e05f223dc59107da0fac211847a951318c4314828d0c3129ee149861894ef094c301423d86024a040a44239847a0b3411c4a7584c2468a538c59106860d1423d8a5907da10a4202850a94df065c0b94a6d880e0fb23b8c3310ee129ae230840f14b1299e2e0868288f711c423d850a94cb18bc30c82cb0c0d29863be893894b746745144a598b220fba046c08d0089295e8ed830094a70e4c8fb831294a300543d94a45841a457a35fd2730e721afa521d18f147d29064e7862c947b162428e851a946f08a44e547358e6a0c02514c1930291289e1159160944b1adc05f4a238f421d5a382c70506210d86178837706c1280693d87aa93df114430149cf88c20f7a4e5c21122bd26e60c986b4930b173429d817292ef0cd4188495186720c4249dc33d1b5924862898ae08ecf1d9c2864737872649cc39b8312923b0c4448cd1df07b523ee8f888f78dfe457a44fc24f046d1f2e10c819f04451efe22f80ac8f6b086c0b347b385ea2b823d6c20d02bd1eae1bb83008f530cdc18847718ee20caa3cfc19902911e5e207838f24cd1e5603f86810d4e00c23c7c21122be1e2e8cf814c8f0f1c7437985748f0b1dac3bfc78d0b991dde3b187ce8aef18cc2bb856e8eeb03f40254771871e49ca3b3d1cb07b51d968b783108ec30f6c8c583048ebf16248fe475d88d20f7a3acc39306251d5e2e783df0c9e11843184733827e288a393c13124c504560428114819304cc064471782624812358c4450d61190e33586428e2b093c92347138cea48c2182c2ed060917de33685f68beb19b42fa40f7826203da32bc6690cad196633486588cab19a432a42ff85da0bfa181c2ed06050c0617683008be719b42f9463f8cd618fa0a4c13f02910c36177830c86230bbc188414b827e052a045c1350115021e09a8086818f04cc06340c38266030a062c13301891906335864086c70bc41b1435f85e20d7a1aec2f106b90d9617883648af319bc2bc47098eca1cca000c70900011c0638487008d7b1c2435e46a38e121a8a368c7590da11aee3ac86ba8d431d64350470f8f5a1d5a37bc7850f2d1b3e3c286ce8de71e7c3bf46a78f3e1a9a34fc7b50eed1a463da869e8d1b1ecc3ca46878f661dd2286c7710a1913b63b384ec8d071d84276467d8ebe13b2332c75d09d90b2638982c880031a3400046638cfa00021edc2f307b50f7e17983de811304d4044466182864662104c143041105ce0a0817282df05040b74171828205c2189c2ef0625047e097811e812304f4048457d826a15f232fc2552489194e00691fe8c9b0954912464b801e486a04ac13d0129023e09e808e812704f40494109827204221b4c2f706d104ae09b812a824f04dc09345838cee160a2c0c6770b0115fe33b857e87d70be41f543e985f20fa21f3c2f907cd1926337915c865b0bd4196432985ea0ca2195c2f506550fb617c83ec87df0be41f7436b85ee0daa30cc6730c99182633a86088c0f19c433246058cea181a301c6750c09172e33a8602824b04dc0924129826e04a22bdc6710cc5155e338866088c719c432f442d8ce6192a1d7c6730c910a5614a924287530b2438782fd8f5a1bca173c2c909da492438a420b81fa03aa0eac2c90e2e1c520c0c01324cd05561d784f30751026628384f50132060433881550b1e19cc3148485074a02148da82d305fa0b9c348826f024e191417c851b09fa0e1416d83dd05c2147c10f8cd91a4a304c6458d5119f2357410887a90859060633a8155010a19c404c858f0bca0bf417c850709fa13d416d82d30416146c28f81d508c60eb4482836904e20e340df81bd030225da231c2f905ca0b6c0ee801103762b840e8420b82aa075417e863901320be41ee84fd0a0e0e1416d82e1043e19cc6b18cd91a4a322c6a88cf91aba08441bb8635157d075604c8155010a163c17e82f90415060e1bb919682ab02640aa87490ce219cc2c88629090a32c404284f50a060b841698435046e25240c141559a2e075404c84f50a0e05541d682ef1ac63364496868283ab0b84169823703a910b61bb8ab883ab13d40aa8503086a060e27a8507075a10b20aac9b91a2e075404c82db05a6060c243827102a90db60e981be830732c40a0811b05de026417c82fd010a19dc33a81830aa2154c1988191113e1a1a0eac50709ea0e94177809905f20bf404281d518261ea46b1892106da118c20783e50626146c393851f0f6a09043b544638a0e13d41d282d305c2075411a842d98261ea40b58d5e86db0b4c170823502360db21c8c58b0a350db6339811d15be183c56c41d58a0e13d41d282fd0a66140c21a8d251abe) (ReplayFast.packedGroup 6 0x35444c3803f0a0613f4290851f081a2892490c0990d92054c4908a2f85ca0b8459349218d92054c16d82e5124207423b7c0990d92144404286730ce20b84169862b0e921dbc0db8cb1046e2c62512c6770cea19cc67c8d5d1a8e0fdc31a8b5916ba14dc53446c9807e13f427a8d51013206f467c86c9144a0dbc1bf836906d62f9c1cf84910b4e03840244a25944a02646a8850709fa0b94005800f17ce0e346458bb5012a070c1b4892b073e01fc6094a25813206ec5a0851300111b260de82610376261c28886730ce218a43a486c90ede11846588c6703ba27664ec8c12942f3544005800f17ce322c5da89dd86fe276e0e1879493b3357c61f892d08361e123b7c5110ce619c43b78628930f00fc69d48f5837a0dac13084610c3d23060e981ba8f73002c07e80ae8f4700dc2b3809a8f1308341f885ba8edf19d404286710a2217942f1840f08c200fc339850309ea18ac3648261085e13d4169812704420b9417082db04661dbc3c487a30c2a30243c28ac08f47314c3c28bfc8f130e7c3224785821a036c91c80be8edf30d430a8c268d97050c66a46c98a2219cc3388a2e822b106c3b7403f8f0a1e8c36581150f0a1e24230803f065e0e3c4a28d51187e358c633855b23d204340e980db03761b2436881c1039646743dc8c8b0c3e18d46ae851d1a8e225659081488d9700fc19789451ac6319c1328cd8822b225402787850f12118401f832f071e251428985111aa230fc6b18c670ab60434460826101b61b2c36886ab0f72017c30f81d30c6a06ec08a8d5c918302642da808505ca0b8416d82d3037a06fc0e88b4103c6054c5a248958f0a1e8e50b80988f1300fc1b5432f890e0daa01fc7850a22021433a86710a0613d41b78367065e0fbc1f6840f07e200fc1cf8c3f086a33e42f282210f12042c1828a250e351e2628384fd0d530e3407e80e6807f141c27e85110f0a0d9c1c683ef0a2613d4169812b01ce00fc004832301310cbe04c878506ce0dbc1c78511073e30fc6338c13021a0cbc0dd81d307da017c1f886a919f245f4182432f8f0a0d9c289851105ca0b6c19781d107de010419180088f0b0f5c28984f505ca0b8416d82d3120a049c3c280990b6a0da43c481b7065e074401d8041187e319c3b480790012304c00a810d047606ac58e8cb10456277a3c4c0990a26141c27e81bb168222540044785813206f40df8369065e2d0428982e505b606f44c383688efb10241f547699abe16d469d469b881e0c3230bc6770ce62c4c2b48b148617171418540f981f202621f1c3e30eb507a600a832c81f303e46b18d5105ea0cc404281e91a4a0bc428d85890b1a33646ae8d5f02861dac3c689d9010a141c27a8015065a0cac20783ab063615e611089488ae302142b7c5910a350ece04283b2892f08a43c244478b1a10c221ec50709ea07741d543e3887a146a1dfc2f524390ece17a851a86eb34bc1bb8d0483d3157469240f98cee19d4339850709fa13d430581e9006e35442ad80f90c1e18d41ba83bf070a2cdc460848d07c62d341d98d2887c719dc28384fd070a230c460893922fa13d459b848d006e021433a867107e20f8c5a885e3166617141828d00877f19dc33a850709fa0e1459e437599f2354419e8377174903e66a8855b03d200dc30586770cea19cc33384fd09ea23cc5ba88f1088e0dd42468b6f0c2e12fc4ee89391622032c3be856f0ae20ee424b83bf0b8603e44ed80dd0af228ea07cc131050200b407c45798cce04bc157869a877f19dc33984f5006e19d45ba85030f1217142188b6686eb19cc33a867703d22dd447a88f111e635442ad808516be146c2c589390efa15bc3c485f11a520ddc67e41e99a4a0cc429c853503d2354431a85670132157c178808506ea357c1df857919620504378868f0ed205ca2bcc015031e0cb41958221081e0e3c2e687a30e7649ca1dfc099010a141c27a81d316820cac1d58ab503ba32c21bac09905ea02141aa8d5c83d3349429a86750ce6141c27e8b5703d215ac1ba433b88ce34ea0f4c5351a4a2d6c0f48b5f1aad07a629a8d2516ae07a433a86730ce22dec1df850709fa19442bc879106760dd61c28b4286772dfc3338cf506760dd43b14b5796ae35425afc5b501312d6e30586750ce613f427a8d35091a119c5b94b578cea19cc47e855f05e22d5c530ca610ae92d5e1bb8cf896ab07045144a73832a05c236cc3310cea19cc36c85390a6a29ca5a9c6dd0291223e04c85b509fa13d4246888f091d2d4627e84f507c2123259cc3f716712d3e347877a969b0bc48c04ab183222ac2362c6c518d5246648c8312939f273c90349458b2225125a5d28102992d2693383e5240d2d1e8fb830e968b08dc0c64b4185ca0b4c009801503c52cee37f8a3e967349ec1814b358f821992598cd251ac634ec17884670edd10f62ee843c965348440564b27802a06aa36fc6df22c605ca592c76b0d3e14fa344c68902e5232e46582c8964718a46b14b2183322ed258fcbb51a8e065c6584b1d99162ed40c98cb08523042414880ac851712d41458108963706fc1b48071162d07de0fb8582963300540c74b17857a04a2587c455089a0c9a583c59109120fb2582c61b061d2bf6007816295f707d404a4af78bde173257ac70d22bd2bc661c8c3705d12bbe32087c124b12bb61bb830506c6)) (q (ReplayFast.packedGroup 6 0x1624052c5b9014a16da2e4c34d013619dc1ba89cd0ad20d764d580df81320bd405182e505b6002c93b4097812e0eca06ec4f505a6049c339867106ba172406e80df0c5917261d985a7069a349433b82e505b6003c00586d303a227342b489aa8b4f141c27e838486bb0b4c04d8d25069a157404c82f501460bc401f80850cee19d417282e105b635ac1ae85b51ade17c46a7855303221b748d48c9086bb026c6b585990b2e026427a82d3024e0ecc17a80a309fa0b9416d848d0b4e1bfc2e480eb0142002c8d481d106b9172604d82610412338a2d3c34d013634943638a931a0903de3e283a701ed0e2627a82d3024e04ac02785a70a0e13f41c484a70196026c04c82f50146349417282db235203dc0e886d7074e1a543e286410b2e16641ae85c9012a1b4c497892114f2009c2be45c981320bd405188a286bb141c27e8389069a349433b86d306ba2a022d3c09905ea028c57043e38a0e13f41a6838500990ece04c82f5014600221c8c099007e0eca1a6c09b1ab6026417a803f010a0d342b78d34869b026c6ad86cb1a4a0bc43398671069a46e428691cb0eba318c1378a40869b0d346ab841b18750d3604d8d5b0427261c04c404d8f4601320b6c6770ce605b45418a8d0ace2a2a0b6c1c10cee19cc8b38212813733e404d8d251aa219d433b8085007e15440b683310abe0bc464587ab027e49ea0b6cd51013600fc33b80850cea15441988d250c72157c1788cf91962050450040f982821d3a04dcd51013205b42da803f05ea02141a6809b0722359a04dc09b069a05b46a3803f01f234942af86750ce6141c27e8d5d0b1616dc1c28cf907e20ddc17f804d0e3a183c552409b869a02640b685b51a8e00fc07c8d250abe19dc33a867309ea0b84169809b07c623c445a88fd0b8a171c29b88e71136219c18a823b0bd623540bb8c130256221c02b884a87c7026417a8d25007e02141f18377072233f22cfc19702e10f8e69282f10a1a1b1c01f80f9060233e21a6c635013205b46a3803f01f20f5c692855f05e219d433987690be223f43b591a10d3e1bdc29f859f0322336418ec20d007e0844645800f02c905b6051816d0f6602620b6c4fd0c1613d4246816d0a0e13f41c48d250da60c7219dd1cb23990c762af88bf169905b619d8d2482d734d41bb8cec8147026405180151961028e01f80850cee19d40b4816d0aa6154404c801306320c742d380a30e8e357c17082d302d21d1c11d84f5025605ac1a68c3f182608ac38c8a4e82db02640b48d250a0e140c27a82e505c20b4c00992110256024c0d9816d06620c6418e874704760f8c2e48bf3171a30640cb822b13be293405989648b930b8416981690e8e08ec2e487310db2065c5de822b17211b664f28a6300a624a22e4c2e105a605a411d850324220bc433a875b0f3a30ec5c88c450aba065c2e486d88f3b08ac05b80b5177a065c4ad475b8cee19d438c8adb149614dc56e4719823a19d44c1871887c70b8416981690e8e08ec27a812b0cea0b9416d8c0d15e2352c0b5822b023a1e742e2871882db05a40a08d2505e21d6c2da8747081e05b469887491a9e119c938416d82d21d6c3a382e505c206cc003803f010a0f8c0b48747081e16d40a08d25010a19d433882210bca16340b6855f16611d6e17282e102d206cc69282d3047628bc08d875a945f05a40a082f105ca0b8416d82d31a8a2bc46a5855d04561dac8b18b1f02e52896112915e930f00fc2c683b2918b098452147478cea19c417082d30466179a364cb0d019a275a359c6ab00b90dd61ba8d5a8c2f261c59e435d8ad22cb2109c6770ce61aca01fc5130d9200fc2a3821306ba05660ac800886bb1b2401f85470e8d00fe01f8d250c2e147c01f86c9010a141c27a8099145e0cac1d5835d0376074c0ee86c92372064455a8cb086bb185c28f86c9013228bc042832b071e231428e91b9032214443398671038235746458cf902920ddc37286e10e761bcc1ae857508c218d459148c58c2e147c8dc82f10d920644643813f118a07045a948c58d92185c28f8507007e46e40c8808509ea0264517832b075606ec0e981dd156a32b236ec13f0b321b7230bc6c905ca0b8430b852103691b7636e814a8c2f351c36488c502ae141c01f84fd070a054c6ae8d5119f20ddc49089870a6a185a4c3c6750ce62d0c2b48a84924319dc33a8673167e2cf42cc8aba918b1d1c364489588d24732447c3f70605218e00a818c8edf4684399d18f22bd1b664318b248d9300fc28886730ce2141c27e8d251aa21b246a387331abe1b64290838519f235741bb888f0c6a1dbc6b1488f8cee19d43398b3f14be14dc5a1476f911e18a2399c6c91a8e354401f8d250aba0bc433b86750ce6141c27e8cf9070a0ddc36c85211aba17c44628b4314ba2cf449c85690a7245f454282ff02b6167455e46d9807e34946a88cf906ee141c27e83850d92351c2ae82f10cee19d43398c8b0a4604fc49c919d22fa2a4c18083f10db216ec1068733029615a429d8b3c8c2f185c53f46c999f219dc33a85590662147c645803f1a4a35441bb83010d8e04fc2ae82f10a1900fe01f8c8b027e24844c3876f1ac635442ad82f30cee19d4364851d0ab233e46ae833116711b2601f8c8b027e1b244c3876f1ac635442ad81c105e6351c49c919d112900fe490876f1ac6) (ReplayFast.packedGroup 6 0x1ca2d3c0250b4e13fc284838c8b4f04f409c85a710de1f84014881a8b4f04f42d3802d004e1fb22d3c13d0272208401587d68ae3081c2064541883247aa285c19302e2141e52d86e88a0704dc09d916f22c60c4c0b980b5016e256a27ec143027e31ca27ac52f065513ae05f83130d7a1cb223dc44d087b135c02640e3856a135407181268827157c2368364806b07ec01a43e385e246121d9c141044a1a221c8c09503ea06ea1c4c4510c090dee22683e108610dd627284e909d618441518aee86e709743894245848a16642f9434d852e10b218ec1970a7e2d3c0b942e988be114c2f342e58b0a10b42a08a3d0c310b8622f860882c3147c0b042d3890a0daa120c1bb056606f211ac4ab09620fb2109c04b008e07ec0494129815e02a412b921080bf1aac35b805f0f2e02fa04dc1a5045e063201bc0371591026601b8a70810b00dc23d4067806e1aba026c0370a1500fe1748037809a019c4a28d3b00ce021401f804d05ee146c2c68d5f00ce021401f804d05ee146c2c48d5d19b2473c33980670ce20264130862d08c2021401f804d05ee146c8e691c3037e050c17982350b1a1d244a284f505a635446588c670cf646840948c13006e0c740bb8213187e17241724037a39a1d2c38087410d1a457c04d85a10ac2171c01b4099809a019c042803f05ee146c12086270132481c1cf82e085cb043411489fa85c30b4c11a84f50252019c042803f009a0bdc28d858d128a0b846338c13042608dc61f892d021a17244fd4241846a019c042803f009a0bdc28d858d0e9219cc338862d08c232c4633867b13b108d6033804d0ce619c42458702823b11844da411b86de037e1c7836880cf037c1eb839105ca164c170824105a608d466c814305e6358c39586750ce6357c08d8cb1023a46dc378850d0c221c048e58af30b8a019a172c0df19b20bcc12083910b0e35744d182411962050c6b1872b138e1dac378826122c61c040df915f03a60c740c8816e85b709840df40df8132021402680df073e0e440098b491a75037e1208099009a0e4417b803f010a19dc33a82e505c20b6c16981e3037606fc1388d3b0b1e241419780df249e15440d9898a8483013404c82f7002a002412082db0132005404281bb03160b940a887208483026400a804d05ee002400582410132005402682f7001200fc04286770cea19c4283850309fa0e341b4834d0bce0cb40bb855306a10d361c882e1001e005401f80850cee19d417285dd062a06342a881b48483026400a8241009a0e4417b80090b26013428384fd05ca0b6c169800f001607441c681bd065e09c2120c099002a013417b800903ba0d3412085711a760bcc6098a1719f10d3604c8015009a0ab617b91a882db1b2451a416b819e271206fc50709fa01041c6409b8b4647348e58798812f4a040a5408783220592033c6750ce60f6c3c4915e809b026c0338c490b4e026417a843d0766002c1d982e505b6463404b834d009a026417a8d25007e0214043816b0386146c0de826f0c4e05b415680df189611a463f42ad8cee19d430b40df810a00fc04c82f50a3616240de826f24ea163469280df08d2313c31c86c482d70d340268675150a05ac06fcd25069a157404c82f505e200fc042851b037a33342c6826101be34fa0b5c34d0cea2a140268d250aba026417a82f1007e021428d81bd0b1a0984137862702da11a46648c6d01bf171c4e3408785ca0b8416d82d315860d3404c82f51a4a00fc042851b037a09bc31380871795025e3698d24810f11a40b6406781320bd433a8673012e019c04380df04262daa06fc08700ce0d3406f809701320bd433b86750ace084c5b240a3899a0abc91d408781be026c1ba406781be026c1ba80df00ce106c692838902d5019e207809b0132019c20980870b6a0e246b740879a820f8c69f40678136103c2f5809901460214933834d01be1e8c2628d2506f60df41b980970cea19cc333850709ea1d8c34187cf0d2a195c16282af055a0eac027808700ce159c5578069129d019e33b86751472019c4a545eb970a0f8c5c145c9913234ea1f1c0850cea19c492540df8a0e13f41c280de8713026417a843c842700fc042850309ea10f4223851a81bf026c6b1809701320bd4051803f010a19d428184f505c20b4c21e851b0b1a08dc2188ad324ce0e2408d40a587ee1d8204bc3b307c6026c283850309fa13d417082d30b92025c1c280a50b0e162421882371ade0dd42f540a5807e19d433980a4812f025c1d985c904260d3404d86770ce6141c28184fd1ad635041c2840d1a0a0dd41fb8b2f165a15a406f8a80812f0b4c17082370b920ecc04b83e31a4a141c27e83850d3e002c369469f89fa140c20684f5086217ac69f91bd143a2cac05b8ace8bd717142e38ad08b9334941a6855d01360264178803f010a19dc33a85b5072216442c58ce31ade35ac0a185f10a1a353c3638551066234141ba83008ae300fc8ca443d807e15c21c4c0a3010a10f40c7435d8912039a141c98d13da03444f440978766141c27e8385012e026c1418375069a026c04c82f5014619cc00591a901be2fbc64981c3150d0a0e27a82d3024e037c06ec26f0379025e1c48283050a03741d980970b4e026c2e4837506b9172601f86750ce617aa1c4c03f0cea19cc1c483b30b4e037404b85c90bd7))) (q (q (ReplayFast.packedGroup 6 0x164452c847b07d924be1808357061d2266165826d11462262496c2f3238d248638088f491fb070c0a448f5a2c228fc44bc1d305b5221e10682610411220e28284ff081a21f616f813905b204ec10f80aa90a70984072484b866206442aa48478c6a23d2422c13d026e20f6009839f00e920de8fa8148905b0b7c16c82e305a22b0c2438bc8904b04f409c88248f171e2c10448258016011a40ec50909fe0e1240ac5f90b71203e31a8a609003002c5f247fb81860b1c08c47f9850a19023fac50509ee14b429784348fe714742fc85548fdf2a3c51f47ed87e202aa3f4c1370276278c05889668fcf0fc410680aa8fc704f409d8a4712e6006449847dd867a0cd45cf47b584a2063228cc1c90f69132e23583de886f0e4c3b9429383de0f0c34940c58a32144c2db85bd0526095401f40898496112c06284cb011110ce21b84f108651f6602882ab023d1f5e1de849d0cf91f4e12781f302ee06ca3cec24b0be51e26270812a8e9f11ac8e6474785ee2b82398c455089a0cb2395d18b0605199e1cf83688c7314b491446278d3a00822e3c41907b50f561f880a8854b0f54049419b81fa03920acc18d0572093401b41318cce1cac15281d703ba04c40de81cb02b2005431c834b011e050c84b8e691dba41ec6ee83390b8d056633382ad02b105760e581bc82b31cac15281d709fa076c33381310e8e00fc0ac80150336189c17a815d0011189e333872b054a075c27e81db02621d1c325803e8c2f0d4419641598e560a940ee81310cce13f40a1815509ae189c4338667054a1cac0eb81dd0286066c0e5808f0fde056473444d79dba0d3e843839320f50a9609881be85170fc405641e5895a10b20acc1430f3904c6395866709fa04c40eb81db036e066c01f8159050e05dc3c4417f801a05fa0cdc6670e56067c398817f842e057a098c72b0cce04c40dd81cb03ca004400a872b0cce067c0bf819b031105fe16e808f0cce1cac0cf863904a20d2c0a18ddd1cd205fc76e41e58cce1cac30b81308337143c325417f80fe1f4c3f4801f0fb904c60dd86390e56199c27e81c9038a072c01f829b056209b415a826b242a1d3c0bf81870022023c2c086270fae066c1d684ef09e2135c216810924220d3c098419b8fae1cac0c4852d030e004490a84fb09e614041e3842d0212484421a8131826204d40f2866f03de066c1458051105a20944258815107a14dc14282a4833704d44438853103a2004142819a83cb220c028884482ff199c395815103ca145c0bf800883cb199c39584fd0392071401f82b1242a0ad40e58949011e079428084f1075a189c3ebc7d7106e1fb43ec47d78fae1f8c02b87ee8faf01443f6887c83cb13f433381c9038a00fc0e58151029e09ac90881e48517050c3fc8847112e203c02880b11d450796056828b014d04c63fa87e30fce1f5c3f487fb0ff21fcc0f28131050a14d4152474f8e56199c0e486390e9e054c0a788fd031e001c28d89210c0a161c30449218cce072c0e484f908be115c08480aa91fb145429686050b9613e422b842d0b7d1d3e39586670c72061c0c480030a1e14b40b2821d0b9518e6395866709fa147c0d085290c72154c3a7886702c206ec3adc1c50eb505860eb81b702c1219e0de81bf039207140ed803e8c7313f4333872b03fa147c0b081c90eb606fc0ed803f0e9e07dc1e986388e9f14a40d0851f04b2094c3a781648eb7072429481a10a3e06dc385818900060ac40b2824d007d05860d0851f037606f43ad816103b6093443344e78396139a478c51f11cf149491448d5914615ea1aac52106a9139e0dd81bd0482139a3a2c4b70e8922fe19a8300916b13bc1c648a3857e0adc0df489b857248ba44cc62d10df18c42c486188e8b0d343a2842c90530da4903832b24ce1b5e26786d68fdb0154029882889cf00340e584e70f461fb40b34867850e00fa42ccb350c81202600181bd0376058c0b387e1050e20223f6c2870fd9208613780ea903706f40dd880985661fb60f9803e8fc3059c12a81628f670cf418047a383960034273825502cd056633381c902b21cc43da479d80fe377227ac01509e91da603f802082b3199c3b4879d0a1e063428981588f3b199c0e4851f05aa0b5c0de828703661e26007815e8ed3199c28f82d505ae000c0e486e9037a0a1c92b815e8eb7068429481630e9f000c0c64749802a499a3a3c1c903791d1614681bc8e63003c333438b839206ea1c3c38b09f60e1a395c143028240ba351c6a30e45137626e86068e43114c9084719866a0c0a389c52914791c0e2428a588dd306fc14481ba83fb075c0fe81ba8dbb13742bd43a984ce03fc072419b827e050400c82470752066a36cd207002a0da427a86d7889e019a369c74507bd1b2e13780ec8d8b09a40de46af8e3a1ce493946958a5e005434a469f83760ac412786708d2b062c12781bf056219ce33981be8d07136c0954677856a04aa33ac1d3037119ce0dd867183f20a2401f4667828604fc7f84639834214a42aa462782863b7230bc19f0c96143c0c545eba45e061a2eec1c5037516d600885b48b9304e409d800f0151169e09e81370b6913f62d384fd027a04e40a1865317a1169e09e850909fe050c01285a709fa33041c68cd306fe1fb409d8809001e04e40a180a7029e216400c8b988b8f01fc3f445b583ba) (ReplayFast.packedGroup 6 0x141409b82470486279c4fa85ad06e509ce28282df026e1f443e386570b86180c2ca85a9074d098e27b82d10baa181a124c13702720a7415189fd053e00e20f3c13702f6033409e891f04ee0c2c096813903ce279c00c81eb048e09cc01c8655146219bc1e18263053a27f414f8a330a6e18f412381eb003204dc09c82d905c600940138283018e074436181450d2e0922131c24704c509ce1858247027a04dc066891f04ee04b433482a304c5079e09b817b019a04f448f830b02da04b409c82d909fe09cc0f382c3047e092c12189fd146627d42a58a3107860a7c01c82930b86176451684c50cae1f3c3b183b705cb16ac30c4293826e033409e891f04ee141416f867f0c0a29dc1db8a350a66165432087c30f920a4a14fc4f705a2175c30341e782f6033409b88430272079c14f829d054627c44fe803902ef05dc163c4f705a20b1a0bbc17709ee0b7c16c84ff05c60b442168619048a06b430385e10ebd0b1e30387770af5079e0bd80cd027a04dc48f850905c6079c0f785831461079e0bd80cd04e604f409b891f04ee0c2c0b68505025a075408c87c7058e09d450d81e713ea0b9451983730b2a16ac1db83a78c8228d2172c17b019a04dc0f389f5061604f448f812d04e609dc08c82c7059209d450d82a114620e9c0ea87550f8e210427e82d909fe0b9430c85950b6628ac25080fa83cf04b40bd80cd04e609dc08c82c70616079c06340fb81f6295c1ff42e582f609dc066816d026e04e41db8a350c8619042cc85690b2a27d4326828285431424171854d0b0909d600d80c684e704dc337866d1462152c51941e7826e05ec066813d123e210c18582d90a1213fc171801b1436079c337866b14620b9451a41e782f604dc066884109fa0c2c09e891f00021c8c00d8a1b041a210c13b816d0a0a04b428484ff05920e9c07d81e714560bfc68183510a8e151428d8a3d0b2210320f3c13902761fb20bdc13905b213fc09d81e713ae18640bd85ab0b5202aa131c01903d6232a0bdc4ff05b204e40f389d7085a18642c4813713360a84411830b0a120b8c4ea85570b0a274c2fa85f704ea09cc13189ad136216c428d817b134e14dc667417b85be0b8c0a781ad02f606fa2fbc139027a24440f7844b049619b42ca84f7025a0b440ea87b10bed17d609c81e713ae13fc16c85d190de10b22abc13909fe0b6421686190b12208c318824589ee0b441ee860683cf04dc09c899b054204f4488830b0a1209e42e889d50496112c12285f50a66079c319862d0896092c33584f7025a0b440ea87b10aad17d6319824b08960914316866b027204f448884f7025a142417182d10b0a274c0f781d505921ec44b6863b0aaf155c2fa463b8f8e18cc316816d0c7618fc2f88d550eef1634317463b82720b8c284858513a61ec409e89110786112c125866b026e266c096863b09da1b0608880c28c77112c27b82d10c7617de3ce85578b86181a122c66b027204f44888137133605b427b812d0a120b8c1688d59048a155c01c84cd0bee14cc2c289d303de19622fbc1370272266c266866b027a2444096865513a607bc1e181d505ce1ec431d85f68cab14241718582848b19ac09c813d122204b428485c3048a14cc2fa87b103aa079e0f381ef135a2acc4e942458b8605b46ac866b027204f4488812d0a120b8c2c28d4d13a607bc29b856903aa269c4d687b10be609142ca864d1361174613c866b0c6604dc09c899b054204f4488830b02da141416f812d0a120b8c2e8862d00721b042c286050c12274c2e1859503de19543e687d10f8207543208243093e26c42d689d08d8305b409c813d12222efc00d80191392153c4d345d18c66141427b82df05a217442ab86030b1218ba2e8c633026e04e44cd830b02da17442eb89b7016218bc623416d89ee0b44305857b02d9196e09e8137122e07bc508461d826e04e450980cf138505ae09b813902d5183609b813902762554067895c876f03342538a34861704dc09c813b12c603344ac416d89fe0b64305842d027a04dc09c8509007205b44ec893d0616079c0f786c115662c22185c139137e13fc16c860b085a2c342538285026e283c26682af027625e409e893d0cd204b428482e30c3a0b240ea87d10f62196c2e1877716121614299830b1616152457c83c108920b9a185c139137e13fc16c860b085a2c34253860d026e283c266813b12f204f449e88a70cd213f409685c508962c0c3b185f707820edc31a8af906162bfc18a8d128eef04b40ea8793027625e409e893d0a0a0b7c1e1829305ce14cc22586051615187609b8a0f099a0abc09d8979027a24f4334850505be04b4123823f0496090c52a8ac516162adc2a58b090786187430282590b861764580865b160610ec3bb461d8a66153c3498af90f2211243b1454b8a120b8c2a5858482db04dc09c861d0c2205b24ecc1370272183c0b5c16b14291c7e4c5872d061d1c6e398804c823b1c6c38f916f23860c3c08e91cc939b0afc0f1852d0c0d26d60f881d08c2f261c30b49ab8d9a035a382c2ef066a1c124d1c4af0211096612c85ad0c1107ee0fd8094931705040004987865a0f1c933498386d60f1490349678e7a0d924a7c3f1015d241617b89049297077c0ec803e840b13c42799267040a0ca24a2c14d0dfa0822498c261037911ee1e28591046a)) (q (ReplayFast.packedGroup 6 0x9f60a1800084ef04d43eb42758db205ea139c2ed0d01098e09f91f084bf0bbc4c5425983b617aa124c1fb0721091e34a9214848b075c2ee421585de0d1a064c5250191030e29280c283df129c3fc41b1802208520d7c1b105ba06ba0f5c00b0ee907a6267837a8137149404d41e78276482a0cec2b90e2905ee297874882ef0b043c4416d8a5e07a20b5c25f05c104b625b834c823f118420783ee82330cf41814117852e12cc216411185ea14bc28d410f859e0b7411940fb851a18841d740f38a5a146a078c62f0c5a163426e40d183a601e2067c38f07c503362c7842b07dd032628e85f90aa1030e28e85f90aa5022e36983628113156c4074039826e04e40748c65026e04e4061808901a6034409d895309ee0b4401c80cd0c0e177c2f08999132202d461e403982da0b6427f80390c32032427f82d90c320b1a01cc08b0272030c04480d3027a04dc068890d0caa26741e181ef0cde04ec4a9816d025a165406789a1093209e432087c50ec6111421f844b132e26644cf85ad04c6263c01c824306e9033e09c80c30112034c09b80d1102e0b6427f842d0b12033c2d8851a819f030c04480d301a204e409b881702761694055408b818602240698139026e034440b813b09ee0b6427f82d1097a12fc4cc80390c0e15ec2ed85df0a3618bc30c85af0b6202aa044c13d026e14241718089122e022c1e185831421022e04580cd82da0b6427f85d10191022e061860d01161874225824b019e04dc09c80891326126c417816d09fa13dc09682d90a1213fc17182d1019a1d8c3d787c50b06181c50885c30be6165430c816b0c8615844a640cd8186022c30e8137027202244c9849b0c1a12f42328a0d089604dc41884f705b213fc16886070af6170c2ef85db0c5e146c30c85950b5e1e749418a0a8117033c09b8089018604e4078808b019a12f425f8a0d04c600e2067c137011220c409c82d90a1213fc171866f0cd219ac5088039142a16141228618811704dc04481391326030c306850505be111421f84491416283450382630072033c32d80f30116181430482590bb216a44f989f702d609fc12182a90e2d022e067865b026e2844078813d122e14cc2a789e10032022c34287910d2503ce09b813d122e04e44c9850909fe0094014838d1411033e28482e3019d03c609b813d122e142417183c30782284450380cf8a921612066c0c3026e04e40448993093604f448b860d025a142417187630cca13b43e292030e9a1a640668a110b0a152c2a489e1140e091c13a40cd818604dc09c80891326126c306816d05b2142427f80cd0b2a18640b586430ace28244bf86f4819b04dc09e89170272264c41784fd05b213fc3fc8a150c3216a42d58a0b13e6090c13e827501f5022604484ff05b21744044816d019318b46b040898272030c067850905c602242c189c08113030c0678139011226bc09e890f0982183427b82d909fe0b44303857b019a170c2c6861d089603c424c89c50c321654064879d0bbe17843d389bd13661b6c05b87d88113022406184c1019e183427b813905b213fc17182d10c0e15ec2e1858d019a187422580f10932271430c859501921e742ef89cd0bc21e9c4de804f13661b6c05b811e81e3030c306844b049604f409c80cf121e0f0c33784c1025a0b6427f87630f5e17cc2ca86190c5d033609c80cf0c1a0a7c4d980b11879032609c881f05b213fc24c8495138a26ec2d28618811304f409c80c3019e243c40f860d026e0b141578113021e0aac1538039135e26cc32a829f138218741e18089003205dc4d240c3819a1424171817b027603344bc81191616112c125819d115204e44df813d127a04dc50782df025a0b6427f82e303de0f0c06486c9085a18642c480f3018609f414080f1156e29f431e85b1003229540a7865f244606d2079c8a9027625e409e893d026e283c09c82af0226043c15582a70072022454c8ac5048a00643e98a54818704441e181ef05ce0b24079868512da15f408680c2822307bc08840c983de112c12582850192044608b81110ff507564b680c281930a1425383c303de112c12582e7021e032208cc19d019a04ec4bc8139137e04f449e8137141e05b428282df025a0b6427f82490232091c11f824314aa2b1455b854b053e2c2401c83c3099a075430c860306e61b242e18af9094e112405141d5827625e409c89bf026e283c09685950b5a16ac58086c90942111442c419d819a1424171866f02f7160c5844119819a09cc124817b027625e409c89bf027a24f409b8a0f02da141416f812d05b213fc17182c924b20464342896d03ce1f0417e8af903d6295400c86b11602075430c86090d9214cc2a484a70c8606745848145078615a40458a7d004a07420f5c0cd04e609240bd813d127a05b42a581eb07862c22139c137141e04e415782a700720a7c5624249827203344df8137141e0b6427f827d050a2adc17286c883d704ec4bc8139137e04f449e8137141e141409682c924b225b43e081e715f20dcc0ea8b010942111436082e683cf25b4224827483ab16542d486c9094e19020bdc13d127a07ac0f78a550a962c22066c16d027a04dc0968139061605ec0668277123e079c27184e909ca111421f8449089628ac5168a1b14660924131803904e60a0c0ea81eb03de279c1508a308507) (ReplayFast.packedGroup 6 0x18cc2df49cd95ee16f22dfc20d0b7d272611281748e831d04290851f2205271617682a69387070406e457385da0dfc0e185729383098451f49bf9fce14747f049bd8af617b247dc22511f526ee0e5890b02b91fbe11287ee936f0cf4149473b86ee157439d49b39e26147478e49b18aba41024d7c42b24cd26b687f851d220d0e6e1d1839b00991f0e3e187ac8e771b1c39d87718ee20c02368c6d1147d269e245836a8db3084436c49a5841a03bc1ec80ab018202ea4c5c98b0f4d1fb617687ec93430a5c315499f8bc211fc23a85f6933b0bb48ee418388d2060a4cdc0db016e28fa4ccc6cf01b5242e0dd82611215178690385e106d50ae642282b8932f0e7c4228828932720a43e1c7c3048d26463a58723131f2a7418147cd85da1f324c5c6c72396153e2a783048f5b481c4bf83688e833ff428e90008c2b1eb405545cd883608a41ef86150e861d04130878d233a45f40de85cd0602070429d8148857717a415d86dc92ff0d9c27a86d702f525e61a2842706590ae6333839f09ea0ae40bd496d88d215748c1458180021d2c2c0496787261b8c4b3460984a618224b1c2b5024d048e288812292bb0bbc4a64959a07a1474821495584da06fa4a9c511151125167fb851f21951d4611f91a7147d160620c875c8247135409181770c6107f60fe85808b8317043a8493da012148489349399efa148479c49219242147c2908f8c92433cec28e8f40853b0fdc14e485990b2147c290911e923f0cd431e49119e7a14847ca490f9222243a48bd0490a3a414a488c51f0a424512487d0190a3a404a47ad11b0a3e402240fc81f2269232e7c4851d1f29186e177861b0c79230688d851d224d22561fb88948f270bbc3c948bfa3ee18f47bd48a982860bbc453c22510df47c43e84859a01a147480348438d1e24823d8c10d0f6120de84a851d213920c626f812690473f3c28e8fd4903f147489d481786fe070c0194789a3e21e22407c195106e29ca3fdc2970c5d1fe61fb85c68fdb0dfc8ee465b82860bbc32d47d98c7a477c2e347d79ebe1c5638a87d3844a1f4637786ff11e91f3e1bf829285530aa414147cd82861f268ee800106de1d2c54f836a8f8f0dfc45f471987ee1c6202dc6ab00b51b4606d86d10dfd1f16242920689d7107411484ea8f87074c1c786ac8f8306cc0af47b1883a02fa3d6c0c101710d1e1a386f08f4f08443c4479d8916481a3c9d27b117d0536319814c81bf0dbc06f830e8f131b9437f89448eef0cd439687230eeb0c3c08d88be8d17156c345476f85de47c23b3d0d70a3a432a3b1c55b21c11d560ca86e50dde1d260a483c114e51cce677851d19f51cae38081910f5a0822390c47f0759112622486ee847f065411f4717831e093c0c54715883247dc8e5843f0cfd1b4e3a0874b233a1b4a37ac67f017e015c8b046e385de000234cc635157d13b60c88ae6847f08940b940c789da02ec05f8699018d08be117818e818f08fc06346e180021116396874b08891b6e2d3869f8a1e07744a481b10d3e19ea36cc6e70da71c044a246c98316063c12781b48d87405c2ad90208d830cf40cc823c8ae714348b589390d8e1bcc8ce83010ae6158e29c81488a7b158c29e46b18e021eea31fc79f0c7e0c0225fc41905de12fa2b2c5650a791a5e19b865587ee195234ac337061d1a4e1fb82a788d20a9a346c55b22711a162ad91048cff10641894665a3b6046232fc2bd024d196e93785c68cab0c0c949863c8c870cd48ce917d0d0e052445f863f8ad614f231ec4190621071e0e381bc8c7700fc92d8505085d188e207817a8c430cc41c784f48c3b0cc4207816c8c1b03f405445f7858a01341cb83688beb157493d45eb9d9e0fdc76545e1873a0b122efc2570e41177609c813d0089176e34685d9826224e2147c28f050e06f22ebc5c7066e1caa0a6c14d0aea1bcc37045d5a37e0f6a082cb4b0609012e082804a8ba31cb418845b38aba0ddc1ba4381859e0b740d18b44858b0e0416245b1873a10a410245af85960b5c16a8237036a06322d5c5110a1e16aa2d6c5f1053d0a36311828c8b57108c39883ea851b0a341d7443da40e260c21e44d589aa0492095c2bd025516a609d8139014d024e0fa80928b33108c1a2816c8313064411081888b0b052c39986e28afb0afc2bd4561866e2e2a2abc6e70e02152a2a7c2a92399153637286ff0a97152c0a544538a22143c2f485e508a61364217454b83222ba48af454989ca3c022a3cec707ee3afa2a2c13f0de21b9c0c98a2907821ad227ecf2709d3156c78d44e58aba3c6a271c417053913762068459014d130625484b106d512fe000874b0eb9126e20183ea892f11841b5447b8e4a0c42224d1f723961116189843f871e273a216c193145205c41e0c1c111810ede24282d308f6481a1d3c4a900990e4609f837b85da253217ec2fd22bd0dd6234918086e70844512436184be1bc21acc359054d0d36233855f12590d1e34789c70617225c8b042fd844217a2173c40f044217bc2f442e5837a0b861208270823b047418142c9839a1b12163c26508d61852162c38300990b0e248803885731b5c90342af961e1032155c0a7242602ba154c46106de0daa153d26f23990a860a1876e853f050c24b429d85e61d9a149c2ed14ad0a0e0a19270850304fc8cd40a3825e028a13fc55d06c1))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb9e10882ed0bd509ce087827305ce0bb430f8a1302860bb489880010e7a25b48a9461f8a4e0bb44cb8a130c3b050c176905d20463ca4112810d0f9a27f40be85eb07e20f64367820d01ae03bc8d642e78a4e050c176861d05ce106c1148a430c3e410c0c986888c3f106c5218e028c3b050c176899705ce106c11489fd114e3b3a2d9ca2705fb225c56642e782860bb482e91f10fde1b9413081bd16aa388a139c10f05da284c888417587ee262a087c17504e6163408785f90a3a14940a182ed05f909360a1818282eb05d4087852502860bb41268015054e00041fb81a122990936087814305da16cc0a182ed0d26441a0bac273021e0bb40ba85f90a3a1634292814314860a9c20783f1249617a44f3865d049a08ca0bac273021e050c176817505ce1a4c17a85250a66050c17680010e7a25b4487922885cf050c176869305ea1494299814305da000439e896d1c320b9c48b922885cf0bb43a04175821e050c176869305da40ec11287ef04c20db40a182ed02e909ce087869f04e60b9c292801505ea0bb406789c50c3a46a481242e78a4a0bd4173861d8a3a03ca173c2ed002a033c2ab82f502862b8474f83791486187414940cf8286157c0674273821e1f0c23482ed138a09cc28e858705ce0fc44f3861f041a17ac10e8fea84e7032c17682e704e60fc482f90250bd6147c007820d0a3202b4057816502ce096c0e587fba42213e408447c38a4a050c17686d30f8614742c385f905fb0b9c1f889e7041a283c17e8a428f870bb4139905f1c4a1d060c983b284e711a4139469f821e1f0c234853305da27143a0869f0b0e0b9c1f889e70c3e0874801461f8abe1474132861e8f87149408784690da61a7c2fc85870a3a050c17687c307e2279c1068a4323e20bf620786ff05f91f0e8e6879b94821d2a34fd11304e7099413945eb828623ea173c143054d043e52b810f0bd60b9c3e1851f20150b9e17a85250a66050c17682e7002a155c3e188c10a3a349c701869f1e062b844ee8e888aaf00541fb82110aae2642173c58d0a4a14cc3e1851d02860bb43fd86d90e961e6c54782e68ff7050c17689591c06283c3f786e504c2184c51447c385ea239a362c005000e0562173c3f7042216841ed82e722bd07860d881dd03c219ca2f5ca5721d6043e5198a5f0a3a147c292814307ae0bb44cb85eb021e1f342a388830f85043e2c68525021e17ac29289970a3a147c2c6853305da1b143e683f714d226fa362c3d70f9a0fdc4418a61137d17ae292851d0a3e16341eb85eb002a026c4bc88830f5a091c1ce839703ae076c026803f08ea1b1413487fa8bd7163429285eb021f140421383450bf617a4087889b0466160c12785588bd7298c29289970a3a147c299814307ae0bb43e683f71106267c2f58a69844a0fc400181431e4604344fe868102fa0f64366918f01ae457c077820d015d298e29289970a3a147c2c6853302860f5c17689790f9a0fdc441899f14c217ae72c89170bd60dfc4ed8dcc94c30bb4414839d072e013423a836b096e18bc13087ee94670bdc2928a3d14be147c519910b13163ffa52fc2f711cd297617687ee94af295c28e8a55225e456452dc3f70f99295e2928a55225e050c4a3858722b21ac61fb87c88c3f161c4f387b7041a18cc10486b10c3d2956132846b04e506061cf8180932f004c4cb4a4f802a46a240ac5871029037e8fb80de923b0fdc19a891c948b1a3c5224087882e021a523c5a703ba19ec0d881bb04da06943384775866a1d548fb86c70ee9210e20b8227108611122eac41902861dcc1ad828284630bb450940d38d72034c05f408784620f6c3a1874b22c61c0455c820d0406021a118c4170baa468a0f0c23103c2063a100c5550402160a2a7c7230e96153a521c4690505290609880009477156c84d4a398b0e251a51ac2ed0001056629481588f6f161c2fc85b68b7f463c3db85bf041128ce1fb910a8b7f16fc30f40f38b0e03ca517c1dd0dd228ba518c9490362226c44f4a2f8cf6252415882708e931a3c3a44a2d88d643c23e4c2ed0f9128ae2af90a4944b11a41b24a1d88d21d2c39e8aa306c9286e0e0890b921606f2185c30b23450b061608606942f09943f74a15871e0d7a509c41b0452050c0be82830d72463c05f80d31599284627b85050862185a067c50d23961d7423480ce941f0bb48f84a0d821a036a4e2c3f702862712437c22510dd282e892855f22a11fbe0a187ee84e7050c176827302fa0a0c4cdc6cd231e266a4c7c3f7131d1b4e10886d31129033e20780cf24cd24b61fb892c85870b4427f82d904e20b0a504c3791c79281e7cf855f1ef51b7e36f81488e9306543a44a0189b215ea0d0c55d0e461cf40d049fd821a27cc0be49fb8a5e3d12154c2ed05520a4a2ffc3450bfe15424fbd211015527d62358265133304344cc817c85770aec2f1414d841a0532437c14310dd27b669589ec93e71ae405f49f184ca47a24f6c4e71d1527a62c389e78bf216f24f1c1cb040d27862ad912e868f17e42f1414182820d1a4ecc5f902ce27462de8117822e16e23b8c3430b051c2e01f894b04d606e20d0c3770ee1056638581a102ca05640b14087810e05ca375c1430dd627424ebc2b70c0d275627381cb0bb9274e2d381dd048d274611282a1156205ca4e7c14112990f9e26083e68b7f) (ReplayFast.packedGroup 6 0x17c23480d7002a0bd4126827d14861cf4207817b15c20e3c74a837906bd017e176805f142644b202fc0d7002a14bc17a80c50196050c17682a7066618e4358812307ea043413e8679132246741fb805f03fa44ac570875f070e3a1c805837f0f9e070c2b18a2080bf050c8f886ff0cf24674331810d002a14bc49e854b01aa080c130836d00bd0fd606b833305ea18e43588f0086670bb41998693225d0cce06b8f010a5e032c51742a781ae005429782f5018a050c17682a70c721ac477e827d13220fdc42c88c115c23a141bf89db1bfd0a9e06280d70a5e032c17691230d2628bc77e40d785da0ccc06b827d0e7a25b482840d785da035c13082a68667139c82042a7837e074c117423185da09f439e823104f725b48824231819e43aa117c1431391035e234814314861a044cd817c819f033c06b822f046203140a180150a5e0f5c1768a11054d08c6118852f132e3c92117c0d705da284c88640d7819e08bc17680d704f60054296827d13220fdc0a180c50cc6005429682f700120a9c171833301e614842bc81d30d910cce0078c8c854f00544c9427b85ee005406b82b904f603cc2908ec484f709ec17b800902860f5c176800f0a8e19946be427b85ee03148d48ec083130cf40cc876881af031415c82f7002a14b40a2814305da1a0433c866302fa1f24366869d233a463c1fa83f30312074c0eb857906662b846c6833d033226dc3cf82a70042008c0a5827b082a0f641de802b0166035c5e187268af3005408686ad00be0e3c11087ad031a0b7c0da433385da050c33c919d0d021a9c00a82f71b122b847898e2b03860dfc3e78149003a00c2117c0cf045e0bdc3e683f7221603cc2908ffe845f033c0f0852d02860bb43e486810cf2198c0be83f10d9a467435b918f0312074c77a810d0d5a0e3c90384611332035c13080ef037a07048ba820d040618520c4c1bf037609840e08a3f031205220f0c52d002207742d3822f03c1033e06784e706660bb450985cd0af203140a1904f1fd21f341fb8dcf0c3a278c19e8e5b0f9e41522e6c0c505da284c333836f0286413c4db8dce8af30bb45098579018a050c176904f1da21f3433c919d1b9e1e7c37e80d48af30e7c90384610cce0dbc062814305da15e44db85cd1b9d15e6509904e85cf065436f40cf819e139c1738fe50a421f341fb9056819f139c199852b05ee0bb44cb89472452161c52d80ce8667139c81c42e785ce0ccc27382ed02860314287899720963b343e68679233a035413081bd03821e7c6e540d5828605f48c786b907e2043406a44e785da21ba232c931147d0b9e173858d08ca0cce81c80c5044a0ccc51f8261037a06fc0e081d30dbe203c0c98df68667089437d83c122c608fc6fb42e785ce161c19984658a56251a199d03905da089488782650d0a271a173c2e70a560bb40ba899710de033a173c0c502ea40ec8899103044a09943a84273801a2752067d05f0d263b3a063c3d31565031606282ed019e050c2c08a1304e60b9c70240c589ce0ccc06782ed018e0314173c337058f050c30d41a382861e22062c5f90b0e14740a185810a5210645d182c71c0e48a400382e71b0a27f432d822107e217940c6865d03460312163c693058e15e46c24333819e187c06382ed0666033a063c2f7019e10641ee80c711e2184a063c2f709ce0f7406784190d3e18e435880c714b611946e140c78832031c232c337054d031e3e683f307ea05d420c814305da2ee45db8d8f021a05f414182a70d72119406346b180221b6a34fc0cf0832184e52d82ed05060a9c23583371c49139e27382ed019e050c2c080d31426411420c86e081a70bb406944e789ce161c28e8525128e0bb406780d3028616048f8865b0dfe0fc44f3820d043a08247ef82610c2645d2069c2250832050c0be828301a61fba273c0cf04e6139c30fc3f70cb5139e17683338286160470183370c3509ce1768273019d0aa608d8300854f050c15442738832050c37040c78666031a0acca350889043e28f8158819f08c406740d5933203544d28208819f043c1398529054e005417a82ed0bd6139c28e92270c3e033c349915a819f3c140678f2a8c3f00540a182ed0c3e1a4c6b689928d27050c4fa461f94aa3caa273c10f04e60a9c00a82f50a520bb4273827d0e7a26441fb913115c211a45218e9d081e0de450a817a8bd700544e944e7854e09cc00a8529021e050c17684e70f9a0fdc6b2899289cf14a44cb81430d623ca217ec2f70e250a9e11882a685cf14a4523427384e6043c17e852705ea1474176922709ce106c11482c705ce416a273c51d05ea149c913814305da139c830846b04ca26647688013132e033c82244e78a3a0bd4293922702860bb42738a5d04ca44cc000873d12da4552273c2250a3a0bd429392270472032c17689970bd6187c34987cd07e20f6452e826104ca06f46b68f2b204e07240e2821d09ce46b40478ea1134601fc49a469382860f0451f8261037a07048bb8a288783064c37d86f922c646740b783c11451187e50b8e268bd7050c16389fd1e550bf617682a720720b9e114814323e21bbc37f82fd22c10a9e087910c84e709cc1fb810f02860a9c20d83db146a1d2a153c3f705ce1f340a182ed054e403c28f89ed05da050c15387ed22510b9e1fb814305da262c17382a72089)) (q (ReplayFast.packedGroup 6 0x293418a87e281a30bc43e1401f803e242200ccc3d047600641e08bb3027a04dc2da82df05c610d419b8503193223c40d58c770326034211dc2f7000e0e92068c337027a04dc2da8c9905be0b6417182d101a21bec11d863b19d61064494423b8a4a0cdc19c82f9066623c4399823b06e631da281c7410869034609e813722c6140c0b8838f01a124a609e813b1252006c4b5443592e610d44af840f0ba20f0221ac13d026e16d416f82d1046508ee19b8cc080332ecc1e0813d026e16d428284f7086a1dbc37786ff127a00644c28c95045232da00cc93d027a04dc2da801904c206fc0e99161195d006616f82d10476006451f8cdc803304f409d841d159a24cc4ba8c95003205ca49ec13d026e16d46218c21127a45840e981bf14ea309249ec13d026e16d42d9cc431842089c61243c1827a04dc2da8cc5078200e41308c2d193a08942d98b3a87832ecc1e086ef0b671edc67243c1891e30b409e81370b6a327466282250a0a13dc5378d0f078210d468d85b30dfe1f0c179893d0e06342a1e0cc2d044a23c44df83c118f1123e17b82f912b2123a4dfcc2d11e20f7463c83731a310e9627b813d026e14241d28074936f106422249a58aba282a247c4f709fe0bdc17c848e933f1a7433c469b871e1a6a4ced16123ca0c424cdc4690f351e564cd8795194d266e0c9819719011e6e179879a933345bc3b5479b8f360f7a2e8c2ef0ba123de3e188f6843f0b7c16c851b147a147c10f47658eca1bea3d7c1930be71a240a5444b93221982141c2830f86118437f89c10071092e22581d5849617cc0ea87ae9107147c44140a38b8a028a495c07f05a20b7c16c82e3158631f4675813d0a1213fc69981d1071a0dfc0e1892a9327141427f840d027204ec054800f110526463e186fe858713dc16145d1948217424bec2ed05e233a24b9c5050a120d224afc137027626444b9895f016e25f24c8c991158e02cc4fc4991816a02c450c498b98062e8c3c68bd892f31ce4340474192f21d046724985844a08ac66e431d8be20c724bcc74119de0ce45cd431b86361e843e74967826e04e4073495d861e2904396495989ee04dc09c84ff01ce0394137848c929b0b7c1718a94927b0bbc1788d068d131f0c372413182621a2237cc1310df1184e09886128bc304c42f044e38262138a14ec13105391f2609887c8926b04c451a436182620d821bdc13106f50d36098834c926304c44db41838262060a496c13112590456098811491f704c44fe47ed82621fb2453c13112cd15ce0988572913f04c44ae479382621e4a42cc13122e91b8e09886e28c3704c430d4831826247723b7c1310edd0dd60988374800304c400044bf826212fa382c1310e090226098808886b304c41ac48158262253221bc131086d0f8e09883e2901f04c45a647dd82622a4235fc1310d7d09fe098827e8cc704c43314679826219e2340c1310d0105f6098817c8de304c437847cf826246823e6c13122d51436098850c8ed704c43b547c3826247c2356c1310d591dce09887728083142427f831f05b20b8c02081d08f6f04c450740418a1213fc18f80410f6d1efe09889988f6f04c417681c10f6e32223dec33705251ede8ba820d0b51087e10f85a88f570b6417181d08f2b06640cb8c708f1b04c43ca4789801e08742d4429382620a4a3a8c13113391d063ee8bab066e343a393c25d0e3f07e40d943898c0a0e2422b83ea8caf12cc31441ff83fe0252320c4c50c22195c3de86408e371c6c7de8a2d21c91c6e38d90fd08da3efa38dc46908ce3f2225dc4bb0c31078611981e1046d1c4e2bd85e28373072c0dc46fd84d606fa109c4050425012e2ee804d058a012a37cc2f323e11b863c6916322de105c11389851555035635086c70046035418146db814e02b425a81088d93149c28d41fb807607ea362c71b07591856260861483ef0f240fb469f863e0da2227c4330862113c195466580e620c403b41878022061a32dc4bb0211187e25c81088427162c1f64063808e0f2c03182128c3b14541b583ed07de12c430ac44d0879184e19c8b048bff1efc2de44918952102424845f786f20d8a2fac335125d17862fa87aa812f025c18045cd86862aa42a845a787ee153a2c0c21d044515e61bf87b28adf0e7c3ce45639306152e25c838c827f04fc4ed43818a520e02000c2f100010a0e17982828a8f0bbc38f40a38cd2028a28cc2f72451145e29385fe8a0f147c36244158a3a20521fac51d0f6d0db6007851886670be42b742c78aba2bb2153c2f722fd035e06b84810bc101b6245879d04de01b4076424d844a05be0c983c1147e09840df81bd03a60704283816e84630d1403341fd821603920d1c257043d050e23080ec81af178423b85f681ab030414540bb85ee002202fc05f01aa02ea069c0110012031628b81228177035c0ac805f018a050c1768a130b02448405d81e11df902ee176805f0286160406981590832031408686630cb61adc1f883f70176447c060800f043a02b206bc15901ad034e02f80d301ab0cd416340d381a6056402f8419018a050c1768581200e07f477e89fd0cb6035410181a283fb050c2c08a1303c24482069c05f01a60564062814305da160481e415980be10640a1815883630bd48bf4123929206c433d81e10562227a067c2251215017e067823105da) (ReplayFast.packedGroup 6 0xb41bc80310ea20fc443e4031846600b41bc82ed027204ec00780a907e220c200dc2ed0cf21a9409c813b038200c43a883f101560834149885902ae1e3400d801d17ee053c4b441578b922e52016c039046600640128c3d18060434015815705da262a015c13d026e04e40158995004e246a015c13d026e04e4016802b121908ee00c8c3d0476300c0868283040e00a469081c318f50a0e01287890f5508ee00c802505b20b8c11d878903a108ee1bc8589126a1c8c39e82ed027204ec103883105260fc4055820d047632144b682c718f908ee61e813d026e04ec42c81c3181e04345d789610036246a119c28317c9087e5e488010465055e1bf8d2081eb11b43df409f88321e6a039c41b0f3500a609e8137027227ac4c680291229012608689ab0d0100e609b81390072214c67b82ed007230f4024896700e6055c663809f0fde328204fcc3d09ee04e4168813b0f6e1bfc5668a3f041234ac110820d0a5a163c05583e1137901ce01c8cf712ce123c2308073013e25644c98c3d0a0a04e409d879b0f92103c20c841b07e2331466e80a90a560f740018616813f0bb409c813b14821f0c3a586ff239a1f9c10440738072256467b89670196209461e8ccb05da04f409b882d0fde328c2da8c070f861bfc104820d0b52003c4958ba6809300e41b18cf705da01cc1bb8049104a027c5e840498072087c61e822117c201246698225195501ce10f82ed187a04f409b80f50b6a08ec1618221045201245f58bc106a630f409b83a5016a02c450f843717ae10ac4ac4049827a04e40248073008e06dc001894c85870bb416143a5827604f4484813712c216d427b850900a60eac4c04363807233dc1b1822105da0de41614363827a04dc01c8cf705da0de407a821f187a04e409d82c304761f0c37f8209041a0d8c05a80b11236265450f80270fea27ac0db818f0006029a1b1c13d026e16d409c813b12ae2584484802712de06dc90a897100a225cc600856112f503d607a823b92f208ea161c6810e72027c11dcce10abe08ec1b140f5987a1fbc65e855f04760e9204fc991147d00e661e84f7027a04dc16c84ff05a209c401c846109260da40df838f03a6027c6608c551a0609948f48bff0b6a49a464c409f85a20b6413884f709fe00e424981bf03a60da41c78c3d027a04dc176809f18a21ab45fd85b5108a32546628547066e2e6204fc2d105b209c427b84ff0072124c0df81d3037a0da41c7846105860f542c584350896074c27b850905c60b4401283c101ea251c04f83ac81eb0b6417180f487830bb41e04435987a0bb41b4838f027a04dc63786ad08690f5616882d904e213dc27f803909260da41ea8571104a2fb22b8c1bf03a60da41c7803908c2112e2258825187a2f244f88bc088970bb40e983c087ab30f417682d105b209c40df81d3071e04f409b83d518d235a43568265182a1fbc2da8cb287ab0bb416882d904e206fc0e9838f05860f541e08bf50d02482402e807f17250f0661e822f07810f5661e82ed03a60e3c17c813d026e1ab41ea8265086b306c2da822f19790f5661e87ef078213dc2848bf9075a005422591a917ed0f0609e81370b6a32ba1d2c97906c50a0e0058233827a04e4119423b88c2259a119c0470082177210fc137027203920abc48712cd01ce09e81390ca5007e00f852700e60cb400182f502ae164410f4157803e0bd42938a3d132501ce17a801f0a4e28f41d2801900e618ec4414073803e0bd42938a3d074a147c03981e910f901ce27b801f05ea149c51e83a509fe0b443038952803f007c27a801909ee14241d5801f02da055c03982d105be08dc2158221081e0064119823b050630ca11dc42b0442103c00c823b180e0a0e1798282847710ac0398221081e0b7c16c82e305a208ec47d8283158108ee2e1823a846730945fd8c5119960bcc47d4157803e14bc27a8015003213dc284818d075608cc297801502ad0e9628284f724520e920abc2df05c606d428281390a1213fc09d83c102a60e3416981570ae202aa1e0c2f524520ccc508423b85e60bb4675842b19fd08ce16f813d02720b8c32981b4803f0b7c16883c1003e08cc11d8b99171e2e5c5d58b95044a065442a83b284770b7c1688233003e0f0400c82d905c61e5421a823b07aa30845788c1f0b661d5431d86f9186518ee29584f70a1210ac1938703075508ee1e0879505be0b4411983d50fd2335c16f82d104661e5411d8ca7067a32621eac13d02760f5211dc13d026e089411d89df1246014c52544358f2a006416f813d05a204ec5fc8bf104662fec11283d58fc6248c00d8964803f0f0400c813d0272142427f86530c760f541c6801f086a32645e78cab0e670cf4281c37f0525007e09e813b17be33bc6058d4300fe0dfc49f801f124d10d621a82df05a2065c281833d0fd208cc3f14503832e2ffc2818bd487ab2e6c09e81390ca62e1c5d78003027204ec1ea87ec8c770bd48d44503827a04dc09d807f0fbe244c48380b1026110d609e82df05b20b8c1688b8f18422bc45e38bf1086a065c03f8924886b0b7c16c82e305a22e3c578833d18510f0616f82e3036501ce137848b0071006609e81370b6a0064009807303a630f46578cd7044a458437787b719ed0e96199843084770b7c09e813705a204ec112823312ca277c49180b30036))) (q (q (ReplayFast.packedGroup 6 0x157c27f40f585e203d2349c2f114850a16179869281ef0a1407b43b7802a0eda2a9c51d0aa501160058044868f161c1a345b38b2216ca300c3531349145e28e85168a0f14744f444e18b1e1d02256c4550a0d0a36256828c85831384160435985e20d621b0c2ef06c10dd617883748aa714a40d286010aa520860e18a28903b0bec24e8a67067d206e1c9912489873e6c7eb90dd00be44f2253c4c31b1907be20680ae81ef07bc25380f6901f1c3c21048099ea2089c7d048018456429a261c1931d99125615f82b30c5511fe26c89d6888711fc90341338266130c05984428107125404147f58956133c026411585e604522bbc7ad1bd206546e340c987ea15dc06447e98a5610ac193440788e6101c1f447e785da25722e4c5c907d51f8e009852b135d0f9e295858f08561c0c15d842508de0f9a212c39d072e013422b84248d3b0f3c559465f8b1e0fba06fc2ed066a1e4c06f850c85170ce45a385e8839b0b540e68614808b03f402240778d3a46748be802301820a2a03ac0750cbe01da050c2f9014209bc49b800901da01ac34147c98d4a45f4019830501de253a341c2bd0d051eb66de8ff5032e3f72393c3b9093a1422247c727091e372a393c193032a384a217c4f30a0210ba00fc2f3003d17a6177850c8bcb087410385810e4e16f2045c51101150ade2f485e5056e28023d5c48503d919de28785150b79187628884db866a18744bb436589be01c4095430d866e24bc1868365081e118418183f107d10f2e26d867680c7018c1b44069879601a23cac4b508190d361fb834c8627105c46883131232166c57a478982d6114a3bec2f5149d1dc66c38d791afe017c6bd475b866a2aaa39bc37d0e6d016e03f805b0cc51d06001870d8a5610ac385c3ef07d6499c4c384d109521cc402646d7838a228c01f46c98a4e15543b88552846707cc16e82cf04650b8e28f82e324451b1617a86c882b30ac40b38165049e05621a3c525068d085610a870d159910962c783ed07d611bc212804c8d1b137c482406980d2024a33fc00f06da05940b381f9007d008601081708ce714bc4314581801e1602325c22714dd12f6325836d097903fe07f82aa8ce319c419a8aac8ce324ec7e0465983ee1562329c51114da0e6a321c3771411039e073867701d518ee1a18326863b089c18e461d881e2b7c18140a1960e122413780a101d518560de81bb04d6099c2ed46078aba0ddc3c9430f8d1a450204bc33d0332025a154d1f70d8e0aa418745df89162082031c00300c516d628884870b6a0fba2edc1d7007d16862ed85a08117022c1f745dd9efe10ac7b3429188122c1a054c291015117262ef80a88b6b1444243801907d911ee19e81990c8611ea010c0550041018e07e80628b6712141f642a585e605f20fac1f505491146280845102da0eb226ec4d1075500b6177802c800b0be400284dd015d16a612e803e8ae326d449b428985121586136803e8a8f162c3be450988820bec91f450789620f3402640b587a207ea058c0b5016225ac05b8964816302c40598a4c816b27944ad80b513bd0a8e33782a30c22132432c45059fb23ccc1158fa6850f0a1c159803e89ff119c407428b8006052c181820d0515087e0e2821f02bd13de3ce848b04de03c225ec245007e09ac141449785de26645554493879607fa1e3c45b078e0132247d04b03323f92225cdc51b9a08446dc443d9efa3ce41088f48887708446d14435832a37621eac2f11029020e25e83d90876020c33e43c189a208121dbc52f02f6261c268804c84ab0b5412a86da874f0cd417f43a5800a146a00cc0190c290e6e00c843c86c7006430e435180321b12118c0190461035e00c80d685c70064283410f8032043a16fc0190e150b6600c897e85a300643d642c580320e6a161c019076d0a4e00c82c48507006443342758032252a123c0190dad08ee00c875a82c300640b04233803219ca10fc0191035056600c867082af0064404413d803209d209dc019105104e600c8246806f006401b409980320262042c0190109019e00c8066809b0064026403f803200fa09bc0010341022e00c850f24ce13444c383eb0b560e9a025c55f08ce022a020c305007345f42ec4031872649ca016ca410e5a0c32015c42b15a9009e0e1879e803f266433f4019803e006467b80410a0a13dc28484ff004e0e32014c3350525009e005804a803f207400c401b8ab6143200cc019092e30f400d80390032269c62a801f17fe043409b802705e621042428cea804f006c00f8bff007200644d38c55187a0da41c78026803f006c00c8039187a21141b4836b05a633941c784610a8233aa00cc01b0072007c00c8bff038220945ea897d00521e345cd4029803633a44128bd506fa33ca00fc01b104a2f54014801b007230f400c80dd17fe043462a401b8072006c4d38c3d06d60da400c8461090a0e3c00f8c0717ea05645fd401f987a0bb416f82d905c60b440138ac1003e027c62b401f987a1414284801f18a2139c626899305fa0d42013c7bf112e1ab200dc02d0036087c01c81370272009a00dc039026e04e400d802786ba256200dc02d0072006462c8379003630f401c801917ea0bb4520872306f200a401380b3086e315c1808331003d00a60158028804f04e409d8957027a04ec4b78027121100b601c82330476) (ReplayFast.packedGroup 6 0xf441e284f3090e3eec3c281511dcd0a4e1e883cf079a0bb4048886111621fdc123c01d1bd906b60d6844709b223520d6c13d10f206b434e88f8835b111c09e8879025a240c0d582ed05e60bbc0d690b7215618d485981ed088e04f443c812d120606ac17682ef035a42dc31b863505e642ac048886b06ce091c1f088d9117223841da853908820cfc2e083f8835b04f443c809110d60bb40d68367048e236445c85390526004c54b90cc852714e41da82ed05de00ec3fe801d06821c243c88648835b111c09e8879025a240c048886b05da0bcc177809d11da00ec24c87fd0786481c18a88b90032007429c88e1068211041fd41ab85da435209ec2f305da431c397842b05da437c0e081bd085606ec159813d02a506762b38874812302440a9c2ed1ebd024617682ef21620bcc17680910856431a048c09105da437a0a8c01300e9024617682f3218e1cbc2148423122e0bac465874d107a06fc0de81f3033a0f9416c809106ce054c28783250a4e1eac03a8151094a06b20a9c1f3132e146c0f18153059a06aa0cec917107a06f40df874d088e108c465874508520a4c175839b1306481c00c832106460c540ce80090426054432688290b3920f648b874d088e108c465874508520a4c175813d05960b3416782b105c207440a98151029e1eac1cd8983240e006419083150b391eae1f2851b064a002209ec423119610a43a689630f56111c13882d705aa0a3c09e86e88f570274048883c827b08dc223842311961d1421481e30a5e04f416c8397062a0e6c00c859d85da084c11a89ef118a1444100859d0f5617c411490688e9b108c4658429090e02741cd84b901cd1cbe176853b85de42c21fdc72f0e9a0fea29bc88b107514d629a88ef116614e443245358a6e215c29a88608a6f14ec29b88b088ff18bc23f8628911721242cb884c8b3b2374446859d11fd1eae44e88930b3a222a223c917124a1eac22389130b2210a4215848509f32a2423f8a64888f13bc27c89290b22111a494c92508ea24a431482f30c5e210417690c6925311d425b836a924b249417982ef124f0b0c87b492585de0bc48754923801606c248dc9b5037d1eae3d5891785e20bb485f47ab8f56244a04ac075012a2bec1678aca922b0e341b4491385da243e17990c69213149c51e48cb86d20dac1cb8730918b0bb486e48c18b2211c45364841885611fa41bc66709560272411c55d07a90b1e39e82c68bb724dc1d485da876f14bc1f583b707dd207e29680cd08560edc1f54363890e0d8a3d6c477240d15de6f0855b1bb50fd62bb87ad07ea066481a473188f21cc23fac7f5240d0fd60c987ac8297064c0a5414d8a0e05341fa478786ee15d2337cf7107ee3da2335c66f0cd619b45ba45b98b12191c2dc45a983f216a2261c4c32141115630089e114150a1e2608455009900de0ec81df006e0a1c0de43b7802a0eda3b3c55f0de11c4638889508d13089419a899d12ee074c39488c5037d0b9e50d82e68ca70e4c3a046158aba2a4c1bb87868b57105c2224465891603b21adc42b0115051e48687670d3626cc0a389ad0b562304110c39304070cdc3f341478442144c0a38ae11211051e2d588c10ece0de4101814704431d9c1768015121a245c34488ca828f1d9c48782ed028e245c3e186e50dde24520a3c5ab11821d9c1bc81470407207c4d641478ece16ac460814706f2210448787670ca61b940a481c1029616ac460850f044219cc41b846504060d6c411861501ba06943ee89078abe452a1adc5ab11821a6c4d9876711960bb428786ad0f7e0d6c3ee4221844220dc232c90f0ca61b940a481c10ca61bfc232481f8b56230434d89b30ece0bb41c984370ea22904483873d103e0f661ec835e920f144421b8ae30ea1051e28781910ca61bfc0c682210b5623043b383790d3626cc176890f106e457c0a3878d12191a6e48986b1122d1a26344890f0ece0bb451481c1037a09843f788368ca71edc3b345ab8ece0bb44868913122e198c35585ab103e194c4d687bd06de0dac230809f1195194e35889b30a2600541688139071e074c570805d00fe24222d5c9070e461cb43b3869b135a00542d586528d37144419b87bd06060dbc1f883690d360faa48cc6e50dde10b248ac42d121b243470c49138ece20dc27388ca921b147470849099d2e14747484907926a1d9a17fc55d06ee143436382fe91a314443408a410e720b1e39182c6814b106c052417982f20c9c0098527094a06ca048c3d10fe900ee01d8090912f0a5c4da488384ae00da3b4c33d0ed121f60df920704c211845064867844e1f421d0c3a100990c2e113830a842b098410a4863933e008a42ac55b22951ed612d87b489770a6425d48538aba3d72422c55d144921060e981389063157486a47498dce1d2203ec07d00b120b6178855d0de11546903864501c619ea100c2010aa120a616e82d503a20b922e4c5c9015d194e04584290a1e04ec32983970e6311bc02640c986ee2a4c18083f106620322151c2110545155619e80d4876f12a439883b687a717e428e8525018615541e98348904b0de449843a7866a0e9c5718310854706640a5427984f20a8a3a0c2ef12b9190613c86408bc30bc42f0461385de184a2ffc40b0bfd028624480a0891f0514247445188b6114236bc1c90dad087e16e821e89ff)) (q (ReplayFast.packedGroup 6 0xec3d742d380761512162c3370bc10aee1c9830c8543157c14dc03b10290a0601d828085331cec372402986f200a214ac3f7052502de00980b706590a4e1bd83590ea10a3611380f8850f064c07c4277871e188a118c5e923ee088e20b87a883f70b6c10441f58076089c47b87c3041a1bbc2768222833b17bc0ce40f9807603e2020c03b06fe01020f9c22703cb286c36f41ad866e0c0a0d5c03b054106768b791630622212c0b941818a3a162c36a4119823226a42cf40b7816e0caa0bcc42b0a8d043e00a800f021d054e2c7881e827b1474362413588e2084a099c7970f3504be78a911d07264402092c227044a3dfa07dc03b0d6902de21182c4816708343e440198b1e0fb400c865e814700ec1fb85a0807700ec48b40918bc618242f64069a33a1a3c2164065852e07941b540578532196a029c4c113ed00ee176890f00761cbc33382d300760dac032806900ae1cbc01d847906d2232c0298401051a06f2034c05700761cbc1b588cb037e100414640658e5e019416d813902490196397806503ee06ac048839d00a700ec397832f162e0bb42be839700ae232c03d83e7036e0a1c22b845902da4384034882f027a014a034c2ed1f760994836405780760da401d805708de1cbc19784790cce0b4c17982ef072e1cc421c842302a6118c07d826105b62c6c0348345078e11740fa857f014620d4427883f107621243ed8669098a02da051c03b05da04bc0518669099a3d7c05988bd11b6238c1dd819c81671334334803b05e60bbc059880b101a20443ea80b78b8a06b413b40a380760bcc17788eb11c2233448088130ffa131c33680b3101e09da034c2ed00760b4c397832f00ae0e5c398842305b609840de81f108f22c6c237815308c6199c0b681e305360b2c166889b00d223ac42788a1016e3d7a034c42307d619a421184390076162c1d780690266028c41a883f0fb620cc41d8537098a04d439340a38cd200ec09784cd02f2028c46488bb118e165c24f85c50c81028e266812f0cd206040ce88df11ba128c30880a2833b0bb4179849d248105e601d88bd115e236c47488e5030212742cb8508826719a421c803b05de117c2e58533026604bc2668179117a22bc46d8181103905e6266866900760bb40f98179119206744054179830205e20f9c2ed11be20340cec61101663d920c0c3b9077a1faa0bcc49d025e0bcc177867d103a1c3c40380b3084104ce334803b05de20d441f87db106620ec2628135077a207207dc03b05a6015c23c872f08de0e5c398842302a60cbc33380fb0265014e02988ad11120acc138815185ae078a099c42302da049602982ed03e641b207dc4630846014c17682eb062e0c641a283c708ba022c2bf851b0b16049407d8151110222144018133111103ee176884f107e20bc42480fb0b8a14dc871415185da054447588ad102603ec0db80b301223d720a8c2ed027a03ec0db809121a904f617688a511562014099c5c501663d8a048c03b012204cc2b4856d118504ce01d88c90ad623ca071c265041102c61cc83a0812300ec43b819d10e101ee21188ca80a70bc417690bf03a600ec17682f305de42c4863805708c211bc24284870cce3b9c03283970e62108c0a990df037e41b413082ed1f76014c7af406580760da202bc03b06d5015684686352109014e08682290da100ee17882ed007642fa028c4ab027900ee03281510122244c3e2890505da01ec07181bf0dd206ec138803b0562014443f8881105621ec3f280b700a63a92028c09102a2019403d80e305da244c48287c5037e1ba413882b1037600ec02a88d30fe220e44488051016e3a9202ac06500f6038c17681bb00763b9c02b80550fb501ee032815100f602c403c407b80ca054448987c5120a0bb417783d101c601ec001801300223ed485b8de320c63d540fd903104ca089451f86fb22c605cc5378191032642b47f9851f02c5038e0328151016306fc071920680cb0bb4032853a81270f44049406582a2024448982ed00ca14041e683cf064e0ca43f48527002605e425286050a6a4332032c91301220544903847902f6241439881330fc60604009850f0a2a149c194922108b6117404a8075047201940a8891301221f1417682730e8a0fd40d785b710d2217443280b10b2e3d82099c91301220544903873102660c9c28a849a82670544048817b05da244c9038479120a2c5c39884390f8a12ac0e984ad0462116c22e81f50afe0a4c0f98261037a0c7c0f8812d052a0fd40d781e30cd61f7c430881910ba217c42d88270ffe0a6c1e184a100a604ca149c2ed20d907ce1769037236208947af406580ca2c5a0bcc1f302f106b6387841e82a3054439741538a56163c21282ba82a3244c1ce8367078a02440a883671226024420183e882a3013409ec4b107d102460d5872f012204f41ce8367073e111c17682f302a643848638ee70846013425b84b90426039c86e8fbb024a18d4086884c827b024417982ed0e5e431c21187f481230bb40d6813d088e0ec41e283cd079e0244096815121c1024604882f105de214443a887310da132418a415185261cbc1e283cd07620bcc17681ad0122431c21590df0ca2054417882ef10d2235c45b8315872a1cfc324415185e60bb43978153078a0f3427a9037218e10ac86f822b035a103c308860f240e) (ReplayFast.packedGroup 6 0x2b9484f457fa0da0fec84d457d8d1e1c04185456d8736458c2b6823f220115b62558f6a8ad7151c7cd456788c203322a7d0b307f6051a29ecf67047e439a29ac55d22711426130828089ef008c843444992aa00fa1acc55d1ed903262ae80c881d303a401183590892445a263c82d2121112612f882d22710d8629287f286b303a4011835906c1065678a8edd032a3c8a1b0c44909ca0d82224ced511523a9a1acc02301d21b8c39e84c70726194c2348449108a0d7c1ac82fb21a9132629b8f7c898f421c258c8a91ef5112623488a681d3008c07484c9089212c417a890901a224646eb85371c1912c687a90750aba09f429b80d10e461e0c87c86ef0dfe0c2c87d80c921551126872908105ea242429b911887e712ac77e43ed867a14f43d940e980461be407484ab223a11248a140e98df2008c07482f507da24241f984498aba0c821f9c17d2386453444a853720d50fb617a86f90dca008c48490870a6e4304701805f087a052a074c3150e7a03a4882896d216103a607490a887af149c91342e786fa0b9a1bac2f5121106560ca83ec8653062435187b285cf15741ba40b381660e5211ec1c306fe08f2074d07300be3d9a038c2250769008e16180228087189c1ca40238086008c808404381d201c424589a70f3a010c15f40e98586008c1eb80e902d20ca47e640e9857e01c61eb802305863f32011c02305ce269c3ce848b07e6010e137893701ba01c402180e887e705a4194c9a70706122c13789371132071c0f14313934e177c02180dc85cf12c47dd857d1f5d008e15f802309623e920f9c419044a11143e886bd0d1e47dc37a4023857e008a0eac2270625008e27b84b10046391c0ea8e490a1235c20eac5390cce39341b784c71ae1008e01184b103aa07cc7d48fb708923cb20f9c5090eea36ba0eacfbb05ee15ac421850902ea36dc1ee8db4804713dc25881f305ce170c2b38fb51f563f043a4875509ce05d40ca877b0a9e1a846d6867107e6008c0ea853e85cf12c427b81f305ce13dc04e84610cce004c1cf856d0afe06540a486e523960f7c2078329079a14d22bfc4b11fa115b627b866706de12c40e18fcf1f7224c46d842e79f563f047e3822705cd07ce17b85391f6a3eac0ba8fc507ba36b40f98fc68ad714246d444f7857e13dc2b584b1108612ac1e185371e620bdc7ec83dd1fad13de2b682bf891609bc49b80dd112e13dc15f862c8adb15ac25882f71f521dd47d683150b4e3ec41ee85ab1f6515ae2cb879d091615ac2bf90b08ad7165c2b584e70ada1e74245857e8adb15b471a459789623eec2b584b10afb139c799456b8ad61e74245857d0aff0e741378937025603b22bece5f0adb269c1b7879d09160d9c353856d01ce03bc4e180328adb137c365456b89623ea42588fab09620bdc18a85a709563ec44848fac8ad3089c0a045678a56265a165c1bf037a07c40f182cb1235046e08d874089630f5c7fc84b100be0f5c79f45198a5614622a2c1970ed114ee19b82a88a73149c4cb44b19fe20f5e16183d70962431c2848e0a87af12c41eb906d0a1237721ebc8a91ebe0f5c45487751f150f5e262817511520f5c17b80cb1f3a0f7426144498832112411f4537862e1e9a286c3170dc9142619b82a9123100860c98695066e0082276c3f70fd913363a88ad90ee502ce05983ae896313b425884cd0956425c02f8f8a899b133425882f70a4e28f428684cd0a4e0bdc51e8509096114d641b838d0ccd13b626684b10a6a13b20f9c19303e514d617b8527147a14361eb80cb0df21bfc261906d06e63d7a284c3d701960c542d384c287a30f4403a44ed8956433226cc2250281134e292910c899b12c483d90b100be3dba258c4b1058613344934443873a110a266c527099312ac89b44c78f661b1c3aa44c5862e219a259c5b30e06164424280cd085212ca258c2f7096228f416184b7a27a424c10882db1c1512ce27c84b30c5e210431444b189560b0c89b44ad9f4e14bc7e144ab862e1d52251c5152386288a20fc41f0d29047e08f83e2893f1c5c9178236893b08a4177449b94a617a224cc7110f3d0fb610883ec88df0c54396839522fa0cd4497829a84ef0f8c13b879a88c70844131854c88bf1c8c4c7445d862e1bfa22dc77314d60f8a22bcfcb1f4a10841c88fba888f162c09e44418efe0c6221cc229079d10b60268343016d1096198888e884315747e9441fa2de0c6220ac4d3012110068be832a87f70c5416343f9862a1c8a01dc03b0ecd0fd601d886287db00ec2f943e5807626e217fc03b05fd0f8601d85ac863700ec18d405b8076016a1e7c03b11ed006e01d801a809300ec0244131807604c21e3c03b0f7d0f0e01d886e845f00ec11743bd807617520a0c03b02810eee01d87ee877300ec37543b5807623ea1d9c03b139d04fe01d813e876300ec34543af8076216213ec03b04f9022601d8088874300ec1d9429f80760a7a131c03b04c50e6e01d8662872b00ec33c436780761a020bec03b02f90d0601d86f0867f00ec3e7432b80761762192c03b0f990c8601d850c863300ec3b5431780761f0a18ac03b14810bce01d878c85e300ec35642ef8076271a176c03b236d00e601d855d07ee00e4549414d80762342082c3770aba05341f88615020a18cc106841485d7147417c88e680d31c94034872c85b7)))) (q (q (q (ReplayFast.packedGroup 6 0x14dc81b82c720a504b62c3819c80cb04b4032425584b6095212fc4f108a1087e16b821e8427133c1e042058b1e1c32034c14500d1068684485872115067628f89d8830714842f2413d827a3fac0c181a0827b04f41a9819d08ae08142c5851d04ca11b42af852700260f8c1c79267016e10142df817c840b3f94132855f0502415a0cec5270026067407bc58b01ee1c2c05bc423016d06767f2855f20ae067421180b708e6040428480ea833b149c0099267065a261c1d18345080e013209ec021027a425c8a580150a5e06742af858b002a0be486682db15c23a4a0ced01501a2451c108854c827b412c010c0210279060e2af905a827b04f41508fea827b40bc81b818301eb162c29b905680430d4c09e8457040a3b1410280150a4e40840ce802104ca03d479f4021862a0082102c35308aa06861318320833b41b413280f51ebd04d60a98599002a149c09a413d82a6166400a8527033a04d6288858b027a173417c8009026a10a423e820509be47bc1f4419d82a600541c08599076e10a409a8343033a13d409e838f03da11841a9845507c506761a184f5079204e42ac81db0d0606941d4803e83070fec828414b9e6e0ed475d4135809a11cc09a413d8c0629dc0d28672826b04040734105809a11cc1f484b501cd03de2398212818f11a41f14069895601a47c58069018e05a424783a0818f12ac034909681873d544848f6080d301a406e81c1126e074c05080c30a16382a061c135018601a406e89370382074c2858e1d052a37b2061c069018e03740e0893703a6028409a80f70186142c6f380711c12041470782271311030e28e81c103a6142c03880fb033a06440618e1e81ef162409e8595126e074c17580f707ca0b2a07bc0dd0382032c3058325067e0b4c35386f32386378c6fc8787054603dc40b413580d224dc06e81c103a6008c1e540c9858218aa063c06901ba070449b81d30191030e1b080c7018503262858ddc816f149c214842c81330ef444f406980d20c5c48c8dec80d302dc04c8023000203242c8806905f214cc1fd83170dde1bfc6ed853706161a6c0d040c98b2201a417c8dd5062e14dc37786ff1c060c2c1ee8e0480d3246403486c7029502de0c18023016e42e441190c4816f008c0c1911703060c5c37786ff212614dc185913d062a1c8c18b87812272032489f40998002097c1eb852707b2164404c8333016e0d746e885371bdd02de00985270e1610ac29980b703260c5c1fd86ef0b2e14dc34d40b78a4e1c2c21585330b5a0c5c18a83fb0dfe16dc6ed40998a4e04d404c80b687b30f5c0c182f5121212da1ebcdfb06bb0c5c48c42eb8aba441216dc3150e7a0de42fb8aeb0ea1097e27b80230306000487582f50026002417a8909222e1384092890b03821e3c36f81931c05060e16d835d0306097c41688a91f2509ee1f8833a83070d7416d802308ae09ec0c1853721b9060e369818305d6386213dc589027a42c42c4813d062a1cf413d43cb8a1638021aec02305b612c416d802306ba14dc1758e0286bb14741ae82f507ad0d761758df285f7105c20c8f6285b7008c00082db10461be448c8dda85b741947a482db20e610640348dd485b7004c16d42eb8df22462034c0690f510b6e83282f50a4e242484482a5854a24d48e1845e859702846fa42a39aea09bc49b82a301b9067620b822705da0c6419f844104c2128c0ce420b81fa122456a835d0796082a151c00b0416066c1268461057a473444183f10c1909363dc8aa1041507c6085814283870e4c14983150ca610dc39e82fb07b106864738e1e80670e5435283150f0615741be81c30aea0ebc019821101ed04ae13789370416066c241812a8003008c000845702d209bc49b80dd059607c40f182bd033502860508ad482f315747c940e9a0da00860d0909a800305e4000802101d23b9c2c88195866e0c542e887230297103c56f81ac80030084074802302f20a8c00083f3062e052c3778ea51da608fc772414b8326164418b83fb0dde052c57281950a8e10ac78f414b8b220b6a000c0e9004205e40c98591049a0b6c00082630dca1bbc37f8ae502963b4c775837305d63ba20a5c591058e052c76d8f1f04220bac78e42db9d4a0fec755424d804600840bc8ea7049a3b52151ceed053615747794179804203a40118d850b2236041fd8d8a80e3157470b402181d21674038839b22c61a4418a872d004605e40c9802107423d5c3ac840f0a8e0b6c10890dc82f30c5439680231c020e4c3ac845b081e15742a385371c3101c62ce80e900e213240bc856d0736458c0c98ae7062e1b940be918f09a608fc151829b0aba453c215856a89a745242158f8b0a8e0dcc8a341798736458c0c98ae70046134c16d821102f208fc2ee8547087905e68908179223d134e011853c89930e6c8b18e13047e3682038c59d01d21644011853300e213242698527066604f416d8211028e0fec86e44d38736458c0c98ae70a66164417c84d3066628f416d82110a9d13261cd9163004601c40c98ae7062e1b940be918f0b22167c09e84c906e644aa2cfd0ef05d6052c10890ec80e305f48c780710b3e149c199851d0b4116de113882d139624322d6ce1b07f637c22d0c5371c39167e2c88de307f637e2038cd9900e20dcc20785471c05167601180e90b2215fc84345979e9a) (ReplayFast.packedGroup 6 0x41541bf82f31b9d0196023823902a642947cf806522b502060dd81bd056605441704065898a08a408680cb02a600840008cbb0326074c178807d08720d9c1cd838f04c2482435b920706d206f40ae8059017211e426a869d00ca397412188d5140627fc04082791409064e0df826100f90636023903720da05be26290de82a70b0c01040478042011c09c82d103a60e3c1788f4f1f3e3e4c2ad8384804307a40109087078600840829040826b0054297821902f504163be8000812f0e5c1a184f480570c5c00d400180023b740008f4f000200ac2708ff1214604140109087000640bc04b811180f63eba04bc363032501ee2978003059604ea000c0011d5a000401580211e020b0c79384e11e4a08a403d8ecd09d2050203dc02b09c200040108f0105863b14773800300f60cbc088836f0b1604d47918f150422025c6c6407b8a5e3c9411480211e0204ec09c8397073a076c0b7858b1e4608443c78585038206440de818d04e20b5411b4001805613840018001203e3cfc010900b0586408406681531f490006015800100f613840e3c4c51f3901ee00089fb0056000400181e9038e3d1403d8193890e0cbc1688983073a064a03dcf3304ca05f48c7866100f63e6a0e3c2c31f3d00061e1800082a7121c197890513060e7407384b9009a108c1f4836306a103d618b87d08003000401580f505861384001915b20b214bc0a98fd90222162c231915682a709940be918f0cc20d6a07ac02b00020c1c0a980cd01ea0d8c25640f5838e3e9c2da80f50749071e001829b0ab60b441cb839d038e3f4a0a9c02b00020b0c001905b0a5e0b0c168838f072e0e7416981c71fb5000601584e1004244b40f290410002054a0f2c02b00420a7c270912d0452079203dc1ed0a8e0b6403d41e58b22028415183b6838f121c197819381ce12e41a8804d08460fa2088c5b5022105be1db8423119608d4026402b838e082c0158ff1205e3d3c08280672145041618b86ef15ca064c6ee402b8416071c0158fe500ce131480f40cd84ca01f2015c20b038e00ac0668ead1d9a089425381e4819b033411f810502de3ccc132817d231e468c0338f9c82df0894191816f1b650c8e13283ba847f08fc0828fa6847f09947a2807d078e159c82c40cda0b63e7c1cd916302fa463c11f83732296111c8ac40678a5610ac2c780cd07ce0fac23c8369064e2c3c0334105890e02ec903898306460e741f48403020901de0cc833d00ed0e1613e834086b709941e38acd08c207b48ab420b8416071a165c139071e0b2a105c0150175071e0109087038e07a60108f7a838f0efc01081c682a708a482081531c01071e1e1904082a71154143407d88ba2b32015c02b00a316cc20484b2808f12142c882f50a5e0054088835b0e0616cc23f85a5096500ae010802b008e0e8c05084570042164480580012066395c028842b07d60fc43f6903e80a30eac8058385081e0c5c37f8001208a40ac2a38a372085011e01580a10b220edc214842302a6230402380a903d2102427c4047802a14bc3da921080570b0c01083bf0756071c295842b019a00ac23083a308ae0f1c024810d04c203bc1b39209037e01440e9807d008d071e01082c3077e0eac10581c687573b240008ebc838f0b0c22b8021077e0e8c2c88385081e29641f5846108e20f1c13082c9037e071c0f18495081218621d1cf3900023d0a1c2c3b5070a4114114902a870b01a48054219930e086430b432d9ce20f84736430b844e08be07c8ab1035500ee2c58409030500860108179053500861c2803b061614ac19682f508561644010875f019a0fac2bf8403045e02440e98625037d0e1601d830b05ea23c4196430b80420a6c2ae909b0616453a1c0c1650e3e059a181c40106050d862ae855f21b50d7610b83fc865b008401d832d00d23fe2196c021007601a42c883fb202d0c2e0688866858f15740a3851a8583157c810419d86ee067214fc45505350a56374876c80a301441c283cd078a0c9a140d0d90636435a09bc32b22fa1afc31083008043052c0a9814b0076008416382951dba14bc17a875f052a0b042ae829f026e0a042078eeb1d4a0f84774429f852a0b042ae852f0b22005478c8ea91e2e08a40d5832b22fa3b942ae870b081e0a7c2cd8a92858314bc17a875f1e263aac78f82291e3a17c42728281081e110214ac2c110460a042078f9301420a6c2108295229d0b1e0a5803b05420b1c16042d382720b2e0e982f0858f0a6c2c8801506a61574088914f1f260284045822905470a8c22b42c19046426a150c4e507a90a5611483b4850316441db4137802a14bc09b421989e20eaa01dc823062a00ec8a8419d8d5e0c02087c00f0a3e162c10e8219081217fc59440218042043c0a5c82320a1030e1bc82f2804300840ce80c30b2215fa061c5910296030c79e83fb1e6d030e0a580150a4e0bd4183828108c6030a140c5330a4e005409b82950665052e00a83530a4e0a040508457054204dc199835b01163fec207822902950a8600a8ec30542406c199822901160a8e20783b48503208c00a852705ea0a84140429588c6051a140c533147a0a0414a42a1802a0bd41ad9228852b10e42319152850308440a38332833b00840ce859120520fec816419d804216440ce8fe307f63f720cec0210b22149c17a8a3d062a)) (q (ReplayFast.packedGroup 6 0xcf40cc823c814b3d9c29b910b05fa37ec1cd86910312440203ecdf521f20bf41cd90f30d220622028c37f027d00963058025016e014403e80a500664352052c2e721a901f605b835306f2017c22b80dd038201f4272813680fb0de400a852f05e601c43ee40519ebe3ab405b852f0aae0de417a8da11f360e44194837501cd00960a680510a5a42c40128f6e80a30d4c0598f6f004a42ac85a841b045201f4349826100a2115a012c353004a0de41438eef1df2017c05284571dee162404e428786a60a1c22b80dd03820a52059c60b1ede02cc8558297006642ba14bc2e7215d02ce2c683530c160de4143845701ba070414a8d83006614dc0598825028e0e9214ac37905e637ea143c05f21ed061605082c308ad05360a68001058643aa0a6c14d0b22000417582db216105360c282950a5a00040a68332830b0614143429580020be414a428780023dba0c2c59100020be40c282870a3605360a690b0830b000417c8185052b2b8473e418580020d4c0c2818b000206fc1308391093a42d20a6c001029a0e5429b8df900ee051a143c33300020a1c735814d1d290a1e17c8ae084f30cd47c84259a0d606346ed4243808e3ffa11fc50d0f3d07fe29a9116831f44b42ae914e83170bac87540d3906242fa062c0711c0100d600881dd01a606ec37480c5128600d449b867b04da19920c3c66f1ea9049e20b84e30356166c220411b882e1d5a06fc33702361ef2069c0d3002207740628ae101be063c0c5889b03ba0044332849303fe049c32240d381a6002c0c34005815e12a400240df83ba0044294867b0dd2037a11bcf4f210e12fc7d742358f5a24520f8c335066e37fa028c41b00a207c403941fd81de07f2093c4f3024d088e05b900483c3074c1c7814a81ef119c07b40479ff2011c8058dc1066e178480b4047808e0b0c0f0401988c200620fcc30703690786361829a830f077414a867b04d607740dd82dd03f207840c34201890e00620dac487120a0cbc4c183ad09de1a3435440df84e20b3416781b504b1011e023900b1046405a023cff920223fc402390111ff23cfc6e080df0d2e407206fc201203e0bdc7fc83dd202a1b0c06f404783d2011a10ac6e30b5508067f890111ff20804023c0471f4908068088ff104460e3c79f82150401088e80884171ff2481c23083df0e8645bc1118dc084330fdc020420b86d6481c4c188b50759081611487b0840315040f884ea83d30c4c15f41e5873209220d7c72d0e7a1c8c186419384ca28320c6c337063245bc1888ae30605054e00b80ba82a30d24100414b80fe1acc1cd41418642472c20c843f003d04f619091f70d8e0e9a098c337026104ce1b185b5128d04c6154832081ef04cc1f140e7858e241c2c49146819b000478883751e1d032601e868301c902e61bc8328816f000429a829a813b09bc49b80dd136a0ea432380c8809702b43ca80a68043119c1bc80211536012a04ac13115620f3a045c3b91ead0216297855680eb157484d40678e022912023c05f1e7d00060008013040a011a028c9f302f9011e000801305ea46a402390a3008e02dc02890870002004c1cf8667013a11e4482806587a20252028c0b700a2011c000801300ca149c0338f351e9a364c7a38e3305322082033c04700a208ac7f88353008e01a422a806680cb0d4c1c38169047241b47a78169035e08ac0328fed1fde36ec0cb83771491019e1438ddc80cb08ac1a9806908aa03e4143843480a3011c00080e7205d011e0238f9d0786011c00080e720b1011e0a080470116014411380670a4e021450381ab05da01d47c0843d04ca019422b407580ce00040428a0706420bb411381ab0a4e004c03a8065019a3cdc05c8f3c819b0a1c21d40b79246000203ac52708ae01d4132873b1f31021611380848117014402380670452021422a8568810b149c000801305ea164428d857d01161e9420780b70b9e13ec238864f0cae0212023c141008d003600691d8816b26c4828404780a2011c05a80670a6604f482040b58a4e000400981dd093e2522023c5270002004c17a85910a36011c04540759eca09947964051816a089c02880750ad202d203ac45500ea242a05ac00101ce3d14000801305ea46a406640758002004c1cf89050cce16c405a8074819b0334000805101ce03dc082d0510ab6416a07bc22903560c8436383410dce0bbc13081bd037e070408281c1041a000400982f515c226d416a829701ee112c0a58fe1042241320a5c7b30f3e0dfc728414185ea000400991a8820b41247f1879f1b9103de2c58409071216ea073c52f14610146073806900a215f407b81050ef61c8c000801305ea0d040a0911d1c02065c1f64141a3524022082c82d0002004c17a91a915c236fc80988251ca503de07b8051217d03de418856881cf00042f58051208200042f5814a819b00042f59036817309fc2f0838f06622a5a033c53900010196000801301ed011e46080b680430de439a85f6800300840338001008e3b740238f251d5a054c793822907623c6a023c047000300840338153020a00047d78fd31f4e3f6c282855b028100060108001090e0cbc2da8905130609cc1ce854b01cd011e01080670002054c06580470102072c0e0818d00ca02e47a78f9d098a3d1205cc0b9213640bc2ad83b28173099406683bb1cb6) (ReplayFast.packedGroup 6 0x16c02140719c42080c870404380421b8c391873d0e5a14dc04182f90136151c0f68027081e1184059804307260c3403883e28087010c70040b3886e42fa04dd12b21ba0aec70e40838a6e00b637187230e5a026c88b8e0b1a6e34e48638393066e1ef40d6802d125e0dc404183e28137026c02f81c31ef5026e85f83931062031a03dd12b21ba088470e405b8042016c79383150a6e3c8c17e8f150eee3b9a02dc02100f61b8c710805b0a2a14b4294809b032a438202dc53722b21c8c17b805b15c2060474d90e122961f1c8a8405b85ee45042d5915b07ba016c8a840a59c2a0cdc869409b8dc6025c3bb80df1c25025e86385ab21bd01f62d5844508323e7203dc2c30a6e1b8c03e807a810b44dc3bb90c680fb0bf4261407b80b643543bb914280b7016c70990cd00a2029202dc76f0ef21ddc14d8ded067206642b2823e80a70e4c20940258ab63f4a010c021048629440298021004a0054297805b016e0b0407b405b8042402c6e08ec500f63952029c021004a408201ec00b0c1a068c3dc40338b1610242e44021804a008488786850535008601980211db900ce010800121260084019803d0042009400a852f210e28ac07b403d807a00543a3403d9bba01ec7344033804a4294010c02500b600f4029803300fa005429782f51e02157c0108ae11c59014e7938f010abe014c03e403380fa005417a8f0715c238bc75980331e4101f600080b71df5014e771846704ed00f67738f2700023c3401e8d8d00fa0054297813b073a0e5c09c81d703b607dc2a98517007e0134147810700a501f678a8f1b0ab602ca019c05f0065016e02d8025053d010e88e833d03322b840218e8680b70054297800100b6382c09c813b03a60e3c0a587471d1d016e02d802500fa021400a80970a5e04e409d81d303b6075c1c7839d0136052c3a38e990172393c02f8e3e8173160c2a98517007e013408182670171026e70b8059053501f600a852f21c237b409c813b03a60e3c0a58e6f013601f205cc47701d5026e09c81d703b614bc00a813b039a035c01f834504be069432c405b804a016a03ecf5f050a3eea03dc52f002a01ea02dc0150136016c3a3807c814b1d1c749405b8272074c297801502760e3c0a580a514a2016c74980b383320cf4190834106561b1c37386870c7d029600a82f515c239ba04dce1700b2005404d87471aed026e70985731bd901f600a852f1d2a01ee09c81e10275016e2ad8e9a80b3156c710404380fe010a01ecee7010a3c8a017c48b134e158c0754025804a41ec012802f007a3b4c02c8ed906ea3b7c76a80011dae00e476d40599afe3b540008ed71d723b6c1bb8aa70d821c740e0873901ba25b47d7403d8002424c01e8375005e005402d858d013601647d7893701ba09bc0ed81d70bb600fc0bb89a080b700f41ba802f00b23ebc1378937002a14bc03d817b130e0d9426e86ca80b300542978059062a103c39180e902da42242129064807b00bc00a800105ea00f48338223211e42046eb80b915c2398a01ec02f002a0bd401e8135081e01f47d7893701ba09bc02d80c9001101f618a874b0eba421a01ec2f5007a148c31c4059862a1d2c3ae83db21120fdc832403d805e016401e8fae80f7000434180ed0426113c218850109b900f609a893701ba075c137801505ea002429785af0d06074401e80e480b304d4843840f133500be76e81e9002a02ec0888f4e804b00947ff8ec5000200bc11182f5002a00bc570805901ba07046e0900b1ff2030c72a4059802a14bc7d2827d2016485c50e402f805e005405d800b0a5e04ec1c7813903a607a40a58e4500f638c2017c015017607a46d3807b1b21009e2948180804b0534012802705ea0054570802f1cde0bd400a8ae1010a016402f807d03d2393a03ec4571d32016e06e893706ea15c409a86830751016617a801515c238fa017c2f5002a2b8429780b71d0638a409c813b03d2074c1c78e4b05e238e2013d0f72162009c02f802f03d23f0a017c457025639f2013c02705ee05d40178ae11b2e3dc417e839500ee3daa017cd751cfe09f417e87230ef639e40cc8e7b07da0a6a013cf671c6a04ac79783670e7225b47b64025829a0094017801500fa016401381e901763b9c297801502760e3c09c81d300f6052c6d54059802a182c02c81e90176016c3b88537014a017c75b40a5819a3c243998f0a80b714bc00a813b071e04e40e9807b029636ca02ccf0100b20e6c18a86910e9604e48958375026a103c341805b00be0f7c22b84610d95016e6fe818900b501f603e80271d4a14bc00a813b071e04e40e9814b1b29009e00a852f1bca098c23186e521820dd485e8027217501f603e8ead0a5e005409d838f0272074c0a58da080fb01f477d8d85010a3c0c1ba8eff01663bf203ec0591c020e6c34881890272074c0a5838f225613d41ba83310a06446a02dd11906ea445202cc0150a5e118a017c0a5005e3b8485481e906ce3ed490486cd1bc6043403f805b00b20e3c0e9887c805f00bc7778eed00be07a475a402f86ce0e6c35392090d2200bc0f4853700fa017c6d68fc503120bf47e0402fa1ca37cc02f807f08ae24dc06e826f03a6070402c81fd005d029605290a91bc6098c29b86e521660bf4856819911fa42ba052c0a51dde3bb40ba8ef705fa360c7788ef30167))) (q (q (ReplayFast.packedGroup 6 0x21c56b83f700a100c60c7832507721ce47bf864300623ac2045c0d301b23d8c0458eeb1ce6436486484190e6d036611380d3045d0016136800f0b1a23c432e863114f618ac25d800481af089c043841707e22732066c581034e087401a851f0a4a141c2fc840b0b7200fc32e8347085e0542065c227012903261b68035018609d422440af842e02bc0b18233036502be0e286d7051229ea054c2d50152042412b80ae818f41e426c8f6c818707140d38afc813b048404e4017817605a400b4037806e06ea05ccf4f083241ea05bc125034208ac7a440b3832203ea04fcf75077241fa04ec48104d603b204dc1bf038a09ac01f409780020aba044c2f9235100d60d4835c800f00d40034085926a018a020c55b0081017611386e10eb61bec3a1872900ba468a041c393029501f619c831c80f711841af4075800242c2023d10f0abe43aa010c55b1f3d001e0108007008d01c620e87651599018e391872d09b5016e2c8805a80bb1e84130811a807b00f47a887191e9500f648f87f9213100b62ad90a4803b0dfc044401980ea421a003c0191dba008400c800700ea377484d83530059001e00c8021000e007402e803d0b16018c0998dd480bb007400c802100ba3774183802700e20d3c098906c80e33774013828b2126421c8369097066e14a428e84971472428a02ec019000e00f60f49086803b00640038021003a00f402e8063860e009c031838f120a0d3a031c307064247dc34a81b520c9017618381b51ba900f68498ddd20da428434b8f4e804f28ec852401d8106421a00cc01d00320a8200ec019000e007400c8021004e3c041908ee70a763632013c01909f900760f48f00803300f400380210032009c00e405b8726047c24d402785220e6c8b7839522fa0e4c2c584370ca6103c1f7846107c6157c1b085f5004e029200ec03d0032001c01082910b1604cc2c590bf1c0211540c6401980320084003801d07260a6c2af8070803b0e6c35580d10dca0e4c06e89370382074c0a4805d00b6194c00e8e0a80b70e4c1cd86ab126e074c02e86530386091a00cc02100c6006488b84551c0242fc19b88bf0641006614d8021003200f202cc0591c2d006617b801907ba0c3c18a807c80330c3c18a82f70b2a16ac02d801910aa051c079914880b7016418a805a80c7008401e800703d201ec28e80dd126e07040e9806280f707a403d4019873645bc3b78779003101ee0be91c30ede1b942c4830701ba24dc13781c103a60ebc0a4820d0322018c29483a5222e09342ff83d30139018e3b786e502920c1c031812f047e3802031c39b0d561d0402e801d1c0100f629b8021007a001c03180cb030a03448ac855f0bd100f629b803d2255018e0318f0d00c63ab40318021007a02647804063804200f429b807a80a30e4c895403d800e00840fc803d1e461b6477385a71e1900f629b913d0042001c028806321ba001c01081cd007a0fc42eb8f9a80c70bdc7068def039a2b84031803d06de0fc46d184190ec1014689e8e1d00a2037c86b40518b4202141b7836b08c2025c0288e98812f027c7b04085827e3a62041c2bf134e0e0c3ce848b059209bc44c861901e1016e22284191b3d00b6836908707260cdc0ce4007805a001c76e402d805a0084003805b210e37741c986e3035e41b203bd08d0036421202dc00700421b8c02d84c72101016e00382370041014e1fc888e805b0084003802d00b6009c371805280b7008400386e305ee01241ee8053a0da1ddc84b4049a126010e10a90a2805b010c00380211bba00b406f906a805b1dbc06f82c3005a41c2021c021000e3774371804301be419a021c0070086169c83640438042037c837402d8ab617a200cc33903322aac19c853f07ea186c1254007800e3adc00380430042006401685371e46151c2c5840f004e3b9c02483fb072a362c03b8f128093361477f847b1df900b600c800700420b0c0168547004e103c7738f271e2a13a4382402d85863c8c36c87230f7608446c68f271dce099427483370f160c040e08f1b06de211a00cc053000f00840038019030a36cc7dd8fdb00b6162c012818c80330084003845700323f346d98f331f7610647e9847b1fa20bf47ed8025028100667e68fd71b663ccc34b8fba800f010c001802102fa1b3c0038019005a151c0f68033081e1184077804901b209840de80270382368424c8f8a805b14dc13e87230e7a1cb404d401984fa000c29b801903da00cc013846101de0124059401982fa1b3c35c82c31f36456410281930032455a003c0210086001c04185950059001e041827d000e02141ee8097016e037c70540b78b56017c7ce4085816626dc04240b39ebe1ddc7c540838a6e130a02dc5371fad010e010804308ae36cc06f8fba80a73ab4786805f1dcd010e010804300b6020c132876f0dc61bfc396873d0cc2014c8958e010166445c2a3840f0f5242fa059c2851ef5016e021802100b6363406f8ee680b71b8c29b872d00b602cc06f90dd0a8e009c2078951219902ce6f68e1d0eee009c709405b8ede1bfc071820f0a6e05a402d80b301be431a059c2650ede1bfc51f817d0d9e1b8c3a5874f08d60a1426585ab0822036406d84a1022608b4383875301be0ffa02dcded1c16017c6d040438086016c01080839e02363477383370f7a0a6c1ab87e68087) (ReplayFast.packedGroup 6 0x1941bb825880cb063409e8dd8805300142c8800f0052072c0ae81bb019e09840e9817900b500a628f808b00ca157474a80290f7a3842032c08b031a04f402ec51f09b2367202bc039000a164402b8019031a375202bc0570396033c7bd405b86821cac07d4057800a00e42c88085006200e428f814511ea3a141bf87bd1bfd00e683680d3006713647af4031800a0004018803920f500c600281690066001401c8031210e09cc2c880c90002135c7348379126a133439e807a807300140b48033000a0be400788f10196063c1d94031800a05a4018803391820284139836d0212164400780890066055c05781c500ae0592018c0c91dce034c002805b217d00160188005212500c6002803900621484024906c806309cc0078039006200140b480650176055c0e2805d005e015c2c0804880bb0dd4024c3150b4e428201cc00500320a6a018c065000a00c483d851f0a420172018c00f006209cc1b680390b12160410e85ff013100e600280650072014c83d4039801e019401880bb02ae071413982f7000a00d447882890dae06fc0e980390b12160410e875f0c6206442a1846102e216f413d86ee8073012472f907909da41f2018c065000a003c03380310a42147c01c82c9039606ec0e98275042e0064059815e8063003c13980c900da00e4103821d0382021c72f907906f200c2043c0ab0aba0ddc303832b0f92399201cc06d010e41e401c907c810f021c055ce6700524252043c55d0c0e426410c8e6480db41cc84190851cc20dfc00c879280cf019400284d7210e09fc84d4065800a41b202ed097214202e448e4053a12e428419a805280270c840a0853b1b25001600283c31f0d0016002814500260174033806504e5019e0028013010e003c02e81b105ea05a403380bd015601b2033c087001e01740d882f502d202f403380ab8a42160410e875f07020954252893680cf208c03380aa817b147c1ba882301570a4c1fb80cb22a5021e02e82f5028a14ac1aa9229010e01960e580cf05260fdc032891081170ddc1bc8e94810f019c036c29307ee208c70c406785260fdc0328e95104a051a032c55d06f5017602e806507863652032c00f028a0c5c377882321b2089c32589450129017617a88f100ba208c6f5405d85361574865819707423d72009c005001e05a402e8067002601b427380650396057412089e3037609840e981e3043e083410486fb0e02458c0b88da1032e169c7c6406589ce071c17a81450a5614641aa83150736169c3488e411b4624842a28eae8027110c17a8667002615bc1cf88cf00c901b61e18f5e80cf001402e800f028a019c0d8806d025609cc0e58fcb0376017c0e98f771b32022c49c406d801e0174036806680fb065c2aa406d836201f4036829b03ea063a03ec2f50a560d54036c08707361a441e18e371b32151475340679eae42ec6f2822514de458c069831880bb147c02e851906ea05bc27384c5062a169c7d0405d85ea23c409280f480631f242ae832a800b001485884e71edd0016018800500ba072c0678f591f0a0b146cd405d800a00c4033805d005238e40368e8c80cf3d6403690c4800b00c40338005066a3e1c88b822505521f42002c0050062139c7c140678062431a02ec031000a208c89a4031800a003c01885890a42278c1038581043a0db40e0819100ba01f42ff80991ef6190c0338e3b0c0e38f204cc1e70db600be137802e80fb16244f1821d0b02064402e800f017e3d74290855d07723d7a033c7c90729015e12a81b28063001400780570866019c03e8099019a00c43038f9680fb139c007807d00623e7203ecf8f10863dda033c16904720bec033835300fa08944dd838701562b4405e90d90502435c1ab81d4817b15741be832d1ce501f67b18f5b1ec2089c429831a80cf02f4033871500f9019e7b188431ead015e002806700ae033419a80290c0e03047c940cd81323e247c6855d07ee0a7417f830904fd0306112865513763a5a02bc58d1ebe08944dd8831067e06ac35c918f2386083402b406d8aba1362033c005017e033406080d709ce003c05d8ead00da019c26140d79ef6106434440cd817e033406b8169009e003c0a940d7866a035c7bc8655224d035e19a85031ef6089432a89bb1d11033600280bf0183139c7c540bf8fae3d5c06984d8817b3d6c38a90ba8157434486790cb044e1574093407da186430403e8de481170fdc08c4087a236447c2768e8480cf0fdc19a811c80bb08940b986ef0dda1aec8e5918f00af106405f80bd0b8e0f7c51f810b01820fc42308261015618bc076805680631d6c02e872d0a22019a002c51f04e600d40028589040e160410e80cd038a0a240c8867f0062021c45181bf128e18c40e985430cee11840b883f10dde472c8e690ab21ea1fb473b408783160a348864031806a147c0028207038a0a2410e8581032203342c4800f037e074c018808b02e100c686f8ae70dda1e8406b90c6800b147c1b68035018600fc1368005006206fc0e990b101b24432028d1111d02442410c90fa806300d428f836d018600fc002826d019200c40df81d300a2021c06cc22722c2022e3db86ee810f139c7ce405180a2210c86340519dd643240f98f62806300d428f836d018600fc00280c904e6003c0b48155086608e40458031044e0c2c2a481ff082e)) (q (ReplayFast.packedGroup 6 0x6410b804502ca064412d8ae7015a019c1f88201060a0c0c32181f0801b0d04380836d005600d413a8031001a221c0dc4031806a00ac00cc00f06821c041b682750062006410681fa80630db4052402d800206d2015c01302d2003c00082f92419004e009906d00260014014c033003f1d8c86a4013800a004c187829a802f056c10b80368027004c00781b1000a05a400b81cb0126007c28f8038803f09cc00bc005002e0a6c50383170fa6007a00bc0170a420014032829a802f005c18b829b000a003c5038091003f28ac03b4017802e01141b68013001e06c400281690102006401e820d003e139c024401f805a015c14d4017800a0a7c00982f5001e00240d8816902ae071400b82cd042e078c0b281bf04b602b405384b501c20dac4c1831e802f0db404d81d3002e16040c88086802f004c17a800f0012055c0e2836d007e026c15e81b701da11840e98017000a164c362801f00ae428c0398f4e802f004c007836d000a05a42958031002e0b343f0821702ca093c2d4825b015a029c02584b5012e109c36e85e6802f05a4002800f0062005c22a833f231e1bdc0158381041a00a41fb85a300820984104829300a901060b4800f000a00c41b6845500ea00fc04d81d3057a050c00f402b801e00141b6801708aa004c0b480310632458c061803f04d600ac0b2819102e2074c04d402b841a030c18c91630052028c2f786c90322053c33a817080530c840078f9b077203448444017801e0db40b48005002600c429582f50012251c04d815703a607140db86d7007e027444d82bd01ca03b40808461002e019400fc00f01f6007c1dc892d2132065c6ef401f925a3e340cb8da2802f003c00b86c90bce053c21381e70095005e29585d30bf601341cb863a8027004c00281690056005c28f809502d200a200bc273005601141b6800f002600140218019043a005c023871b00820454028401980321b6a00bc36d0056001400b804504ea06fc13882b50086003c009805b049201e41c7845500a6007a02dc4fb0a0201ea022c00f042e09540b240438056004c00282e5008600f6007858104aa003c10e808b0556187c1b5402b802e003c01581cb008a00f428981bb00c2002201ec1cb001e03f4046836d0f460b7a015c013000a05a402d80298a42147c1a58433047200ac042803d0112281c32a841900522b1a01ec319064245bc36391cb007a014e1a084d90afa01b47bf834d1f4500ae015806f00a5016e002806b010a001400b8099001e01ac0098169013e16541038581043a06441c0825d04b6274405683f101420c8407c91cb00b602dc2e3864309fd027e00280170132003c035836d0026029410b81650322096c05683f1013e028604487d9140d027e19080f92396016c01485c7069a04947a4409986da00d4050406b86da003c00b8013000a05a417b80a5042e00d40b285310322096c28d80ad014e164c1f8840b096a02c4903846101c206fc0e9806a812b072c01cc03905c9010e015806f0085024e0e5804503d6024c0dd402b8082139c83c802b20fd01067ba81871eda010471a401b9ba641dc83c907f00fa006a037c4e710863e8c7d08f9700de390a048c2250129022e4d191ad0982124427984d10d3d0216023829a80df0fdc020406b82e20cec377402d805a1edc3cc40658092015e27383150042169c7ca402d80ca3d42009c005001e05a400b8031002600b428f805700d6077c04c81d9011609d2035c00f0a3e0e2c0dd81bf039609c415887890db5015e00b800f02d20014009802d0a26002428f85110a1e00c402b82cd013e01bc0358085033603b407284af015615ec24682350a0210bc04840ab89e2133c20a409f802e004c0b48005005a003c02b851f006206fc042c2cd0a22143c042825304a202b402584f1089a1c4a042c5110a1e1e2415b85fd0095015e00780ff014900b60078031001a05940b3836d005a1b6c12a82750dae06fc0ac82e9242100b61b6800f02ca02140524013802e085c10d82750026056c0dd4013842e005c10d8275041a05a4002800f006202ac009829e803f007c20f8d928027013c0df82610026015c01690a10aee3d3c34b907880af08243db86fe80270c64190834122de472c380820900ae004c1fb809f0e9e3eaa055c2170436029613a809b813606ea050c27501861bf401f409985aa09c40ae86db02d60944229408b83921f0200bc005001e0a6c00b8454811307c419a855f0149021e0b883170ddd0216166825d04b6093c056804b09e211342bd85e680f71034084812880eb0714926816280db368c1188fa080b747dc8e585c700b62aac7d140679ee6369419b80d5064100c610e8581040e14840078587025a00c2032cf530d323d3202dc2791ee9015e7a88ddf1dbe0a9c83e83370c7900e600782d705aa086c0e787c080630e040c1825d022d00663fd82aa800b001416180188053202411288008033001400080310a3e0064014906320e641dc83c83771262374a014c019000a00040078029039605740dd826103a600e4067835900b500e600080cf1ecd00a601880050032147c00080290072157485790ff011624c46fc4039800a147c00083210d8e01d426c80c71ed62a9c6cb40298062001400c851f0002439c8548e7521d20dfc4988df2803300c428f80050b2200e402b80290032) (ReplayFast.packedGroup 5 0x29b002e000400980050006001c00e8000800b000c0038001002e00640cf82d50586001427d85010212003c10b858103dd00160008017000a0da49038475071900160018007002e0bdc8d48003000a000400b80150e42082a002c003000e000400b8019059a1ac40ee801104e624dc2a881e50cc9000e0018005206d000e00280170002003400d800320720024017800a803700148174003802e037c001400d8002001400680168003007c0028105000e000400d80170006037c010802d061e0c542d3877d097a1a1429091128043008c00b4001802e000c00f80df00420c3c00080308043009c00f805f0041008e15c8030800b001400b8023003e009c2738020802f00cc012801703fd0096015818b0052186c7bd40178056062c00b80b50052009422a859105c6034c18a8063223900ce015818b00060cdc069402b802e02d4014802508aa0bd400080150a5e07fc3af912b054a034a014c025005209142ae80030056143c294852f0a5a09cc8a1818b031e3a5419c80330a9219ec130909b00e23e4a019c0030672013c1c9807f02aa023c1a5894080570094014855d005606ec0de81612286034c2378033031500ae01280290aba000c0e58e95005619ec0df84e503a600cc041818a8067115417a8001002a1d7c0ff80d3054a4532015c02500521574001823b036e048c8a1813909ca062c40d86128053005c05a4025802e001c05a401788aa001403480172015000e0018058803700947ed40038036001c001801b003b00640cf81cb02fd000e062801b003a004c00c80030f96004400a82c305aa082c23a80a9042e103422c86da803b0ab40624019848a006200dc0c51b9600140114019850609a42b040178c020014034921680271e74137893706ca1192006c2c3208d002e7d3805f1e89002600581051e8a40dc0d8805f02563e9a002c005001a009c006906d0026003c015800d00020014004851f002e00a400d400982d2004c17c800f003200340008009000a00cc83e907f20f2055c13981c1003a397a019c1690026003c00c800d000a0be400483210066426c84382c51bb900ce29d815704e6377c6f08ddb038200746b940298a22063418c83211bb245bc363861c801b004c0008005001a00c4014801e80631a14887402988aa00843e9853b00b100860108f92801b00ac00680050052003c26c8321002e147c009800100623dac03e8d9680630c84363831922de1444009861d031a017200cc10f0075003600783b91ebe09cc19086c7001e0ee4006802b0026000400c80c71ed6365c2bc8e348033004c00783b906421b1c1a0868f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30311 : (runProg 6 (evenMask 217) (s30311,get4 s30311 0) p30311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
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
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h51 h55 h57 h68 h69 h73 h74 h75 h85 h89 h98 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s30311 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z4065,Z7536,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,⟨(R u96 Z1245 96),Z5255,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2165,Z6134,Z2165,Z2165⟩,⟨Z3093,(R (R (R Z6859 u55 55) u68 68) u119 119),Z3093,Z3093⟩⟩,⟨⟨Z356,Z4399,(R Z7705 u89 89),Z356⟩,⟨(R u32 Z1533 32),Z5474,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2336,Z6378,Z2336,Z2336⟩,⟨Z3321,Z7007,Z3321,Z3321⟩⟩,⟨⟨(R u74 Z704 74),Z4727,(R (R Z7783 u55 55) u119 119),(R u74 Z704 74)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5733,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2481 112),(R Z6564 u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3561,(R (R Z7148 u55 55) u119 119),Z3561,Z3561⟩⟩,⟨⟨Z979,Z5021,Z979,Z979⟩,⟨Z1954,Z5942,Z1954,Z1954⟩,⟨(R (R Z2888 u118 118) u119 119),(R (R Z6738 u68 68) u98 98),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3816,(R Z7376 u75 75),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4153,(R (R Z7563 u55 55) u119 119),(R (R Z164 u2 2) u3 3)⟩,⟨Z1360,Z5281,Z1360,Z1360⟩,⟨Z2211,(R Z6242 u75 75),Z2211,Z2211⟩,⟨Z3138,(R (R (R Z6880 u55 55) u68 68) u119 119),Z3138,Z3138⟩⟩,⟨⟨(R u74 Z503 74),Z4511,(R (R (R Z7727 u55 55) u89 89) u119 119),(R u74 Z503 74)⟩,⟨(R u32 Z1575 32),Z5560,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),Z6418,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3357,Z7036,Z3357,Z3357⟩⟩,⟨⟨Z766,Z4780,Z7806,Z766⟩,⟨Z1808,Z5778,Z1808,Z1808⟩,⟨(R u113 Z2557 113),(R Z6610 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3639,(R Z7166 u118 118),Z3639,Z3639⟩⟩,⟨⟨Z1019,Z5071,Z1019,Z1019⟩,⟨Z2018,(R Z5996 u68 68),Z2018,Z2018⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R (R Z6775 u55 55) u68 68) u75 75) u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3855,(R Z7395 u75 75),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z292,Z4235,(R (R Z7608 u55 55) u119 119),Z292⟩,⟨(R u32 Z1420 32),Z5330,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2253 48),(R Z6284 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3181,(R Z6929 u75 75),Z3181,Z3181⟩⟩,⟨⟨Z565,Z4605,(R Z7745 u98 98),Z565⟩,⟨(R u96 Z1608 96),Z5624,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),(R (R Z6494 u89 89) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3434,Z7089,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4860,(R (R Z7829 u55 55) u119 119),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1841,Z5813,Z1841,Z1841⟩,⟨Z2660,Z6652,Z2660,Z2660⟩,⟨Z3697,(R Z7317 u75 75),Z3697,Z3697⟩⟩,⟨⟨Z1095,Z5144,Z1095,Z1095⟩,⟨(R u48 Z2048 48),Z6030,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2998,(R (R (R Z6802 u55 55) u68 68) u119 119),Z2998,Z2998⟩,⟨Z3875,Z7455,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z332,Z4299,Z7632,Z332⟩,⟨Z1466,Z5389,Z1466,Z1466⟩,⟨Z2295,Z6328,Z2295,Z2295⟩,⟨Z3260,(R Z6984 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z654,Z4671,(R (R (R Z7765 u55 55) u98 98) u119 119),Z654⟩,⟨(R u96 Z1654 96),Z5686,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),(R Z6530 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3491,(R Z7128 u98 98),Z3491,Z3491⟩⟩,⟨⟨(R Z931 u81 81),Z4928,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1894 u5 5),Z5855,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2736,(R (R Z6698 u55 55) u119 119),Z2736,Z2736⟩,⟨Z3761,(R (R Z7359 u75 75) u98 98),Z3761,Z3761⟩⟩,⟨⟨Z1191,Z5197,Z1191,Z1191⟩,⟨Z2110,(R Z6082 u118 118),Z2110,Z2110⟩,⟨Z3043,(R (R Z6838 u68 68) u89 89),Z3043,Z3043⟩,⟨Z3989,Z7495,Z3989,Z3989⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z4085,(R Z7541 u118 118),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5259,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u74 Z2172 74),Z6144,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3104,(R (R Z6864 u68 68) u118 118),Z3104,Z3104⟩⟩,⟨⟨Z378,Z4419,(R Z7709 u89 89),Z378⟩,⟨(R u96 Z1547 96),Z5480,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2340,(R (R Z6386 u55 55) u119 119),Z2340,Z2340⟩,⟨Z3325,Z7013,Z3325,Z3325⟩⟩,⟨⟨Z721,Z4742,(R Z7789 u118 118),Z721⟩,⟨Z1770,Z5743,Z1770,Z1770⟩,⟨(R u112 Z2485 112),Z6572,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3613,Z7152,Z3613,Z3613⟩⟩,⟨⟨(R Z984 u81 81),Z5055,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1974 u118 118),(R Z5956 u68 68),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2924 113),(R Z6742 u68 68),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3827,(R (R Z7383 u75 75) u118 118),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z262,Z4197,(R (R Z7578 u89 89) u98 98),Z262⟩,⟨Z1376,Z5291,Z1376,Z1376⟩,⟨Z2226,(R (R Z6254 u75 75) u98 98),Z2226,Z2226⟩,⟨(R Z3152 u117 117),Z6894,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4536,(R Z7733 u98 98),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1579 32),Z5576,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),Z6428,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3382,(R Z7062 u75 75),Z3382,Z3382⟩⟩,⟨⟨Z774,Z4793,(R Z7810 u118 118),Z774⟩,⟨Z1813,Z5788,Z1813,Z1813⟩,⟨(R u113 Z2605 113),Z6620,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3647,Z7170,Z3647,Z3647⟩⟩,⟨⟨Z1030,Z5087,Z1030,Z1030⟩,⟨(R Z2026 u119 119),(R Z6004 u68 68),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2984,(R (R Z6782 u68 68) u89 89),Z2984,Z2984⟩,⟨Z3859,(R (R Z7434 u89 89) u98 98),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4243,(R Z7618 u118 118),(R Z297 u69 69)⟩,⟨(R u32 Z1431 32),Z5354,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),(R Z6292 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3207,Z6937,Z3207,Z3207⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4615,(R Z7752 u98 98),(R (R Z616 u68 68) u75 75)⟩,⟨(R u32 Z1642 32),Z5668,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),(R Z6504 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3441,Z7099,Z3441,Z3441⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4882,(R (R Z7838 u55 55) u119 119),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R Z1866 u68 68) u98 98),Z5823,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2671,Z6664,Z2671,Z2671⟩,⟨Z3704,(R (R Z7345 u75 75) u89 89),Z3704,Z3704⟩⟩,⟨⟨(R u85 Z1126 85),Z5152,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2064 112),Z6042,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3009,(R (R Z6813 u68 68) u118 118),Z3009,Z3009⟩,⟨Z3880,Z7460,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z336,Z4307,(R (R Z7691 u89 89) u98 98),Z336⟩,⟨(R u85 Z1501 85),Z5401,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2313,Z6338,Z2313,Z2313⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z6988 u55 55) u89 89) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z668 u69 69),Z4687,(R Z7771 u118 118),(R Z668 u69 69)⟩,⟨(R u96 Z1658 96),Z5695,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2466 48),(R Z6538 u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3498,(R Z7134 u98 98),Z3498,Z3498⟩⟩,⟨⟨Z936,Z4943,Z936,Z936⟩,⟨(R (R Z1920 u69 69) u117 117),Z5859,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2749,Z6706,Z2749,Z2749⟩,⟨Z3765,(R Z7363 u75 75),Z3765,Z3765⟩⟩,⟨⟨(R u32 Z1216 32),Z5211,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2131 u73 73),Z6092,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3049,(R (R Z6842 u68 68) u98 98),Z3049,Z3049⟩,⟨Z4009,Z7499,Z4009,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4111,(R (R Z7548 u55 55) u119 119),(R u65 Z126 65)⟩,⟨Z1316,Z5264,Z1316,Z1316⟩,⟨Z2191,(R Z6152 u118 118),Z2191,Z2191⟩,⟨Z3109,(R (R Z6869 u68 68) u118 118),Z3109,Z3109⟩⟩,⟨⟨Z403,Z4483,(R (R Z7713 u89 89) u118 118),Z403⟩,⟨(R u96 Z1557 96),Z5508,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2344,Z6398,Z2344,Z2344⟩,⟨Z3331,(R Z7022 u118 118),Z3331,Z3331⟩⟩,⟨⟨Z737,Z4763,Z7794,Z737⟩,⟨(R (R Z1789 u3 3) u51 51),Z5748,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2508 113),Z6580,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3617,Z7157,Z3617,Z3617⟩⟩,⟨⟨Z989,Z5061,Z989,Z989⟩,⟨Z1978,(R (R Z5968 u68 68) u75 75),Z1978,Z1978⟩,⟨(R u113 Z2936 113),(R (R Z6765 u68 68) u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3831,(R Z7387 u75 75),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4212,(R Z7588 u98 98),(R (R Z270 u2 2) u5 5)⟩,⟨Z1404,Z5303,Z1404,Z1404⟩,⟨(R Z2238 u75 75),(R Z6264 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3157 u117 117),(R Z6918 u75 75),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z518,Z4575,(R (R (R Z7737 u55 55) u98 98) u119 119),Z518⟩,⟨(R u96 Z1599 96),Z5585,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),(R (R Z6436 u55 55) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3394,(R Z7066 u75 75),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4839,Z7815,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,Z5801,Z1818,Z1818⟩,⟨(R Z2626 u119 119),Z6632,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3656,(R Z7301 u75 75),Z3656,Z3656⟩⟩,⟨⟨(R Z1039 u68 68),Z5122,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z2030,(R (R Z6012 u68 68) u118 118),Z2030,Z2030⟩,⟨Z2990,(R (R Z6788 u68 68) u118 118),Z2990,Z2990⟩,⟨Z3864,(R Z7441 u89 89),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z308,Z4255,(R (R (R Z7623 u55 55) u118 118) u119 119),Z308⟩,⟨(R u96 Z1445 96),Z5360,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),(R Z6306 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3223,Z6946,Z3223,Z3223⟩⟩,⟨⟨Z628,Z4625,(R Z7757 u98 98),Z628⟩,⟨(R u96 Z1646 96),Z5674,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),(R Z6512 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3447,Z7105,Z3447,Z3447⟩⟩,⟨⟨Z921,Z4903,(R (R (R Z7845 u55 55) u118 118) u119 119),Z921⟩,⟨(R (R Z1870 u68 68) u98 98),Z5832,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2675,(R (R (R Z6676 u55 55) u118 118) u119 119),Z2675,Z2675⟩,⟨Z3712,(R (R Z7350 u75 75) u89 89),Z3712,Z3712⟩⟩,⟨⟨(R Z1147 u118 118),Z5173,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2071 112),(R Z6058 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3026,(R (R (R Z6829 u68 68) u89 89) u98 98),Z3026,Z3026⟩,⟨Z3886,(R (R Z7475 u55 55) u119 119),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z346,Z4335,(R (R Z7696 u89 89) u98 98),Z346⟩,⟨(R Z1515 u89 89),Z5414,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2327,Z6350,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6998 u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z679,Z4713,Z7775,Z679⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5704,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2473 112),(R Z6548 u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3506,Z7139,Z3506,Z3506⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4970,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1925,Z5865,Z1925,Z1925⟩,⟨(R Z2756 u50 50),(R Z6716 u68 68),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3773,(R Z7367 u75 75),Z3773,Z3773⟩⟩,⟨⟨(R u96 Z1229 96),Z5230,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,(R Z6106 u75 75),Z2136,Z2136⟩,⟨Z3054,(R (R Z6846 u68 68) u98 98),Z3054,Z3054⟩,⟨Z4019,(R (R (R Z7518 u55 55) u89 89) u119 119),Z4019,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4127,(R Z7558 u118 118),Z158⟩,⟨Z1348,Z5271,Z1348,Z1348⟩,⟨Z2204,Z6164,Z2204,Z2204⟩,⟨Z3119,(R (R Z6875 u68 68) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u74 Z498 74),Z4503,(R Z7720 u89 89),(R u74 Z498 74)⟩,⟨(R u96 Z1561 96),Z5537,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),(R Z6410 u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,(R (R Z7031 u55 55) u119 119),Z3339,Z3339⟩⟩,⟨⟨Z741,Z4774,Z7800,Z741⟩,⟨Z1798,Z5764,Z1798,Z1798⟩,⟨(R u113 Z2518 113),Z6590,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3632,Z7161,Z3632,Z3632⟩⟩,⟨⟨Z1005,Z5067,Z1005,Z1005⟩,⟨Z2007,(R (R Z5986 u68 68) u89 89),Z2007,Z2007⟩,⟨Z2959,(R (R Z6771 u68 68) u75 75),Z2959,Z2959⟩,⟨Z3848,(R (R Z7391 u75 75) u118 118),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z288,Z4223,(R (R Z7601 u55 55) u119 119),Z288⟩,⟨(R (R Z1410 u75 75) u89 89),Z5307,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2242,(R Z6272 u75 75),Z2242,Z2242⟩,⟨Z3167,(R Z6925 u75 75),Z3167,Z3167⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4587,(R Z7741 u98 98),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1603 96),Z5617,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z6444,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3427,(R Z7084 u89 89),Z3427,Z3427⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4848,(R (R (R Z7823 u55 55) u118 118) u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1828,Z5809,Z1828,Z1828⟩,⟨Z2647,(R (R Z6639 u55 55) u119 119),Z2647,Z2647⟩,⟨Z3665,(R Z7312 u75 75),Z3665,Z3665⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5137,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u48 Z2041 48),(R Z6019 u68 68),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2994,(R Z6793 u68 68),Z2994,Z2994⟩,⟨Z3871,(R (R Z7448 u98 98) u118 118),Z3871,Z3871⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4277,(R (R Z7628 u55 55) u119 119),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),Z5376,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),Z6318,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3235 u55 55),Z6968,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4647,(R (R Z7761 u98 98) u118 118),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1650 96),Z5682,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3456,(R Z7122 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z925,Z4916,(R (R Z7850 u55 55) u119 119),Z925⟩,⟨Z1879,Z5848,Z1879,Z1879⟩,⟨Z2680,(R Z6686 u118 118),Z2680,Z2680⟩,⟨Z3756,(R (R Z7355 u75 75) u98 98),Z3756,Z3756⟩⟩,⟨⟨(R u85 Z1177 85),Z5186,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2084,Z6070,Z2084,Z2084⟩,⟨Z3035,(R (R Z6833 u68 68) u89 89),Z3035,Z3035⟩,⟨Z3981,(R (R Z7484 u55 55) u119 119),Z3981,Z3981⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4367,(R (R Z7700 u89 89) u118 118),(R Z350 u69 69)⟩,⟨(R u32 Z1523 32),Z5434,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,Z6366,Z2332,Z2332⟩,⟨Z3317,Z7003,Z3317,Z3317⟩⟩,⟨⟨Z695,Z4719,Z7779,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5712,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2477 112),(R (R (R Z6556 u55 55) u98 98) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3553,Z7143,Z3553,Z3553⟩⟩,⟨⟨Z968,Z5007,Z968,Z968⟩,⟨Z1931,Z5871,Z1931,Z1931⟩,⟨(R Z2864 u55 55),(R (R Z6732 u68 68) u75 75),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3799,(R (R Z7372 u75 75) u118 118),Z3799,Z3799⟩⟩,⟨⟨(R u96 Z1238 96),Z5248,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2157,Z6118,Z2157,Z2157⟩,⟨Z3080,(R (R Z6851 u68 68) u118 118),Z3080,Z3080⟩,⟨Z4037,(R (R (R Z7527 u55 55) u98 98) u119 119),Z4037,Z4037⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4067,Z7538,(R u65 Z19 65)⟩,⟨Z1255,Z5256,Z1255,Z1255⟩,⟨(R u74 Z2166 74),Z6138,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3100,(R Z6860 u68 68),Z3100,Z3100⟩⟩,⟨⟨Z366,Z4405,(R Z7706 u89 89),Z366⟩,⟨(R u32 Z1534 32),Z5476,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2337,Z6380,Z2337,Z2337⟩,⟨Z3322,Z7009,Z3322,Z3322⟩⟩,⟨⟨Z707,Z4731,Z7784,Z707⟩,⟨(R (R Z1736 u2 2) u50 50),Z5738,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2482 112),(R Z6566 u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3564,Z7149,Z3564,Z3564⟩⟩,⟨⟨Z980,Z5028,Z980,Z980⟩,⟨Z1959,Z5946,Z1959,Z1959⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z6739 u68 68),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3817,(R Z7377 u75 75),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4172,Z7564,(R (R Z165 u2 2) u3 3)⟩,⟨Z1371,Z5284,Z1371,Z1371⟩,⟨Z2217,(R Z6244 u75 75),Z2217,Z2217⟩,⟨Z3141,(R Z6881 u68 68),Z3141,Z3141⟩⟩,⟨⟨(R u74 Z504 74),Z4512,(R (R (R Z7728 u55 55) u89 89) u119 119),(R u74 Z504 74)⟩,⟨(R u32 Z1576 32),Z5563,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),Z6422,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3359,(R (R Z7057 u75 75) u89 89),Z3359,Z3359⟩⟩,⟨⟨(R Z771 u75 75),Z4787,Z7807,(R Z771 u75 75)⟩,⟨Z1809,Z5784,Z1809,Z1809⟩,⟨(R (R Z2574 u98 98) u118 118),(R Z6612 u118 118),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3641,(R (R Z7167 u55 55) u119 119),Z3641,Z3641⟩⟩,⟨⟨Z1022,Z5072,Z1022,Z1022⟩,⟨Z2021,(R Z5998 u68 68),Z2021,Z2021⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6776 u68 68) u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3856,(R Z7397 u75 75),Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z293,Z4236,Z7609,Z293⟩,⟨(R u32 Z1425 32),Z5336,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2254 48),(R Z6286 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3182,(R Z6930 u75 75),Z3182,Z3182⟩⟩,⟨⟨(R Z588 u10 10),Z4607,(R Z7746 u98 98),(R Z588 u10 10)⟩,⟨(R u32 Z1628 32),Z5649,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),(R (R Z6496 u89 89) u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3436,(R Z7090 u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4875,(R (R (R Z7833 u55 55) u118 118) u119 119),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1850,Z5814,Z1850,Z1850⟩,⟨Z2663,(R Z6654 u118 118),Z2663,Z2663⟩,⟨Z3699,(R Z7324 u75 75),Z3699,Z3699⟩⟩,⟨⟨Z1114,Z5145,Z1114,Z1114⟩,⟨(R u48 Z2050 48),Z6031,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2999,(R Z6803 u68 68),Z2999,Z2999⟩,⟨Z3877,(R (R Z7457 u55 55) u119 119),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z333,Z4301,(R (R Z7688 u89 89) u98 98),Z333⟩,⟨Z1472,Z5391,Z1472,Z1472⟩,⟨Z2307,(R Z6332 u118 118),Z2307,Z2307⟩,⟨(R Z3261 u119 119),(R Z6985 u89 89),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z660,Z4679,(R Z7766 u98 98),Z660⟩,⟨(R u96 Z1655 96),Z5690,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),(R Z6532 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3493,(R Z7129 u98 98),Z3493,Z3493⟩⟩,⟨⟨(R Z932 u81 81),Z4932,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1896 u5 5),Z5856,(R Z1896 u5 5),(R Z1896 u5 5)⟩,⟨Z2737,(R (R Z6700 u55 55) u119 119),Z2737,Z2737⟩,⟨Z3762,(R (R Z7360 u75 75) u98 98),Z3762,Z3762⟩⟩,⟨⟨(R Z1199 u119 119),Z5198,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2115,(R Z6084 u118 118),Z2115,Z2115⟩,⟨Z3046,(R (R Z6839 u68 68) u98 98),Z3046,Z3046⟩,⟨Z3993,(R Z7496 u118 118),Z3993,Z3993⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4087,(R (R Z7542 u55 55) u119 119),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5261,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u74 Z2178 74),Z6146,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3105,(R (R (R Z6865 u55 55) u68 68) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z379,Z4423,(R Z7710 u89 89),Z379⟩,⟨(R u96 Z1548 96),Z5499,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2341,(R (R Z6388 u55 55) u119 119),Z2341,Z2341⟩,⟨Z3326,Z7014,Z3326,Z3326⟩⟩,⟨⟨Z724,Z4750,(R (R Z7791 u55 55) u119 119),Z724⟩,⟨(R Z1786 u51 51),Z5744,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2487 112),Z6574,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3614,(R Z7153 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R Z985 u81 81),Z5056,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z5958 u68 68),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2927 113),(R (R Z6743 u68 68) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3828,(R (R (R Z7384 u55 55) u75 75) u119 119),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z263,Z4199,(R Z7580 u89 89),Z263⟩,⟨Z1380,Z5293,Z1380,Z1380⟩,⟨Z2229,(R (R Z6256 u75 75) u98 98),Z2229,Z2229⟩,⟨(R Z3153 u117 117),Z6895,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4543,(R Z7734 u98 98),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1580 32),Z5581,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),(R Z6430 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3384,(R (R Z7063 u75 75) u118 118),Z3384,Z3384⟩⟩,⟨⟨(R Z775 u75 75),Z4804,(R (R Z7812 u55 55) u119 119),(R Z775 u75 75)⟩,⟨Z1814,Z5796,Z1814,Z1814⟩,⟨(R u113 Z2615 113),Z6622,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3649,Z7172,Z3649,Z3649⟩⟩,⟨⟨(R Z1036 u68 68),Z5093,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z2027 u119 119),(R Z6006 u68 68),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2985,(R (R Z6783 u68 68) u98 98),Z2985,Z2985⟩,⟨Z3860,(R Z7435 u89 89),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4245,(R (R Z7619 u55 55) u119 119),(R Z298 u69 69)⟩,⟨(R u32 Z1432 32),Z5355,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),Z6296,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3208 u118 118),Z6939,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z618,Z4617,(R (R Z7754 u98 98) u118 118),Z618⟩,⟨(R u96 Z1643 96),Z5669,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),(R Z6506 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3443,Z7100,Z3443,Z3443⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4898,(R (R Z7839 u55 55) u119 119),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R Z1867 u68 68) u98 98),Z5825,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2672,Z6668,Z2672,Z2672⟩,⟨Z3706,(R (R Z7347 u75 75) u89 89),Z3706,Z3706⟩⟩,⟨⟨(R u85 Z1127 85),Z5156,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2065 112),Z6044,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3018,(R (R (R Z6814 u55 55) u68 68) u119 119),Z3018,Z3018⟩,⟨Z3881,(R (R Z7464 u55 55) u119 119),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z343,Z4311,(R (R (R Z7692 u89 89) u98 98) u118 118),Z343⟩,⟨(R u85 Z1506 85),Z5404,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2314,Z6340,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6992 u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4691,(R (R Z7772 u55 55) u119 119),(R (R Z669 u69 69) u73 73)⟩,⟨Z1659,Z5696,Z1659,Z1659⟩,⟨(R u48 Z2467 48),(R Z6542 u98 98),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3500,(R Z7135 u98 98),Z3500,Z3500⟩⟩,⟨⟨Z941,Z4946,Z941,Z941⟩,⟨(R (R Z1922 u69 69) u117 117),Z5860,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2750,Z6708,Z2750,Z2750⟩,⟨Z3767,(R Z7364 u75 75),Z3767,Z3767⟩⟩,⟨⟨(R u32 Z1218 32),Z5213,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2133 u73 73),Z6094,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3050,(R (R (R Z6843 u68 68) u98 98) u118 118),Z3050,Z3050⟩,⟨Z4011,Z7500,Z4011,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4119,(R Z7552 u118 118),(R u65 Z127 65)⟩,⟨Z1329,Z5265,Z1329,Z1329⟩,⟨Z2193,(R (R Z6156 u55 55) u119 119),Z2193,Z2193⟩,⟨Z3113,(R (R (R Z6870 u55 55) u68 68) u119 119),Z3113,Z3113⟩⟩,⟨⟨(R Z404 u68 68),Z4487,(R (R (R Z7714 u55 55) u89 89) u119 119),(R Z404 u68 68)⟩,⟨(R u96 Z1558 96),Z5524,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2345,Z6400,Z2345,Z2345⟩,⟨Z3333,(R (R Z7023 u55 55) u119 119),Z3333,Z3333⟩⟩,⟨⟨Z738,Z4768,Z7795,Z738⟩,⟨(R (R Z1791 u3 3) u51 51),Z5757,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2509 113),(R Z6582 u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3618,(R Z7158 u118 118),Z3618,Z3618⟩⟩,⟨⟨Z992,Z5062,Z992,Z992⟩,⟨Z1990,(R Z5970 u68 68),Z1990,Z1990⟩,⟨(R Z2942 u89 89),(R (R (R Z6768 u68 68) u75 75) u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3832,(R (R (R (R Z7388 u55 55) u75 75) u118 118) u119 119),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4215,(R Z7589 u98 98),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5304,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R Z2239 u75 75),(R Z6266 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3158,(R (R Z6921 u75 75) u89 89),Z3158,Z3158⟩⟩,⟨⟨Z519,Z4579,(R Z7738 u98 98),Z519⟩,⟨(R u96 Z1600 96),Z5586,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),Z6438,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3395,(R Z7067 u75 75),Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4843,Z7817,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1819,Z5803,Z1819,Z1819⟩,⟨Z2628,(R Z6634 u118 118),Z2628,Z2628⟩,⟨Z3658,(R (R (R Z7303 u55 55) u75 75) u119 119),Z3658,Z3658⟩⟩,⟨⟨(R Z1040 u68 68),Z5127,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u48 Z2032 48),(R (R (R Z6014 u55 55) u68 68) u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2991,(R (R (R Z6789 u55 55) u68 68) u119 119),Z2991,Z2991⟩,⟨Z3866,(R Z7442 u89 89),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z309,Z4257,(R Z7624 u118 118),Z309⟩,⟨(R u96 Z1446 96),Z5362,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),(R Z6308 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3224,(R Z6954 u118 118),Z3224,Z3224⟩⟩,⟨⟨Z634,Z4627,(R Z7758 u98 98),Z634⟩,⟨(R u96 Z1647 96),Z5677,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),(R (R Z6514 u89 89) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3452,(R (R Z7118 u89 89) u98 98),Z3452,Z3452⟩⟩,⟨⟨Z922,Z4904,(R Z7846 u118 118),Z922⟩,⟨Z1871,Z5834,Z1871,Z1871⟩,⟨Z2676,(R Z6680 u118 118),Z2676,Z2676⟩,⟨Z3713,(R (R Z7352 u75 75) u89 89),Z3713,Z3713⟩⟩,⟨⟨Z1148,Z5183,Z1148,Z1148⟩,⟨(R u112 Z2073 112),(R Z6060 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3028,(R (R Z6830 u68 68) u89 89),Z3028,Z3028⟩,⟨Z3973,(R (R (R Z7479 u55 55) u118 118) u119 119),Z3973,Z3973⟩⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4339,(R Z7697 u89 89),(R Z347 u69 69)⟩,⟨(R u32 Z1520 32),Z5415,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2328,(R Z6358 u89 89),Z2328,Z2328⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6999 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z680,Z4715,Z7776,Z680⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5705,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2474 112),(R (R Z6550 u98 98) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3510,(R Z7140 u118 118),Z3510,Z3510⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4992,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1927,Z5866,Z1927,Z1927⟩,⟨(R Z2757 u50 50),(R (R Z6720 u68 68) u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3774,(R Z7368 u75 75),Z3774,Z3774⟩⟩,⟨⟨(R u96 Z1232 96),Z5236,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2138,(R Z6108 u75 75),Z2138,Z2138⟩,⟨Z3075,(R Z6848 u68 68),Z3075,Z3075⟩,⟨Z4025,(R Z7522 u98 98),Z4025,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4129,(R Z7559 u118 118),Z159⟩,⟨(R u74 Z1350 74),Z5272,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2205,Z6166,Z2205,Z2205⟩,⟨Z3120,(R (R Z6876 u68 68) u118 118),Z3120,Z3120⟩⟩,⟨⟨(R u74 Z500 74),Z4505,(R (R (R (R Z7723 u55 55) u89 89) u118 118) u119 119),(R u74 Z500 74)⟩,⟨Z1572,Z5547,Z1572,Z1572⟩,⟨(R u48 Z2352 48),(R Z6412 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3341,(R (R Z7033 u55 55) u119 119),Z3341,Z3341⟩⟩,⟨⟨Z742,Z4775,(R Z7803 u118 118),Z742⟩,⟨Z1799,Z5765,Z1799,Z1799⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6594,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3633,(R (R (R Z7163 u55 55) u118 118) u119 119),Z3633,Z3633⟩⟩,⟨⟨Z1010,Z5068,Z1010,Z1010⟩,⟨Z2010,(R (R Z5990 u68 68) u98 98),Z2010,Z2010⟩,⟨Z2962,(R (R Z6772 u68 68) u75 75),Z2962,Z2962⟩,⟨Z3849,(R (R (R Z7392 u55 55) u75 75) u119 119),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z289,Z4227,Z7602,Z289⟩,⟨(R Z1411 u75 75),Z5308,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2243 48),(R (R Z6276 u75 75) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3175,(R Z6926 u75 75),Z3175,Z3175⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4595,(R Z7742 u98 98),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1605 96),Z5621,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2390 112),Z6445,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3428,(R Z7085 u98 98),Z3428,Z3428⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4853,(R Z7824 u118 118),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1832,Z5810,Z1832,Z1832⟩,⟨Z2648,(R (R Z6640 u55 55) u119 119),Z2648,Z2648⟩,⟨Z3668,(R Z7314 u75 75),Z3668,Z3668⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5141,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2044 48),(R Z6020 u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2995,(R (R Z6795 u68 68) u89 89),Z2995,Z2995⟩,⟨Z3872,(R (R (R Z7449 u55 55) u98 98) u119 119),Z3872,Z3872⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4283,(R (R Z7629 u55 55) u119 119),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1456 96),Z5381,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2285 112),Z6320,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3236 u55 55),Z6969,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4651,(R (R Z7762 u98 98) u118 118),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1651 96),Z5683,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),(R Z6524 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3460,(R (R Z7123 u89 89) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z927,Z4921,(R (R Z7851 u55 55) u119 119),Z927⟩,⟨Z1885,Z5849,Z1885,Z1885⟩,⟨(R u49 Z2686 49),(R Z6688 u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3758,(R (R Z7356 u75 75) u98 98),Z3758,Z3758⟩⟩,⟨⟨(R u85 Z1185 85),Z5188,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6074,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3037,(R (R (R Z6834 u68 68) u89 89) u118 118),Z3037,Z3037⟩,⟨Z3983,(R (R Z7485 u55 55) u119 119),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4375,(R (R (R Z7701 u55 55) u89 89) u119 119),(R Z352 u69 69)⟩,⟨(R u32 Z1530 32),Z5453,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,Z6370,Z2333,Z2333⟩,⟨Z3318,(R Z7004 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R Z697 u10 10),Z4720,Z7780,(R Z697 u10 10)⟩,⟨Z1723,Z5724,Z1723,Z1723⟩,⟨(R u112 Z2478 112),(R Z6558 u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3555,Z7145,Z3555,Z3555⟩⟩,⟨⟨Z969,Z5012,Z969,Z969⟩,⟨Z1932,Z5872,Z1932,Z1932⟩,⟨(R Z2865 u55 55),(R Z6733 u68 68),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3800,(R (R (R Z7373 u55 55) u75 75) u119 119),Z3800,Z3800⟩⟩,⟨⟨(R u96 Z1241 96),Z5252,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2158 u10 10),(R Z6126 u89 89),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3086,(R (R (R Z6852 u55 55) u68 68) u119 119),Z3086,Z3086⟩,⟨Z4041,(R Z7529 u98 98),Z4041,Z4041⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4079,Z7539,(R u65 Z23 65)⟩,⟨(R Z1275 u9 9),Z5257,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2168,Z6140,Z2168,Z2168⟩,⟨Z3101,(R Z6861 u68 68),Z3101,Z3101⟩⟩,⟨⟨Z372,Z4411,(R (R Z7707 u89 89) u118 118),Z372⟩,⟨(R u32 Z1535 32),Z5478,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2338,(R Z6382 u118 118),Z2338,Z2338⟩,⟨Z3323,Z7010,Z3323,Z3323⟩⟩,⟨⟨(R u74 Z715 74),Z4732,(R (R (R Z7787 u55 55) u118 118) u119 119),(R u74 Z715 74)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5741,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2483 112),(R Z6568 u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3566,Z7150,Z3566,Z3566⟩⟩,⟨⟨Z981,Z5046,Z981,Z981⟩,⟨(R (R Z1971 u98 98) u118 118),Z5950,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R Z2892 u118 118),(R Z6740 u68 68),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3823,(R (R Z7378 u75 75) u118 118),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z247,Z4189,Z7565,Z247⟩,⟨Z1374,Z5286,Z1374,Z1374⟩,⟨Z2218,(R (R Z6250 u75 75) u89 89),Z2218,Z2218⟩,⟨Z3147,(R Z6882 u68 68),Z3147,Z3147⟩⟩,⟨⟨(R u74 Z505 74),Z4531,(R (R (R Z7729 u55 55) u89 89) u119 119),(R u74 Z505 74)⟩,⟨(R u32 Z1577 32),Z5565,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),Z6424,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3372,(R (R Z7058 u75 75) u98 98),Z3372,Z3372⟩⟩,⟨⟨(R Z772 u75 75),Z4789,(R (R (R Z7808 u55 55) u118 118) u119 119),(R Z772 u75 75)⟩,⟨Z1811,Z5785,Z1811,Z1811⟩,⟨(R u113 Z2603 113),(R (R Z6616 u55 55) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3642,(R (R Z7168 u55 55) u119 119),Z3642,Z3642⟩⟩,⟨⟨Z1024,Z5077,Z1024,Z1024⟩,⟨(R Z2024 u119 119),(R Z6000 u68 68),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2978,(R (R Z6777 u68 68) u75 75),Z2978,Z2978⟩,⟨Z3857,(R (R Z7407 u55 55) u119 119),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4237,Z7610,(R Z294 u69 69)⟩,⟨(R u32 Z1426 32),Z5337,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2255 48),(R Z6288 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3184,Z6932,Z3184,Z3184⟩⟩,⟨⟨Z590,Z4609,(R (R Z7749 u98 98) u118 118),Z590⟩,⟨(R u32 Z1629 32),Z5658,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),(R Z6498 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,(R (R Z7091 u55 55) u119 119),Z3437,Z3437⟩⟩,⟨⟨Z883,Z4877,(R Z7834 u118 118),Z883⟩,⟨Z1852,Z5815,Z1852,Z1852⟩,⟨Z2664,(R Z6656 u118 118),Z2664,Z2664⟩,⟨Z3701,(R (R (R Z7328 u55 55) u75 75) u119 119),Z3701,Z3701⟩⟩,⟨⟨(R u85 Z1122 85),Z5146,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2058 112),Z6032,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3005,(R (R Z6807 u68 68) u89 89),Z3005,Z3005⟩,⟨Z3878,Z7458,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z334,Z4303,(R (R Z7689 u89 89) u98 98),Z334⟩,⟨Z1485,Z5393,Z1485,Z1485⟩,⟨Z2308,(R (R Z6334 u55 55) u119 119),Z2308,Z2308⟩,⟨(R Z3262 u119 119),(R Z6986 u89 89),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4683,Z7769,(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1656 96),Z5692,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),(R Z6534 u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3495,(R Z7131 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R Z933 u81 81),Z4940,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1897 u5 5),Z5857,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2738,Z6702,Z2738,Z2738⟩,⟨Z3763,(R (R Z7361 u75 75) u98 98),Z3763,Z3763⟩⟩,⟨⟨(R u32 Z1210 32),Z5202,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2121,(R (R Z6086 u55 55) u119 119),Z2121,Z2121⟩,⟨Z3047,(R (R Z6840 u68 68) u98 98),Z3047,Z3047⟩,⟨Z3995,(R (R Z7497 u55 55) u119 119),Z3995,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4095,Z7543,(R u65 Z67 65)⟩,⟨Z1307,Z5262,Z1307,Z1307⟩,⟨(R Z2183 u98 98),Z6148,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3107,(R Z6866 u68 68),Z3107,Z3107⟩⟩,⟨⟨Z382,Z4459,(R Z7711 u89 89),Z382⟩,⟨(R u96 Z1549 96),Z5501,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2342,Z6390,Z2342,Z2342⟩,⟨Z3327,(R Z7017 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z735,Z4751,(R (R Z7792 u55 55) u119 119),Z735⟩,⟨(R Z1787 u3 3),Z5745,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6576,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3615,(R (R Z7154 u55 55) u119 119),Z3615,Z3615⟩⟩,⟨⟨(R Z986 u81 81),Z5058,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z5960 u68 68),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u113 Z2930 113),(R (R (R Z6744 u55 55) u68 68) u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3829,(R Z7385 u75 75),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z267,Z4205,(R (R Z7583 u89 89) u118 118),Z267⟩,⟨Z1385,Z5298,Z1385,Z1385⟩,⟨Z2236,(R Z6258 u75 75),Z2236,Z2236⟩,⟨(R Z3155 u117 117),(R (R Z6897 u55 55) u119 119),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4551,(R Z7735 u98 98),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1581 32),Z5583,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),(R Z6432 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3385,(R (R (R Z7064 u55 55) u75 75) u119 119),Z3385,Z3385⟩⟩,⟨⟨Z777,Z4820,(R (R Z7813 u55 55) u119 119),Z777⟩,⟨Z1815,Z5798,Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z6624,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3651,(R (R Z7297 u75 75) u98 98),Z3651,Z3651⟩⟩,⟨⟨Z1037,Z5097,Z1037,Z1037⟩,⟨(R Z2028 u119 119),(R Z6008 u68 68),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2988,(R Z6784 u68 68),Z2988,Z2988⟩,⟨Z3861,(R Z7438 u89 89),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z299,Z4247,Z7620,Z299⟩,⟨(R u96 Z1440 96),Z5357,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),Z6298,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3210 u118 118),Z6940,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z621,Z4619,(R (R (R Z7755 u55 55) u98 98) u119 119),Z621⟩,⟨(R u96 Z1644 96),Z5671,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),(R Z6508 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3445,(R (R Z7103 u55 55) u119 119),Z3445,Z3445⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4900,(R (R (R Z7843 u55 55) u118 118) u119 119),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1868 u68 68) u98 98),Z5826,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2673,Z6670,Z2673,Z2673⟩,⟨Z3708,(R (R (R Z7348 u75 75) u89 89) u118 118),Z3708,Z3708⟩⟩,⟨⟨(R u85 Z1129 85),Z5161,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2067 112),Z6048,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6815 u68 68),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3882,(R (R Z7470 u55 55) u119 119),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z344,Z4331,(R (R (R (R Z7693 u55 55) u89 89) u98 98) u119 119),Z344⟩,⟨(R u85 Z1507 85),Z5405,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2315,Z6344,Z2315,Z2315⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6995 u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4707,Z7773,(R (R Z670 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5697,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2471 48),(R Z6544 u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3503,Z7137,Z3503,Z3503⟩⟩,⟨⟨(R Z957 u3 3),Z4951,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5862,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2754,Z6710,Z2754,Z2754⟩,⟨Z3769,(R (R Z7365 u75 75) u118 118),Z3769,Z3769⟩⟩,⟨⟨(R u32 Z1219 32),Z5217,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2134 u73 73),Z6098,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3051,(R (R (R (R Z6844 u55 55) u68 68) u98 98) u119 119),Z3051,Z3051⟩,⟨Z4013,(R Z7516 u89 89),Z4013,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4121,(R (R Z7553 u55 55) u119 119),(R u65 Z130 65)⟩,⟨(R Z1333 u10 10),Z5266,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2202,Z6158,Z2202,Z2202⟩,⟨Z3114,(R Z6873 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R Z405 u68 68),Z4491,(R (R Z7718 u89 89) u118 118),(R Z405 u68 68)⟩,⟨(R u96 Z1559 96),Z5526,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),(R Z6406 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,(R (R (R Z7027 u55 55) u118 118) u119 119),Z3335,Z3335⟩⟩,⟨⟨Z739,Z4769,Z7797,Z739⟩,⟨Z1796,Z5759,Z1796,Z1796⟩,⟨(R u113 Z2512 113),(R Z6584 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3619,(R (R Z7159 u55 55) u119 119),Z3619,Z3619⟩⟩,⟨⟨Z993,Z5064,Z993,Z993⟩,⟨(R Z1998 u55 55),(R Z5974 u68 68),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2946,(R (R (R Z6769 u68 68) u75 75) u98 98),Z2946,Z2946⟩,⟨Z3842,(R (R Z7389 u75 75) u118 118),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z285,Z4219,(R Z7591 u98 98),Z285⟩,⟨(R Z1408 u89 89),Z5305,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2240 u75 75),(R Z6268 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3163,(R Z6923 u75 75),Z3163,Z3163⟩⟩,⟨⟨Z522,Z4581,(R Z7739 u98 98),Z522⟩,⟨(R u96 Z1601 96),Z5597,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),Z6440,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3397,Z7073,Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4844,(R Z7818 u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1821,Z5806,Z1821,Z1821⟩,⟨Z2645,(R Z6636 u118 118),Z2645,Z2645⟩,⟨Z3661,(R (R Z7309 u75 75) u89 89),Z3661,Z3661⟩⟩,⟨⟨(R Z1041 u68 68),Z5132,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u48 Z2038 48),(R (R (R Z6016 u55 55) u68 68) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2992,(R Z6790 u68 68),Z2992,Z2992⟩,⟨Z3868,(R Z7444 u98 98),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z310,Z4267,(R Z7625 u118 118),Z310⟩,⟨(R u96 Z1450 96),Z5368,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),(R Z6310 u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3233 u55 55),(R (R Z6955 u55 55) u119 119),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4641,(R (R (R (R Z7759 u55 55) u98 98) u118 118) u119 119),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1648 96),Z5679,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),(R (R Z6516 u89 89) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3454,(R Z7120 u89 89),Z3454,Z3454⟩⟩,⟨⟨Z923,Z4910,(R Z7848 u118 118),Z923⟩,⟨Z1873,Z5836,Z1873,Z1873⟩,⟨Z2678,(R Z6682 u118 118),Z2678,Z2678⟩,⟨Z3715,(R (R Z7353 u75 75) u98 98),Z3715,Z3715⟩⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5184,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u112 Z2074 112),(R Z6062 u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3031,(R (R Z6831 u68 68) u89 89),Z3031,Z3031⟩,⟨Z3975,(R Z7480 u118 118),Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R Z348 u69 69),Z4355,(R Z7698 u89 89),(R Z348 u69 69)⟩,⟨(R u32 Z1521 32),Z5416,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2329,(R Z6360 u89 89),Z2329,Z2329⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7001,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z692 u10 10),Z4716,(R Z7777 u118 118),(R Z692 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5706,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2475 112),(R (R Z6552 u98 98) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3512,(R (R Z7141 u55 55) u119 119),Z3512,Z3512⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4996,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1929,Z5869,Z1929,Z1929⟩,⟨(R Z2759 u50 50),(R Z6722 u68 68),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3793,(R Z7369 u75 75),Z3793,Z3793⟩⟩,⟨⟨(R u96 Z1235 96),Z5242,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2141,Z6110,Z2141,Z2141⟩,⟨Z3077,(R Z6849 u68 68),Z3077,Z3077⟩,⟨Z4033,(R Z7525 u98 98),Z4033,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4133,(R (R Z7561 u55 55) u119 119),Z160⟩,⟨(R u74 Z1353 74),Z5278,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2209,(R Z6236 u75 75),Z2209,Z2209⟩,⟨Z3121,(R (R (R Z6878 u55 55) u68 68) u119 119),Z3121,Z3121⟩⟩,⟨⟨(R u74 Z501 74),Z4507,(R (R Z7724 u89 89) u118 118),(R u74 Z501 74)⟩,⟨(R u32 Z1573 32),Z5548,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),Z6414,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3351,Z7034,Z3351,Z3351⟩⟩,⟨⟨Z743,Z4778,(R (R Z7804 u55 55) u119 119),Z743⟩,⟨Z1800,Z5775,Z1800,Z1800⟩,⟨(R u113 Z2550 113),Z6596,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3635,(R Z7164 u118 118),Z3635,Z3635⟩⟩,⟨⟨Z1015,Z5069,Z1015,Z1015⟩,⟨Z2014,(R (R Z5992 u68 68) u98 98),Z2014,Z2014⟩,⟨Z2965,(R (R Z6773 u68 68) u75 75),Z2965,Z2965⟩,⟨Z3852,(R (R (R Z7393 u55 55) u75 75) u119 119),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z290,Z4229,Z7606,Z290⟩,⟨(R (R Z1412 u75 75) u89 89),Z5309,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u48 Z2248 48),(R (R (R Z6278 u55 55) u75 75) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3177,(R (R Z6927 u75 75) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4599,(R (R Z7743 u98 98) u118 118),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1606 96),Z5622,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),Z6446,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3430,Z7087,Z3430,Z3430⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4854,(R (R Z7827 u55 55) u119 119),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1834,Z5811,Z1834,Z1834⟩,⟨(R (R Z2651 u50 50) u51 51),Z6644,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3670,(R (R Z7315 u75 75) u118 118),Z3670,Z3670⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5142,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2045 48),(R Z6024 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2996,(R (R Z6796 u68 68) u98 98),Z2996,Z2996⟩,⟨Z3873,Z7453,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4287,Z7630,(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1457 96),Z5387,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),Z6322,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3250,Z6970,Z3250,Z3250⟩⟩,⟨⟨Z647,Z4663,(R (R (R Z7763 u55 55) u98 98) u119 119),Z647⟩,⟨(R u96 Z1652 96),Z5684,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),(R Z6526 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3488,(R (R (R Z7124 u55 55) u89 89) u119 119),Z3488,Z3488⟩⟩,⟨⟨Z928,Z4926,Z928,Z928⟩,⟨Z1892,Z5850,Z1892,Z1892⟩,⟨(R u49 Z2687 49),(R (R Z6692 u55 55) u119 119),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3759,(R (R (R Z7357 u75 75) u98 98) u118 118),Z3759,Z3759⟩⟩,⟨⟨(R u85 Z1186 85),Z5189,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6076,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3041,(R (R (R (R Z6835 u55 55) u68 68) u89 89) u119 119),Z3041,Z3041⟩,⟨Z3985,(R Z7491 u98 98),Z3985,Z3985⟩⟩⟩,⟨⟨⟨Z353,Z4389,(R Z7702 u89 89),Z353⟩,⟨(R u32 Z1531 32),Z5459,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2334,Z6374,Z2334,Z2334⟩,⟨Z3319,(R (R Z7005 u55 55) u119 119),Z3319,Z3319⟩⟩,⟨⟨(R u74 Z702 74),Z4721,Z7781,(R u74 Z702 74)⟩,⟨(R Z1733 u50 50),Z5726,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2479 112),(R Z6560 u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3559,Z7146,Z3559,Z3559⟩⟩,⟨⟨Z970,Z5015,Z970,Z970⟩,⟨Z1934,Z5930,Z1934,Z1934⟩,⟨Z2866,(R Z6734 u68 68),Z2866,Z2866⟩,⟨Z3810,(R Z7374 u75 75),Z3810,Z3810⟩⟩,⟨⟨(R u96 Z1242 96),Z5253,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2159 u10 10),(R Z6128 u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3088,(R Z6856 u68 68),Z3088,Z3088⟩,⟨Z4047,Z7533,Z4047,Z4047⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4083,Z7540,(R u65 Z27 65)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5258,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u74 Z2169 74),Z6142,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3103,(R Z6862 u68 68),Z3103,Z3103⟩⟩,⟨⟨Z377,Z4413,(R (R (R Z7708 u55 55) u89 89) u119 119),Z377⟩,⟨(R u96 Z1546 96),Z5479,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2339,(R Z6384 u118 118),Z2339,Z2339⟩,⟨Z3324,(R (R Z7012 u55 55) u119 119),Z3324,Z3324⟩⟩,⟨⟨(R u74 Z716 74),Z4735,(R Z7788 u118 118),(R u74 Z716 74)⟩,⟨Z1765,Z5742,Z1765,Z1765⟩,⟨(R u112 Z2484 112),Z6570,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3578,Z7151,Z3578,Z3578⟩⟩,⟨⟨(R Z983 u81 81),Z5053,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z5954 u68 68),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u113 Z2921 113),(R Z6741 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3826,(R (R (R Z7379 u55 55) u75 75) u119 119),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z261,Z4191,Z7566,Z261⟩,⟨Z1375,Z5289,Z1375,Z1375⟩,⟨Z2223,(R (R Z6252 u75 75) u89 89),Z2223,Z2223⟩,⟨Z3150,(R Z6883 u68 68),Z3150,Z3150⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4535,(R Z7730 u89 89),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1578 32),Z5574,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),Z6426,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3375,(R Z7060 u75 75),Z3375,Z3375⟩⟩,⟨⟨(R Z773 u75 75),Z4790,(R Z7809 u118 118),(R Z773 u75 75)⟩,⟨Z1812,Z5787,Z1812,Z1812⟩,⟨(R u113 Z2604 113),Z6618,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3644,(R (R Z7169 u55 55) u119 119),Z3644,Z3644⟩⟩,⟨⟨Z1028,Z5083,Z1028,Z1028⟩,⟨Z2025,(R Z6002 u68 68),Z2025,Z2025⟩,⟨Z2982,(R Z6779 u68 68),Z2982,Z2982⟩,⟨Z3858,(R (R Z7419 u55 55) u119 119),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4241,(R (R Z7614 u55 55) u119 119),(R Z295 u69 69)⟩,⟨(R u32 Z1430 32),Z5353,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),(R Z6290 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3191,(R Z6936 u98 98),Z3191,Z3191⟩⟩,⟨⟨(R Z591 u10 10),Z4611,(R (R (R Z7750 u55 55) u98 98) u119 119),(R Z591 u10 10)⟩,⟨(R u32 Z1633 32),Z5666,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2408 48),(R Z6502 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3439,Z7092,Z3439,Z3439⟩⟩,⟨⟨Z894,Z4880,(R (R Z7837 u55 55) u119 119),Z894⟩,⟨(R Z1865 u98 98),Z5816,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2670,(R (R Z6660 u55 55) u119 119),Z2670,Z2670⟩,⟨Z3703,(R (R (R Z7343 u75 75) u89 89) u98 98),Z3703,Z3703⟩⟩,⟨⟨(R u85 Z1124 85),Z5147,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2061 112),(R Z6038 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3006,(R (R Z6808 u68 68) u98 98),Z3006,Z3006⟩,⟨Z3879,Z7459,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z335,Z4305,(R (R Z7690 u89 89) u98 98),Z335⟩,⟨(R u85 Z1500 85),Z5394,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2312,(R (R Z6336 u55 55) u119 119),Z2312,Z2312⟩,⟨Z3264,(R (R Z6987 u89 89) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4685,Z7770,(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1657 96),Z5694,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),(R Z6536 u98 98),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3496,(R (R (R Z7133 u55 55) u98 98) u119 119),Z3496,Z3496⟩⟩,⟨⟨(R Z934 u81 81),Z4942,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1899,Z5858,Z1899,Z1899⟩,⟨Z2748,Z6704,Z2748,Z2748⟩,⟨Z3764,(R Z7362 u75 75),Z3764,Z3764⟩⟩,⟨⟨(R u32 Z1215 32),Z5203,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2130,(R (R Z6088 u55 55) u119 119),Z2130,Z2130⟩,⟨Z3048,(R (R Z6841 u68 68) u98 98),Z3048,Z3048⟩,⟨Z4001,Z7498,Z4001,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4109,Z7544,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1309,Z5263,Z1309,Z1309⟩,⟨Z2189,(R Z6150 u118 118),Z2189,Z2189⟩,⟨Z3108,(R Z6867 u68 68),Z3108,Z3108⟩⟩,⟨⟨(R Z400 u68 68),Z4481,(R Z7712 u89 89),(R Z400 u68 68)⟩,⟨(R u96 Z1556 96),Z5505,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2343,Z6392,Z2343,Z2343⟩,⟨Z3328,(R (R Z7018 u55 55) u119 119),Z3328,Z3328⟩⟩,⟨⟨Z736,Z4757,(R (R Z7793 u55 55) u119 119),Z736⟩,⟨(R (R Z1788 u3 3) u51 51),Z5746,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2506 113),Z6578,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3616,Z7155,Z3616,Z3616⟩⟩,⟨⟨(R Z988 u81 81),Z5060,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1977,(R (R Z5966 u68 68) u75 75),Z1977,Z1977⟩,⟨(R u113 Z2933 113),(R Z6745 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3830,(R Z7386 u75 75),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4211,(R (R (R Z7584 u55 55) u89 89) u119 119),(R (R Z268 u2 2) u5 5)⟩,⟨Z1395,Z5302,Z1395,Z1395⟩,⟨(R Z2237 u75 75),(R Z6260 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3156 u117 117),Z6900,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4567,(R (R Z7736 u98 98) u118 118),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1582 32),Z5584,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),(R (R Z6434 u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3393,(R Z7065 u75 75),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4829,(R (R Z7814 u55 55) u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1817,Z5800,Z1817,Z1817⟩,⟨(R u113 Z2617 113),Z6628,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3653,(R Z7298 u75 75),Z3653,Z3653⟩⟩,⟨⟨(R Z1038 u68 68),Z5104,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z2029 u119 119),(R (R Z6010 u68 68) u118 118),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2989,(R Z6787 u68 68),Z2989,Z2989⟩,⟨Z3863,(R (R (R Z7440 u55 55) u89 89) u119 119),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z300,Z4251,Z7621,Z300⟩,⟨(R u96 Z1444 96),Z5359,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),Z6300,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,(R (R Z6942 u55 55) u119 119),Z3211,Z3211⟩⟩,⟨⟨Z622,Z4620,(R Z7756 u98 98),Z622⟩,⟨(R u96 Z1645 96),Z5673,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),(R Z6510 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3446,Z7104,Z3446,Z3446⟩⟩,⟨⟨Z920,Z4901,(R (R (R Z7844 u55 55) u118 118) u119 119),Z920⟩,⟨(R Z1869 u68 68),Z5827,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2674,Z6672,Z2674,Z2674⟩,⟨Z3710,(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119),Z3710,Z3710⟩⟩,⟨⟨Z1138,Z5164,Z1138,Z1138⟩,⟨(R u112 Z2070 112),Z6050,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6816 u68 68),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3885,(R Z7474 u118 118),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z345,Z4333,(R (R Z7694 u89 89) u98 98),Z345⟩,⟨(R u85 Z1512 85),Z5413,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2326,Z6346,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z6997 u55 55) u98 98) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z671,Z4711,Z7774,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5702,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2472 112),(R Z6546 u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3505,Z7138,Z3505,Z3505⟩⟩,⟨⟨(R Z958 u51 51),Z4957,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1924,Z5864,Z1924,Z1924⟩,⟨(R Z2755 u50 50),Z6712,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3771,(R (R (R Z7366 u55 55) u75 75) u119 119),Z3771,Z3771⟩⟩,⟨⟨(R u32 Z1221 32),Z5229,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2135 u73 73),Z6100,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3052,(R (R Z6845 u68 68) u98 98),Z3052,Z3052⟩,⟨Z4017,(R (R Z7517 u89 89) u118 118),Z4017,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4124,(R (R (R Z7557 u55 55) u118 118) u119 119),(R (R Z139 u68 68) u75 75)⟩,⟨(R u74 Z1347 74),Z5267,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2203,Z6160,Z2203,Z2203⟩,⟨Z3115,(R (R (R (R Z6874 u55 55) u68 68) u118 118) u119 119),Z3115,Z3115⟩⟩,⟨⟨(R u74 Z497 74),Z4501,(R (R (R Z7719 u55 55) u89 89) u119 119),(R u74 Z497 74)⟩,⟨(R u96 Z1560 96),Z5529,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),(R Z6408 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,(R Z7028 u118 118),Z3337,Z3337⟩⟩,⟨⟨Z740,Z4773,(R (R Z7799 u55 55) u119 119),Z740⟩,⟨Z1797,Z5760,Z1797,Z1797⟩,⟨(R u113 Z2513 113),(R (R Z6588 u55 55) u119 119),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3620,Z7160,Z3620,Z3620⟩⟩,⟨⟨Z999,Z5066,Z999,Z999⟩,⟨Z2004,(R Z5978 u68 68),Z2004,Z2004⟩,⟨Z2958,(R (R Z6770 u68 68) u75 75),Z2958,Z2958⟩,⟨Z3847,(R (R Z7390 u75 75) u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z287,Z4221,(R (R (R Z7593 u55 55) u98 98) u119 119),Z287⟩,⟨(R (R Z1409 u75 75) u89 89),Z5306,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2241 u75 75),(R Z6270 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3166,(R Z6924 u75 75),Z3166,Z3166⟩⟩,⟨⟨Z531,Z4583,(R Z7740 u98 98),Z531⟩,⟨(R u96 Z1602 96),Z5603,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),Z6442,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3424,(R (R Z7078 u55 55) u119 119),Z3424,Z3424⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4846,(R (R Z7819 u55 55) u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1822,Z5807,Z1822,Z1822⟩,⟨Z2646,(R (R Z6637 u55 55) u119 119),Z2646,Z2646⟩,⟨Z3663,(R (R Z7310 u75 75) u98 98),Z3663,Z3663⟩⟩,⟨⟨(R u85 Z1070 85),Z5133,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2039 48),(R Z6017 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2993,(R Z6791 u68 68),Z2993,Z2993⟩,⟨Z3870,(R Z7447 u98 98),Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z320,Z4275,(R (R Z7627 u55 55) u119 119),Z320⟩,⟨(R u96 Z1451 96),Z5374,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),Z6314,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3234,Z6963,Z3234,Z3234⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4643,(R (R Z7760 u98 98) u118 118),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1649 96),Z5681,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z6518 u55 55) u89 89) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3455,(R Z7121 u89 89),Z3455,Z3455⟩⟩,⟨⟨Z924,Z4912,(R (R Z7849 u55 55) u119 119),Z924⟩,⟨Z1874,Z5837,Z1874,Z1874⟩,⟨Z2679,(R Z6684 u118 118),Z2679,Z2679⟩,⟨Z3719,(R (R Z7354 u75 75) u98 98),Z3719,Z3719⟩⟩,⟨⟨(R u85 Z1175 85),Z5185,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2083,Z6066,Z2083,Z2083⟩,⟨Z3032,(R (R Z6832 u68 68) u89 89),Z3032,Z3032⟩,⟨Z3977,(R (R Z7483 u55 55) u119 119),Z3977,Z3977⟩⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4363,(R Z7699 u89 89),(R Z349 u69 69)⟩,⟨(R u32 Z1522 32),Z5417,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2330,(R Z6362 u98 98),Z2330,Z2330⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7002,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z694 u10 10),Z4717,(R (R Z7778 u55 55) u119 119),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5707,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2476 112),(R (R (R Z6554 u55 55) u98 98) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3536,Z7142,Z3536,Z3536⟩⟩,⟨⟨Z967,Z5001,Z967,Z967⟩,⟨Z1930,Z5870,Z1930,Z1930⟩,⟨Z2840,(R (R (R Z6727 u55 55) u68 68) u119 119),Z2840,Z2840⟩,⟨Z3794,(R Z7371 u75 75),Z3794,Z3794⟩⟩,⟨⟨(R u96 Z1236 96),Z5247,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2144,Z6114,Z2144,Z2144⟩,⟨Z3078,(R Z6850 u68 68),Z3078,Z3078⟩,⟨Z4035,(R (R Z7526 u98 98) u118 118),Z4035,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4148,(R (R Z7562 u55 55) u119 119),Z161⟩,⟨(R Z1355 u89 89),Z5279,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2210,(R Z6238 u75 75),Z2210,Z2210⟩,⟨(R Z3130 u57 57),(R (R (R Z6879 u55 55) u68 68) u119 119),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u74 Z502 74),Z4509,(R (R Z7725 u89 89) u118 118),(R u74 Z502 74)⟩,⟨(R u32 Z1574 32),Z5558,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),Z6416,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3352,Z7035,Z3352,Z3352⟩⟩,⟨⟨Z749,Z4779,Z7805,Z749⟩,⟨Z1801,Z5776,Z1801,Z1801⟩,⟨(R u113 Z2552 113),Z6604,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3637,(R Z7165 u118 118),Z3637,Z3637⟩⟩,⟨⟨Z1017,Z5070,Z1017,Z1017⟩,⟨Z2016,(R Z5994 u68 68),Z2016,Z2016⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z6774 u68 68) u75 75) u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3854,(R (R (R Z7394 u55 55) u75 75) u119 119),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z291,Z4231,(R Z7607 u118 118),Z291⟩,⟨(R u32 Z1419 32),Z5312,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),(R (R (R Z6280 u55 55) u75 75) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3180,(R (R (R Z6928 u55 55) u75 75) u119 119),Z3180,Z3180⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4601,(R (R (R Z7744 u55 55) u98 98) u119 119),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1607 96),Z5623,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),Z6448,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3433,Z7088,Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4859,(R (R Z7828 u55 55) u119 119),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1839,Z5812,Z1839,Z1839⟩,⟨(R (R Z2652 u50 50) u51 51),Z6648,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3680,(R (R (R Z7316 u55 55) u75 75) u119 119),Z3680,Z3680⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5143,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2047 48),(R Z6026 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2997,(R (R Z6801 u68 68) u118 118),Z2997,Z2997⟩,⟨Z3874,Z7454,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4291,Z7631,(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1458 96),Z5388,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),Z6324,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3258 u119 119),(R Z6983 u89 89),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z648,Z4667,(R (R (R Z7764 u55 55) u98 98) u119 119),Z648⟩,⟨(R u96 Z1653 96),Z5685,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),(R Z6528 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3489,(R Z7125 u89 89),Z3489,Z3489⟩⟩,⟨⟨(R Z930 u81 81),Z4927,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1893 u5 5),Z5854,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u49 Z2698 49),(R (R Z6696 u55 55) u119 119),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3760,(R (R (R (R Z7358 u55 55) u75 75) u98 98) u119 119),Z3760,Z3760⟩⟩,⟨⟨(R u85 Z1188 85),Z5196,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6078,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3042,(R (R Z6836 u68 68) u89 89),Z3042,Z3042⟩,⟨Z3987,Z7493,Z3987,Z3987⟩⟩⟩,⟨⟨⟨Z354,Z4391,(R Z7704 u89 89),Z354⟩,⟨(R u32 Z1532 32),Z5464,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,Z6376,Z2335,Z2335⟩,⟨Z3320,Z7006,Z3320,Z3320⟩⟩,⟨⟨(R u74 Z703 74),Z4723,(R Z7782 u118 118),(R u74 Z703 74)⟩,⟨(R Z1734 u2 2),Z5727,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2480 112),(R Z6562 u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3560,(R Z7147 u118 118),Z3560,Z3560⟩⟩,⟨⟨Z972,Z5020,Z972,Z972⟩,⟨Z1943,(R Z5934 u118 118),Z1943,Z1943⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R Z6737 u68 68) u89 89),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3813,(R Z7375 u75 75),Z3813,Z3813⟩⟩,⟨⟨(R u96 Z1244 96),Z5254,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2162 u10 10),(R Z6130 u98 98),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3092,(R Z6857 u68 68),Z3092,Z3092⟩,⟨Z4059,(R (R Z7535 u55 55) u119 119),Z4059,Z4059⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30311 ok30311)
