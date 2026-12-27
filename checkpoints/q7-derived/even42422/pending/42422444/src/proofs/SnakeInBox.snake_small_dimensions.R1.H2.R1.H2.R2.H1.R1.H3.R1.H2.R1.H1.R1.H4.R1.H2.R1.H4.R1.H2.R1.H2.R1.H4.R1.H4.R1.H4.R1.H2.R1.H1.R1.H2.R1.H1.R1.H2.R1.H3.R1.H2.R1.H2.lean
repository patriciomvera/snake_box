import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s15190 : Store4 := (node (node (node (node (node (node (lf 1220745) (lf 135253218738246) (lf 1220745) (lf 1220745)) (lf 12685107373) (lf 15906676901) (lf 9297978763947629002798)) (node (lf 13745439023113) (lf 12101460473106039078920) (lf 9298262528114529304756) (lf 1157540562082611208)) (node (lf 828759099802173604) (lf 64327135158293) (lf 3178761) (lf 1157559257807093828)) (node (lf 134702591025331) (lf 14832853195) (lf 3506553) (lf 1098960780236013590))) (node (node (node (lf 13490266249) (lf 16509747310) (lf 13490266249) (lf 13490266249)) (lf 17114325175) (lf 1126029664986939562) (lf 7822320306140008218676)) (node (lf 1286173) (lf 1679437) (lf 66528440393817) (lf 1319054)) (node (lf 130304007577771) (lf 9003002017000365523092) (lf 3260709) (lf 17248911468)) (node (lf 65424633258007) (lf 14832853149) (lf 9372062961325334003728) (lf 108862791794726))) (node (node (lf 5435957257) (lf 1515681) (lf 9298226494919463764140) (lf 9372080996614564446262)) (node (lf 270365) (lf 999913480378728646) (lf 9372081034555501134010) (lf 1157560354231730198)) (node (lf 855780697969082510) (lf 135804116164807) (lf 3260741) (lf 9933275156)) (node (lf 8120639543) (lf 17114587351) (lf 9371864809538799108124) (lf 13288947782))) (node (node (lf 14295474325) (lf 14295834821) (lf 16846315731) (lf 9298239993616737894484)) (node (lf 125906229502117) (lf 16174948497) (lf 1153061709118423230) (lf 13557383329)) (node (lf 168228903354419) (lf 14564384969) (lf 3424597) (lf 7231871355800711905300)) (node (lf 12685107371) (lf 1810649) (lf 9371765739143089799212) (lf 13557448754)))) (node (node (node (node (lf 1613973) (lf 1098993771356258386) (lf 1613973) (lf 1613973)) (lf 12685058205) (lf 974959) (lf 9298113871936450363438)) (node (lf 84122774184073) (lf 114912455614601) (lf 69827109511223) (lf 88520619311124)) (node (lf 129204361732267) (lf 121510330785989) (lf 3211543) (lf 17248600134)) (node (lf 99517816152213) (lf 14967070923) (lf 3416479) (lf 909835987386417188))) (node (node (lf 900812294652559497) (lf 466993) (lf 62129722466349) (lf 9371864822732938641460)) (node (lf 14832345237) (lf 130305886871749) (lf 113643749955258445950812216) (lf 141303619895412)) (node (lf 130304812884133) (lf 65427317907539) (lf 3457321) (lf 17249026170)) (node (lf 135802102669479) (lf 16980353229) (lf 9371765728147973521432) (lf 129753513033766))) (node (node (lf 936845490254913672) (lf 2105505) (lf 8523735119) (lf 9372026963314640552008)) (node (lf 1319065) (lf 7583965261) (lf 68727732084845) (lf 1157522971909570598)) (node (lf 7583703081) (lf 135804116066455) (lf 3408201) (lf 11409670254)) (node (lf 12416639157) (lf 778329) (lf 9372026939125384740892) (lf 13557383278))) (node (node (lf 1237015) (lf 1026937276964864197) (lf 2007157) (lf 9372026971011221946454)) (node (lf 100067236446375) (lf 185823505580115) (lf 2105599) (lf 141303083253868)) (node (lf 133602945179827) (lf 16711885013) (lf 3440993) (lf 11409719316)) (node (lf 138001528610995) (lf 1777873) (lf 9371900847131911159852) (lf 108864805060676)))) (node (node (node (node (lf 22541666230281) (lf 16510435446) (lf 22541666230281) (lf 22541666230281)) (lf 16980091037) (lf 974887) (lf 8855419035764380090414)) (node (lf 7969822190145161560200) (lf 972891882211803272) (lf 136905775308983) (lf 11409825934)) (node (lf 128654538801323) (lf 117112149942421) (lf 3490073) (lf 141303083516012)) (node (lf 134702322458773) (lf 16846119115) (lf 7822122127965194256400) (lf 111061681160228))) (node (node (lf 5167751185) (lf 1564849) (lf 130307900154029) (lf 9372062981116543303732)) (node (lf 1288063580436160534) (lf 1062970472298815684) (lf 1153058410315055288) (lf 17248190484)) (node (lf 97318524510375) (lf 65426781003799) (lf 3277107) (lf 141304022384750)) (node (lf 135801968418967) (lf 6376087631) (lf 9372062965723380514840) (lf 882803394908553266))) (node (node (lf 46732801187861) (lf 1459212463857270853) (lf 140753663295664) (lf 9298113888429124780108)) (node (lf 160531650773029) (lf 14027448521) (lf 139105067180253) (lf 945847192018108454)) (node (lf 11879702673) (lf 9076770979996205891734) (lf 3539273) (lf 13288718406)) (node (lf 12416622761) (lf 729169) (lf 9372080983420424912926) (lf 1098993769208774738))) (node (node (lf 1252047979033116695) (lf 117661570236615) (lf 68727329169461) (lf 9298276037806919712880)) (node (lf 1384489) (lf 133605361377491) (lf 3187075) (lf 17248436274)) (node (lf 133053390684339) (lf 9150562459341049888920) (lf 3408241) (lf 9002902902068126203924)) (node (lf 138001260109995) (lf 1712289) (lf 9298276000423524368428) (lf 13154238532)))) (node (node (node (node (lf 10268844169) (lf 14093762642) (lf 10268844169) (lf 10268844169)) (lf 12819325087) (lf 15906726059) (lf 9372026949020989390894)) (node (lf 12483543196) (lf 119860593524939) (lf 1144050661371822262) (lf 141300398669892)) (node (lf 59926672416805) (lf 9003002018649834406084) (lf 3490077) (lf 141303754604662)) (node (lf 9002857885867424645268) (lf 8389369885) (lf 7822230214356251344912) (lf 97867675353126))) (node (node (lf 95668115996815) (lf 1548465) (lf 9298240007368016167116) (lf 9371900852629469298742)) (node (lf 10671546511) (lf 122609439695047) (lf 69827377979451) (lf 1157522970835828758)) (node (lf 96218744414351) (lf 135804250415303) (lf 3424565) (lf 91268592222216)) (node (lf 7010591510958326464662) (lf 14967070927) (lf 7822230220953321111580) (lf 891820489767960644))) (node (node (lf 12147957909) (lf 178126521466949) (lf 16443662515) (lf 9372062994310682837068)) (node (lf 11611218085) (lf 16174948557) (lf 9445872513899808129212) (lf 1157559255793827878)) (node (lf 16174686381) (lf 8120901717) (lf 3277139) (lf 1163374)) (node (lf 1531963) (lf 1827033) (lf 9372026945722454507560) (lf 16510173302))) (node (node (lf 100066162573463) (lf 1646665) (lf 9298276040563618513108) (lf 2105377)) (node (lf 92919941079177) (lf 133055538446547) (lf 3482023) (lf 1157562555134066738)) (node (lf 64324987412517) (lf 1558312547454246994) (lf 3408249) (lf 91269531746326)) (node (lf 8389107765) (lf 1990891) (lf 9371756733043346669614) (lf 115462009143366))))) (node (node (node (node (node (lf 1351817) (lf 1098987168515080262) (lf 1351817) (lf 1351817)) (lf 12685107357) (lf 16443547845) (lf 9371783754641110941742)) (node (lf 84628054252200188107210772) (lf 114912455614661) (lf 9298276040562678857908) (lf 17248092168)) (node (lf 828759099802173576) (lf 64327135043605) (lf 3375377) (lf 1157560357318737988)) (node (lf 103915996995749) (lf 16846135515) (lf 3187075) (lf 1107967979624972310))) (node (node (lf 110511187435657) (lf 12819226783) (lf 1941613) (lf 9371846808334429126708)) (node (lf 6241361941) (lf 7315497029) (lf 66528440393785) (lf 10805690478)) (node (lf 103915460059301) (lf 9003002018649834291348) (lf 3309861) (lf 2105454)) (node (lf 65424633159703) (lf 14832804045) (lf 9372080975723843518480) (lf 13557350438))) (node (node (lf 10035389090458612408328) (lf 2105529) (lf 9298240007367613317292) (lf 9298239979323086733370)) (node (lf 270361) (lf 8191291231262545068174) (lf 9372081034555501002938) (lf 1157562553255018518)) (node (lf 855780697969049742) (lf 118211661586583) (lf 3293509) (lf 11007016996)) (node (lf 8120639541) (lf 14967038111) (lf 9298113862040845713436) (lf 108863060557894))) (node (node (lf 117110136348821) (lf 15369576645) (lf 16846315699) (lf 9372026969911710318676)) (node (lf 1026919682631073957) (lf 1728595) (lf 1153061708849987774) (lf 17248633002)) (node (lf 168229171789875) (lf 16711885015) (lf 3359067) (lf 7748380189865518874644)) (node (lf 16845873339) (lf 1810641) (lf 7822338316140471222316) (lf 111062620684338)))) (node (node (node (node (lf 1613989) (lf 15839346796) (lf 1613989) (lf 1613989)) (lf 16980091061) (lf 909383) (lf 9371900848231422787630)) (node (lf 6789122479188201341064) (lf 972891882211819716) (lf 66528440148023) (lf 90170759168036)) (node (lf 129205167038635) (lf 134705007206611) (lf 3408153) (lf 108862456578118)) (node (lf 134702322573477) (lf 138003407855819) (lf 3506557) (lf 108862657576996))) (node (node (lf 630829) (lf 96718788214909369626001440) (lf 68726792233005) (lf 8855392017465150701620)) (node (lf 14832607389) (lf 130306960629963) (lf 13872528070710259286072) (lf 141303754113142)) (node (lf 846773498580123812) (lf 52232641470487) (lf 3522857) (lf 1157559260491448428)) (node (lf 105015642841255) (lf 14832738461) (lf 9371864807339775852568) (lf 11140972582))) (node (node (lf 1220629) (lf 9445588753034933305504) (lf 8523735087) (lf 9372062992111659581512)) (node (lf 1319057) (lf 7583965257) (lf 68727732019261) (lf 1157532867514368038)) (node (lf 7583703057) (lf 9076798002144061571270) (lf 3424585) (lf 11946541106)) (node (lf 12416639145) (lf 778321) (lf 9372062967922403770396) (lf 135253487599734))) (node (node (lf 47832447000599) (lf 1630279) (lf 68727597867093) (lf 9372062999808240975958)) (node (lf 11678318759) (lf 185823505596499) (lf 2105597) (lf 11409825902)) (node (lf 133603213615283) (lf 16711885001) (lf 3514795) (lf 93468421373972)) (node (lf 12819325099) (lf 2105561) (lf 9371909854331165917228) (lf 13557596228)))) (node (node (node (node (lf 40133852274697) (lf 134153975529582) (lf 40133852274697) (lf 40133852274697)) (lf 4228309023) (lf 581671) (lf 9371927869829187059758)) (node (lf 12550660253) (lf 120410416455883) (lf 135805995245751) (lf 17248370830)) (node (lf 128655344107691) (lf 134704470319253) (lf 3375389) (lf 13557309550)) (node (lf 6936804533563976614036) (lf 9224371956933029675210) (lf 9371648630159615164432) (lf 11006754852))) (node (node (lf 5167751197) (lf 1564833) (lf 132507057823949) (lf 9372080995515052818484)) (node (lf 1288081172622204950) (lf 114912858300615) (lf 1153058410180837560) (lf 1157554856539291668)) (node (lf 97318524510351) (lf 52232641372183) (lf 3309875) (lf 1157560360539963508)) (node (lf 105015642742935) (lf 6376087583) (lf 9372080980121890029592) (lf 891810594163310642))) (node (node (lf 10537345173) (lf 1459212463857270853) (lf 16577896691) (lf 9371900864724097204300)) (node (lf 160532187643941) (lf 16174948559) (lf 139105067180221) (lf 1157540564095877158)) (node (lf 16174686383) (lf 9076798002144061472918) (lf 3162451) (lf 1654926)) (node (lf 16711622837) (lf 663585) (lf 9371765736944066543656) (lf 15839084652))) (node (node (lf 100615985504407) (lf 13826064583) (lf 134706483601589) (lf 9372063014101892137072)) (node (lf 10920724719606218129416) (lf 119861130461395) (lf 3350935) (lf 1157554858552557618)) (node (lf 133053390700723) (lf 1794139) (lf 3441009) (lf 13557202964)) (node (lf 16845856947) (lf 9445732885817342951584) (lf 9372062976718496792620) (lf 135253084520516)))) (node (node (node (node (lf 13490069641) (lf 135254024044626) (lf 13490069641) (lf 13490069641)) (lf 17114325179) (lf 16846250187) (lf 9372062977818008420398)) (node (lf 14631026844) (lf 128656686547147) (lf 1117028513516011702) (lf 108862456840262)) (node (lf 59927477723173) (lf 8117540287063797563540) (lf 3359007) (lf 17248698450)) (node (lf 1499191) (lf 14832853205) (lf 9371765723749927010320) (lf 7748515307749944885286))) (node (node (lf 113260302041231) (lf 1548449) (lf 9298240007368016167084) (lf 9371909859828724056118)) (node (lf 12819095695) (lf 113813078204559) (lf 68727731871803) (lf 1157540563022135318)) (node (lf 105015105904783) (lf 119311441649815) (lf 3350935) (lf 11409621000)) (node (lf 9076653869361651925158) (lf 17114587355) (lf 9371765730346996776988) (lf 13154730052))) (node (node (lf 14295441557) (lf 117111747322053) (lf 16846348531) (lf 9372081008709192351820)) (node (lf 12148088997) (lf 14027432081) (lf 9445872510601273245884) (lf 1157560355305472038)) (node (lf 11879653521) (lf 8120901705) (lf 3293523) (lf 16375726196)) (node (lf 103916399648939) (lf 1827025) (lf 9372080988917983051816) (lf 135251339690094))) (node (node (lf 117658348617879) (lf 44535120453701) (lf 9298276040563618513076) (lf 141303619682337)) (node (lf 97318121824393) (lf 1744981) (lf 3514795) (lf 1157540566109143108)) (node (lf 64324987412501) (lf 121510733439179) (lf 3424633) (lf 11409735702)) (node (lf 8389107757) (lf 16242262244) (lf 7896026214343152943150) (lf 129755660517446))))) (node (node (node (node (node (lf 1613961) (lf 9076897071433748742214) (lf 1613961) (lf 1613961)) (lf 16980091067) (lf 16443547813) (lf 9371864819434403758126)) (node (lf 84628054252200188107210760) (lf 119310502125765) (lf 2023543) (lf 1157554855733985288)) (node (lf 828759099802157192) (lf 102762974726248130400632852) (lf 3440913) (lf 945864784204152902)) (node (lf 103915996995733) (lf 122610245066955) (lf 3219847) (lf 91270471270436))) (node (node (lf 110512261177481) (lf 17114325167) (lf 68727060930637) (lf 7822338320538517733428)) (node (lf 10478164998020239958036) (lf 114912724082885) (lf 13872528070710259515480) (lf 17248141422)) (node (lf 130303739125925) (lf 1761367) (lf 3326245) (lf 17248977012)) (node (lf 101717107957927) (lf 16980353237) (lf 9371648634557661675544) (lf 115459861659686))) (node (node (lf 114910844559503) (lf 1450145) (lf 8523751535) (lf 9371900862525073948744)) (node (lf 1319071) (lf 999913480378728590) (lf 9372081034554964132026) (lf 17248321572)) (node (lf 3288719377) (lf 135804653068487) (lf 3342661) (lf 11141234726)) (node (lf 8120639529) (lf 17114587343) (lf 9371900838335818137628) (lf 1107994371393765446))) (node (node (lf 14295670933) (lf 14295867589) (lf 16309182643) (lf 9372062998708729348180)) (node (lf 1368103) (lf 1522266157846528083) (lf 2105473) (lf 115460130742354)) (node (lf 168229171806259) (lf 14564384921) (lf 3318163) (lf 91269397528596)) (node (lf 105015911276715) (lf 2105565) (lf 9371864818334892130348) (lf 11946278962)))) (node (node (node (node (lf 107763146588296) (lf 1654894) (lf 107763146588296) (lf 107763146588296)) (lf 12684992669) (lf 909351) (lf 9150548926545760272430)) (node (lf 7969822190145161576596) (lf 7969930299079227113608) (lf 69826975031351) (lf 141298251186212)) (node (lf 129205167055019) (lf 121510330785941) (lf 3424537) (lf 115462278226002)) (node (lf 134702322573461) (lf 14698569931) (lf 3383707) (lf 9002902910864219226148))) (node (node (lf 3020136465) (lf 1564861) (lf 1639378441600868396) (lf 9298239976024551850036)) (node (lf 990895282853224596) (lf 990906280989769924) (lf 13872528070710125068344) (lf 1157532866306408468)) (node (lf 1062952877965025450) (lf 65426781003847) (lf 3162419) (lf 1157560360003092588)) (node (lf 100617327796375) (lf 16980353181) (lf 9371909843336049639448) (lf 134151559610406))) (node (node (lf 29139004497941) (lf 1613893) (lf 13577380161132188794928) (lf 9372081006510169096264)) (node (lf 1351717) (lf 7583965201) (lf 114852675792886373586534460) (lf 891803996489564198)) (node (lf 11879702701) (lf 8191327264458147414166) (lf 3457353) (lf 13154500676)) (node (lf 12416639129) (lf 761945) (lf 9372080982320913285148) (lf 14094254162))) (node (node (lf 1252047977422454807) (lf 5839069255) (lf 68727597867061) (lf 9372081014206750490710)) (node (lf 12215189671) (lf 120410953392339) (lf 2105593) (lf 141303620124788)) (node (lf 102266796671155) (lf 14564270233) (lf 3244397) (lf 107762072190996)) (node (lf 16845889723) (lf 1777825) (lf 9298239971626505338924) (lf 111063828643908)))) (node (node (node (node (lf 40134926082057) (lf 135253487173742) (lf 40134926082057) (lf 40134926082057)) (lf 12819325111) (lf 16846266603) (lf 9150666020136072118318)) (node (lf 14698143901) (lf 129206509478091) (lf 140204310192311) (lf 97867340562482)) (node (lf 128655344124075) (lf 134704738771141) (lf 3391773) (lf 141303620386932)) (node (lf 9002857885867424759972) (lf 8389369941) (lf 7822194185559232315408) (lf 135250937036836))) (node (node (lf 113810124972175) (lf 2105535) (lf 130307497500845) (lf 9371846809433940754486)) (node (lf 10551960982613844549654) (lf 114912858300559) (lf 2056315) (lf 1157559254585868308)) (node (lf 97318524477583) (lf 65426780905495) (lf 3326259) (lf 1157562559563251828)) (node (lf 135802505322663) (lf 6376054815) (lf 7822194192156302082076) (lf 11946770482))) (node (node (lf 99516339658901) (lf 178125984563269) (lf 16846332147) (lf 9372026965513663807564)) (node (lf 160532187676709) (lf 14027448465) (lf 9445872513900345131196) (lf 17248337958)) (node (lf 11879686313) (lf 9076798001593970114710) (lf 3195219) (lf 14094024786)) (node (lf 12416524441) (lf 106390194915959185433296928) (lf 9371846801737359360040) (lf 1392750))) (node (node (lf 118208171548823) (lf 14362935495) (lf 139104664330421) (lf 9372081028500401651824)) (node (lf 97318121824421) (lf 133055269994707) (lf 3416479) (lf 1157559256599134258)) (node (lf 1482805) (lf 1558297154291458130) (lf 3482023) (lf 111060607418388)) (node (lf 16845856939) (lf 1925349) (lf 9372080991117006307372) (lf 13557612614)))) (node (node (node (node (lf 11342651529) (lf 1108000964973805650) (lf 11342651529) (lf 11342651529)) (lf 12819292335) (lf 16846250155) (lf 9372080992216517935150)) (node (lf 14631256220) (lf 128657491853515) (lf 1144050661371592886) (lf 13557309582)) (node (lf 7315234853) (lf 9003002018649834406036) (lf 3408159) (lf 1157554860700041298)) (node (lf 30239992635415) (lf 14832853197) (lf 7822338300747308433424) (lf 107763280150566))) (node (node (lf 113261375783055) (lf 2105533) (lf 8855504637150434525356) (lf 9372026953419035902006)) (node (lf 14966579343) (lf 122609439694991) (lf 69827243499579) (lf 1157554856673509398)) (node (lf 105015105872015) (lf 135804250415255) (lf 3440961) (lf 93467616067592)) (node (lf 9076653869361651925142) (lf 14967070879) (lf 9371846795140289593372) (lf 107763548930116))) (node (node (lf 117110136316053) (lf 125907840344261) (lf 16577880275) (lf 9298239990318203011150)) (node (lf 15369314469) (lf 16174948553) (lf 69827243729007) (lf 1157562554328760358)) (node (lf 16174686377) (lf 8120901657) (lf 3342675) (lf 16509943926)) (node (lf 12685107379) (lf 2105567) (lf 7822230229749414133804) (lf 1108019660161204340))) (node (node (lf 117659959230615) (lf 40136939708425) (lf 9298276040563618382004) (lf 1157506477221642248)) (node (lf 101716168335497) (lf 64327135158341) (lf 3547567) (lf 17248583748)) (node (lf 64324987297813) (lf 138003542139091) (lf 3449251) (lf 93468555591702)) (node (lf 8389107741) (lf 16443613413) (lf 8855256906177794457646) (lf 13288456262))))) (node (node (node (node (node (lf 1351829) (lf 14094516306) (lf 1351829) (lf 1351829)) (lf 12685058221) (lf 1099008066820014244) (lf 9150539919346505515054)) (node (lf 84628054252200188107194376) (lf 110514274869385) (lf 69827109511255) (lf 1157559253780561928)) (node (lf 102816082665643) (lf 102762974726248130400518164) (lf 3162391) (lf 1157540566243360838)) (node (lf 134702859460787) (lf 14967070931) (lf 3391869) (lf 11409850404))) (node (node (lf 110512261243017) (lf 516153) (lf 68727060930605) (lf 9298077846437966217268)) (node (lf 12684861589) (lf 121509793849541) (lf 13872528070710259515448) (lf 134151224279156)) (node (lf 130304007577765) (lf 48934106587159) (lf 3424553) (lf 17248993398)) (node (lf 101717107859607) (lf 14832803997) (lf 9371720692151699734552) (lf 9002956955159259398182))) (node (node (lf 936845490254913678) (lf 2105521) (lf 7584210991) (lf 9371909869724328706120)) (node (lf 1319069) (lf 999913480378695822) (lf 9298289549712696230074) (lf 1157559255659610148)) (node (lf 7583703085) (lf 122609976533143) (lf 3375433) (lf 1392782)) (node (lf 8120639513) (lf 14966972575) (lf 9371909845535072895004) (lf 1654954))) (node (node (lf 954862087519273109) (lf 15369609413) (lf 9224480056519836713138) (lf 9372081013107238862932)) (node (lf 100617059377319) (lf 185823237144659) (lf 1056889) (lf 2105514)) (node (lf 102816619602099) (lf 14564368585) (lf 3408225) (lf 9002758786880050085908)) (node (lf 12819325107) (lf 1810593) (lf 9298113870836938735660) (lf 135251876560946)))) (node (node (node (node (lf 1122313) (lf 16376217716) (lf 1122313) (lf 1122313)) (lf 16980091053) (lf 974919) (lf 9371909855430677545006)) (node (lf 7969822190145161576584) (lf 972891882211819656) (lf 136905775538359) (lf 91270270795814)) (node (lf 102266259734699) (lf 134704470319301) (lf 3473689) (lf 2105546)) (node (lf 134702591025317) (lf 16846119123) (lf 9371630615761105649680) (lf 13557334052))) (node (node (lf 5167620113) (lf 1564857) (lf 1639378441399271468) (lf 9372026952319524274228)) (node (lf 1302559) (lf 1062970472298815690) (lf 136905775554777) (lf 1157540562887917588)) (node (lf 1062952877965025444) (lf 47834326425623) (lf 3195187) (lf 141303619682414)) (node (lf 135801968418983) (lf 6376087639) (lf 9372026936926361485336) (lf 135251071254566))) (node (node (lf 46731190542357) (lf 46734412161093) (lf 140753663525040) (lf 9150539935839179931724)) (node (lf 1315079681447624741) (lf 14027448525) (lf 139105067245805) (lf 111061815795750)) (node (lf 11879702697) (lf 9076798002144061571222) (lf 3490121) (lf 107761669881924)) (node (lf 16711622839) (lf 761937) (lf 9372026940224896368670) (lf 115460130324562))) (node (node (lf 1252047979033067543) (lf 118211393167559) (lf 66528305913909) (lf 9372026973210245202010)) (node (lf 12215238823) (lf 133605092925651) (lf 2105585) (lf 1157532868319674418)) (node (lf 133053122248883) (lf 16711884953) (lf 3285391) (lf 108861583835156)) (node (lf 12550824107) (lf 2105553) (lf 9372026947921477763116) (lf 1107996572161851460)))) (node (node (node (node (lf 1188989886728962057) (lf 1108019662308687988) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 12819325103) (lf 15906726091) (lf 9298239972726016966702)) (node (lf 14698373277) (lf 129207314800843) (lf 1144050661371822294) (lf 107762945212484)) (node (lf 1417261) (lf 134704470204565) (lf 3440925) (lf 135253487526006)) (node (lf 9002857885867424759956) (lf 6241755165) (lf 9371720687753653223440) (lf 11409866790))) (node (node (lf 113811198828687) (lf 1548473) (lf 139104127393965) (lf 9371864823832450269238)) (node (lf 10551960982613844549654) (lf 114912858267791) (lf 69827377979483) (lf 1157516373765963798)) (node (lf 105015105904807) (lf 119311441748167) (lf 3391797) (lf 1157562559697469558)) (node (lf 135801968320663) (lf 14967070935) (lf 9371720694350722990108) (lf 97867944280114))) (node (node (lf 117108525703317) (lf 178126521434181) (lf 16443662547) (lf 9298276018015710412876)) (node (lf 99517413531813) (lf 14027432137) (lf 9445872513900345000124) (lf 91270270533670)) (node (lf 11879686289) (lf 8120901719) (lf 3227987) (lf 15838855276)) (node (lf 16711622809) (lf 1827037) (lf 9298239969427482083368) (lf 16375955572))) (node (node (lf 118209782161559) (lf 14362984647) (lf 134705544077493) (lf 9372081032898448162936)) (node (lf 101716168335525) (lf 133055538430163) (lf 3449251) (lf 1157560356110778418)) (node (lf 29140480991253) (lf 1558312547588472923) (lf 3252619) (lf 9933013012)) (node (lf 9224227824150620029098) (lf 1990885) (lf 7822230230848925761582) (lf 1098989373041311814)))) (node (node (node (node (lf 13490135177) (lf 15838593132) (lf 13490135177) (lf 13490135177)) (lf 12819292319) (lf 15772246187) (lf 9371765743541136310324)) (node (lf 14631256222) (lf 128657491869899) (lf 1144050111280234678) (lf 115459526606930)) (node (lf 97318390292645) (lf 9002984002601856041108) (lf 3178789) (lf 1157559258746617938)) (node (lf 65424633258023) (lf 16980353243) (lf 9372026932528314974224) (lf 9002893904764476096550))) (node (node (lf 113261375897743) (lf 1515697) (lf 9298240007368015970476) (lf 9372062982216054931510)) (node (lf 8191210140627843072142) (lf 122609439662223) (lf 9372081034555501134042) (lf 1157559254720086038)) (node (lf 855780697969082534) (lf 122609976631495) (lf 3178821) (lf 1107978975949275144)) (node (lf 9076653869361651826838) (lf 14967038159) (lf 7822338307344378200092) (lf 111063963353158))) (node (node (lf 12147990677) (lf 13758963909) (lf 16577880243) (lf 9372026966613175435342)) (node (lf 12148121765) (lf 14027399313) (lf 69827243663423) (lf 108863060975686)) (node (lf 16174686353) (lf 14564384981) (lf 3391829) (lf 7305649324896429572116)) (node (lf 138001394393267) (lf 1826977) (lf 9297969755648862617644) (lf 108863597101106))) (node (node (lf 117659959279767) (lf 12101460473106039095364) (lf 9150688575524852891828) (lf 1157532865501102088)) (node (lf 6789194545579406164104) (lf 46734814781461) (lf 3383707) (lf 1157554859760517188)) (node (lf 93091568025198314593222676) (lf 14832853203) (lf 3473785) (lf 1107978976888799254)) (node (lf 12685107381) (lf 15906676933) (lf 9150404811357684154414) (lf 134153707094086))))))
set_option maxRecDepth 524288 in
private def p15190 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfbc1f5825d001e09fc31b8425062218e4235872b05220f3e27684eb048608f4201848308f21164004800b03250c46130825d001e0fac1f7829084ff097400783ef07d6097c148425d811213a4277863d09d619041f783e507a2109431b831104ba09fc158431189d213b431f83eb0492090c0e381c3079e16a430f80590121097634184e909da18fc31c835909d6190423584e5095a15fc27c852909de18f41e884250c6e109c2f0808907de0f94123823d06220ac4097825d019a1c94079848301ae174a1e8c0890e410f3e0e281c70ba6009c2d443118292052c2e980250b3509fe04484e909de18f4275864104b603fe31b84250e41022627484ed0c7e13ac32083eb07ca02241fb83ff07fa126433c87270e4a128c235846d094218e430f832300c6012c02e85bb0b520e640fe80ff0453021c1e7850a81ff13a4275864109da18fc04483fd0e4a11ac31c846d0c3e0ffc1f583e5064601742d4840107de091c121800f0e5d0226438842309d213b431f84ef0c7a13ac32084e507d60f941ee843901fe08a41e683d106ae0d641ad835d0c7618e431a85a904b60c6418d846900ae01742dd847b03fa114c266834f0b0e022427a850f0ae2166c0a5844c845303fc27784eb10e210e427484ed0c7e19041f583e50622012c114846908d611b431c861f06320174031824d04b616a42dd863501860e640fe827f079f13d428a80a484ff13a4277863d059613b431f81c7018613941f583dd0a1615242bc808304fe12ac0348335090a0d3c31d4229884613a4276863f09de18f4275864109ca0fbc1248247079e16ec1cc81fd060a133411481c5038e161c2e985a909ea15c422682cb059a18d42cd802700910f3e188804b09de108c27484ed0c7e18f427283cf095a15e42bd858109ea13dc27d85870ae6144429385a90186021c007850f0b3616260a582cd0899149e27584e90c82139402b80550c72187c1ca83d383f213321e7c1c7038616a402a861e862303fc27483e5049208f41888873084613a4276863f09de18f4275864109ca0fac1248243073207f426683050b0e08a40e281c709ea174c2d485710122113401382cb0c690c4627484ed0c7e13ac32083eb07ca11a4235831d0c710c160fe8399095a1334177c5790b12161a07fc4ef09d6108c27484ed0c7e18f432084e507ca092411e80ff0ba607140a482ef00960c1418884ad0af215ec27a84f70b0e15cc22683cf099a07f4439431185de012c27784eb10e210e427484ed0c7e0fbc1f5824904860d5c1ac835b06ba18ec31c86350b52096c046834305150c16177804b10e213ac27484ed0c7e1904121823d08d211b430f8857032d0bbe27484ed0c7e03fc2e981c505c613ac32084e507d6092412183050c720c4442d82ef095a11b430f83d30d06143c2cd80110b520174048450f87de0924123804887a713a4277863d029213b431f81c50846139400780f30a4e14a427b84f90ae6143c22683d305960b3404386350b36008c2d442ef89ca13ac274864109da18fc17180ff0ba60714182863910e20d5c31d82ef07f5216e27484ef0c7a0524276863f038a108c27283ef0492091c2bd857f09ee13e42b98529089a03cc166800f0092166a182c46b06b20e54256830510b615e2188c4ef09d621c421c82a10876045c27484ed0c7e190431c86b106260c4439286fd08da21d412c425184a221d62a284f301a9159629185438aca150a42bc46507f503fe27784eb10e210ec27484ed0c7e1904121887507f6119442b80ff0c3d21d622b83fa90e702b42dd487189d213b41fc849910c71c9c204872281ff11b407f472f8522041431a80150ba51bb6204872e81ff13a41f28249048608f407f86b5015a16ec43186c703321bb430f81770dea07bc0b6486389d20fac12482431066000c31c8091009e16a207fc4e909de18f427586410cf61394123823d009603fc2dd839903fa029428c84fb0b16133421184270bc2001c09740ff89d2014c2d484e907de092412382430002001c34380490d52166c00885d301fe218c09c86ec90df118c0f981728317101422c818a8b0702e404d45018b061402436c34304ed219627784eb083210e229ec8650a7921ae29b817e90d3096c1d182ac90cf114c24c486589ee15ea42dc5890abd16160aa885a8a131614284486381de03fa430c3e1052107a60f481ab08c605ca42fc41508792176064808f07d6092a42dc0d70209216622d83fa90af035c103819490ab081c0aa824a81170324045485386ce0b5c12d829090a30ea426d484f87fe0fea047c0c9011d213620e83fa9097107c1fd432b883e0a7a193c32b064e0f52424c41d03e20452423c5890ae1211620283fa8c3b117c1fd460589de13ac274861d0c321094302484387de0f9400282b08a4b091c11e800b025d13ce279852490831034391483989de13ac41c483f9056154a41dc4ef09d620ea41ec46d08d615be0b1883505d1156e2b2855a8ab315bc2ac483b824a10ea41cc2a9087120de1758165106b156c2b2853290670fac1f2800700160c8a418c19d0d8120be296851f8b06147a416c4ed09d6090c11e847b032613b4275831308f114c62b78530891b123430d418b89da13ac0c5847a9057160c29f482989da13a41a08496904f0fe4412c34305f1208e0d7849881cf091c12180e70201) (q (ReplayFast.packedGroup 6 0x13a427785370c5e13b433980750cd20d5c27280b107a602cc25440b189d213bc272857909da19cc1ab83eb0492090c11e80910006066423484ac80eb13a4277807500ee173c04482130a3a030405845378a3a142c27484ef018213b433985370b5e152c1e4835706b219a4331854d00ea01dc2e78089042602da2a6c3eb0492090c02d808c8a9713a427784ed0ce6070c275867508da15e427284ac8167147427484ef018213b4339848b011201cc2e783b501651526000885c8a7b0fac00482908a6f070c060835d009a020a0a3c4ed09d206bc0a344f983fa094a250c4ed09d2219a23dc4ed09d60c3c22b847888e31b1c35a81770de908ae29e822a8887198c031862e82070fbc1f582470486040c147847c87a713ac27484ef0cea13b4339846b08da198c02e862e84a713941f783e50b0e133421182b080ab0fac1f78009051a094c02a84ed09d20c1432586450e4a11b40328622872b11b41e94253801213b427483ef07d60a3418282530c950c1625086fc84a70ff402a82470486110c27483eb07de0a34322831303220a8423484e50baa1c2437e871b038a094c29f84f10aa60b9c1ab832d060a1c9c2de845308f5015627684eb09d20fbc1f583dd05f6002402a846b00020a3439283fd08f2114c22b834b0e121bf434187270e3609f4196864680ab002402a800109d213b42d883ef07d60924123828d0c96012427c85a080ab13b4274805508e20164318405589da13a402985cb03fa01541ca804b09ca015e266858b09f61464052405589da13a406080c30b9616c402b80550cf611c4318452b85ce12ae41a8160862f1af43798243046a06f439681a1011106e627684e9048608d40dc81bb08a60d2424b4191862e00040c844a189421a0a1e7c4ef09d613a41e784ab0ce914a61fc8478885701242cf419181c20644215852780b213b4275805b03f110ae12382430856110e003810488570fbc1f5829109d613a423e8721084a19342d9842b0bb5064627784eb048e08f421f83fd088621940c8812a80af13b4275805700aa07e2287c5b1091616b227ec4eb09d20fbc1f582910c9a13e60098682899713b427584e90cee122c336447b89da13ac23d806308f112ae21485f4894713bc2758247047a10fc1fe886502550f3e27784e9079d128613e870888fb13bc27485af0bb21924215c0150d050f4637b88310db50f3e212842b0bdd0c5e18b83ce84ff09642b280d281c303841e88247047a04bc1e884e909d6196c277865504fe1792096c4ed09d60fac1f2847b03f2115c18d402587de09241238025009104260cf808881c30f4427684e90cb213ac32d84ef0caa1c8421385e502121014070847c821308f41e8824709d213bc32a84eb0cb61c8421385e5025a042439284c90e52213422d8862821308f41e8824709d213bc32a84eb0cb61c8421385e5025a04241fd846909d213bc32a84eb0cb60f4439084270bca0334276865908aa115c39484a1099618a40fc852505f6070c38d84e507d60f9418d86fd009609640bf853f0a6e13c427a85530af20b9c1ab84ac8943115c38d84e903221ac423983cf0ca60bfc37e410989d213bc32a84eb0cb60f4439084270bca042430284470e45110e27784ed09d60ff423d83f908710f4627584ef07a210fe22183f5087d0f4621184ed09d21964275865b09ca0fac1f28249048608f41e8800301be001c3148091015a11b40e185ab0b82120e1ae830487a3108c27684e90cb213ac32d8247047a04ac43283fd07a211f6314846d0e490f4627684e90cb213ac32d84e5048608f40cc805900ca017c2d586530b820d740e3846b06090c46123823d01be04ba12ec10501d9093e25682810afe15d42a641f989060fdc23e414788be126207fc00b000a0412079c247048604040018102811313bc27684eb09d213941f583e50c8218f431f825d0c6a0b2c1ad824f07a207e42d480c3038e02242f08147084e11342b984f70a1a152c188808709420a02044c4e909de18f404484eb0c8203cc07f44a1849a012c19140f3862213a4276863f09d61904250846d0c3e07e42d481c709de18f412e863506b60b2c04483ef07ca091c11e82b1025e093406680d70502174c2a8814901e613f429544a189d213b431f81f90b52071c1e884ef0c7a097431a835b05960224275864109ca0fbc1f2872b095a10942bf863709f215341888281049a0ac2188c4e903f216a412e8635001e004c287859a83f3093c27484ed0c7e097431a835b011213ac32084e5048e08f418884a30942012c02e861f03f2070c2568579025e13d4066886a89430f440448311049e0fac1f284a089470c441e8824f011213a4276863f09d619041f583e508da187c02e84a18a4a0c8a188c4e909de18f404484eb062219021e8c4e909de18f404484eb0c820fbc1f28721084a18dc1588469049e0c5c27484ef0c7a1ac4275864101121c842128637084e17841f583e50492091c121823d025e02b42dd83d10b52210c04843d1819a13a4277863d09da18fc12e863506b613940e3804d095a187c2bf80d709f2174c2948149002a03ca127c4e909de18f404484eb0c82093c29283118bc209fe2138720849f13a431c83e507de022427484eb0c8213bc31e825d0c6a093c1588636849f109412786fe84bb022427484ed0c7e13bc31e84eb0c82) (ReplayFast.packedGroup 6 0x13bc1f78249047a0f9400885c90a7a02b2008c4e909de0fbc1248247002201242cf83b507de00d41f280750559004601a801100d213ac27484ef0cea07f41cc84ed0ce613941f783eb07ca0f7400780410cc6010c2d7835d038e0174234805501c221a415782ad08460c3c266858709ea15e42548485069e19a4198833504ea1c1a02ac4e909de091c11e80330bde0154001812e80ab13a427784eb0cea0e640fe800f0082198c01985ef0542010c2d784ed0ce60d740e38055009a18bc02e8469002201a42728243046a108c25184cd0316035c2c384f50af212a424281bd011203b40d081a30d91017627584e909de19d41cc81fd001e010433180430b5e13b4339835d038e015402583eb07ca00141914055818208a2021c035002201a427584e909de19d40fe8399018213b433984e507de0fac1f28249048e090c11e808d07a60174025862f014a145c28c84f709f614e42c5817f099a0334211812f0385010627484ed09de19cc1ac84eb0cea11ac01a801100d207f41cc80c109ca0fbc1f583e50492090c02a85af011a012c05285170a3213dc27d85610b160c1c266824d055a0a8c0704035802201a427584e909de19d40fe839909da19cc1f582490486010400780350cc601542d78043011901561ac80c1038e013c11440438002010201ac04109de13a401a866f071a13ac33a81fd0732030427283ef07d60f94002831b0632012c2348191014a0ac428c842309f6162c266404189de13a402180410cc5010e27484ed09de19cc1238235047a090c008806910ba16bc0e3835d07de0924024859f09d619d40fe839901820fac235804f0162029427a85170a1613dc043856100260c1c324824d0521010617d84e909de091c11a823d04860044034885d0b5e0fbc12480490b3e00d4337838d008219240098681005e0ba4070855300ea13c433f853f04b101061f783eb04c20a4201ac01100d213a427783eb07ba09241238243047a08d41b9804107920f2c1d883b3075e197c2e78669017e00d401b82bb0b3e18641a68353028a117424282f700aa051c021885d0205010e0088069018213a427684ef0ce613941f583e50492090c0078001000a010c04683230a0a16bc23484f7038e15ec254405589de13a402083af0cd2004403483eb07ba0ec432f823504920ecc2e780bf05760d3417184eb0cea0e641e580350b3e00dc30c8145016e13fc2b18379096a0d4c22e837305ee028404e83e5047a07dc20f8111053a0ddc21a8125055220b4191800100a902de008806909d613a4277867503fa0e640608247048608f411a85030a26010c052800f010221742d7404186e6028404e8373002201a405084ef09d213ac1f583e507ba09241238243047a08d405b821303de026c05f82ef011a01042d7804d009e18bc331816702d602240358669072a0a741bb82a9064611dc0c5812b08750e5627684e907de0fac1f283dd082e12641a982bb053209cc1bac26105610bbe1b980b7042607bc27584e909de19d40fe839901820fbc1f2804b014a144c28c84ff09f6158c2c5837505c60bbc0038009056201921bbc3ef07ca0a7403a82b085df13ac27484ef0cea07f41cc84ed0ce613941f583e50846105c266829d08d211ac15483190cc5084e0088069014213bc27484eb0cea0f741248247047a08d40fb841f0656084c020809b017e00dc15d8111000e0004097805588460152020c01100d213bc27483eb0492090c04680410b5d084e008806909de13a41f58249048608f4025808d0b5e0134027862f0cc6064c0cb840508e60fea05bc373002201a427584e909de19d40fe839901820fac1ee8249048608d425a81f308360ddc25f856308b6118427f81bd069e144c0448669014a01ac025808d0b5d010627484ed09de19cc0e3835d09d619d40fe8399018213941f78249048e029428a84f50a16159c04383d5001e010421540b385de12a203ac4ef09d20024002825f04ca19243318075016d019611e8247025613bc27580e1087e0f3c374401189d613a4277867503fa0e6406084ed0ce61394121823d002213d428a8587016601942118395099a18bc23482130331019627484ef047a091c059812f0bde0fbc0328249005a167c421804880cb02cc27784e9048e08f40708065025e00cc2f740658166004427a858709d613a4277867503fa0e64276867309ca090c11e842309460e54266862f08d6066403286628167000c0594213809602920e1c2af079e03820bfc46d038605fa059c4ef09d2004427a80b10cc60fbc12382490092167c28a83eb042602cc148825b076b00bc07040b389d213bc124824307d6012c04885af009a18bc1f782470092167c059847c842713a427784eb0cea07f41cc80c1014902de27484ef07de091c12480490b3e0fac12180910cfa004c2d740b189d213bc1f78247049201242cf85870abe13ac33a81fd073213b433984e507ca11ac1ac84cd084601d4183802f049a0ac4070407589de13a41f582490486012c02780910b5d004627484ef018213b433983ef0492091c28585370c5e01d42d7835d038e021400780490b3e00442ec80b10167035c01685ee8163091c121810480eb0fac1248247048608f411a80750a92023203ac4e909da13bc33980750cd2147406080b1044e070404480730b9e0ed405b40b18af2))) (q (ReplayFast.packedGroup 6 0x117c17c401588ae0c4c17b4013847a090c1f283eb049213a42758013003a012c0268323002a199c05685cd00a218cc0018198809b000402540158096007400986b500060052025c4e909d6092400984ed0cee0fac121804b0b66024402c863300b6199c2378724809713a427583ef048e092402485a3003a13f2023c45b09810076005801c808704e408a401d8012004c39286c509d613a4121823d0039010620c84011075008e22e8828803b1ac40cc817d0c65005600984eb09d213b433b83eb07ca090c11e8199064618cc23786668027010412483e5047a02b427484eb009618cc020824907de0fac12382430026007404882910b66193434180150bb6036c082401d808613ac27484ed0cee00741ae81c7001e1734060846909ca12b42c0856b0a220214034857b0afa15a402080130046115c37e86b1009618cc1f783eb07ba090c11e801905161c24051864d04f60f5419980f30cda03e41a988230325010e27584e909da19dc234801d038e0d7427284ad0af615f42b980130dfa00441f783eb07ca176c0a4801905161c24326827b089a108c15182b10cb5007600983ef07d6007400c828a803b13a4275804b0c6611a427686770022139432682cb06b600742ed8149038a12b42bd857d0ae611342118311079e210c32d401d89d213ac00e85b2804713ac27483eb07ca0c6c0218666802713a427585cd0182010423484ed0cee0044272824907d6090c126805d00461934165835b0e36004c00780550502089c0e081c70a8e153c32085b30b1a15ac046851b0b0201a403b8073094a19b42e883290169004e27584e904920fbc1f582470486024434185b3002601242d1402389d213ac2e683ef07d6008c00c828e804713ac27484ed0cee008c0e281c70bb6009c2d9402389d613a42768677004616cc1ae8287001e0174060804108d2004427283eb07ba1ac438d84ad009e15ec2c086670afa15ac12d85690a22196c04282c9072e01a4193834d0cd9008e143805d008e13ac27484ed0046168c38d8709009a1c9c229847904b600bc32d404d89d613a41f583dd090a0cb41a5866c809713ac27485cd02ea012c02685b280ab0b2c1ad824e809b011c020812d0492090c1f580050121012e020804d0d61011e201804109d613a412483e5047a028403280ad0bea196c01985cc80871ac437e82ff0e350106000801909d613a41f783eb051e193400483048033010400c81910012019200cc04109de13ac27483ef07ca0924123823d015a010c02580e1087e01540238049017213a402a8005003201ac1a1807a8097019427684eb048608f404382650016064c0fc404387ca010411e8249015a015c021804b0112090c11a8065010e06f422984ed080613ac0414087880613b427584590107099423c40438492090c1f5808d047a0f9405684ef09d613a41f7824701c210fc1e786b30d7a010c035800500921a14040858e80d70f3c38e86b309d20fac1f2831b0dfe0bfc2e280330bd1015e02084ef09d60f74124823500ba0194070843f079e1c441c6809b010e02fa025c04103361284025845700ba019407083cf00ae01961f783e5055a0ac420b807480bb100c23d405789de13ac21f8317031605cc0f780648097066c250824904860fac046823d07ca02b40208469002213b427483dd069e012c041806b084e015c2e5805d0b8d01ae27684e90be617ac02ec48b0161015e0cd84a107d60f741a78469008208f41f28249015a090c046804b0106030c27784ed09d613a4272805d00ae19ac027806b0cca1af418d80d7087d020e27584e9099602c4336405d89ca0512025c01109da13ac27484e50b4e16942d885b30b5a037c0fd83990382109c1ab80b309990106123823d014201040958007016d0106050846907de0f941248247047a01740258191000e01040008009025e012415684230862040c03485270296004427684eb09d21394061817f00ae19dc04185a282ff004427684e909ca172c2c98083838e020c2c44057873207f402b4083818613b427584e90ae215cc27a84f70a1a020c1e6835d0cee13e42e5414b802213ac27484e50b1e16942d982cd02960e640fe844d108e094a0a2c1c70905040e1f583dd02060cac1c68277069e042e22983fa82070f74124823505760a4c05f809a80bb028405b805c81bf13b4274850e81af096c13a40b781be002c09640b180d61b0202ec23d014213b4275824704860174097843107f611640c981f904ca04b2052c0a102160fea050c247047a10141fe812e810f13b427583ef07ca0aec14c829f07ea0fe420b827306ea11e203ac4ef09d60ff421d405d848e08f4251812e80ab010c2c980330b2d010e01780310b6d00d636a8727033e1bc2008c4ef09d20f94124823d002217240568001006a13a427780110b9208f41f28249015a010627684eb00be01840fc4035806a13a427783ef048e0924024859f00860f9411e80110b9202b41f586870d5201042d780130c92002415682b1051a105c15d829f012a00ea020c4e909de00442e4823d07ca092402980ac806b08f41f2824909d213bc00885c9015a0644021803500821922021c23d07ca092427484ef0022172405684eb0cea13b4339846b08da110a020c4e909de0fbc12382490092167c1f2823d0022172405686870026014c2d7403589d2) (q (ReplayFast.packedGroup 6 0x10041ba8863028e008c24b849906320c940cd86e702260764043837300ca0caa043c37510c6051c38d88370de1011e27684e9008e0fdc20b886307ca040c1f5801908d2008c18c849706ea051c21a840105360196137824308d208f40ca835d0de21b140bc8620808f105c08b802502060fbc1f583dd048e08f411a8047028204fc09582bb07f609cc13b829f05220bc407c806501da124c1a74047882e13ac2778439004a0064020804702720dd2023c7230542091c11a8409028611a439386c5028e008c378835d02f2094200cc0470e4a02cc04380a508a6115c1f583dd003209cc13b834f00ca035426e86a480cb0fbc12380b900ca00ea06ac0a508a61aaa043c0a508a602cc15d80190d4a1374355407585760502023c417008e01d404380a508a60d6439840a5882e02261fe83fa810f13ac2748247047a11540c884c1014a04aa023c41709da13ac27487350dda1ccc22d8499008e12fc04384970336076442083730e3e0c9441b86d9035e1bd2012c6e700821b140448417004a044408a80a50e4a022408186fd0112105c01283fb022210d414e838d0e46022420b80b3004a0fec0888435053a0454052810307d60f9418c83730222045c38d82fd01fe148c06a8175006a13b4275835a81ff156c2a182fd04ae0a3417240898e4613bc27580250dc610641fd83ff07de0f94156843f022e0ff4020833301de066c1ab87250d8a070c378407388020fea032c01b0091016e2498326804b1c8c01280358896111c0084025804a00d40758051848e090c07f4025804a1bf201ac02507ee13ac27783f9087202cc27684e907d60f9402880130c3600d4011845301120aa438740358e4e0194028802507ee13ac27783f9087201cc154803507ca0f7422c846507261c5427684e90c36004c23685f90e5205ac02d407389da13a430d801307d60f94039845908ca02263808319011101ce3658243046a06ec08486ee80a30144032c45b0e46103420486da80a31c8c032872300a2117c26e840d0db501460128723016601440dc839704ea01cc20686ca80e70fdc27584ef07f2097c21c4065881a1b72028c0b309d6019402883490686067430080730e510146059802507ee13ac27783f9087213b42748051093a09d412f8702833b009439183f709d613bc1fc843901660d240ce84dd0e060aa438c419d8dba1cdc0cf86f880e71c8c01283f709d613bc1fc843907ca0f7426e84b70e060aa41c984450c210196012872307ee13ac27783f9087202cc27683e507ba019401184530662067403984450c2e185425b83290c221bbc1548392833b1bd435f819d0db10ca625b83290d760674369433189da13ac2ff86010e521c6c39286f1096e0ca2032c4ef00ca0cc21aec71b05fa1c921a9c3350e3e0bfc35a433585fa0c0c3574333881a1b52012c33507ee13ac27783f908720d4c199843b022e0a840598377004a0e54349812506ba0e5c13a80f104f209542a284f301a21a321ccc275072f124c193834308cd0e561fb84eb09de0fe41bb843b048e08f41ca80d902550e561fc837983ea0452012c2bb007a0094139437781d60dd642086d4866b0fe41ab833486bb03bc123824302010d6e303860908da17da19ac0b306a60cd415d869286b3102439b4335849a0fac059827307ee13ac27783f908760fbc123823d06ae0cd4095435783de04521a9c24d09de13ac1fb83f908720fbc1f282ac8667114c22a8723066602ca19ac00305210cce00c872909ba1c9a198c4450bf90cb612c85450a8205f42ac816500ba0ba2194c4b910790c9e1f583dd048608d40de8465069d040e1ff8102862f105c14d418988c60622013c02703aa0242188c6970d320fca186c461071e0bda0a8c03f00760544024430785220f6c1a74305833603b20c4c18902e10bbe1c78260859b03dc0d280ec8597081c0a6824a85930bf43b342af85a609ca147c2e7051b09e419282748517131c260822100a90a0618682f684f70c3c17a426188c20be212dc28304e5094e26283f90985093e20487aa849303c4076422981de03ac05d8227839606f20f6c1e303d9084e0bd816083db07b41254211875a084402541fd81ea03aa0fdc1770381071e180817b0a55068617f81a0838705e40e0c161105e03520d1c46303e605c20d0c2e7107e09620c8c4551089062e0e8885482ff139c253417d8a7614d20a5c5770ad9028e20d80a280ab13a402a404f89d6013a0a4c4eb10a101260658048817f031405f414589de1142096c4ef089d02460648090811b03240464103882e20e2079c4eb09b5038627684b281bf13a427140db89da12c206bc4e909c1030e27584d8818313ac26b40b789d6135205ac0b9007502ce384840b0e4502c609c80ee808f13ac2748046815b132439240a389d613a41c8845b097d01ce03986dc81430e3414f408988d6182a043c4eb09d20e2c25f408588da11c2041c391097d01de27784eb002212dc32e40738df20674361406580ca1adc1e881a10d9101ae05c807e80d302e404f406587a2067c0d186b880a313b4274805100ca122424385fa80cb13a427680510112122c3074035848608d40dd80350111017625e84bb0025016e27480130c2612ec301405780c2083402540558776138a028c5ff091a1832027c21109b1013616b839d07e5012e06380ac803b) (ReplayFast.packedGroup 6 0x15bc0b2817b033603b403c80dd05220fec13a8117069d033e03b819f04761a4408c86950d36090406280c7048a03241b980cf0d1202640ec80090002058c03382fb05d215740be8165033609720b1c0c7018a02640ec869102321a541f683f102ea058c299855b05d60c9411540cf833e08ec34580770d22046434a869b027e0a5c1718241018a031c122823301920dcc0bb80cf06020c44002809903b2058c299855b05d60c9413a807b04c604141fd80ed037a045e22986a6819f0ba42b785530aba076428f817d0242058408b819b0492033a11dc0cb018a0c7408186de833f04fc14982970476091c347813f05260a5c123840d0d4504fe06580c500761a8203bc077027e0c740cf413f827e01da0cfc07705820e3403b813f019603140cf810308261b4218ec0cb018a0aec01d42c1871a1c1211dc70b081a1b320cfc077071a1b9209fc38d0d3d01de34e831d0196031401d803907be0fc41228233058204fc1ef80c5018e08ec119870d0e2601dc204809903ee035c38b8465035e067a18ec1090d9e1034389431187da0f7c1f883e706220bfc34f431988b205ba18bc46303be1302178c1d1039203b2172c02303ba06f216cc09905970e8402542c586aa0f641a842af86c20d2a151c36706be09d2146c3d707c60b1213fc129024e008a137c2e7107e095a128c2210782125406f424b850a09d2123c2bb053507060e082af0289054e139827706c20a4207cc15301f207041394243865e0b9a11ec3b9058d08d60e680ec84570a4413a40c3873e030a10dc2d710c20ac208fc113022a048c08f8201826e008a0f6c41f044a086c08a41c7883e0a6c195804d84e609dc1db804c838b0494200844083870eac02541c185ba05120dcc34900f9038624c849f06c603820d0c3c501ad067e1a0849e833b0f1406f419583aa01e200bc081002d046e08d8042832304541008110809b0d84026418b88320fea0bfc39d055905ae15382850069052e20f8147822a046e0758111042a072c08d4143822a046c0884121883e044a08dc1550402008a08cc0c5018e07bc04c410981960314081c139007103fe21d843d04160ea406040f985a6054c0a240e78876035616c814481670d7c056c3bf006902961c5829c8147118c0b84097839e0382043c36301b502161038201046e08b40b881bc80cb0aa418b405b873a0e8c17b401180220b2a028c01103d90136008804c808300440c5403580220fca011c01104950066008811101d603bc09081cb0495004638780110146218a008c6e706ea02cc00883f900320fbc1f58247047a008c01a81130a4a04bc00180d9052203b413a81ad00b500d60f780238022218c22e84530166019439484ed09d60fac1f28243047a021c0568195006a0024028831d01da0e5c13a825f0e4a132401180410cae11bc042404189de13b427580d508de19c421485f0804713bc27580230c4d00d6121801110c6114c11e80b300ca1c3c04380ad032a0fe4089845d0e52006427783ef07d60f9418c82b1053a025c052827505220004020808501aa1324238803481ab13bc27585e708521982052c3ef07ca0064158801108a60fac22e8319048608f404380ad032a1ca42758247064a124c07681050002010405280850992179c01985c2815b004422e84530e52006427784eb07de0fac1f2800b000e000c41982910562010413a8325014a13242f3866108521942052c71f0d6a1c0415181a0810f004400c83ef07d6091c11e8525025e000c06c8291073203b2008c70f0022212c373408589da13ac328864f010a1892041c461109901de1c7809a80eb10740fa8112806b00d4315405d883a0de201ac4270bb9008e2ef84290c59004e298816080231c3c391805d09da13a41fb808300ca004423480a509ba1c9c24c819b092e0c9401a8375028e1bc40e386b1000e047436240118cf200d408b808300ca008c1fb83f509de13b427584e909ca1c9420286c502360464373811302220764008801309ba137c393849901ce111433885d7038a08ac0bf401187ee13b427484270022137425b8727092e1264192819b010d00d6041806500460fdc27684eb09d2218c24c819b006a035438d80a506ea100c20281470dfa1b14378832d015a070201ac023006a1c6a02ec0230e3500d6431808300ca008c27784eb048e08d407f805d01f212dc01a8445089201dc30b80750165017643180ff0106019401184ef09d603e402e84b7088a17b43218107006a185a07cc3f709d213b424b832505d6155c0a580f9085d03fe04183f709d213b44318497064a019401183f505420a741b982eb0aae052c07c8445085903e627684e907ee12640cd8497064a12e404340d58022109400940ad82ea0bec0fc40a5815a004a041c72907ee0fd427584e90105019600c87208047008c0594047871a0a72011c02310c5006600c870e80830d4c38083350df60c04356402588a6022200cc0b302061bf40128417003213bc2758247046a011c13c827304ea0aec0a081430082019421c83fb0542218c2498147004603b4078846906ba1bc4362817904fd01960128247046a011c13c827305760504020814304ea0c9400c846909da13a41fb8863028e008c24c819b0e360d7437886c505ce05e425540478032105c234810309de13b427584e907d60f94023843b07ee)))) (q (q (ReplayFast.packedGroup 6 0x3ee07d80fd00450e4e0b9816f071607fc011407780ee10b2172c077072502b603b80ac823f01dc08f41f180ee07c209bc077026d03ce03b80f2855701dc15540cf80ee033a15fc07705c904c603b8130850701dc15f40a580ee0292100c077040109fe03b8282839b01dc13f414380ee050a0b5c07702d5071e03b81c6829701dc0a5414780ee051a00cc0770031004603b801080a301dc028404180ee010201ac0770069008e03b8022836306c423c4151817a0542035c0b900d601ec0e68090850f0a1c1cb410b8806042a220c41510b110e6154841708710f0620a884e874b116c24d426f85fe09ba1b4c5b5005e1652063c3ff0881031622d807280ef0314063807701350ca606c80ec80e710540394223877e0d3a079c14f01de088c01140db88ca086424040b7816e03cc1be83a50601021e06d808706d20bd20a7c0ed029e03ba06fc0fb026a03aa02ac0df00aa0f04194404982b601221c9c35f074a00d2181c20b0181028e0ef80a285b70b6c156406382ce0c04031809c848b0c2c23941fd826a07f20f8c1c903e20e4c42441e588b205c209bc245058d045620f81e5026e045208fc41f023d0c0623282f6815b02cc05641c58832071214bc41f022106fe16081bf052d0836106809885930b243cd879f06021d82164c30305921d8a181c30305fe1e9a162c2c5069e0d841394481843e05ca23ec1230306044c1fc817088f711940b7412f825e106408a42e185c2051223cc45f02e511de0f7810e88e7115c17b42fd8676024403c40ad86be02b212cc2fd04b1115615d83d2875f104c1d7440d80be070a1d7c0e5063a10343fe827b87da0cc2052c41b0149089e1d7876e83e310740f840c9882e032208dc45704f5010e0588163008611b410a82268113115420a80888213042408d4471849e1eba236c13902120f3423643cb82120f2a237c4090e7911b60b1813908ce050a12cc55d0a8a0962235c2bb04e50dd620d837487a7106c1e9446988122002233c1b5027a03ba228c4531095113e3e284090f850aae20b82aa869710243bf428f85fa0d2c147444d8822112e206882080df020403742ab85660ae401a82ab08930e0414e444786062022222c3810621110e206841110290ec620487d881a70ec440c401382ee058c05880f10336004c069443b857609da067c023019e07ac087443587020a62218c2d702a510be2048794885b0bc400843eb8936125c1f5827687530ea415841d3890211e40e98086885705ec3c6442988521f9a0d0c225034110a620487e4869713cc0be834a884f1f4c1fe87d6884b1d5c1fe875a866b1fec1fe87fe857f0afc15b803485d30ba419a437587220a72098c131026e0dd21f9c7e5081a1e621f8c7a307df1034406431d8faa10343cb404d863a01321f6c2bb063a071a147c55d0a8a0a3a174c2ff07310a861f6879284b3096415082e887db10343c243eb84420682123c33904e9013612382bb00990f4619c83d087cf0c0417443e58f520ff43d643df90160ff440743dd881620321eac40b0fc9083610681128293101420083f707ea0e4403a81f5053a048c0a4426d85fe09b21e9c391053d034e0bb80d287a30fdc2578496866b05dc19a43cf81de072c07543cd835203ba1e5c3f5023704e408d80b0879303ac07781cb02090f1620587f0877706dc076424384fa0bf412143b584fa0bfc121c24304ad07c60f881128767102c40c43b18812206a0a4c149098d0ebe2058776875b09043c543a187ae0f841a643998a86156c147c28f04ad0e5e1a18274872b0fdc1fa81e502e6087408a432386be0c8a1c9c21d00210dc6077822701d5022e0458370871708541c5425d845a08e411b81bd04b902b614f8119015906560d3819501d90e2e10b80ee86eb0dd4011437987ae0f64191437787c60fa4191437583520d7607e80ec811b0734046435b844602fa1acc75d08121d621aac0d30027004c2904353844a035a1a8c4f302fa0b9a1a5c17905cd0cd6291853305cf0b9c06942438a821564121430588161d62173c0f1060a0582136c55d0a8a0b9c136825686670cec13a43318e8a10343ac40b387360e8c14e40a587160294059829e864307bc0b8431f86420f8418f42a186e60a82172c29b009b013414f42a185420a7200cc41900310a0e10a82e482d70a0c0b54147828e03ba064c2a90191052e0a580ee865b04c40fe413f882e04fa194c46505f1029620d80a4864f07bc04f4311883e0a72013c36d004d0b062328172852f11940b84057874e015a027c3ad009d080607680ef01ee03d4100429385e205ba131c39f018109261a48274833b131c129845b0339007622f8173092a00720dfc1c9037d091615180348483102c3c9423b829a04ba119c29105ba0b5c21f422b881a104c3fe419f826608aa0b1c13901d5055e0ab8048827f0aa414e413384ea0b4413b4119853a0b3c14f411785a6051206ec0a1071a0fe417c40cf827604cc01140cb82e207240b940b3859e118402d846104c202cc17b40c980ca0ee414e407780ee0b8c1f383df01920e4c06280c70dc207d404c40c9819e032406580c50826102c36b81030dd5033e1f883df027e032413582c6819304fc14b807705c60fb41ef80c5018e0fc40648373033e08ec34d869102321a540678003000e1a24005831105d215740be809903b2) (q (ReplayFast.packedGroup 6 0x32c06d80108047104405182210046093c055c1330272058c1e4815508ed028e1108023049e021e2328133021a058c09b81ab010e03ea011c411004502862328478810f0dfc0ee80ab0139008e0dd8087049e0884232813302de08c419b8023007a01dc1428479001900f61108465026605bc0d581a5046208ec01e827f030205c2043c0a30441015620487d4804710440118055010b105c050405580461e8c1108465026608c416080df038204dc19f81ab07c60212011c221049e11940998023026e0aec1bd82108047119409982310582037c09b81a503560f8c0638023010e06141be8054810f06041858086844311341168133044206f43d7422d889a04cc1168220814304cc15d80a0845b093c0dec0330272058c0588003079e06f410f803e80c30bbc1c7830d013a01841d38322844b08ec22b8133071a011c09b828510a611ca110c3b10fa906ee099804d07f206ea09bc1370545053620b804c80b3091c1128058826f0cfc19b813304420a12099c14d026605341c6804704960374116813705e5092e0a68047071a0cdc19f8219075600d415982d704e509160ea808e846710243e5414d829a0d04408414d88122032099c13307f20e340a641bb815a011c1c682a307f60bdc19f82950375074e22e83fa83a3205c204881283171fb420487ee8307008c0c18170825b0aa4096414d872e21b2063c3d703a1017e15480c680930724024404f88121fc2008c46503de0c8400883270132062c176804f0412017c0e9819882570d2c3be4085810a016c0e8843e810b0214095814d052507461cf82e50601016602c837f061101de0d5818505220f8c16b82dd048a05c4181823300ee07440754245834a077413f80c1087e05540a680ea830b101c0c2423b86fe0912035c00900d5089615b825a83d30ebc1f740b785b2027a051c2ef071e00740d1886f03e6018c05b81c90332134c05141cb85620f5c163407587220dd40fa805d00ea08ec16a822504a505ae0b9816b0665064601a833b0495050e26781988067058c05881cb006606f2021c163008602c409c81a70366050a0c2c42107f5006620c8139016206440198018808b069411881e908c20614011803d06fa0a0201ec33f066e00d41288135008a00f200bc501002d0a161428274835f117c0d7816e850b09441394133868604cc4124283853a04641d44263876e1162128c3370505064e0c9847e829f0efc0a782c2837706ec1394221851200d204bc497012e127a063c417018d083e1698064825b0ffc20b8221027e04b421e41e5856a0a12096c20f04c5045e08b80650259011e1c680470532209c0f2423188ca0a8a116c39d07460bca097c12f006a084602d829883cb0aec1704115822a008a0c6c1df00cd05b61a2816c82e70a9c152414f867600d2097c385055900ce10e8215046208b4097810e806306340f2402d805a164401885be805b00b4019859c821b11940a780ef02e604341fd41df82ea0d5205bc46302e609441294055845a077c02a8252814702dc10580a283ff07cc0d183750722103404e41f9842202720e7c3df07ea109c21283cb009a0f94209833480230fdc1fa83950021021e23282f508f607e40e78491010d05be0ff816e842f085c216423b841e10dc11d429381f603aa0a7c14f07ee0a4c1c94285857a00d2123c285066e09d211ac285048d07560ea823485fb03bc1e783c9046206f217cc187040107b60f680d6855b0dec01a41ff83fe05ca03fc2fd00fd0a2e0db807e832f07240cb415187b605420e8c1d10b0908861ff843883b7076c23e41e7873a12020ddc367074903e607c80ea836b127c24c83a1078e0f0c1b1803482db0ce401a416982d205dc0bc877082d310ac3af404980920a2c10a81ba814f0f841f482ac80b30c241c38034802307bc1ab8011022500e60d680b9032a01e4053805903ce008c0b4813502b600e202cc05902d9029e05381dd0131061e0da81a9004506060c08187004500761c7830d034607cc437847504a6088400e805485c30e34023829907f20ae415982f705f208641af83a70069057e0af82e0847f038c003823e881b082420643c787b60fa41a642a5854a00d21a0c45d06810b0623d81ff05810b7e159825a826f0ae4159813683ff07fc1c5814f05bd06160c280a286130be417b833f061200d21dcc46f0e7d0e6e15382a5057205ac123803485bf0bc401142d185a20b7c01d422384ea088c139433d878e00dc1ad4319831a0c62074c0f7035203a2048c079067a02420cbc1bd045a065a1a0c34105470be4099c2f504ee04cc1dc839b054600d2240c3b9059e00d20b4c13501d1059e04f809b0406070a024c16702d20a2a01fc039009200fa10cc09b0432027202bc30d071e01d40fa8057013902b61fb838d015a0be223cc37f050102b61fb83f5071a02b417b401182e2032c00841f188c621bc0f8832088b30d8401a442d840a008a1ecc45706260bd21b7c3f50a51075e0eb836f011d086610c80be874b0e8c16b803485ab107c1e9839103ea06720f5c32d004607ac08f404985aa01221cbc11906860aec15c82f3016604da1b5c34504ed05660ac8144847f08e411f819680c70e3c437806303450d2605c807a81fb06dc1a480fc86a707bc0b9420d83c2083207ec27501de03b4010819f07b20dac1d283530939) (ReplayFast.packedGroup 6 0x1efa015c3dd008601aa011c01b0022017a00dc01b0046016c22a87c68047006c02d8023017a0194011c06b00461efa012c1e300a2061c1ae402380461fe41d98023875a008c00d806b0fbe106c3dc8031004a108c0448803081220140e78858804b00ac012403182f20d4412c402b8002106c1c883d306ea046415883e1016602a404d8583006e091407580ef00ce03c40cd81de804b003406f841b07220214043802501760f3c149845b00a2027c2634025810a021c05c82288047006c20d802310b2099c1ba4023803600140048087004500861d987f88027004c113401f80d61f0200dc01b003e010403b401f8036007c3fc81af0079007e1d680210036000401c81af0082007c0158135004a113c01d840f0e7e090c3ee402b803e000401c81af008203ac077803f01e2066c057844f02560cbc03885070a3e20ac068802b04aa09f41dc40258062022c18c401f801201043dc80090789006e00d801f0272052c403401f8f9a006e012801b07da1f8401280210002006c023803302720f3c08483f900a600fc0b183c902aa043c04981d901e202c40cd83ed003e059429983990f1e0bec0c64053811e075c1b283ea803f0084012801b07da00243f5401b8f8e007c01080250002053415d843b003609cc0298373070205b416880950f6a10ec19c8245057609cc13c832500121e1c17585530aba147c415817d05ce05d403382fb04ae1eea029c00904360a6200fc0210012009400080fd00a6007a012c02507aa1f7a012c021004a01e409c800100b211b41e684190162058c0cd80f1020a055408781d902ca14b428f87fd0482045c068405980f2008400080588047008c05c803e80f31f54012c021000203e4023802508da107c20587f4804b03e409c802381de0dc410f803e8043008c0208139029600843f18021004604e40a58079004a1dd203cc13902961e42010c0210046010409c814b0fc100860108025004604e40a58772804b004c011c7cd0046009403bc1af0156007a011c7c7004a0aec139827908760c94011801b01821da413780770f61008e010879280370aec1398023003602d4029c2bb04e610ec03c8052804b00943e3403b881600ea035c40b0fa9017e02f84690ff90096012806b017b1ff40d784688117069413f406b804a01960d7805f8816103c410403d8816040a01dc40f0f05009607c87c301f2090401d8417007a009402f806b076500f607c87e501a600ec01e824101f21fc40868226807b105c00280c90552019402f80db01c200f406e403b848203e43e7803b00d71f943de810d0eed00ee07c87b701f209043e780fb000a00ec035837301161dac0bb83510aba0bac1f3832f0f01022e07d846701f20904035838901ae001401d810b025e031c11b811d019501ae002803b08ce01ac05e80d7025a036c14f829d006e099c132825f01de022c1fd412d87f204b2097c453025b06d408ec19b044e07ec08bc11d103d038620180e0821b05dc1a8826c8207103c40e40fb81f2103c3ed403d855e00f207cc40b0f81038618a826881bb0bf412e813d006e031a06dc0db057a07940b9844881b705440b9829a81970fe406b849901c2127c257834c811706a424784930115027e10281f880d7027c04d820300d5031e0fb80b68043008415040c185be097c21a816c816b09dc0a882c4804300840d7842e815706bc026843b05760fe4139802302de0d8400d81ad02a20d3a050c20b0285010609c804107f20d5a048c0f902ba070201dc0b9036e0a2c0ca809080431e1c05083ad00420a8420f8005081200ec3ca40a181420032051c3d108a101f60ea833b034e01f2050c3ad0f0e0a843c782df0296071c15c80a1067a028c1c08035046a10ba051c167062102860e382b905be05ac1888381032101e616f827704e60cec1a3825f086a00d2029c0b900a60b441c08262802f03c400b404182720d4c1908477035601040b1406986220cac08c81ca8087107c0214053817201a42c1820303ee003410a805300f1021e1e98037010b0dd41c8816680bf04fc0968381041e045c0ac82390182017a03dc1b7037101de3a6876d00261eea035c38b03ed016e20e810880b306f40b181390792056c05c8102807f00fc075404f81120b22023c163027202e401f404583c2043a010c7e10006001401083f10f1e00043f582e90ee500ee084814701fa04c4106835b067a0daa011c011016a09dc01d80bd058900860088806803f08cc3e44011868211341a0802308e209340228011068609d413b81330042007c075803700f5008e0118045026600441a1824700d501160088343026609d40cf803d86da0d22011c011050e0d043f98011050e013a008c341044204cc008846500b100462268011044200f4011804501561eba008c221007a08c40f88003002100f6011803d000e031c40840458266088423280a30f5d00f602d800d00b60884099803d010a0284023821b050900f622181bb00b6003401187af04420114118833708ca04cc0b7805b007a11e403b8284808b1194099804502dd016e1108465010e011c02d8136810f008c3e5403d804600f422587ae8023021c00840238822008c12781330442119405140c782660aec06e833f066e0884232813305760894097838d06ee0c02051c2cd02de07f413f81ab0305004623281ef037e))) (q (q (ReplayFast.packedGroup 5 0x4400d80c5005a062c008801b0252022400e802d063e0dd406280130106005404783e107d2012c0ab8023032e16e4312802f0b31008e008832900350056008801b0252004c00a80ed01ee01fa006c05d001a001c018801a801b1054006885900bd003601683fd0802006c011803b001a018406f8024805b00dc1ff802d07e21104011402d805a031401e402d80f20ffc014c44100bd007623183c1003a018c0f98189003607fc1f8401d834621bc0e48073080210541fe8199040e082400e801b063e00a4219815f03d2013c0164029882a00740398401003600cc1c181a310de07241fe8199047204040508317040e07fc23181f3087e05fc16d80a703ce0b5c024801b036212540468271005207a4049407390de105423181a3039201cc050801d0036012420a861c80e7118c0394033882a118c0f984c709a2134c02581f30139007623181f3003a0e3c01984c680bb08ac02e40958022014c02e40938e721e943d0879d0eca0ed43bc4035813a00d404c408f833e0c1c02340678802019a02bc41700ad019e19681250832044c0888067010a085a045c08b01d901fe079807e811700ec20080eb043a0504093823e810f10c4139408581ee0bc4071408385fe111a03cc01100ef002c00d4015834e0052002c2b1000901c619681db059a045202bc32d024a100414b812100ce085c07b80e3031e015a033c401024a039c0e2405b807611b4011403388c200cc1bb82f68067118417b826106f20b92016c02d06d2178a00ac1b30399004e00880030035002601580410075001614e823d0535000602d8065019a006c008802b0fbe00cc0b180f10162066c066801b0796004409c802b000200240028067079e006c22e830f02360f2424882390325000601980cd00560004066801b002200640b180f10162066c236841f0796020c09c800d00260d540bc87f68027006c18983d9002a12441e4836f0472030a000c001019a006c008801280cf05a41aa40658f4609ec02ec7ab08161e8202dc0cd004600f202cc41f03ea0f4c1c8805d050601a409d819c80af03fc0a280d507c60c0c0e24053802208aa023c011044500fe1e287e8807b11342384019803200ea019c0cd006500ae015803a8047008c01d401b803600ee01981af06b100d61de80be80670c143a187510e9600cc3a98759006a1d1c0088755038e0ae4159814b0342093414784090eba03f401e803b0eb500f61748740806b00f43a4874f05be071c15c803506b100f63a6874705be071c15c84090eba00d611a839b088a00d201dc0a3006a0e04054821880730a340a7403785520dd2019c74700ea1d4a018c057014a) (ReplayFast.packedGroup 4 0x3420f800700260084006c007083e00bc02d4007883e016c00e80ad046e00640694005804a001c0028029007d001e1718076800b0b8c00d801d000e00ac200814900620934014841f00d20e241c081ed000a0fa4171801b080a0fdc1e3809700bd001e01882e30036007411b822f049a00a420f8007001a015c03482cb006600b401a8107010900b6171802d003500ce171801b00520074074805e80630b8c00d8071008500be003814b083e0afc00e82370056021419e8107016d00a6171801b005200b600e802b846e069c100402985c6006c0a5841f057e0cf420f804d041a00641ac4025804a0172006c00d00b1009619883ed07e100760f581e1023d006619682f8802b048c022401383a6017a006c1e9002a00741358013001a0fca00ac05d0027039400e80130802006c0158019002200343d9401380521104009801d085100360068015002603141f880750f2d0056006803d00270054008801b0802105400982390252134c0734013805a004400d80c5004a004c0438067011200740e1802f0722053415582b9013a022c10c807d01ea0142017c087059e029c0bf8291008e067c2c18038804b0044011c00700350056008801b000e004400d8401002a024442f401586ea004400d80c501121dcc00a817b03a100561ba877306ea)) (q (ReplayFast.packedGroup 3 0x5400d801100320074009800f0102002c00f814d057610ec0268153064a0ce41fa83e308d6086c14c82d106360dcc13c80af004201b407680170a0d008600383250336124c248806f0a1214bc2aa821302c205d423f82eb0fa1007e00680e500021f1a00ec00d01ca00043bd401984920eec013807a802b00340728001003d004e00680e500021da4008c007004600360f48009800a1e5a003c009000e01aa004c0110f82001e0298000800b07a4000c065000a001c00d803b0012004402080010f11001e032800d000e0cb41e58139002a0214067400d80ca001c06c8162800f1d4c002c005000e1e940028095000f) (ReplayFast.packedGroup 1 0x1418e80e500aa00243ec81af0f6a000c00680e500021d1a001c007001a006c0058003001a0394000873a8017001c00680e50002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15190 : (runProg 6 (evenMask 217) (s15190,get4 s15190 0) p15190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h5 h6 h9 h50 h51 h52 h57 h66 h67 h70 h77 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u7 := (R u6 (R u5 (R u1 Z195 1) 5) 6)
  have u13 := (R u6 (R u5 (R u1 Z199 1) 5) 6)
  have u21 := (R u6 (R u5 (R u1 Z200 1) 5) 6)
  have u37 := (R u6 (R u5 (R u1 Z201 1) 5) 6)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s15190 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R Z7785 u52 52) u116 116),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R u96 Z1547 96),(R u113 Z2555 113),Z5530⟩,⟨Z567,(R Z1844 u52 52),Z2997,Z6004⟩,⟨(R Z1037 u116 116),Z2146,Z3351,Z6560⟩,⟨Z1337,(R u77 Z2330 77),Z3863,(R Z7392 u119 119)⟩⟩,⟨⟨⟨(R u66 Z183 66),(R (R (R Z7838 u52 52) u116 116) u119 119),(R u66 Z183 66),(R u66 Z183 66)⟩,(R u96 Z1605 96),(R Z2731 u119 119),Z5610⟩,⟨Z671,Z1924,Z3055,(R (R (R Z6146 u7 7) u52 52) u116 116)⟩,⟨Z1125,Z2187,Z3493,(R (R Z6656 u52 52) u116 116)⟩,⟨Z1376,(R u112 Z2378 112),Z4902,(R (R Z7599 u52 52) u116 116)⟩⟩,⟨⟨(R u6 Z366 6),(R u96 Z1653 96),Z2785,Z5707⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z2024 u119 119),Z3153,Z6288⟩,⟨(R Z1198 u119 119),Z2229,Z3637,(R (R (R Z7047 u7 7) u52 52) u116 116)⟩,⟨(R u32 Z1420 32),(R u112 Z2433 112),Z5164,(R (R (R Z7654 u21 21) u52 52) u116 116)⟩⟩,⟨⟨(R u66 Z503 66),(R u66 Z1753 66),(R u113 Z2936 113),Z5848⟩,⟨Z927,(R u112 Z2076 112),(R Z3261 u119 119),(R (R Z6462 u21 21) u37 37)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u112 Z2273 112),Z3710,Z7217⟩,⟨(R u77 Z1500 77),(R u112 Z2477 112),Z5453,(R (R (R Z7706 u37 37) u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z7800 u37 37),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u96 Z1557 96),(R u51 (R u49 Z2586 49) 51),Z5570⟩,⟨Z593,Z1851,Z3006,(R Z6102 u7 7)⟩,⟨Z1072,Z2167,Z3424,(R (R Z6580 u52 52) u116 116)⟩,⟨Z1341,(R u77 Z2336 77),Z3875,(R Z7531 u37 37)⟩⟩,⟨⟨(R Z192 u67 67),(R u32 Z1636 32),Z2750,Z5624⟩,⟨(R u77 Z704 77),Z1956,Z3075,(R Z6160 u7 7)⟩,⟨Z1139,Z2201,Z3512,(R (R Z6672 u52 52) u116 116)⟩,⟨Z1395,(R u112 Z2388 112),Z5001,(R (R Z7618 u52 52) u116 116)⟩⟩,⟨⟨(R Z405 u70 70),(R u96 Z1657 96),(R u51 Z2804 51),Z5785⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2044 48),Z3163,Z6408⟩,⟨(R u32 Z1219 32),Z2235,Z3653,(R (R (R Z7114 u7 7) u21 21) u119 119)⟩,⟨(R u96 Z1440 96),(R u48 Z2457 48),Z5189,(R (R (R Z7663 u21 21) u37 37) u119 119)⟩⟩,⟨⟨Z512,(R Z1759 u97 97),Z2946,Z5859⟩,⟨(R (R Z984 u81 81) u115 115),(R (R (R Z2108 u9 9) u33 33) u57 57),(R u112 (R u96 Z3300 96) 112),(R Z6476 u21 21)⟩,⟨Z1284,(R u112 Z2280 112),Z3760,(R (R (R Z7232 u21 21) u52 52) u116 116)⟩,⟨Z1505,(R u112 Z2481 112),Z5493,(R (R Z7735 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R (R Z7806 u37 37) u52 52) u116 116),Z158,Z158⟩,(R u96 Z1561 96),(R u51 (R u49 Z2590 49) 51),Z5577⟩,⟨Z617,(R Z1870 u116 116),Z3035,(R (R Z6122 u7 7) u21 21)⟩,⟨(R (R Z1091 u69 69) u81 81),Z2171,Z3437,(R Z6612 u37 37)⟩,⟨Z1353,(R u77 Z2341 77),Z4761,(R (R Z7542 u37 37) u119 119)⟩⟩,⟨⟨(R u6 Z263 6),(R u96 Z1645 96),Z2770,Z5651⟩,⟨(R (R Z745 u7 7) u13 13),(R Z1976 u70 70),(R Z3103 u116 116),(R (R Z6212 u52 52) u116 116)⟩,⟨Z1175,Z2205,Z3559,(R Z6700 u119 119)⟩,⟨Z1402,(R u48 Z2403 48),Z5055,(R Z7633 u21 21)⟩⟩,⟨⟨Z478,(R (R Z1733 u33 33) u50 50),(R (R Z2891 u116 116) u119 119),Z5800⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u112 Z2061 112),Z3192,Z6422⟩,⟨(R u96 Z1235 96),Z2239,Z3660,(R (R (R Z7139 u7 7) u52 52) u116 116)⟩,⟨(R u96 Z1450 96),(R u48 Z2465 48),Z5312,(R Z7670 u21 21)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z1812 u97 97) u115 115),Z2965,Z5869⟩,⟨Z989,Z2121,Z3318,(R (R Z6512 u52 52) u116 116)⟩,⟨(R (R Z1305 u73 73) u81 81),Z2292,Z3827,Z7262⟩,⟨Z1510,(R u112 Z2485 112),Z5506,(R (R (R Z7755 u52 52) u116 116) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),(R (R (R Z7819 u52 52) u116 116) u119 119),(R u66 Z178 66),(R u66 Z178 66)⟩,(R u96 Z1601 96),(R u113 Z2714 113),Z5583⟩,⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R (R Z1919 u69 69) u97 97),(R Z3047 u115 115),(R Z6132 u7 7)⟩,⟨Z1108,Z2183,Z3456,(R Z6624 u37 37)⟩,⟨Z1359,(R u48 Z2364 48),Z4831,(R (R Z7582 u52 52) u116 116)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u96 Z1649 96),Z2781,Z5692⟩,⟨(R u77 Z761 77),Z2014,Z3109,Z6252⟩,⟨Z1186,Z2223,Z3566,(R (R Z6812 u52 52) u116 116)⟩,⟨Z1407,(R u112 Z2429 112),Z5120,(R Z7643 u21 21)⟩⟩,⟨⟨(R u66 Z499 66),(R (R (R Z1737 u2 2) u33 33) u50 50),(R u113 Z2928 113),Z5815⟩,⟨(R u66 Z921 66),(R u112 Z2070 112),Z3208,Z6440⟩,⟨(R u96 Z1242 96),(R u48 Z2254 48),Z3703,(R (R (R (R Z7159 u7 7) u52 52) u116 116) u119 119)⟩,⟨Z1466,(R u112 Z2473 112),Z5414,(R (R (R Z7676 u21 21) u52 52) u116 116)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z1818,Z2993,(R (R Z5930 u52 52) u116 116)⟩,⟨Z1018,(R (R Z2135 u73 73) u97 97),Z3335,Z6532⟩,⟨Z1316,(R (R Z2320 u13 13) u37 37),Z3859,(R (R Z7326 u52 52) u116 116)⟩,⟨(R u32 Z1532 32),(R u113 Z2515 113),Z5520,(R (R Z7776 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z7791 u119 119),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R u96 Z1548 96),(R u113 Z2556 113),Z5541⟩,⟨Z588,Z1845,Z2998,(R (R Z6008 u52 52) u116 116)⟩,⟨(R Z1040 u116 116),Z2156,Z3392,Z6564⟩,⟨Z1338,(R u77 Z2331 77),Z3866,(R Z7393 u119 119)⟩⟩,⟨⟨Z185,(R u96 Z1606 96),Z2734,Z5616⟩,⟨(R u6 Z689 6),(R u6 Z1943 6),Z3056,(R (R Z6154 u7 7) u119 119)⟩,⟨Z1126,Z2188,Z3495,(R (R (R Z6660 u52 52) u116 116) u119 119)⟩,⟨Z1380,(R u112 Z2385 112),Z4903,(R (R (R Z7606 u37 37) u52 52) u116 116)⟩⟩,⟨⟨(R Z378 u7 7),(R u96 Z1654 96),Z2786,Z5748⟩,⟨(R u48 (R u32 Z796 32) 48),Z2025,Z3154,Z6292⟩,⟨(R Z1199 u119 119),Z2230,Z3639,(R (R (R Z7089 u7 7) u52 52) u116 116)⟩,⟨(R u32 Z1426 32),(R u112 Z2434 112),Z5176,(R (R Z7656 u21 21) u119 119)⟩⟩,⟨⟨Z504,(R u66 Z1754 66),(R u113 Z2937 113),Z5849⟩,⟨(R Z931 u81 81),Z2083,(R Z3262 u119 119),(R (R Z6464 u21 21) u37 37)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u112 Z2274 112),Z3733,Z7220⟩,⟨(R u77 Z1502 77),(R u112 Z2478 112),Z5474,(R (R Z7708 u37 37) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R (R (R Z7803 u37 37) u52 52) u116 116),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R u96 Z1558 96),(R u51 (R u49 Z2587 49) 51),Z5571⟩,⟨Z612,(R Z1865 u116 116),Z3009,(R Z6114 u7 7)⟩,⟨Z1077,Z2168,Z3433,(R Z6586 u119 119)⟩,⟨Z1342,Z2338,Z3878,(R (R Z7533 u52 52) u116 116)⟩⟩,⟨⟨(R u6 (R u5 Z257 5) 6),(R u32 Z1642 32),Z2754,Z5634⟩,⟨(R u77 Z707 77),Z1958,(R Z3077 u52 52),(R Z6164 u7 7)⟩,⟨(R Z1142 u70 70),Z2202,Z3515,Z6680⟩,⟨Z1397,(R u112 Z2389 112),Z5028,(R (R (R Z7619 u52 52) u116 116) u119 119)⟩⟩,⟨⟨Z459,(R u96 Z1658 96),(R u51 Z2805 51),Z5787⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2047 48),Z3167,Z6412⟩,⟨(R u32 Z1221 32),Z2236,Z3654,(R (R (R Z7122 u7 7) u52 52) u116 116)⟩,⟨(R u96 Z1444 96),(R u48 Z2458 48),Z5191,(R (R Z7665 u21 21) u37 37)⟩⟩,⟨⟨Z522,Z1765,Z2958,Z5861⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z2109 u9 9) u33 33) u57 57),(R u112 (R u96 Z3306 96) 112),(R (R Z6478 u21 21) u119 119)⟩,⟨Z1287,(R u112 Z2285 112),Z3763,(R (R Z7234 u21 21) u119 119)⟩,⟨(R u77 Z1506 77),(R u112 Z2482 112),Z5498,(R (R (R Z7742 u37 37) u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z7812 u37 37) u119 119),Z159,Z159⟩,(R u32 Z1578 32),(R u51 (R u49 Z2591 49) 51),Z5580⟩,⟨(R u77 Z647 77),Z1899,Z3041,(R (R Z6124 u7 7) u21 21)⟩,⟨(R (R Z1093 u69 69) u81 81),Z2172,Z3451,(R (R Z6614 u37 37) u119 119)⟩,⟨Z1354,Z2342,Z4767,(R (R (R Z7553 u52 52) u116 116) u119 119)⟩⟩,⟨⟨(R u6 Z267 6),(R u96 Z1646 96),Z2772,Z5652⟩,⟨(R (R Z746 u7 7) u13 13),Z2004,(R Z3104 u116 116),Z6216⟩,⟨Z1177,Z2207,Z3560,Z6704⟩,⟨Z1403,(R u48 Z2405 48),Z5056,(R Z7634 u21 21)⟩⟩,⟨⟨(R u66 Z496 66),(R (R Z1734 u2 2) u33 33),(R u113 Z2921 113),Z5801⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u112 Z2064 112),Z3193,Z6424⟩,⟨(R u96 Z1236 96),Z2240,Z3697,(R (R (R (R Z7146 u7 7) u37 37) u52 52) u116 116)⟩,⟨(R u96 Z1452 96),(R u48 Z2469 48),Z5362,(R (R (R Z7673 u21 21) u52 52) u116 116)⟩⟩,⟨⟨Z544,(R (R (R Z1814 u67 67) u97 97) u115 115),Z2982,Z5870⟩,⟨(R Z1015 u52 52),(R (R Z2131 u73 73) u97 97),Z3328,Z6516⟩,⟨(R (R Z1306 u73 73) u81 81),Z2295,Z3828,(R (R (R Z7266 u37 37) u52 52) u116 116)⟩,⟨(R u77 Z1511 77),(R u112 Z2487 112),Z5507,(R (R Z7757 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z180 66),(R (R Z7821 u52 52) u116 116),(R u66 Z180 66),(R u66 Z180 66)⟩,(R u96 Z1602 96),(R u113 Z2724 113),Z5585⟩,⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R (R Z1920 u69 69) u97 97),(R Z3049 u115 115),(R Z6134 u7 7)⟩,⟨Z1113,Z2184,Z3460,(R (R Z6632 u52 52) u116 116)⟩,⟨Z1360,(R u112 Z2375 112),Z4848,Z7590⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u96 Z1650 96),Z2782,Z5697⟩,⟨(R u77 Z764 77),Z2016,Z3115,Z6268⟩,⟨Z1188,Z2224,Z3613,(R (R (R Z6823 u21 21) u52 52) u116 116)⟩,⟨Z1408,(R u112 Z2430 112),Z5137,(R (R (R Z7646 u21 21) u52 52) u116 116)⟩⟩,⟨⟨(R u66 Z500 66),Z1749,(R u113 Z2930 113),Z5816⟩,⟨(R u66 Z923 66),(R u112 Z2071 112),Z3210,Z6444⟩,⟨(R u96 Z1244 96),(R u48 Z2259 48),Z3704,(R (R (R Z7160 u7 7) u52 52) u116 116)⟩,⟨Z1497,(R u112 Z2474 112),Z5417,(R (R Z7683 u21 21) u119 119)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z1819,Z2994,Z5942⟩,⟨Z1021,Z2136,Z3337,Z6544⟩,⟨Z1317,Z2326,Z3860,(R (R (R Z7337 u21 21) u52 52) u116 116)⟩,⟨(R u32 Z1534 32),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z5526,(R (R Z7782 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z7794,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u96 Z1549 96),(R u113 Z2557 113),Z5558⟩,⟨Z590,Z1846,Z2999,Z6012⟩,⟨(R Z1041 u116 116),Z2159,Z3394,Z6574⟩,⟨Z1339,Z2332,Z3868,(R (R Z7495 u52 52) u116 116)⟩⟩,⟨⟨Z186,(R u96 Z1607 96),Z2748,Z5618⟩,⟨(R Z694 u13 13),Z1951,(R Z3073 u52 52),(R (R Z6156 u7 7) u119 119)⟩,⟨Z1128,Z2189,Z3496,(R (R Z6664 u52 52) u116 116)⟩,⟨Z1388,(R u112 Z2386 112),Z4920,(R (R Z7612 u52 52) u116 116)⟩⟩,⟨⟨Z389,(R u96 Z1655 96),(R u51 Z2792 51),Z5773⟩,⟨(R u112 (R u96 Z813 96) 112),(R Z2027 u119 119),Z3155,(R (R Z6380 u52 52) u116 116)⟩,⟨(R u32 Z1209 32),Z2232,Z3641,(R (R (R Z7101 u7 7) u52 52) u116 116)⟩,⟨(R u32 Z1431 32),(R u112 Z2435 112),Z5177,(R Z7658 u21 21)⟩⟩,⟨⟨(R u66 Z505 66),(R u66 Z1756 66),(R u113 Z2939 113),Z5851⟩,⟨Z936,(R (R Z2105 u9 9) u33 33),Z3264,(R Z6466 u21 21)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u112 Z2275 112),Z3756,(R (R Z7221 u52 52) u116 116)⟩,⟨Z1503,(R u112 Z2479 112),Z5480,(R (R (R Z7719 u52 52) u116 116) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u70 70),(R (R (R (R Z7804 u37 37) u52 52) u116 116) u119 119),(R (R u66 Z87 66) u70 70),(R (R u66 Z87 66) u70 70)⟩,(R u96 Z1559 96),(R u51 (R u49 Z2588 49) 51),Z5574⟩,⟨Z614,Z1866,Z3018,(R Z6116 u7 7)⟩,⟨Z1083,Z2169,Z3434,(R Z6602 u37 37)⟩,⟨Z1343,(R u77 Z2339 77),Z3881,Z7536⟩⟩,⟨⟨(R u6 Z261 6),(R u96 Z1643 96),(R (R Z2756 u50 50) u53 53),Z5648⟩,⟨(R Z723 u70 70),(R Z1972 u70 70),(R Z3078 u52 52),Z6196⟩,⟨(R Z1145 u70 70),Z2203,Z3553,Z6684⟩,⟨Z1400,(R u112 Z2390 112),Z5046,(R (R Z7620 u52 52) u116 116)⟩⟩,⟨⟨Z471,Z1712,(R Z2866 u52 52),Z5788⟩,⟨Z883,(R u48 Z2050 48),Z3184,Z6414⟩,⟨(R u96 Z1229 96),Z2237,Z3656,(R (R (R Z7131 u7 7) u52 52) u116 116)⟩,⟨(R u96 Z1445 96),(R u48 Z2461 48),Z5192,(R (R (R Z7667 u21 21) u52 52) u116 116)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R u51 Z1773 51),Z2959,Z5862⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z2110,(R u112 (R u96 Z3309 96) 112),(R Z6484 u21 21)⟩,⟨(R (R Z1301 u73 73) u81 81),(R u112 Z2286 112),Z3813,(R (R Z7251 u52 52) u116 116)⟩,⟨(R u77 Z1508 77),(R u112 Z2483 112),Z5504,(R (R Z7744 u37 37) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z7813 u37 37) u119 119),Z161,Z161⟩,(R u96 Z1599 96),(R u113 Z2712 113),Z5581⟩,⟨(R u77 Z648 77),Z1900,Z3044,(R Z6126 u7 7)⟩,⟨(R (R Z1094 u69 69) u81 81),Z2176,Z3452,(R Z6620 u37 37)⟩,⟨Z1355,(R u48 Z2360 48),Z4806,(R (R Z7555 u52 52) u116 116)⟩⟩,⟨⟨Z335,(R u96 Z1647 96),Z2779,Z5671⟩,⟨(R Z747 u13 13),Z2007,Z3105,Z6224⟩,⟨Z1180,Z2209,Z3561,Z6708⟩,⟨Z1404,(R u48 Z2408 48),Z5095,(R (R (R Z7637 u21 21) u52 52) u116 116)⟩⟩,⟨⟨Z497,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u113 Z2924 113),Z5813⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u112 Z2065 112),Z3206,(R (R Z6428 u52 52) u116 116)⟩,⟨(R u96 Z1238 96),Z2241,Z3699,(R (R (R Z7152 u7 7) u52 52) u116 116)⟩,⟨(R u96 Z1456 96),(R u48 Z2471 48),Z5381,(R (R (R (R Z7674 u21 21) u52 52) u116 116) u119 119)⟩⟩,⟨⟨Z545,(R (R (R Z1815 u67 67) u97 97) u115 115),Z2991,Z5871⟩,⟨Z1016,(R (R Z2133 u73 73) u97 97),Z3331,Z6524⟩,⟨Z1307,(R (R Z2317 u13 13) u37 37),Z3830,(R (R Z7268 u37 37) u119 119)⟩,⟨(R u77 Z1512 77),(R u113 Z2507 113),Z5508,(R (R (R Z7770 u37 37) u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z181 66),(R Z7828 u119 119),(R u66 Z181 66),(R u66 Z181 66)⟩,(R u96 Z1603 96),(R u113 Z2725 113),Z5586⟩,⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R (R Z1922 u69 69) u97 97),(R Z3050 u115 115),(R (R Z6138 u7 7) u37 37)⟩,⟨(R u6 Z1114 6),Z2185,Z3462,Z6636⟩,⟨Z1374,(R u112 Z2376 112),Z4869,(R (R Z7591 u52 52) u116 116)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u96 Z1651 96),Z2783,Z5704⟩,⟨(R u77 Z765 77),Z2018,Z3121,Z6276⟩,⟨Z1191,Z2225,Z3616,(R (R Z6825 u21 21) u119 119)⟩,⟨Z1409,(R u112 Z2431 112),Z5156,(R (R Z7648 u21 21) u119 119)⟩⟩,⟨⟨Z501,Z1750,(R u113 Z2933 113),Z5833⟩,⟨(R u66 Z925 66),(R u112 Z2073 112),Z3222,Z6448⟩,⟨(R u96 Z1245 96),(R u48 Z2261 48),Z3706,(R (R (R Z7161 u7 7) u52 52) u116 116)⟩,⟨(R u77 Z1498 77),(R u112 Z2475 112),Z5436,(R Z7685 u21 21)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z1822,Z2995,Z5964⟩,⟨Z1023,Z2144,Z3339,(R (R Z6548 u52 52) u116 116)⟩,⟨Z1327,Z2327,Z3861,(R (R Z7339 u21 21) u119 119)⟩,⟨(R u32 Z1535 32),(R u113 Z2553 113),Z5528,(R (R (R Z7783 u52 52) u116 116) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R (R Z7797 u37 37) u52 52) u116 116),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R u96 Z1556 96),(R Z2574 u116 116),Z5569⟩,⟨Z591,Z1848,Z3005,Z6020⟩,⟨Z1070,Z2162,Z3422,Z6576⟩,⟨Z1340,(R u77 Z2334 77),Z3874,(R (R (R Z7506 u21 21) u52 52) u116 116)⟩⟩,⟨⟨Z187,(R u32 Z1628 32),Z2749,Z5623⟩,⟨(R u77 Z703 77),Z1955,(R Z3074 u52 52),(R Z6158 u7 7)⟩,⟨Z1134,Z2193,Z3510,(R (R Z6668 u52 52) u116 116)⟩,⟨Z1394,(R u112 Z2387 112),Z4965,Z7615⟩⟩,⟨⟨(R Z403 u70 70),(R u96 Z1656 96),(R u51 Z2794 51),Z5778⟩,⟨(R u112 (R u96 Z819 96) 112),(R Z2028 u119 119),Z3156,Z6392⟩,⟨(R u32 Z1216 32),Z2233,Z3652,(R (R (R (R Z7112 u7 7) u21 21) u52 52) u116 116)⟩,⟨(R u32 Z1432 32),(R u112 Z2436 112),Z5182,(R (R (R (R Z7661 u21 21) u37 37) u52 52) u116 116)⟩⟩,⟨⟨(R Z508 u73 73),(R u66 Z1757 66),Z2942,Z5852⟩,⟨Z967,(R (R (R Z2107 u9 9) u33 33) u57 57),(R u48 (R u32 Z3283 32) 48),(R (R (R Z6472 u21 21) u52 52) u116 116)⟩,⟨Z1281,(R u112 Z2279 112),Z3759,Z7224⟩,⟨(R u77 Z1504 77),(R u112 Z2480 112),Z5492,(R (R Z7721 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z7805 u37 37) u52 52) u116 116),Z141,Z141⟩,(R u96 Z1560 96),(R u51 (R u49 Z2589 49) 51),Z5576⟩,⟨Z616,(R Z1869 u116 116),Z3029,(R Z6118 u7 7)⟩,⟨(R (R Z1089 u69 69) u81 81),Z2170,Z3436,(R (R (R Z6608 u37 37) u52 52) u116 116)⟩,⟨Z1348,(R u77 Z2340 77),Z4750,(R (R (R Z7540 u37 37) u52 52) u116 116)⟩⟩,⟨⟨(R u6 Z262 6),(R u96 Z1644 96),(R (R Z2759 u50 50) u53 53),Z5649⟩,⟨Z724,(R Z1974 u70 70),Z3081,Z6208⟩,⟨(R Z1147 u70 70),Z2204,Z3555,(R Z6692 u119 119)⟩,⟨Z1401,(R u48 Z2402 48),Z5053,(R (R Z7621 u52 52) u116 116)⟩⟩,⟨⟨Z472,Z1723,(R (R Z2888 u116 116) u119 119),Z5799⟩,⟨(R (R Z904 u2 2) u17 17),(R u112 Z2058 112),Z3189,(R Z6418 u37 37)⟩,⟨(R u96 Z1232 96),Z2238,Z3658,(R (R Z7133 u7 7) u119 119)⟩,⟨(R u96 Z1446 96),(R u48 Z2462 48),Z5309,(R (R Z7669 u21 21) u119 119)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z1796,Z2962,Z5865⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z2112,(R u112 (R u96 Z3310 96) 112),Z6496⟩,⟨(R (R Z1304 u73 73) u81 81),(R u112 Z2287 112),Z3823,(R (R Z7259 u52 52) u116 116)⟩,⟨(R u77 Z1509 77),(R u112 Z2484 112),Z5505,(R Z7746 u37 37)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7815 u37 37),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u96 Z1600 96),(R u113 Z2713 113),Z5582⟩,⟨(R u77 Z654 77),Z1911,(R Z3046 u115 115),(R Z6130 u7 7)⟩,⟨Z1095,Z2182,Z3454,(R Z6622 u37 37)⟩,⟨Z1356,(R u48 Z2363 48),Z4812,(R (R (R Z7572 u21 21) u52 52) u116 116)⟩⟩,⟨⟨Z346,(R u96 Z1648 96),Z2780,Z5679⟩,⟨(R Z749 u7 7),Z2010,Z3108,Z6244⟩,⟨Z1185,Z2217,Z3564,Z6712⟩,⟨Z1406,(R u112 Z2428 112),Z5101,(R (R Z7639 u21 21) u119 119)⟩⟩,⟨⟨Z498,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u113 Z2927 113),Z5814⟩,⟨Z920,(R u112 Z2067 112),Z3207,(R Z6434 u119 119)⟩,⟨(R u96 Z1241 96),(R u48 Z2248 48),Z3701,(R (R (R Z7158 u7 7) u52 52) u116 116)⟩,⟨(R u96 Z1458 96),(R u112 Z2472 112),Z5413,(R (R (R Z7675 u21 21) u52 52) u116 116)⟩⟩,⟨⟨Z548,(R (R (R Z1817 u67 67) u97 97) u115 115),Z2992,Z5872⟩,⟨Z1017,(R (R Z2134 u73 73) u97 97),Z3333,Z6528⟩,⟨Z1315,(R (R Z2319 u13 13) u37 37),Z3854,(R (R (R Z7279 u52 52) u116 116) u119 119)⟩,⟨Z1514,(R u113 Z2508 113),Z5514,(R Z7773 u37 37)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z182 66),(R (R (R Z7833 u52 52) u116 116) u119 119),(R u66 Z182 66),(R u66 Z182 66)⟩,(R u96 Z1604 96),(R u113 Z2726 113),Z5597⟩,⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R (R Z1923 u69 69) u97 97),(R Z3051 u115 115),(R Z6142 u7 7)⟩,⟨Z1122,Z2186,Z3488,Z6644⟩,⟨Z1375,(R u112 Z2377 112),Z4900,Z7594⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u96 Z1652 96),Z2784,Z5706⟩,⟨Z775,Z2021,Z3152,Z6284⟩,⟨(R Z1196 u119 119),Z2226,Z3632,(R Z6827 u21 21)⟩,⟨Z1411,(R u112 Z2432 112),Z5158,(R (R Z7652 u21 21) u37 37)⟩⟩,⟨⟨(R u66 Z502 66),(R u66 Z1751 66),(R u113 Z2934 113),Z5834⟩,⟨(R u66 Z926 66),(R u112 Z2074 112),Z3226,(R Z6458 u21 21)⟩,⟨(R u96 Z1247 96),(R u112 Z2269 112),Z3708,Z7206⟩,⟨Z1499,(R u112 Z2476 112),Z5441,(R (R Z7699 u52 52) u116 116)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z1839 u52 52),Z2996,Z5992⟩,⟨Z1036,Z2145,Z3341,Z6552⟩,⟨Z1333,(R u77 Z2328 77),Z3862,(R Z7341 u21 21)⟩,⟨(R u96 Z1546 96),(R u113 Z2554 113),Z5529,(R (R Z7784 u52 52) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15190 ok15190)
