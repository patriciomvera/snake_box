import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s33038 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3473761) (lf 891790796242894862) (lf 1204363)) (node (lf 89464347826477860678582280) (lf 1117004868713644108) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 181425459003467) (lf 7600959370658021179432) (lf 181425459003467) (lf 181425459003467)) (node (lf 1621361844068098120) (lf 141300800765974) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 43433863667727) (lf 954870333050617872) (lf 108856349114390) (lf 43433863667727)) (node (lf 7583703087) (lf 8043555114444149587984) (lf 7583703087) (lf 7583703087)) (node (lf 122609439662223) (lf 9371783754641110941742) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144046262788145326) (lf 17248600134) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 47830836387863) (lf 783715955963707422) (lf 11140415526) (lf 47830836387863)) (node (lf 104466222637210) (lf 6862900449926877265948) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967038163) (lf 9372080998813587701818) (lf 14967038163) (lf 14967038163)) (node (lf 8389501021) (lf 8781316786604770230280) (lf 8389501021) (lf 8389501021))) (node (node (lf 8117414157133615939732) (lf 900827139535339566) (lf 1062964974068793414) (lf 8117414157133615939732)) (node (lf 2105529) (lf 7379472335485979164702) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 1157536164036034568) (lf 6376087639) (lf 6376087639)) (node (lf 3309861) (lf 9395421196) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3457393) (lf 1071972169565454350) (lf 1122313)) (node (lf 163830319906859) (lf 1080983768276009050) (lf 163830319906859) (lf 163830319906859)) (node (lf 51132458688581) (lf 9372062974519473537064) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 1157536165243994138) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 810737553325326360) (lf 129756465823766) (lf 1187857)) (node (lf 16174686353) (lf 9298275985030361579536) (lf 16174686353) (lf 16174686353)) (node (lf 5436448785) (lf 9298239972726016966702) (lf 5436448785) (lf 5436448785)) (node (lf 132507191877809) (lf 1157536168196784198) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 1080953531370700830) (lf 7453376409769309945894) (lf 1269787)) (node (lf 12685107357) (lf 7527046286976412385308) (lf 12685107357) (lf 12685107357)) (node (lf 16711885015) (lf 9298086866831360507980) (lf 16711885015) (lf 16711885015)) (node (lf 1056889) (lf 7231862342004387381256) (lf 1056889) (lf 1056889))) (node (node (lf 122606218076303) (lf 927840490224205876) (lf 122606218076303) (lf 122606218076303)) (node (lf 8412670172896167502018) (lf 7896017198347805163550) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587351) (lf 882782497342234636) (lf 17114587351) (lf 17114587351)) (node (lf 3457327) (lf 7453232280287582666764) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13624254603) (lf 3416479) (lf 107762072190996) (lf 13624254603)) (node (lf 130303739076749) (lf 6346364587667236257808) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629963) (lf 7896044227642150830124) (lf 130306960629963) (lf 130306960629963)) (node (lf 130307900154029) (lf 1157536165915082788) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114910844559497) (lf 734173611149213724) (lf 129752707727386) (lf 114910844559497)) (node (lf 12416639143) (lf 6420178589958019465240) (lf 12416639143) (lf 12416639143)) (node (lf 118211795902611) (lf 9372026952319524274228) (lf 118211795902611) (lf 118211795902611)) (node (lf 136354744402100) (lf 141303083581548) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 102815008776339) (lf 927833893154439208) (lf 1062957271447273514) (lf 102815008776339)) (node (lf 4228243487) (lf 8043600157037493141532) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066907) (lf 9371927887421373104206) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 891787497708011528) (lf 3244301) (lf 3244301))) (node (node (lf 1368227) (lf 1135007172595253302) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 9371864810638310735902) (lf 44535120453701) (lf 44535120453701)) (node (lf 1826977) (lf 141296773971982) (lf 1826977) (lf 1826977)) (node (lf 3293509) (lf 945864782794768396) (lf 3293509) (lf 3293509)))) (node (node (node (lf 95118293049483) (lf 756694357259911184) (lf 90162772344854) (lf 95118293049483)) (node (lf 91277957943850287122137102) (lf 8855139796094808195088) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197523471) (lf 9298086849239174463532) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574767) (lf 1157554857747251238) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516071190675) (lf 954852741669879836) (lf 111061680865316) (lf 99516071190675)) (node (lf 12416639129) (lf 8043555118842196099096) (lf 12416639129) (lf 12416639129)) (node (lf 14295916741) (lf 7822347331036307374138) (lf 14295916741) (lf 14295916741)) (node (lf 2040041) (lf 639585915353808904) (lf 2040041) (lf 2040041))) (node (node (lf 51129237069837) (lf 918828892922937388) (lf 130855172161606) (lf 51129237069837)) (node (lf 499745) (lf 8043708243428550230044) (lf 499745) (lf 499745)) (node (lf 6241820701) (lf 9372026973210245202010) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 8707773004689676255240) (lf 3522841) (lf 3522841))) (node (node (lf 30239724216359) (lf 954873083104755784) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125705) (lf 9371720700947792756776) (lf 119310502125705) (lf 119310502125705)) (node (lf 128658162860194) (lf 1157552657516003348) (lf 128658162860194) (lf 128658162860194)) (node (lf 3359055) (lf 6125057700878335901710) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597587) (lf 3211625) (lf 108861181181966) (lf 1597587)) (node (lf 128104447402149) (lf 981897979403911246) (lf 128104447402149) (lf 128104447402149)) (node (lf 113813212455051) (lf 9298077839840896450600) (lf 113813212455051) (lf 113813212455051)) (node (lf 136905372803273) (lf 129749620105238) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938927759) (lf 1116982327450206224) (lf 13556596758) (lf 96217938927759)) (node (lf 3288670225) (lf 8043591143241168617488) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 9371846805035894243374) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946257) (lf 15570575464) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1253401) (lf 837759151492251678) (lf 107763280150566) (lf 1253401)) (node (lf 4094124085) (lf 7895918118056491204636) (lf 4094124085) (lf 4094124085)) (node (lf 1777753) (lf 8855365006862502707272) (lf 1777753) (lf 1777753)) (node (lf 16980484285) (lf 74769609441288) (lf 16980484285) (lf 16980484285))) (node (node (lf 17044242358287) (lf 963865988708352046) (lf 17044242358287) (lf 17044242358287)) (node (lf 9445588753034933305504) (lf 8043555122140730982430) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054863) (lf 1157554855733985288) (lf 6376054863) (lf 6376054863)) (node (lf 3506473) (lf 693631311247785996) (lf 3506473) (lf 3506473)))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 747678904554274836) (lf 40134926016521)) (node (lf 59926672416811) (lf 1144034165206794330) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162629) (lf 7600842279266732589100) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 1157554856941944858) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907356971112272592904) (lf 900809545872900120) (lf 945846092036341786) (lf 82209907356971112272592904)) (node (lf 1387141674337476644) (lf 6346382606463792283672) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14027448525) (lf 9372080992216517935150) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464107209818288) (lf 1157554859894734918) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 50031738740763) (lf 878296496611885096) (lf 8707773021182350671910) (lf 50031738740763)) (node (lf 16980091061) (lf 8855211860285916020764) (lf 16980091061) (lf 16980091061)) (node (lf 14564368537) (lf 9150566957436944203852) (lf 14564368537) (lf 14564368537)) (node (lf 2105593) (lf 8560027915313891016712) (lf 2105593) (lf 2105593))) (node (node (lf 8191210140627843104910) (lf 981891933230809140) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1026937276964839618) (lf 7379535385880762466334) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 17114587295) (lf 1157533965281181708) (lf 17114587295) (lf 17114587295)) (node (lf 3359031) (lf 882782497342308364) (lf 3359031) (lf 3359031)))) (node (node (node (lf 909811796654784651) (lf 3539325) (lf 127553281785876) (lf 909811796654784651)) (node (lf 1062946280693858444) (lf 9297843639466133225488) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306960629957) (lf 9371783753541599313964) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 1157554857613033508) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7674638256168252833928) (lf 774708756574732316) (lf 8707745992987516633114) (lf 7674638256168252833928)) (node (lf 3825655861) (lf 7526983234382605828120) (lf 3825655861) (lf 3825655861)) (node (lf 8043744303020015894674) (lf 9371864823832450269238) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16711868599) (lf 1157555961688080488) (lf 16711868599) (lf 16711868599))) (node (node (lf 120409073868939) (lf 981877088682983464) (lf 1062960569982205994) (lf 120409073868939)) (node (lf 12819325103) (lf 7822257242551085383708) (lf 12819325103) (lf 12819325103)) (node (lf 8191345281055680184474) (lf 9298276019115222040654) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3375377) (lf 108860778528776) (lf 3375377) (lf 3375377))) (node (node (lf 160531650773029) (lf 927843788759089210) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729259986953) (lf 8043744273325080887326) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810593) (lf 1157532865903755278) (lf 1810593) (lf 1810593)) (node (lf 3490121) (lf 1062964970176479244) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112710479126669) (lf 783715955024183312) (lf 1044925280483049494) (lf 112710479126669)) (node (lf 131404458746023) (lf 6420178585559972954128) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858300615) (lf 9371927868729675431980) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648379043718479918) (lf 2105386) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 117110136283283) (lf 981891931620196380) (lf 7453367401470543560740) (lf 117110136283283)) (node (lf 16711622837) (lf 8043618169236979400728) (lf 16711622837) (lf 16711622837)) (node (lf 14564368533) (lf 9371873833230728282170) (lf 14564368533) (lf 14564368533)) (node (lf 16712016089) (lf 7305550239107557474312) (lf 16712016089) (lf 16712016089))) (node (node (lf 85837127663781805736280076) (lf 954870334929666092) (lf 130855440597066) (lf 85837127663781805736280076)) (node (lf 96718788214909369626001440) (lf 8855419025868775440412) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853205) (lf 9298276037806919712880) (lf 14832853205) (lf 14832853205)) (node (lf 3375389) (lf 8781695088973470040072) (lf 3375389) (lf 3375389))) (node (node (lf 819750800968704162) (lf 981894683016511560) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 128106595131529) (lf 8855220874082240544808) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 90162369667094) (lf 15638241445) (lf 15638241445)) (node (lf 3391829) (lf 7453223274187839537166) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 319497) (lf 3309933) (lf 129751902421006) (lf 319497)) (node (lf 97318121808009) (lf 1144027565989544014) (lf 97318121808009) (lf 97318121808009)) (node (lf 129207314800843) (lf 9150512894450206359592) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621449416) (lf 738675003700289562) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 113810124955787) (lf 734173610880778264) (lf 15972810774) (lf 113810124955787)) (node (lf 11879702697) (lf 9371783738148436525072) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092016033906830) (lf 8043708253324154880046) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991998988336) (lf 891820483057057825) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 84628054252200188107194376) (lf 918823944785068062) (lf 127554489745446) (lf 84628054252200188107194376)) (node (lf 4094074925) (lf 9371657643955939688476) (lf 4094074925) (lf 4094074925)) (node (lf 5973385289) (lf 9371900862525073948744) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002892771967038) (lf 909801896485765128) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 52228882915343) (lf 1116988376039227438) (lf 52228882915343) (lf 52228882915343)) (node (lf 1728707) (lf 6641611579735509680158) (lf 1728707) (lf 1728707)) (node (lf 6375989279) (lf 1157506477490077708) (lf 6375989279) (lf 6375989279)) (node (lf 3244331) (lf 8707556834106585333772) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110512261177481) (lf 3449251) (lf 8707556838504631844884) (lf 110512261177481)) (node (lf 59926403915789) (lf 1144046259834699888) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 7527082324569524437036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1639378441600868396) (lf 141298250367012) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 79724190736521) (lf 954852741401444376) (lf 10335109146) (lf 79724190736521)) (node (lf 12416622741) (lf 7526974227183351070744) (lf 12416622741) (lf 12416622741)) (node (lf 14027432137) (lf 8043618184630142189620) (lf 14027432137) (lf 14027432137)) (node (lf 16980582613) (lf 115462277963850) (lf 16980582613) (lf 16980582613))) (node (node (lf 87421711769747) (lf 878300894658461736) (lf 13153894442) (lf 87421711769747)) (node (lf 1564735) (lf 7379481341585722294300) (lf 1564735) (lf 1564735)) (node (lf 9150562459341049888920) (lf 9372026965513663807564) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3318163) (lf 7231871349203642138632) (lf 3318163) (lf 3318163))) (node (node (lf 270365) (lf 837769597188259894) (lf 270365) (lf 270365)) (node (lf 5839069255) (lf 7896044219945569435678) (lf 5839069255) (lf 5839069255)) (node (lf 761889) (lf 1062926485121409036) (lf 761889) (lf 761889)) (node (lf 3440961) (lf 1071933684510441484) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42334217707533) (lf 3441023) (lf 8707773011286746021908) (lf 42334217707533)) (node (lf 1433647) (lf 6346382602065745772560) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 9371846803936382615596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167116) (lf 141298384584742) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 115459056894099) (lf 878300893853155356) (lf 7231871364596804927524) (lf 115459056894099)) (node (lf 3825639465) (lf 9297870665461944008728) (lf 3825639465) (lf 3825639465)) (node (lf 1744981) (lf 8043681238323460374586) (lf 1744981) (lf 1744981)) (node (lf 16644751542) (lf 5682227753418909384712) (lf 16644751542) (lf 16644751542))) (node (node (lf 8043618172539944263818) (lf 1134999476013858856) (lf 14094467140) (lf 8043618172539944263818)) (node (lf 12819292319) (lf 9150422815860589019164) (lf 12819292319) (lf 12819292319)) (node (lf 999919527894007962) (lf 9298239993616737894484) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490065) (lf 129751499767816) (lf 3490065) (lf 3490065))) (node (node (lf 125905692598437) (lf 981891933633462330) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527527676485861384) (lf 9371927861033094037534) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105553) (lf 115459526606862) (lf 2105553) (lf 2105553)) (node (lf 3244363) (lf 8559955861018387841038) (lf 3244363) (lf 3244363)))) (node (node (node (lf 918820095555379338) (lf 837759150552727568) (lf 11140382742) (lf 918820095555379338)) (node (lf 1071961176731410598) (lf 7526983229984559317008) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131405666967695) (lf 9372062976718496792620) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 17248698410) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136348821) (lf 1134996726765027356) (lf 8560181053094384680996) (lf 117110136348821)) (node (lf 1531963) (lf 9371864807339775852568) (lf 1531963) (lf 1531963)) (node (lf 8117540287063797563540) (lf 8855419042361449857082) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1024091) (lf 8781289765007005958152) (lf 1024091) (lf 1024091))) (node (node (lf 121506572230805) (lf 1080958479508570156) (lf 129757942218856) (lf 121506572230805)) (node (lf 1564833) (lf 9372026939125384740892) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 88520082333708) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 8781289767206029213708) (lf 3490077) (lf 3490077))) (node (node (lf 1384489) (lf 1144024267454660680) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 9371756729744811786280) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1876165) (lf 17247322134) (lf 1876165) (lf 1876165)) (node (lf 3424599) (lf 91268994875406) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 581647) (lf 3309935) (lf 8560181040999756775438) (lf 581647)) (node (lf 8560081976655523119240) (lf 1135023665269669972) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8634058123378647646346) (lf 9371927866530652176424) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1117024664621220008) (lf 17248239642) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 927828394321764490) (lf 774708756306296856) (lf 909835981346619414) (lf 927828394321764490)) (node (lf 11879686289) (lf 9371864802941729341456) (lf 11879686289) (lf 11879686289)) (node (lf 7583965263) (lf 9371873826633658515502) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107217) (lf 1157552660737228868) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 972865490711117960) (lf 954870333990141982) (lf 945863685027954726) (lf 972865490711117960)) (node (lf 8389107757) (lf 8043537106642709839900) (lf 8389107757) (lf 8389107757)) (node (lf 5973286937) (lf 9298276015816687157320) (lf 5973286937) (lf 5973286937)) (node (lf 1153061708313116862) (lf 7305604282303086018568) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 86440483642843358226989070) (lf 900818892459933748) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 178126521434181) (lf 8043564129339985739806) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070927) (lf 1157509776025010188) (lf 14967070927) (lf 14967070927)) (node (lf 3457325) (lf 7453223273088327909388) (lf 3457325) (lf 3457325)))) (node (node (node (lf 109962438246537) (lf 3187075) (lf 8781388850795878055956) (lf 109962438246537)) (node (lf 97318390243469) (lf 1144052854756982908) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 9371765739143089799212) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057873101) (lf 882795697723179044) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114908697059465) (lf 1080953530968047640) (lf 108861986488346) (lf 114908697059465)) (node (lf 12148056213) (lf 9297861658262689251352) (lf 12148056213) (lf 12148056213)) (node (lf 14027399313) (lf 8043708256622689763380) (lf 14027399313) (lf 14027399313)) (node (lf 15369674933) (lf 1157555959674814538) (lf 15369674933) (lf 15369674933))) (node (node (lf 102814874558611) (lf 900812295390167080) (lf 15570108458) (lf 102814874558611)) (node (lf 8523341883) (lf 9371729701549977747484) (lf 8523341883) (lf 8523341883)) (node (lf 6107521051) (lf 8043735292514105196622) (lf 6107521051) (lf 6107521051)) (node (lf 3482023) (lf 8560036922513145774088) (lf 3482023) (lf 3482023))) (node (node (lf 1319069) (lf 963870386754863158) (lf 1319069) (lf 1319069)) (node (lf 113263121064130) (lf 9297996769550045495326) (lf 113263121064130) (lf 113263121064130)) (node (lf 1827037) (lf 141296773808142) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 14094008332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1207006484530167821) (lf 734172510832263184) (lf 10334978070) (lf 1207006484530167821)) (node (lf 61026049810471) (lf 7526974222785304559632) (lf 61026049810471) (lf 61026049810471)) (node (lf 1695823) (lf 9298077842039919706156) (lf 1695823) (lf 1695823)) (node (lf 9298226494919463764140) (lf 891803990382395425) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46732801155093) (lf 900809546141335580) (lf 891802890870800420) (lf 46732801155093)) (node (lf 8120639529) (lf 7822176175558769311768) (lf 8120639529) (lf 8120639529)) (node (lf 14564368595) (lf 8043699252721969889338) (lf 14564368595) (lf 14564368595)) (node (lf 1693423836756508728) (lf 7305541231908302716936) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 15944730714125) (lf 878300894926897196) (lf 111063962566726) (lf 15944730714125)) (node (lf 17114325151) (lf 9371846795140289593372) (lf 17114325151) (lf 17114325151)) (node (lf 8389369947) (lf 9372026971011221946454) (lf 8389369947) (lf 8389369947)) (node (lf 3375385) (lf 8781532959386884407304) (lf 3375385) (lf 3375385))) (node (node (lf 1026915284316102818) (lf 1144016570873266234) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 110514274869385) (lf 6862963506918730334248) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876163) (lf 88520618328084) (lf 1876163) (lf 1876163)) (node (lf 3391821) (lf 891790796242731022) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1171471) (lf 918823943845543952) (lf 115459861299222) (lf 1171471)) (node (lf 1450033) (lf 9297870661063897497616) (lf 1450033) (lf 1450033)) (node (lf 131406606491851) (lf 9371765740242601426990) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203773255855) (lf 141303216980010) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 954862087519248530) (lf 756694358199435294) (lf 1044950573277577252) (lf 954862087519248530)) (node (lf 3959775259) (lf 9372080980121890029592) (lf 3959775259) (lf 3959775259)) (node (lf 119311441748167) (lf 9298239979323086733370) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040443) (lf 81372987424776) (lf 1040443) (lf 1040443))) (node (node (lf 121508719730837) (lf 810743601377476654) (lf 8707773037675025088580) (lf 121508719730837)) (node (lf 1548449) (lf 7379454321087469649950) (lf 1548449) (lf 1548449)) (node (lf 14832738461) (lf 1157506477221642248) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 7453151215494289850380) (lf 3522847) (lf 3522847))) (node (node (lf 57727112241189) (lf 954875284275494988) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 8043618178033072422952) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 141300398063638) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342687) (lf 8560036925811680657422) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 1335435) (lf 3490145) (lf 1044913185855193102) (lf 1335435)) (node (lf 89464347826477860678565896) (lf 1135019267223158860) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 181425459019851) (lf 9298059825442386935848) (lf 181425459019851) (lf 181425459019851)) (node (lf 1621361844068098088) (lf 14094180374) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 87420906365067) (lf 981874338628845584) (lf 14093205526) (lf 87420906365067)) (node (lf 3288703017) (lf 9297933711458680799248) (lf 3288703017) (lf 3288703017)) (node (lf 131405532684431) (lf 7600959373956556062766) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712696787118) (lf 13556596769) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 47832447000599) (lf 810737553727979550) (lf 882796790993469478) (lf 47832447000599)) (node (lf 12617998490) (lf 7379409283991684235292) (lf 12617998490) (lf 12617998490)) (node (lf 14430134471) (lf 8855355999663247949896) (lf 14430134471) (lf 14430134471)) (node (lf 8389500989) (lf 693629111150755848) (lf 8389500989) (lf 8389500989))) (node (node (lf 8117414157133615939724) (lf 918829992434565166) (lf 8781695123058330501190) (lf 8117414157133615939724)) (node (lf 1450145) (lf 7527046288075924013086) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 115459526557704) (lf 6376087631) (lf 6376087631)) (node (lf 3326245) (lf 891789696731103244) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1677860873) (lf 3482023) (lf 8781695092272004923406) (lf 1677860873)) (node (lf 163831125213227) (lf 1117012565295038554) (lf 163831125213227) (lf 163831125213227)) (node (lf 59928551710789) (lf 9372080988917983051816) (lf 59928551710789) (lf 59928551710789)) (node (lf 130857723322570) (lf 141301338292250) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 44531361882121) (lf 819744752580083736) (lf 130855977467926) (lf 44531361882121)) (node (lf 8855234388183685070992) (lf 9372062961325334003728) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965257) (lf 9372026949020989390894) (lf 7583965257) (lf 7583965257)) (node (lf 132507057856721) (lf 115462009045025) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 32437673631771) (lf 1116982328389730334) (lf 945864784539598886) (lf 32437673631771)) (node (lf 16980091067) (lf 7600833263271384809500) (lf 16980091067) (lf 16980091067)) (node (lf 14564384921) (lf 8043735291414593568844) (lf 14564384921) (lf 14564384921)) (node (lf 1056881) (lf 7305649318299359805448) (lf 1056881) (lf 1056881))) (node (node (lf 122608365592731) (lf 954862087988478004) (lf 122608365592731) (lf 122608365592731)) (node (lf 954875284611965122) (lf 8043591150937750011934) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967038111) (lf 882794047046451212) (lf 14967038111) (lf 14967038111)) (node (lf 3522863) (lf 8707610877302113878028) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10403045515) (lf 3441021) (lf 108861583835156) (lf 10403045515)) (node (lf 130304812884109) (lf 6420151563962208682000) (lf 130304812884109) (lf 130304812884109)) (node (lf 121509793849485) (lf 8043618180232095678508) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057823917) (lf 115459727065121) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7674566190327676371080) (lf 878288799225069596) (lf 130852219371546) (lf 7674566190327676371080)) (node (lf 12819292327) (lf 6641539518842936737816) (lf 12819292327) (lf 12819292327)) (node (lf 120410819158163) (lf 9372080995515052818484) (lf 120410819158163) (lf 120410819158163)) (node (lf 138553767657652) (lf 130855977885806) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 120407194820755) (lf 954855490918711336) (lf 1071964470836232234) (lf 120407194820755)) (node (lf 8523341871) (lf 7379535384781250838556) (lf 8523341871) (lf 8523341871)) (node (lf 122610245001371) (lf 9150666037728258162766) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 1044909887320309768) (lf 3260685) (lf 3260685))) (node (node (lf 1351717) (lf 900822190994817082) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 8043708244528061857822) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810649) (lf 10805690382) (lf 1810649) (lf 1810649)) (node (lf 3342661) (lf 8707754992490189996044) (lf 3342661) (lf 3342661)))) (node (node (node (lf 112710479093899) (lf 878294295977984016) (lf 11006148630) (lf 112710479093899)) (node (lf 97318524477583) (lf 9371648630159615164432) (lf 97318524477583) (lf 97318524477583)) (node (lf 61029271330831) (lf 9371873825534146887724) (lf 61029271330831) (lf 61029271330831)) (node (lf 62129856700463) (lf 1157555957258895398) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108257235091) (lf 954870333855924252) (lf 14094204964) (lf 117108257235091)) (node (lf 16711622839) (lf 9371720692151699734552) (lf 16711622839) (lf 16711622839)) (node (lf 117112149942421) (lf 8043708259921224646714) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040025) (lf 6051171642093026263048) (lf 2040025) (lf 2040025))) (node (node (lf 51129237020685) (lf 918841537910636588) (lf 14094516298) (lf 51129237020685)) (node (lf 466977) (lf 9371873816738053865500) (lf 466977) (lf 466977)) (node (lf 8389369933) (lf 9298276025712291807322) (lf 8389369933) (lf 8389369933)) (node (lf 3277083) (lf 1044950571398529032) (lf 3277083) (lf 3277083))) (node (node (lf 3154452519) (lf 954873085252239432) (lf 3154452519) (lf 3154452519)) (node (lf 128106595147913) (lf 6715398561528040243240) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 1157554856539291668) (lf 15906709733) (lf 15906709733)) (node (lf 3440975) (lf 738668407033200654) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 106663500726410) (lf 3178861) (lf 111060204470286) (lf 106663500726410)) (node (lf 97318121824393) (lf 1080977171206242382) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314784459) (lf 9371864816135868874792) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803241) (lf 129753177489430) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124972175) (lf 1134996725959720976) (lf 1720342) (lf 113810124972175)) (node (lf 7583703081) (lf 7527109330774125920272) (lf 7583703081) (lf 7583703081)) (node (lf 8781587041621250719886) (lf 8855355985369596788782) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129722695729) (lf 17248878696) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13745439023113) (lf 878304192522305566) (lf 108862791794726) (lf 13745439023113)) (node (lf 4094124077) (lf 8855148809891132719132) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 9150512912042392404040) (lf 5973401685) (lf 5973401685)) (node (lf 16980353213) (lf 9126985736) (lf 16980353213) (lf 16980353213))) (node (node (lf 34636696870935) (lf 981880387217866798) (lf 34636696870935) (lf 34636696870935)) (node (lf 1614019) (lf 8855211861385427648542) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 639588115115261964) (lf 8523604055) (lf 8523604055)) (node (lf 3522857) (lf 84671790792716) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 9932292116) (lf 40134926082057)) (node (lf 24741897609229) (lf 1117024659922944112) (lf 24741897609229) (lf 24741897609229)) (node (lf 59929625468997) (lf 8855220876281263800364) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722466349) (lf 1157555956453589018) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849072140) (lf 900827138058944536) (lf 8707601877799440515098) (lf 82209907429036952849072140)) (node (lf 1387141674337476628) (lf 6420169582758764707864) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 14027448521) (lf 9371765743541136310324) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464106941382832) (lf 1071965570347876385) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1270064574955225115) (lf 783718705078321192) (lf 1044950573411794982) (lf 1270064574955225115)) (node (lf 12684992669) (lf 9297933718055750565916) (lf 12684992669) (lf 12684992669)) (node (lf 16711885001) (lf 9298140910026889052236) (lf 16711885001) (lf 16711885001)) (node (lf 2105585) (lf 8707601867903835865096) (lf 2105585) (lf 2105585))) (node (node (lf 999903581619609742) (lf 1080962877555081268) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1630279) (lf 7527109338470707314718) (lf 1630279) (lf 1630279)) (node (lf 778333) (lf 1157536164304470028) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 891789696731267084) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155085) (lf 3359103) (lf 130851816718356) (lf 1155085)) (node (lf 1062952877965025420) (lf 9371630615761105649680) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 121509793800333) (lf 7527172396562072010796) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 1071946878649925665) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403094675) (lf 878296495806578716) (lf 945864783734292506) (lf 10403094675)) (node (lf 3825655849) (lf 7600770210677578252312) (lf 3825655849) (lf 3825655849)) (node (lf 963886882651390098) (lf 9371873831031705026614) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 17114521783) (lf 1071986461069115425) (lf 17114521783) (lf 17114521783))) (node (node (lf 6862900449933387776138) (lf 981891932425502760) (lf 1071984262045827114) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 7896044218846057807900) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253867162) (lf 9372062995410194464846) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3408145) (lf 111059801817096) (lf 3408145) (lf 3408145))) (node (node (lf 160532187643941) (lf 954865386523361338) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259970569) (lf 8855419026968287068190) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777873) (lf 891790796242821134) (lf 1777873) (lf 1777873)) (node (lf 3539273) (lf 8781713105571002810380) (lf 3539273) (lf 3539273)))) (node (node (node (lf 112711552868493) (lf 878297594512916496) (lf 1062939679260966934) (lf 112711552868493)) (node (lf 131403384938639) (lf 6641539514444890226704) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967755) (lf 9298239971626505338924) (lf 131405666967755) (lf 131405666967755)) (node (lf 1648386740299874350) (lf 141300398063658) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 99516339658901) (lf 1080953531236483100) (lf 945863684893736996) (lf 99516339658901)) (node (lf 12416524441) (lf 9297996766251510611992) (lf 12416524441) (lf 12416524441)) (node (lf 14832804037) (lf 8043735281518988918842) (lf 14832804037) (lf 14832804037)) (node (lf 1040509) (lf 945833996200296456) (lf 1040509) (lf 1040509))) (node (node (lf 85837127663781805736230924) (lf 963864889196724268) (lf 15570976872) (lf 85837127663781805736230924)) (node (lf 1564861) (lf 9150566931048665137180) (lf 1564861) (lf 1564861)) (node (lf 14832853197) (lf 9372063014101892137072) (lf 14832853197) (lf 14832853197)) (node (lf 3391773) (lf 6051171644292049518604) (lf 3391773) (lf 3391773))) (node (node (lf 95668787273890) (lf 1080973872671359048) (lf 95668787273890) (lf 95668787273890)) (node (lf 128107132035209) (lf 9150368779262130241576) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941733) (lf 141298250317846) (lf 1941733) (lf 1941733)) (node (lf 3424597) (lf 8560027918612425900046) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 581641) (lf 3342701) (lf 130851414065166) (lf 581641)) (node (lf 128104447385737) (lf 981901277938794580) (lf 128104447385737) (lf 128104447385737)) (node (lf 120410416439435) (lf 9371873823335123632168) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117024664621449384) (lf 141297579278362) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 113811198697611) (lf 878288798956634136) (lf 891820483057057814) (lf 113811198697611)) (node (lf 11879702673) (lf 9371846788543219826704) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 8855364992568851546158) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991730552880) (lf 1157533969039278148) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 101715094446217) (lf 918841536971112478) (lf 129753513033766) (lf 101715094446217)) (node (lf 4094074909) (lf 6420223628153316507676) (lf 4094074909) (lf 4094074909)) (node (lf 8120901717) (lf 8855419050058031251528) (lf 8120901717) (lf 8120901717)) (node (lf 17114718431) (lf 115457847902216) (lf 17114718431) (lf 17114718431))) (node (node (lf 52231030431771) (lf 1135002774548742190) (lf 52231030431771) (lf 52231030431771)) (node (lf 1613893) (lf 7379481342685233922078) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 76968028717068) (lf 8523603999) (lf 8523603999)) (node (lf 3309867) (lf 90169349013516) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110512261243017) (lf 3473785) (lf 6125057704176870785044) (lf 110512261243017)) (node (lf 90673421238059478307651620) (lf 1135043456478969976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 8043591158634331406380) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639371844329504812) (lf 11006148641) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 97316511015053) (lf 954870333587488792) (lf 115459056025626) (lf 97316511015053)) (node (lf 103915996881045) (lf 7600761203478323494936) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948557) (lf 9371783757939645825076) (lf 16174948557) (lf 16174948557)) (node (lf 16980582581) (lf 141301338685514) (lf 16980582581) (lf 16980582581))) (node (node (lf 87421711769739) (lf 819747502097350696) (lf 13288128554) (lf 87421711769739)) (node (lf 4228341815) (lf 7600842270470639566876) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 9298276018015710412876) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 7305658325498614562824) (lf 3350935) (lf 3350935))) (node (node (lf 270361) (lf 900819991971561526) (lf 270361) (lf 270361)) (node (lf 5839118407) (lf 8043618172535514284062) (lf 5839118407) (lf 5839118407)) (node (lf 729121) (lf 1157554856002420748) (lf 729121) (lf 729121)) (node (lf 3473729) (lf 107761535320076) (lf 3473729) (lf 3473729)))) (node (node (node (lf 42334217805837) (lf 3473791) (lf 8781695095570539806740) (lf 42334217805837)) (node (lf 61026184060971) (lf 6420169578360718196752) (lf 61026184060971) (lf 61026184060971)) (node (lf 8117504253868195217548) (lf 7600977387255553949740) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167084) (lf 11140382753) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1220629) (lf 819744752848519196) (lf 945847192219074596) (lf 1220629)) (node (lf 3825639449) (lf 9371657641756916432920) (lf 3825639449) (lf 3825639449)) (node (lf 1531274456747122708) (lf 8855337977568157040698) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 17047404726) (lf 6051162634893771505672) (lf 17047404726) (lf 17047404726))) (node (node (lf 8043618171440365453450) (lf 1144006675268616232) (lf 127556503011396) (lf 8043618171440365453450)) (node (lf 17114325175) (lf 9297996768450533867548) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 9372026969911710318676) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 7305793433487435923464) (lf 3522833) (lf 3522833))) (node (node (lf 125906229502117) (lf 1080966176089964602) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 9298239963929923944478) (lf 114912455614661) (lf 114912455614661)) (node (lf 1712289) (lf 1157552657113350158) (lf 1712289) (lf 1712289)) (node (lf 3260747) (lf 747675606019391502) (lf 3260747) (lf 3260747)))) (node (node (node (lf 918828891648401546) (lf 878304191582781456) (lf 882796790993436694) (lf 918828891648401546)) (node (lf 1071953480082833550) (lf 7822131135164449013776) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609439695047) (lf 9372080991117006307372) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735727) (lf 141302814277674) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 810733705035423890) (lf 1135014318951071772) (lf 8707755005684329529380) (lf 810733705035423890)) (node (lf 4094124059) (lf 9371873814539030609944) (lf 4094124059) (lf 4094124059)) (node (lf 1761367) (lf 9150566947541339553850) (lf 1761367) (lf 1761367)) (node (lf 1024059) (lf 666607513118081032) (lf 1024059) (lf 1024059))) (node (node (lf 103914386186381) (lf 1116987276527599660) (lf 130857722298476) (lf 103914386186381)) (node (lf 2105535) (lf 9372062967922403770396) (lf 2105535) (lf 2105535)) (node (lf 16980353237) (lf 141300800765985) (lf 16980353237) (lf 16980353237)) (node (lf 3359007) (lf 5682263784414951669772) (lf 3359007) (lf 3359007))) (node (node (lf 26940786663461) (lf 1144024269602144328) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 9371765736944066543656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1876133) (lf 1318934) (lf 1876133) (lf 1876133)) (node (lf 3539287) (lf 7231871352502177021966) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 319511) (lf 3375473) (lf 8781541969884674048014) (lf 319511)) (node (lf 8560118005452542083208) (lf 981902377450422358) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8634058124478159274122) (lf 9298239969427482083368) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150666052578913616040) (lf 882790193923629082) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 927837190414786698) (lf 878296495538143256) (lf 1044943972181000214) (lf 927837190414786698)) (node (lf 16174686381) (lf 8043708236831480463376) (lf 16174686381) (lf 16174686381)) (node (lf 5436465169) (lf 9371900848231422787630) (lf 5436465169) (lf 5436465169)) (node (lf 132507192107185) (lf 1157554859760517188) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 972878685320454292) (lf 963859941058854942) (lf 8560172046994641551398) (lf 972878685320454292)) (node (lf 8389107741) (lf 9371702679952213475356) (lf 8389107741) (lf 8389107741)) (node (lf 8120901657) (lf 9372062992111659581512) (lf 8120901657) (lf 8120901657)) (node (lf 2105473) (lf 6125057697579801018376) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614550798358) (lf 900827139937992756) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 178126521466949) (lf 6862999530218191224862) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587355) (lf 738667307118895116) (lf 17114587355) (lf 17114587355)) (node (lf 3506477) (lf 8707601870102859120652) (lf 3506477) (lf 3506477)))) (node (node (node (lf 109962438312073) (lf 3219847) (lf 91269397528596) (lf 109962438312073)) (node (lf 130304007577741) (lf 1144052856904466556) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849541) (lf 7527109346167288709164) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057873069) (lf 1157532867380150308) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114910844559503) (lf 1116982327987077144) (lf 111061009776666) (lf 114910844559503)) (node (lf 846777897163456660) (lf 9371648634557661675544) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16174948497) (lf 9371873829932193398836) (lf 16174948497) (lf 16174948497)) (node (lf 138555109966036) (lf 127557443002472) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 120407060603027) (lf 900827139132686376) (lf 15838576682) (lf 120407060603027)) (node (lf 4228309039) (lf 6862999529118679597084) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439179) (lf 9371900865823608832078) (lf 121510733439179) (lf 121510733439179)) (node (lf 3514795) (lf 8707610875103090622472) (lf 3514795) (lf 3514795))) (node (node (lf 1319065) (lf 981884785264377910) (lf 1319065) (lf 1319065)) (node (lf 117661167575234) (lf 9371783745845017919518) (lf 117661167575234) (lf 117661167575234)) (node (lf 1827033) (lf 1157509776159227918) (lf 1827033) (lf 1827033)) (node (lf 3178821) (lf 129751768203276) (lf 3178821) (lf 3178821)))) (node (node (node (lf 86321394720907) (lf 878287698908119056) (lf 891797393312530454) (lf 86321394720907)) (node (lf 61027123585067) (lf 7600761199080276983824) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028197556295) (lf 9371864818334892130348) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007367613317292) (lf 1157533967026012198) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46732801187861) (lf 900827138327379996) (lf 1044925280483098660) (lf 46732801187861)) (node (lf 8120639513) (lf 7895963151853741735960) (lf 8120639513) (lf 8120639513)) (node (lf 121510330785989) (lf 8855355991966666555450) (lf 121510330785989) (lf 121510330785989)) (node (lf 1693423836756377656) (lf 945832896688652296) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 33537051025429) (lf 837764099630121004) (lf 14094483526) (lf 33537051025429)) (node (lf 516129) (lf 7822338307344378200092) (lf 516129) (lf 516129)) (node (lf 6241869853) (lf 9372081014206750490710) (lf 6241869853) (lf 6241869853)) (node (lf 3408153) (lf 7453376393276635529224) (lf 3408153) (lf 3408153))) (node (node (lf 1026919682362613922) (lf 918844286085726280) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 128107132035271) (lf 7527046293573482151976) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876131) (lf 141297176461332) (lf 1876131) (lf 1876131)) (node (lf 3440973) (lf 115458250555406) (lf 3440973) (lf 3440973)))) (node (node (node (lf 25840603766799) (lf 918841536031588368) (lf 1044926379994693654) (lf 25840603766799)) (node (lf 3288719405) (lf 7895963147455695224848) (lf 3288719405) (lf 3288719405)) (node (lf 122609439694991) (lf 7600896323561772761134) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144046262788374734) (lf 13154656324) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 954862087519273109) (lf 878294296917508126) (lf 1071972171041849380) (lf 954862087519273109)) (node (lf 104466222637210) (lf 6198817663272125448220) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384979) (lf 9372026955618059157562) (lf 14564384979) (lf 14564384979)) (node (lf 8523571259) (lf 7231790284410349322248) (lf 8523571259) (lf 8523571259))) (node (node (lf 121508719730829) (lf 819750800632234030) (lf 8781695121958818873412) (lf 121508719730829)) (node (lf 2105533) (lf 8043537107742221467678) (lf 2105533) (lf 2105533)) (node (lf 16980353181) (lf 1157516372826439688) (lf 16980353181) (lf 16980353181)) (node (lf 3178789) (lf 8707529812508821061644) (lf 3178789) (lf 3178789))) (node (node (lf 57727112241161) (lf 981896879892283468) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 9297996775047603634216) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 108856349040662) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375457) (lf 8781397854696597929998) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 1597579) (lf 3514795) (lf 1062927584633110542) (lf 1597579)) (node (lf 101716168335525) (lf 1144026466477916236) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410416455883) (lf 9371846801737359360040) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621357445551554600) (lf 127554154201110) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 96216999387275) (lf 981891930814890000) (lf 13153894422) (lf 96216999387275)) (node (lf 3288702993) (lf 9371720687753653223440) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491791) (lf 8855337970971087274030) (lf 131406606491791) (lf 131406606491791)) (node (lf 1974385) (lf 1720481) (lf 1974385) (lf 1974385))) (node (node (lf 47832447049751) (lf 878300893987373086) (lf 891803990382428198) (lf 47832447049751)) (node (lf 12752216218) (lf 7600770212876601507868) (lf 12752216218) (lf 12752216218)) (node (lf 14967038151) (lf 9298077857433082495048) (lf 14967038151) (lf 14967038151)) (node (lf 14020102025498287898684) (lf 738665108095549448) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 8117414157133615890572) (lf 927837191689322542) (lf 8781695125257353756746) (lf 8117414157133615890572)) (node (lf 2105521) (lf 7600833264370896437278) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 141301338144776) (lf 8523604059) (lf 8523604059)) (node (lf 3424553) (lf 1062926485121318924) (lf 3424553) (lf 3424553)))) (node (node (node (lf 22541666230281) (lf 3506545) (lf 8781713106670514438158) (lf 22541666230281)) (node (lf 163831125229611) (lf 1135026963804553306) (lf 163831125229611) (lf 163831125229611)) (node (lf 42336231399437) (lf 6862972516317008347180) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1157552657918656538) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398537) (lf 837759151089598488) (lf 738675004102967322) (lf 44533509398537)) (node (lf 1482805) (lf 9372080975723843518480) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 9298276001523035996206) (lf 5436416017) (lf 5436416017)) (node (lf 132506789224625) (lf 1044943972181000225) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50029859676187) (lf 1134996726899245086) (lf 8560181054193896308774) (lf 50029859676187)) (node (lf 12685058221) (lf 7895981168451274506268) (lf 12685058221) (lf 12685058221)) (node (lf 14564368585) (lf 9371900864724097204300) (lf 14564368585) (lf 14564368585)) (node (lf 2105599) (lf 7453223270889304653832) (lf 2105599) (lf 2105599))) (node (node (lf 855771900802187406) (lf 954870335466537012) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1026932878649893058) (lf 6863008537417445982238) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 17114587343) (lf 1157532865769537548) (lf 17114587343) (lf 17114587343)) (node (lf 3391797) (lf 8781397853597086302220) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13624270987) (lf 3473789) (lf 111060607123476) (lf 13624270987)) (node (lf 846773498580074636) (lf 6862873421732043227152) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130305886871693) (lf 8855274919476792344620) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 1157552658589745188) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7674638256168252850316) (lf 756694358065217564) (lf 7453367395972985421850) (lf 7674638256168252850316)) (node (lf 104465954168998) (lf 6862900447727854010392) (lf 104465954168998) (lf 104465954168998)) (node (lf 120410953375891) (lf 8043618185729653817398) (lf 120410953375891) (lf 120410953375891)) (node (lf 17114800343) (lf 141303217799278) (lf 17114800343) (lf 17114800343))) (node (node (lf 102815008776331) (lf 954870334661230632) (lf 115462009045034) (lf 102815008776331)) (node (lf 8523341855) (lf 7527109337371195686940) (lf 8523341855) (lf 8523341855)) (node (lf 120410684874907) (lf 9298239990318203011150) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 1071931485487185928) (lf 3293453) (lf 3293453))) (node (node (lf 29140078370853) (lf 900827140340645946) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 9371873817837565493278) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810641) (lf 882783596853862414) (lf 1810641) (lf 1810641)) (node (lf 3408201) (lf 945866981818056716) (lf 3408201) (lf 3408201)))) (node (node (node (lf 112711552835723) (lf 774708755769425936) (lf 882795691481792534) (lf 112711552835723)) (node (lf 131403519221903) (lf 6198817656675055681552) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 9371900847131911159852) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438094895) (lf 344097) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 99516339626131) (lf 963877533110681628) (lf 127554355527716) (lf 99516339626131)) (node (lf 12416622761) (lf 8043564126041450856472) (lf 12416622761) (lf 12416622761)) (node (lf 14295916693) (lf 8855364999165921312826) (lf 14295916693) (lf 14295916693)) (node (lf 2039993) (lf 6124958618387998687240) (lf 2039993) (lf 2039993))) (node (node (lf 85837127537679366701088780) (lf 927836092177694764) (lf 127556905664586) (lf 85837127537679366701088780)) (node (lf 1056825) (lf 8043735265026314502172) (lf 1056825) (lf 1056825)) (node (lf 6241755165) (lf 9372063002007264231514) (lf 6241755165) (lf 6241755165)) (node (lf 3293467) (lf 1071972169162801160) (lf 3293467) (lf 3293467))) (node (node (lf 3691323431) (lf 963880284506996808) (lf 3691323431) (lf 3691323431)) (node (lf 128107132035269) (lf 7379481348182792060968) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908965) (lf 1157555956050935828) (lf 1908965) (lf 1908965)) (node (lf 3457359) (lf 90169483231246) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 122889) (lf 3195245) (lf 14094024718) (lf 122889)) (node (lf 101716168335497) (lf 1117005968225271886) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410282221707) (lf 8043708250025619996712) (lf 120410282221707) (lf 120410282221707)) (node (lf 132506789159081) (lf 141303082745878) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113811198713999) (lf 734172511369134104) (lf 15570108438) (lf 113811198713999)) (node (lf 7583703057) (lf 7600896307069098344464) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297806) (lf 9298077843139431333934) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991999184976) (lf 17248911468) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 84628054252200188107210772) (lf 900809546275553310) (lf 111061815083046) (lf 84628054252200188107210772)) (node (lf 4094124061) (lf 9150296715071022415900) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 9298086864632337252424) (lf 5973401673) (lf 5973401673)) (node (lf 1153060608667254972) (lf 882780298318888968) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 52228882915351) (lf 981891932828155950) (lf 52228882915351) (lf 52228882915351)) (node (lf 1630403) (lf 9297933719155262193694) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 1157503178955145228) (lf 6376054815) (lf 6376054815)) (node (lf 3162411) (lf 7453178237092054122508) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92919001391241) (lf 3408249) (lf 1044916484389912596) (lf 92919001391241)) (node (lf 59926403964965) (lf 1135039058432458864) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 9371729710346070769708) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1157516374705487908) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849072136) (lf 918823944382414872) (lf 91269800181786) (lf 82209907429036952849072136)) (node (lf 11363464596172608667668) (lf 6862891440528599253016) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16174948559) (lf 7527109350565335220276) (lf 16174948559) (lf 16174948559)) (node (lf 9445818463007429755056) (lf 1157555959406379078) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1270064576834273307) (lf 878297596123529256) (lf 1071972171176067110) (lf 1270064576834273307)) (node (lf 16980091053) (lf 9371720694350722990108) (lf 16980091053) (lf 16980091053)) (node (lf 14564270233) (lf 9371927886321861476428) (lf 14564270233) (lf 14564270233)) (node (lf 3187075) (lf 8781388844198808289288) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 1135006073083625524) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 7600896314765679738910) (lf 47834058006599) (lf 47834058006599)) (node (lf 778273) (lf 141301338177548) (lf 778273) (lf 778273)) (node (lf 3375425) (lf 909804095509184524) (lf 3375425) (lf 3375425)))) (node (node (node (lf 24740957921293) (lf 3383707) (lf 7453367392674450538516) (lf 24740957921293)) (node (lf 1062952877763625100) (lf 5829873768000938803216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 8855337969871575646252) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 1157555957124677668) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161191059) (lf 783715955829489692) (lf 747687700915863588) (lf 14161191059)) (node (lf 3825655833) (lf 8043492068447412797464) (lf 3825655833) (lf 3825655833)) (node (lf 981901281160872082) (lf 9371927874227233570870) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17047683286) (lf 1157555961956515948) (lf 17047683286) (lf 17047683286))) (node (node (lf 8043492070650799079562) (lf 1080956280485314600) (lf 108864805060676) (lf 8043492070650799079562)) (node (lf 17114325179) (lf 8043618171436002656284) (lf 17114325179) (lf 17114325179)) (node (lf 999920078253801626) (lf 9372081009808703979598) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3440913) (lf 14093975560) (lf 3440913) (lf 3440913))) (node (node (lf 160532187676709) (lf 963872585778118714) (lf 160532187676709) (lf 160532187676709)) (node (lf 99135754527527676485877828) (lf 9150566932148176764958) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2105561) (lf 1157533965415399438) (lf 2105561) (lf 2105561)) (node (lf 3162443) (lf 6051198666989325418510) (lf 3162443) (lf 3162443)))) (node (node (node (lf 112711552966797) (lf 810737552788455440) (lf 1071946878649925654) (lf 112711552966797)) (node (lf 131404458745999) (lf 6862900443329807499280) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 9372026947921477763116) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735787) (lf 141300532297770) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108525703317) (lf 1080971123422527516) (lf 8560172045895129923620) (lf 117108525703317)) (node (lf 16711622825) (lf 9371783742546483036184) (lf 16711622825) (lf 16711622825)) (node (lf 14832803989) (lf 8043744288718243676218) (lf 14832803989) (lf 14832803989)) (node (lf 8523849819) (lf 8559928836122088685576) (lf 8523849819) (lf 8523849819))) (node (node (lf 86322065875085) (lf 981879287706239020) (lf 15839412332) (lf 86322065875085)) (node (lf 1564857) (lf 9298140883638609985564) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 9372081028500401651824) (lf 16980353243) (lf 16980353243)) (node (lf 3440925) (lf 639588115719241740) (lf 3440925) (lf 3440925))) (node (node (lf 100066833784994) (lf 1117002669690388552) (lf 100066833784994) (lf 100066833784994)) (node (lf 8560262142083443769540) (lf 9371729708147047514152) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 91262015512598) (lf 15906676933) (lf 15906676933)) (node (lf 3539285) (lf 8707601871202370748430) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 188431) (lf 3211631) (lf 8707745986390446866446) (lf 188431)) (node (lf 6789194545579406164104) (lf 981901280086278228) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8043708269824413548682) (lf 8855419032465845207080) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080992018976014504) (lf 10805788698) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 113811198828687) (lf 756694357796782104) (lf 909834881834975254) (lf 113811198828687)) (node (lf 16174686383) (lf 8043699229632225706000) (lf 16174686383) (lf 16174686383)) (node (lf 5436465229) (lf 9150512897748741242926) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279994892218925104) (lf 1157536168062566468) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 119307280490633) (lf 927831144039825438) (lf 130853024677926) (lf 119307280490633)) (node (lf 8389107765) (lf 7600815248872875294748) (lf 8389107765) (lf 8389107765)) (node (lf 5973385241) (lf 9298239987019668127816) (lf 5973385241) (lf 5973385241)) (node (lf 17114718399) (lf 1044909887320145928) (lf 17114718399) (lf 17114718399))) (node (node (lf 34636696838159) (lf 1144009973803499566) (lf 34636696838159) (lf 34636696838159)) (node (lf 46734412161093) (lf 7527055295275178770462) (lf 46734412161093) (lf 46734412161093)) (node (lf 105785658223678075989245982) (lf 141296639590412) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326251) (lf 7231862344203410636812) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92369178460297) (lf 3506553) (lf 90169885884436) (lf 92369178460297)) (node (lf 90673421238059478307651596) (lf 1135043458626453624) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082885) (lf 9371756731943835041836) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639378441399271468) (lf 17248321572) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 114908697059469) (lf 963859940656201752) (lf 1062934181702877210) (lf 114908697059469)) (node (lf 12685058213) (lf 8043483061248158040088) (lf 12685058213) (lf 12685058213)) (node (lf 14027432081) (lf 8043699249423435006004) (lf 14027432081) (lf 14027432081)) (node (lf 16711852213) (lf 1157552661139882058) (lf 16711852213) (lf 16711852213))) (node (node (lf 102815008792731) (lf 878301994170105896) (lf 13556596778) (lf 102815008792731)) (node (lf 4228341807) (lf 7895990175650529263644) (lf 4228341807) (lf 4228341807)) (node (lf 6241869851) (lf 9372062994310682837068) (lf 6241869851) (lf 6241869851)) (node (lf 3416479) (lf 7453232278088559411208) (lf 3416479) (lf 3416479))) (node (node (lf 270353) (lf 900827140072210486) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 8855274911780210950174) (lf 118211393167559) (lf 118211393167559)) (node (lf 663585) (lf 1071933684510367756) (lf 663585) (lf 663585)) (node (lf 3506497) (lf 108861046964236) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1206988891270283277) (lf 734170311808974864) (lf 738675003700232214) (lf 1206988891270283277)) (node (lf 34637770743847) (lf 6862891436130552741904) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854109071898132620) (lf 8855355984270085161004) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 882796790993436705) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 29139004497941) (lf 837759151358033948) (lf 8781397866791225835556) (lf 29139004497941)) (node (lf 8120639541) (lf 7527028270378879615000) (lf 8120639541) (lf 8120639541)) (node (lf 12544200349672429617172) (lf 9371846811632964010042) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2039929) (lf 6124949611188743929864) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 783720904101576748) (lf 129755526299716) (lf 8043618172539877081226)) (node (lf 12819226783) (lf 9371783744745506291740) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 9298276022413756923988) (lf 6241869909) (lf 6241869909)) (node (lf 3293461) (lf 8560172030501967134728) (lf 3293461) (lf 3293461))) (node (node (lf 810742502202319010) (lf 1116994973108994106) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 119310502125765) (lf 9372026940224896368670) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445732885817342951584) (lf 1157554856136638478) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3293515) (lf 78068144324622) (lf 3293515) (lf 3293515)))) (node (node (node (lf 918828892453707914) (lf 900809545336029200) (lf 891803990382395414) (lf 918828892453707914)) (node (lf 1071961176731410574) (lf 8043492064049366286352) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532717255) (lf 8043591159733843034158) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507191861423) (lf 129753177489450) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 954848893111279762) (lf 1144003926019784732) (lf 945866983428669476) (lf 954848893111279762)) (node (lf 4228341803) (lf 9372026936926361485336) (lf 4228341803) (lf 4228341803)) (node (lf 1540282755513507910) (lf 9298140900131284402234) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 8389353531) (lf 6051198663690790535176) (lf 8389353531) (lf 8389353531))) (node (node (lf 103914386137229) (lf 1135001675037114412) (lf 945864786552864836) (lf 103914386137229)) (node (lf 1548473) (lf 9372080982320913285148) (lf 1548473) (lf 1548473)) (node (lf 14832803997) (lf 141302814277665) (lf 14832803997) (lf 14832803997)) (node (lf 3408159) (lf 81373255860236) (lf 3408159) (lf 3408159))) (node (node (lf 31338833174565) (lf 927853684363739212) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 7527109343968265453608) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 2105366) (lf 15369543845) (lf 15369543845)) (node (lf 3293535) (lf 7305658328797149446158) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 581655) (lf 3408241) (lf 8560199055398266290190) (lf 581655)) (node (lf 8560118009301034107016) (lf 1135024764781297750) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1679437) (lf 9372026945722454507560) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 1157532866709061658) (lf 16040960235) (lf 16040960235))) (node (node (lf 927837191354318991) (lf 783715955561054232) (lf 1062958370958917654) (lf 927837191354318991)) (node (lf 11879653521) (lf 9371873810140984098832) (lf 11879653521) (lf 11879653521)) (node (lf 5436448841) (lf 9371927869829187059758) (lf 5436448841) (lf 5436448841)) (node (lf 132507192074449) (lf 1157555959272161348) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 972878685320454280) (lf 981874339568369694) (lf 8707745999584586399782) (lf 972878685320454280)) (node (lf 12685107381) (lf 6862963500321660567580) (lf 12685107381) (lf 12685107381)) (node (lf 14564384981) (lf 9372081006510169096264) (lf 14564384981) (lf 14564384981)) (node (lf 1056895) (lf 738665108498317320) (lf 1056895) (lf 1056895))) (node (node (lf 86441664369572614550798350) (lf 918833290969448500) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117111747322053) (lf 7379508364282998194206) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 1157515273583230988) (lf 14967070879) (lf 14967070879)) (node (lf 3522861) (lf 8781388846397831544844) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9597722763) (lf 3375485) (lf 8560036929110215540756) (lf 9597722763)) (node (lf 103915460010125) (lf 5756068777307456864272) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 7600896322462261133356) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 891802890870751265) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 97316510998665) (lf 1134996726496591896) (lf 14094123034) (lf 97316510998665)) (node (lf 1499191) (lf 6198817661073102192664) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 9371927873127721943092) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 138555109966004) (lf 141302815146088) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 102814874558603) (lf 918826693899681832) (lf 15972810794) (lf 102814874558603)) (node (lf 4228309023) (lf 8043591149838238384156) (lf 4228309023) (lf 4228309023)) (node (lf 121510733373595) (lf 8855419053356566134862) (lf 121510733373595) (lf 121510733373595)) (node (lf 3547567) (lf 8781397851398063046664) (lf 3547567) (lf 3547567))) (node (node (lf 1319057) (lf 1080963977066709046) (lf 1319057) (lf 1319057)) (node (lf 117661570228418) (lf 8043681222930297585694) (lf 117661570228418) (lf 117661570228418)) (node (lf 1827025) (lf 738668406630522894) (lf 1827025) (lf 1827025)) (node (lf 3195205) (lf 945863683283124236) (lf 3195205) (lf 3195205)))) (node (node (node (lf 95117487743115) (lf 734173610343907344) (lf 1044919782924828694) (lf 95117487743115)) (node (lf 61026049810447) (lf 7895909104260166680592) (lf 61026049810447) (lf 61026049810447)) (node (lf 43435743043599) (lf 8043708252224643252268) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 1157536166049300518) (lf 1957999) (lf 1957999))) (node (node (lf 1243039680132481045) (lf 918823944650850332) (lf 107763145932836) (lf 1243039680132481045)) (node (lf 12416639157) (lf 9371702677753190219800) (lf 12416639157) (lf 12416639157)) (node (lf 14832804051) (lf 9298077849736501100602) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070709319761976) (lf 8559919828922833928200) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 51129237069845) (lf 900814494413422636) (lf 127556637229126) (lf 51129237069845)) (node (lf 499769) (lf 8043699236229295472668) (lf 499769) (lf 499769)) (node (lf 6241820749) (lf 9150666044325327929434) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 8560181037701221892104) (lf 3424537) (lf 3424537))) (node (node (lf 1026919682631049378) (lf 918844288233209928) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912455614601) (lf 7895981175048344272936) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925315) (lf 17248190484) (lf 1925315) (lf 1925315)) (node (lf 3457357) (lf 1071934784021905422) (lf 3457357) (lf 3457357)))) (node (node (node (lf 43432789811215) (lf 927831143100301328) (lf 1062940778772611094) (lf 43432789811215)) (node (lf 3288719401) (lf 8043537100045640073232) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717199) (lf 8043618181331607306286) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788374702) (lf 17248583748) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 2080579607) (lf 774708756708950046) (lf 8781695104366632828964) (lf 2080579607)) (node (lf 12752224443) (lf 6346391615862070296604) (lf 12752224443) (lf 12752224443)) (node (lf 14564384967) (lf 9298276008120105762874) (lf 14564384967) (lf 14564384967)) (node (lf 745531) (lf 7305577260705321746440) (lf 745531) (lf 745531))) (node (node (lf 6936696433977169445004) (lf 837765199141748782) (lf 945866985710370886) (lf 6936696433977169445004)) (node (lf 1515697) (lf 9297915704756752678942) (lf 1515697) (lf 1515697)) (node (lf 9298154428528259072156) (lf 1157532865501102088) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3195173) (lf 738667307118805004) (lf 3195173) (lf 3195173))) (node (node (lf 57728185999397) (lf 981896882039767116) (lf 57728185999397) (lf 57728185999397)) (node (lf 1486237360290627659) (lf 9371783751342576058408) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 62129453998121) (lf 141300532297750) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408225) (lf 9529802766) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 1335443) (lf 3539297) (lf 107761669537806) (lf 1335443)) (node (lf 92919941079177) (lf 1144026468625399884) (lf 92919941079177) (lf 92919941079177)) (node (lf 129206509478091) (lf 8043699242826365239336) (lf 129206509478091) (lf 129206509478091)) (node (lf 128108474212521) (lf 141302814277654) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113809185431691) (lf 1080953530431176720) (lf 13288128534) (lf 113809185431691)) (node (lf 7583703085) (lf 9371729694952907980816) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297862) (lf 9150485876150976970798) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 2105554) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10256777044239291973655) (lf 819744752982736926) (lf 115459861332006) (lf 10256777044239291973655)) (node (lf 1548349) (lf 7822131141761518780444) (lf 1548349) (lf 1548349)) (node (lf 999917878962176198) (lf 9371864833728054919240) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16980484317) (lf 747672307484508168) (lf 16980484317) (lf 16980484317))) (node (node (lf 1302559) (lf 954858789453594670) (lf 1071984268756762728) (lf 1302559)) (node (lf 2105505) (lf 7822194193255813709854) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 1157552656710696968) (lf 6376087583) (lf 6376087583)) (node (lf 3457321) (lf 6051225687487578062860) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40133852274697) (lf 3539313) (lf 738671705165316116) (lf 40133852274697)) (node (lf 1417261) (lf 1144034163059310682) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 7527055302971760164908) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 1062934181702803482) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82208726765350394861289480) (lf 878304192119652376) (lf 90170288537626) (lf 82208726765350394861289480)) (node (lf 33538661720085) (lf 5829873772398985314328) (lf 33538661720085) (lf 33538661720085)) (node (lf 7583965201) (lf 9372062977818008420398) (lf 7583965201) (lf 7583965201)) (node (lf 9445818464107210014928) (lf 1157552660871446598) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 50031738724379) (lf 774711505823563816) (lf 945866983562887206) (lf 50031738724379)) (node (lf 12685058205) (lf 8043555121041219354652) (lf 12685058205) (lf 12685058205)) (node (lf 16711885013) (lf 8855419052257054507084) (lf 16711885013) (lf 16711885013)) (node (lf 2105597) (lf 945846090828382216) (lf 2105597) (lf 2105597))) (node (node (lf 999903581619609754) (lf 981883685752750132) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1026937276696404162) (lf 8043600158137004769310) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 14966972575) (lf 891789696731193356) (lf 14966972575) (lf 14966972575)) (node (lf 3424565) (lf 9395585036) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13624369291) (lf 3506557) (lf 14094073876) (lf 13624369291)) (node (lf 1062952877965025444) (lf 8043465042451602014224) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306155323533) (lf 9297996777246626889772) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091565) (lf 1062939679260966945) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7674638256168252850312) (lf 878294296783290396) (lf 945863684222648346) (lf 7674638256168252850312)) (node (lf 1515577) (lf 7379409281792660979736) (lf 1515577) (lf 1515577)) (node (lf 981902380739748034) (lf 9371783759039157452854) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 17114800311) (lf 1157554862176436328) (lf 17114800311) (lf 17114800311))) (node (node (lf 120409073901723) (lf 963862690173468712) (lf 1062958370958917674) (lf 120409073901723)) (node (lf 12819325111) (lf 7600896313666168111132) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253867210) (lf 9372026966613175435342) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326221) (lf 107761266884616) (lf 3326221) (lf 3326221))) (node (node (lf 1315079681447624741) (lf 918836589504331834) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 40136939708425) (lf 8043735266125826129950) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105565) (lf 882794047180668942) (lf 2105565) (lf 2105565)) (node (lf 3457353) (lf 8707773006888699510796) (lf 3457353) (lf 3457353)))) (node (node (node (lf 95118293082253) (lf 878296495001272336) (lf 115459727065110) (lf 95118293082253)) (node (lf 105015105872015) (lf 6346391609265000529936) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929432590) (lf 9371909854331165917228) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648386740367253582) (lf 1318954) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 117108525670547) (lf 981874339434151964) (lf 129753378816036) (lf 117108525670547)) (node (lf 12416622745) (lf 9297942723055982067736) (lf 12416622745) (lf 12416622745)) (node (lf 14564368581) (lf 9298086856935755857978) (lf 14564368581) (lf 14564368581)) (node (lf 16712016089) (lf 78074452492296) (lf 16712016089) (lf 16712016089))) (node (node (lf 85837127663781805736280084) (lf 954857689941966892) (lf 129755928952906) (lf 85837127663781805736280084)) (node (lf 401441) (lf 8043744272225569259548) (lf 401441) (lf 401441)) (node (lf 8389369885) (lf 9372081016405773746266) (lf 8389369885) (lf 8389369885)) (node (lf 3326235) (lf 8707908112678497615880) (lf 3326235) (lf 3326235))) (node (node (lf 100617059377319) (lf 981894680869027912) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455598217) (lf 8043564134837543878696) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241477) (lf 141297579147286) (lf 15638241477) (lf 15638241477)) (node (lf 3539279) (lf 7305649321597894688782) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 188425) (lf 3244397) (lf 127552879132686) (lf 188425)) (node (lf 128104447402121) (lf 1135020366734786638) (lf 128104447402121) (lf 128104447402121)) (node (lf 129206375243915) (lf 8855364989270316662824) (lf 129206375243915) (lf 129206375243915)) (node (lf 136904835670185) (lf 141303216979990) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 96217938911371) (lf 878287699444989976) (lf 15838576662) (lf 96217938911371)) (node (lf 11879702701) (lf 8043618164838932889616) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125265038) (lf 9371864819434403758126) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991999184944) (lf 17248927854) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 84628054252200188107210760) (lf 900827138461597726) (lf 14094221350) (lf 84628054252200188107210760)) (node (lf 8389107771) (lf 9297870667660967264284) (lf 8389107771) (lf 8389107771)) (node (lf 5973401625) (lf 9371873840927309676616) (lf 5973401625) (lf 5973401625)) (node (lf 2089087) (lf 891787497707847688) (lf 2089087) (lf 2089087))) (node (node (lf 34636696870927) (lf 1080959579020197934) (lf 34636696870927) (lf 34636696870927)) (node (lf 1663171) (lf 9371720695450234617886) (lf 1663171) (lf 1663171)) (node (lf 8523604047) (lf 725160913262510092) (lf 8523604047) (lf 8523604047)) (node (lf 3195179) (lf 945840593538596876) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110511187435657) (lf 3424633) (lf 84672327663636) (lf 110511187435657)) (node (lf 59926403964941) (lf 1144046257687216240) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947140) (lf 6862999537914772619308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1639378441600868428) (lf 90162772344865) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 82209907429036952849055752) (lf 927831143637172248) (lf 945847191547985946) (lf 82209907429036952849055752)) (node (lf 12416622757) (lf 7379400274593406222360) (lf 12416622757) (lf 12416622757)) (node (lf 14027448465) (lf 7600896326860307644468) (lf 14027448465) (lf 14027448465)) (node (lf 16980582629) (lf 115462277513249) (lf 16980582629) (lf 16980582629))) (node (node (lf 1270064576834289691) (lf 810740302842593320) (lf 8781695105466144456742) (lf 1270064576834289691)) (node (lf 16980091037) (lf 6715398554930970476572) (lf 16980091037) (lf 16980091037)) (node (lf 16711884953) (lf 9298239989218691383372) (lf 16711884953) (lf 16711884953)) (node (lf 3252619) (lf 91268592222216) (lf 3252619) (lf 3252619))) (node (node (lf 270367) (lf 1144013272338382900) (lf 270367) (lf 270367)) (node (lf 5302198343) (lf 7822257243650597011486) (lf 5302198343) (lf 5302198343)) (node (lf 761945) (lf 1157552656979132428) (lf 761945) (lf 761945)) (node (lf 3408193) (lf 1062926485121482764) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42333143965709) (lf 3408255) (lf 945863683819995156) (lf 42333143965709)) (node (lf 8707709976289488437388) (lf 6198808649475800924176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629901) (lf 9298059827641410191404) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127393965) (lf 91270269976614) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161240211) (lf 810737553593761820) (lf 91270471270436) (lf 14161240211)) (node (lf 8120639543) (lf 8855148807692109463576) (lf 8120639543) (lf 8120639543)) (node (lf 981902380672499858) (lf 7600959380553625829434) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17047683254) (lf 5460866824533992112136) (lf 17047683254) (lf 17047683254))) (node (node (lf 8043618172539944263826) (lf 1116985077504344104) (lf 111063828348996) (lf 8043618172539944263826)) (node (lf 12819292335) (lf 8855274910680699322396) (lf 12819292335) (lf 12819292335)) (node (lf 990912328639266970) (lf 9371927890719907987540) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3457297) (lf 127552476479496) (lf 3457297) (lf 3457297))) (node (node (lf 99517413531813) (lf 981886984287633466) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485877768) (lf 9298140884738121613342) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777825) (lf 1157536164438687758) (lf 1777825) (lf 1777825)) (node (lf 3195211) (lf 81373390077966) (lf 3195211) (lf 3195211)))) (node (node (node (lf 774704907479523466) (lf 878300893047848976) (lf 91262283989014) (lf 774704907479523466)) (node (lf 855780697969049742) (lf 7379409277394614468624) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858267791) (lf 9298276000423524368428) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192090831) (lf 141300800765994) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136316053) (lf 1116982328255512604) (lf 8707745998485074772004) (lf 117110136316053)) (node (lf 16711622809) (lf 7822320290746845429784) (lf 16711622809) (lf 16711622809)) (node (lf 14295802005) (lf 9371909862027747311674) (lf 14295802005) (lf 14295802005)) (node (lf 8523849787) (lf 8707502788712033533960) (lf 8523849787) (lf 8523849787))) (node (node (lf 103914386186389) (lf 981891932693938220) (lf 15973630062) (lf 103914386186389)) (node (lf 1564849) (lf 9371927859933582409756) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 9372081032898448162936) (lf 14832853149) (lf 14832853149)) (node (lf 3473693) (lf 8707502790911056789516) (lf 3473693) (lf 3473693))) (node (node (lf 100067236438178) (lf 1135017068199903304) (lf 100067236438178) (lf 100067236438178)) (node (lf 7969930299079227113608) (lf 7896017203845363302440) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 10804871190) (lf 15906676901) (lf 15906676901)) (node (lf 3359063) (lf 8781388847497343172622) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 319503) (lf 3285391) (lf 8781532962685419290638) (lf 319503)) (node (lf 8560118009301034123428) (lf 1117009266760155220) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634004080183119200394) (lf 9298140890235679752232) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117020815994978472) (lf 10335821850) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 783713206245908618) (lf 878294296514854936) (lf 1044942872669356054) (lf 783713206245908618)) (node (lf 11879686313) (lf 9298077826646756917264) (lf 11879686313) (lf 11879686313)) (node (lf 5436465225) (lf 9298086850338686091310) (lf 5436465225) (lf 5436465225)) (node (lf 132507192107241) (lf 115461874810913) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 828750302635262088) (lf 954852741804097566) (lf 7453367402570055188518) (lf 828750302635262088)) (node (lf 4094009373) (lf 7895963154052764991516) (lf 4094009373) (lf 4094009373)) (node (lf 8120901705) (lf 9372026963314640552008) (lf 8120901705) (lf 8120901705)) (node (lf 17114587327) (lf 1062924286098063368) (lf 17114587327) (lf 17114587327))) (node (node (lf 52228882882575) (lf 837768497676632116) (lf 52228882882575) (lf 52228882882575)) (node (lf 178125984563269) (lf 7822203200455068467230) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070935) (lf 693631310643806220) (lf 14967070935) (lf 14967070935)) (node (lf 3391789) (lf 7305649320498383061004) (lf 3391789) (lf 3391789)))) (node (node (node (lf 109961364504713) (lf 3539321) (lf 8560027921910960783380) (lf 109961364504713)) (node (lf 90673421238059478307602444) (lf 1144050655733727352) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323595) (lf 6863008545114027376684) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091627) (lf 882795691481792545) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 97316511015049) (lf 981874339165716504) (lf 107762474844186) (lf 97316511015049)) (node (lf 12685058197) (lf 8855139800492854706200) (lf 12685058197) (lf 12685058197)) (node (lf 16174948553) (lf 9371864822732938641460) (lf 16174948553) (lf 16174948553)) (node (lf 16980287669) (lf 1157554860163170378) (lf 16980287669) (lf 16980287669))) (node (node (lf 120407194837147) (lf 837761900606865448) (lf 1720362) (lf 120407194837147)) (node (lf 4228341791) (lf 8855220867485170778140) (lf 4228341791) (lf 4228341791)) (node (lf 6376087579) (lf 9372081008709192351820) (lf 6376087579) (lf 6376087579)) (node (lf 3449251) (lf 945847190340026376) (lf 3449251) (lf 3449251))) (node (node (lf 1319071) (lf 927841589735833654) (lf 1319071) (lf 1319071)) (node (lf 963883583378350274) (lf 9150422816960100646942) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 106390194915959185433296928) (lf 1157555955514064908) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522881) (lf 111060070252556) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1207006484530069517) (lf 878285499884830736) (lf 747682203089190934) (lf 1207006484530069517)) (node (lf 25841409253391) (lf 7379400270195359711248) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898083468) (lf 9150503889449974857772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368015970476) (lf 1157532867514368038) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 46731190542357) (lf 878304192388087836) (lf 11006197796) (lf 46731190542357)) (node (lf 3825541145) (lf 7600815246673852039192) (lf 3825541145) (lf 3825541145)) (node (lf 119311307530437) (lf 7822338323837052616762) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693423836756508760) (lf 7231754255613330292744) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 1286173) (lf 810742501865848876) (lf 130855037943876) (lf 1286173)) (node (lf 17114325167) (lf 7822320292945868685340) (lf 17114325167) (lf 17114325167)) (node (lf 6241869901) (lf 9372081013107238862932) (lf 6241869901) (lf 6241869901)) (node (lf 3211543) (lf 8707745983091911983112) (lf 3211543) (lf 3211543))) (node (node (lf 8412526040113757855906) (lf 1135009371618508858) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128106595147973) (lf 9372080983420424912926) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925349) (lf 1157555955648282638) (lf 1925349) (lf 1925349)) (node (lf 3342667) (lf 9529638926) (lf 3342667) (lf 3342667)))) (node (node (node (lf 918828892453732493) (lf 900827137522073616) (lf 909818389160312854) (lf 918828892453732493)) (node (lf 1071961176664227982) (lf 8855148803294062952464) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 113813078204559) (lf 9371756733043346669614) (lf 113813078204559) (lf 113813078204559)) (node (lf 131407411798191) (lf 141303082745898) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 954862087250813074) (lf 1144021518205829148) (lf 8707773020082839044132) (lf 954862087250813074)) (node (lf 4228341787) (lf 9372062965723380514840) (lf 4228341787) (lf 4228341787)) (node (lf 1540282755513507862) (lf 9371927876426256826426) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 1040475) (lf 6124985639985762959368) (lf 1040475) (lf 1040475))) (node (node (lf 121506572181645) (lf 1144008874291871788) (lf 945866985576153156) (lf 121506572181645)) (node (lf 1548465) (lf 6346436652957855711262) (lf 1548465) (lf 1548465)) (node (lf 16980353229) (lf 1157502079175065608) (lf 16980353229) (lf 16980353229)) (node (lf 3473695) (lf 7231790286609372577804) (lf 3473695) (lf 3473695))) (node (node (lf 22542605918217) (lf 954875282128011340) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 7600896320263237877800) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 107756703195158) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 945847190742679566) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 581671) (lf 3441009) (lf 8707773007988211138574) (lf 581671)) (node (lf 32438747504683) (lf 1144031964036055126) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921925) (lf 9298275998224501112872) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726091) (lf 909811792090505242) (lf 15906726091) (lf 15906726091))) (node (node (lf 927837191354310794) (lf 878297595049787416) (lf 127557442535446) (lf 927837191354310794)) (node (lf 16174686377) (lf 9372026932528314974224) (lf 16174686377) (lf 16174686377)) (node (lf 7583965261) (lf 9150666020136072118318) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074417) (lf 909835981346619425) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7969822190145161560200) (lf 981891931754414110) (lf 8781532975879558823974) (lf 7969822190145161560200)) (node (lf 12685107373) (lf 7379472334386467536924) (lf 12685107373) (lf 12685107373)) (node (lf 14564384969) (lf 8855365009061525962828) (lf 14564384969) (lf 14564384969)) (node (lf 1056893) (lf 90169080578056) (lf 1056893) (lf 1056893))) (node (node (lf 105014032031887) (lf 918841538447507508) (lf 105014032031887) (lf 105014032031887)) (node (lf 125907840344261) (lf 7600869293167915466782) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038159) (lf 141296639754252) (lf 14967038159) (lf 14967038159)) (node (lf 3359023) (lf 91268860657676) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10403029131) (lf 3391869) (lf 9932455956) (lf 10403029131)) (node (lf 130304812884133) (lf 5829855753602429288464) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 7822257251347178405932) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 1157533966891794468) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697043081) (lf 1144003925751349272) (lf 127553684439066) (lf 114908697043081)) (node (lf 1396149973103861782) (lf 6346391613663047041048) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 120410953392339) (lf 9298239976024551850036) (lf 120410953392339) (lf 120410953392339)) (node (lf 138555109834932) (lf 129756465823777) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 120407060603019) (lf 918841537642201128) (lf 909834881834975274) (lf 120407060603019)) (node (lf 8523341879) (lf 6863008536317934354460) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066955) (lf 9298140911126400680014) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 9127149576) (lf 3195149) (lf 3195149))) (node (node (lf 1351843) (lf 1116992774085738550) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 8043699237328807100446) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 1157516373229092878) (lf 2105567) (lf 2105567)) (node (lf 3227973) (lf 8707745985290935238668) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112709673787531) (lf 878288798419763216) (lf 747687700647411734) (lf 112709673787531)) (node (lf 61026049777679) (lf 8043483056850111528976) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 8855364991469339918380) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574799) (lf 1157552658723962918) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 86321931657363) (lf 927848736091652124) (lf 108862657576996) (lf 86321931657363)) (node (lf 12416639145) (lf 6862963498122637312024) (lf 12416639145) (lf 12416639145)) (node (lf 121510330785941) (lf 9371864826031473524794) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070709319761976) (lf 8707493781512778776584) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 33537051025421) (lf 900827139401121836) (lf 129755660517446) (lf 33537051025421)) (node (lf 499761) (lf 9371864809538799108124) (lf 499761) (lf 499761)) (node (lf 8389369941) (lf 9298239996915272777818) (lf 8389369941) (lf 8389369941)) (node (lf 3490073) (lf 8560199052099731406856) (lf 3490073) (lf 3490073))) (node (node (lf 1368103) (lf 927851485340483656) (lf 1368103) (lf 1368103)) (node (lf 128107668906183) (lf 8043555127638289121320) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925283) (lf 909815645347594260) (lf 1925283) (lf 1925283)) (node (lf 3490125) (lf 84671925010446) (lf 3490125) (lf 3490125)))) (node (node (node (lf 43433863553039) (lf 954852740864573456) (lf 344086) (lf 43433863553039)) (node (lf 3288719377) (lf 6862963493724590800912) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491847) (lf 8855274920576303972398) (lf 131406606491847) (lf 131406606491847)) (node (lf 1080995317913600174) (lf 13288874054) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 30238650343447) (lf 878296495940796446) (lf 8781713118765142343716) (lf 30238650343447)) (node (lf 104466222637210) (lf 6420178592157042720796) (lf 104466222637210) (lf 104466222637210)) (node (lf 122609976631495) (lf 9372062984415078187066) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072701) (lf 8559955857719852957704) (lf 2072701) (lf 2072701))) (node (node (lf 8117288054694580748428) (lf 900815593925050414) (lf 8560199086184591867974) (lf 8117288054694580748428)) (node (lf 1515681) (lf 6862963501421172195358) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 1157533965012746248) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 747674506507763724) (lf 3227941) (lf 3227941))) (node (node (lf 57727112224777) (lf 1080976071694614604) (lf 57727112224777) (lf 57727112224777)) (node (lf 181424653697099) (lf 7527172394363048755240) (lf 181424653697099) (lf 181424653697099)) (node (lf 66527500509225) (lf 111055640731670) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440993) (lf 882783596853936142) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p33038 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47c406980d5253947c60d891f0940f0e1c9408d2d0e4a28143938d370e5634c42e6838100ce316c3148d890be6077415c811f1bc649bc57842a9a502171c1c3837b01420aa40e7807700e600fc15c818085531c940da92810096070c3948d350e4e34dc2e68387070232dc18a82d5032a2bc408f80d3055a1e9c39b876d0552493c5af42a98e521c9c07686be832b1ca43928d3505aa1c9c69b83152502070c2e3838706f6065406980d516be060401f8a070e6a1e94154529986d21ec45e0c737105e1b6a503c7290e4a34d416a87271a6e0c543958d31051a06d45038a050e361ebc1b481390016337c09883371781065639487251a6a146c16a87271a6e0c543958d31094e0a340da92810096070c38d85bf070e0dcc15687a50e6a1d2c3ad87af015604341b48079032a06ac5e052819a5a0e141bd824b0e4a1ca469a872b1a624a042fc8d070bf6302c94b8a991a5a28143938d370b8e0e1c1bd8c5b0c5236cc02685f316be474c0c252978ba20e1c1c2803101914a0694b8725253232dc2f487290e56171c1c3837b057206145af92810c254a7608f8af0a5031c9494c8cb7252e34b43938d370e5634c42e88387070a073c1098c5b01924a0454c529b8bd21cac39482090c254a663948727054a4a5c2f486bca52f0dec69683850e4a1cac69887271a6e3b1c314824b18b54a56067800a9a5b1ca43928d350e5634c439386571a5a4a342f591f50c264a4e60585fb1d154a461cb928fa4ba0722696cd2d251b1ca439385eb0d7934b602587270e56195c12086250e4a1ca41c0837b0bd6194430f86bb1a5a2d7c945c0f105754a263b588410eb534b639287271a6e1c6c2e385bf06f60dcc0d8856706361c14423873b0ee205a409083010a9a337c0938d2c90431ce4410465b85b6499232bc65b0bae195a943c38506f6002c94281cf007201741255285870a4a0e1bd8246a503055c1138629009a01dc6d9527f9afe35f41e28d86a4fb1b7c1e8927b90661f1e41187c68c371cac39481d3039e186a3c5c73d0f1549e62e683870702046a93bc7290e4e49d62f886baa4e7179430952718e521c9c35d526f82163832936c183008e002a935c28d094e02ba934c28d094e1a52933c3150e09499618d85670dbe1c14931c82d24c3210441f525f854a1af292ec78124b71fdc3e052598bd617823b0c73d0ec1495e39492558e4a1b3a929c5d70e521c9c15c86bca4a313bc35d524f8ace05aa926d1df1059492e1ce86baa49339dc6d9822b1c91491e2e3838706f6061406581829a531cac3948d290c4e3572922c04302a9490e39587270c3a19428d2c39123494906067923f8086002a91ec7250b4a175291dc56f027e060a90dd21524352cae14b81cf04290c3e91d830f06162caa91dcb1d06322d4a91cc3690dba481c3d843bd871a0ef2909c4b1242548de5f9816aa41f16fc392920ea46b0dcc2df81a8827304f409c800aa46700fc03952018b6e480426a4151837215bc0a852318e6a1e94156522fa3f61c42916c1b906420d1c1c45209869e48228c7c37d06da463a915c5e903b5484e1ce83ee82a316642ea414f82a200040a74da5871612ac2cc922324261754202852507511ab639584b70d59368e6d18da5071148a61ce857108a5489e30385e0a44b1cac35652238ad215ac1d45221819603ca90fc7af06d1484e25592130ba9487628283f4a43707bc10a521987160e9a8fdd1fb06d1485e0e7821ca42b06fc0e08214a4270f542445211871a002a907c489091e188433e520d807e01ba57bc71d0e422bda905c73d100d48260f382c4a40f1cdc4174bf38b6e1dac42087fc97c72fcc1a18be2a40b21043cb52038c421782900c7fd23ff21043f448038e76200c2db479b8ac618b411b84330f361f7e40287dea3fb0da48f091fb8f5a212e426884a8eaf20ec3ab51f990821e9271dc735105a1b6a71cce3b1c720e228fbc51309a947d614b8325039e09128f9c1bb023a17341c451f182d60ab43b691ef90621e9a8f6c5e30bc1045e0dd8116834b06dc0d24e678ee20da439d87b49ca339a473383889c9f393c7288388a3d70d1c17d51e98722138426651e78a5204760dd811ca3cb139426651e387f610c21dbc38d076d1c4638e858f0e21478638e8710a3bf21043b551dd8e461a4c8edc3691042208c3d951d98e3e1c8c31851d7908220723f7c84d0fdd1f8642687e090731e34405c839101547568d78400a3a70ae40ee51d18e561c9c3928d4d0cc235128e7c5bf070e0dcc0a181a68f2b17441c3838500d60312399c7330f291f4620191af04491e4641487d08e5f1e440e4872f0efd1e0e3998782887f0e3c21f83a8a39b07348df878ca39703a400551c982b204b28e3c7290e4a47161c08373058a1b3a8e1c017003e37328e0c4e10d7546fe41c877aa37b039400551bb8e521c9c1c0837b0d7a0aec8dcc7290e4e139435d51b7816246d601e809aa367007c75051b1a3520e5a8d7c793235b1fdc3ea51ab88020e6c8d4c7cd0f7720e43dd51a78e521c9428186cca34b13841d451a38462109c0ac8058a343177c2ee919f807a002a8cec4230735466e39487270d7946664148790a32f141c3664dfd8036007c6fe519584b208928c9ce7304b23b228c8c38506e6463e0e0826ea31b128c14585fd0d25462e1c2838103ce085a8c4c3b507d9) (ReplayFast.packedGroup 6 0x16fc1b9803d03562f5496992af16e14b4e0d7803f00961c9c392872b1ada1ca46b5871b06f6159c18d92bb0ed61cd43d792d718da4b4c60e82d905060da419b925723d633ea969c7250e5600cc0168d17153e0a1496952d78e4e1c943958d6d0ace06bc02592bb0ee21cec423876b0e6a1d2c18d803d00421c6c1c2837b06e601740328a9f032a1284057827f0512328c60e826f040e091c96ac6250e094b4e3958725094a06c43a585cd070202bc0108027023a2bd2968c7270e4a1cac6b6871b0b8e16fc1c38dbb00960194031803d007e017c0208c6d16e248d454f83190ace2f542528bf3259f15346b04bf3836204942c38bf302d136ee39587250ba2171c1c3838506f6114c2068045008e10246b080c5030648d46a38a9f16e22f5403e81251b754b3638d85d10b8e1dac41f92bb0e0a012c3128456a5970b6c36d8111106a4b26402875ea58b0a0434a5193a58a4b1c1e291931cbd4b1e72d8e6d04b23ab2962ce6b1d3a096472b52c3808a002a956c5fd25594b06395872504d619f295fcea71d6a116c76452bd85aa499c2d786dea5770c6c0b5527f8e561c9424f84951a8d497639487270bd6494439487250ba217341f7925d24de4aec68d526fa4de49fc74983c91d314aee92e838507024aec2e685d107de49749588e8aa5431ca495052b18e561c9495885f925794ac639587252562345a90bc3850702485a95cc72b0e4e4ade2f58652a4db171c1c3837b24da03d295ac5b70eba20c43ff40e781ce002a3a7c7390e9d4a8639385eb0d7539f640d8d2d909a1dca688c7350fd213523bdc38b0bda0ea20e3c0d3032a1ca439387250e3617442e68d2d038e1afc15c877b0bd617949508e9b1d8e39f475483ed078a344468d8d1d0aba144c95a928518a14ad618c870510864ace39b87eb09a539f695091a71cf94a863bd85eb038e1c9c39486bf0572065494287c0a32f0444944816a9cfb1dec2f58ec08ef749c40e3c1950e561c9c39284e5038e17642ee8a31147619443138ec0838f134469681c70e561c9c1c2837b232e471c0e0877b0cae4a3495b8227054a0ae407780e9048a0efc005805d006a07c473e477b832a4a843e0929f25091cb6396877b03914a8e10382a8a5431394760529f8e521c9c9505293807e48d293bc38106e60b128cbc4e51bf31ca439285cd0b7e465a6bec7290e4e176c35e4c058c22085a0e3c1950e561ca439285d10b9a0e141c081c707de49746be926f1a2e346c6fc85eb251a0ae410e91b9180a17ec75e4df98b9a17441f78df924ba1ca4393838507024ae495a526fa4fe0f2c9494d7d838e49742e685d107de065439587290e4a0e141c08d7d1d263a641e48d171a3637e42fd8e9b180a4acc946525d8bca34c26fcc72b0e4e1c9468e86271a2d071e93b85e50e561ca43098611077e49740e38d7d001e37e23e0c72b0e4e1c9493792a31ad9071e1c281f10bca065439487270e4a17441c386bd0d764aa415282b909a24a1450380c90f8239246d981c700a6014453147c1870a0dec127926f253d1cc693884d107321f04398878124be072a92ec1f10e561ca43938657251a089c15282b90d76134473ece351cfa071e0e3925d073149de0ca85d10b9a0e141c0837b06e60fdc95b91f324ed4ad62e885cd07ee1cac3948725256a3b1c6b58d17257b17fc60e42a9837e0aa295dc7290e4e4ae293bc7290e4e0e141c0927725734a8410e52778ba217341fb87290e4e1c9494092b50c4e35bc68e8af9184617e493b52b7871a1cac39487270ba216fc1c2837b0cae17ac94686512486187c15c85df048a0ee435d848d01d2467a95ac5d10b9a0fdc39487251d8e3a6c6c483cb2562346a959c2b904394ac62fd8c04a55f1ca439380ed01d61afa956c0291b0d4aae2fc80271b0d4aa639487270d7a4a9e07886ba832f1c9c39285bf06e60e1c0d58bd70e5235bc38d85d10b9a0fb46e98e991d4e381c68e819707864a962db86df240e1ffa951c62b18e54a8615c85f30d794a7e39387250e5635b42e88387070a0dec064824f154a31cc028862b1b654a763958727070a0dec1228656a4df1cac392926ea5270f1c75352818e561ca430c87251ad62bd460e8d170bfe49de0158d86a4df189c3168c6c81cf1ca439380e701ca1afa698c72b0e5217442e683ef0c2134b62779276832b065469687250e5634c43938d3724de18a49428c5aa4df34b4746524f87020dec27782baa3af0fa41d24d35a4ba072a683c72b0e52083c30947538e7a1d4a5e0c385032a1c9469687271a6e1cac698837b049e316c314924895e306246e941d397821d320cacd2d0e4a28143948d350e4e34dc3958d31032a302c2fd81d318b6076431485e91d8d074e57881950e521cac0e986130e521c9469a872b1a6206549494af18e4a065450282a98be6076a0cad2810096070c39287291a6a1c9c69b872b1a621c6c0ca8d07094617e41548c5b0f2f073c0e8919a85530a1c3148319046e1a548eb8796832b4a0402581c30e4a1c9c69b872b1a620aa40108031153206d414684a7015e1d2c39a8797032a32dc0e78c5b0c520c6411b41958e4a0aa40198af10062065454c4a078ba20e1c1c2807700ea00f406342a9a502012c0e187290e4a34d43938d370ba217341c3838507020aa454c80c7007a281c5af80750ace0c6c0e78cb705aa)) (q (ReplayFast.packedGroup 6 0x1c12074c0e70e6a20fc39387250e5635b418d85670e364b5407480e70e6a1fa439387250e5635b42b3805d0e5235ac2e885c70f4a115c1c9839d1aa6144c3ca84d48f4b06543d28d7980ba36523d2c05d0e561c941c2837b00a6092c636479581ae1e92074c0e70e6a20fc39387250e5635b418d856700ba28c4394871b0ba2171c07487050c4a17d422b81950f821afc0e787948beb17d41d34bf38c4a17442e3838506f6011c125861b88aa1f040ca40e98e4a1cac07487950c36330406a87a595ea0e1c1c080d30b9a046a3cac72b0e4a1ca46b592b10c32381a30dc0e70e6a20fc39387250e5635b418d856700ba1c6c2e885c7039e31b438286250f822f0422b84e101ce1cd43b587270e4a1cac6b6831b0ace06c42e385bf06f60dcc17e8cfb0dea35842a5812102d208bc6f840e98f2a17441c2838700ba1c9439587271ada159c0d880e70e6a1dac95d87291ad60c6c3d281c3183a33045f98a9f018a20fc5178a310e361c143128d790c36073c94392b101d237826bcc7270e4a1cac6b6831b01ce1cd441f85670e361c1431287291ad61e940e18c1d198201745178a310ba2171c3e08bc108aa011400580e91bb52fce3958725014201345f98c6c983b0b541564bf3839e00e23cac72b0e4a039c39a879b1aa617441c2838700ba032454f883f0ed61c9c6b6831b0ace1c6c2e683810e0a18946bc80d3023e2bd406a8cc117e61e541fb839d032a013c3e08d77039e009460e4bf38e4a1cac1c383810b9a034c08f8af501aa33042e8838500ba032454f8d1725022fcc0e7804d18d935e6392872b0ba20e141c3805d01922a7c3938d6d0ace06c42e392bb009e2f0422b839d1a2e13bc392872b0ba20e141c3805d01922a7c2e68381023e35e40138af48f371c9439585d1070a0e1c02e80c9153e20fc3f4876b0e4e35b418d856703621ca46b5871b0b8e144c38286250f364aec26a804f0726115c5e0479b8e561c942e683870702034c06b879a97e71c9439585d1070a0e1c02e80c9153e1c9c6b6831b0ace06c42e6838102d635dc06980270f37047c57a47958e4a1cac2e88385070e01740648a9f01ce1cd43ec876b0e4e35b418d85670362171c2df879507260e740ca804f094205a4218812107f2153496b47958bd21c9439585d1070a0e1c02e80c9153e039c39a883f0e4e35b42b387290e36171c3098d95009a013c6368bc1039e115c660862524cd039e39387250e5635b418d81b100ba1ca46b5871b0ba217341c383850eb620b40738cc10f2a2bd428d82db021e043401080d70192354c54f8025004e307468b8bf30386073c636804d0f364b7c1fb479b850a0e4c1ce819509421e6a5f9c71b070a0e0496f821c8f2b1c9439580e7198220b45178a310e5235ac39385cd070e0e141c0837b06e6046c8f980e101de354c0e385130f2a0b6460e80331a2e002c93a92d08f2b1c94394872b0cee35aa073c75b0e4a1cac3948d6b01ce2bd43ca85131aa62fcc02e872b0e4a28bc51885cd070e0e0408d81c71b7713bc6dd800a97e717341c3838101c6046a3cac7250e561ca46b582d5105a19de38d86da81cf0b540d8851b01aa043202ec7270e4a1cac6b687291ad6017466092d315ea0b6c28d804b145e28c438d86db105a1cd43b5867716e2039c01f816d0016033c97585f10d7919de0d9856701aa4aea073c7250e5628bc51885c7070e0dec0c080e700c6071a02ec72b0e524b34939872b0e4a4b342e892ef0b9a19dc1fa805d25d22f543948d6b25a62bd416d851b03661c9c6b6871b0be21b3436d86bb076a20bc1ce8d470e6e06542c884950ffe4b823c3c8230f0d19de02e92cd25a600d405892f30be2470496687250e5628bc0ec80670f2a2dc40ca87270e4a1cac6b6831b0ace4ba45ea91c70e5235ac9698af50a36012c5178a310e36171c2df838506e607ac2f082750c4219dc2a3927f17e6358202ed2cd25de1c9439591c70e5235ac9698af505b6146c0258a2f0e4e35b451885d10b9a171c1c2838106f60dcc1fb83ed004200d405881eb25ea0aec2f981d900ba019c13a800b16e2159c18d919701ae354c27885e1098219dc1de51978366465a97ac7250e521cac6b592d315ea146c0d9871b01a64b2a977d2d300764a02966d2ef01a61c9439587291ad64b4c57a82db0a3606cc3938d6d0e360e141c082b9038e4bcc36d92cb105a008439a821d0bca4aa45b8856706364b32979c7290e4e17c492786baa5df1c94395838106f60aec0e78c6d25de495a8e0c7290e4e4702977c7270e4a1cac6b6831925d22f548e387291ad64b4c57a82db0a3606cc38d92eea5e300fc00552ef83ce328c1a0827b25314bb61b4810f0f621d76418875ca5d34a4c392872b145e28c4974800aa5d71ca439385cd0b8e13c435f52e98e4a1cac5188a2f25260dcc2df8387034e4b9c09087291ad64b4c57a82db0a3606cc02587271ada1c6c9718b710ace0c6c0b4924d0db54b9e065800aa5cb1ec41b45293870e00f494952e38b8e0e1c1bd813103014b862b185b683a7074c05752df8bee1b7296ec1b3022202bc3ae88310e994b6e2e885c7038e46e42f592d98be2114296bc5391ac11ea642687a8a5a70e141c0837b06e647cc3958725145e28c4969800b070e0e042e6811b0e4e1ca407180e10d7d4b4e1c383810b9a046c06987250e56) (ReplayFast.packedGroup 6 0x2a4e0ac8de48f5f1c9439387ae86830dec1b982fb008a1de403c87270e4a0244049879506821ebe5ba8b6f0dea2d523bcc5c70b7e15321a0c37b06e60bec312865b03621c9c392871b1a0233dc5dd856706361c142c38341024a21240ce873d8e7a1de232dc72514623862207c72519ee2eec187c1251c4508ce024804501ce171c1bd838701de060c1c6872b0e521c9c2e885bf06e60c3c2eb86bb081e189432b84532452153418091c10772021c04880930f2a08cc3d28dad0c37017439487270e4a1c6c2e683870702186c08f804d15462a945498a4b0bf2145c32d47a58e4e1c946398c690dea312230dc5cd070e0e0408d803684671c945968233043e2d52207c045071a17442e38387070a11540ca861b0f8203240438eb71b660ee421283d91d350c3e02280e70b8e0dec1c381830e4a174495c8455032a186c3e0830f010e021459c805d0e4a1e6c766866316c501262e3837b070e03bc0c1872b0e4e17441c28373018a1e94024861b081a1024207879b04ea2f5495b87ae97ab171c1bd838703060174393872517aa2dd43148b2c97ab0e1c91a85d1070a031402e87270e4a2f543148aa519523534026807f1b192f5602e872518c630b45c78c690cc6049471547af870a0dcc13a85d1070e03143928e771b663754766825d150e2ce40268c2c8c371cac39381950cae1f0430d430f9c5236cc0ac8de28467017439487270e4a1c6c1c2838116e62dd45318b2d16aa2c4418781b5094e0a34314833717aa2c6c5f9883f108a1cd439c87af103a1e641b4869504660b6c2fb85f903862aec10e803316b12fce393872516ea1c6c2e385bf0e0a15642a68b6e97ab17ec16c8b71a3b61a5257ac05d0e521c9467f85fb17f928c6093812317a11fa61c6872b0e52184c1dc83d70f2f17442e384530f2e0e141bd929d049d1e961bd8385049617ac3d2919a8f4f0be411147a5870a0dcc1bd824b01de012430f872b0e4e17ac32884090f3609d400191f524ae07ac93b479b8e561c9433d47958e4e1c946548c9d0dea3202077c0030e561ca439387250ba2171c1c3838506f60dcc5f9804700860314073818501de065430d928d0bd6195c8fa924304ea07ac8e2461b8e4a0e141bd8db3049603c60788a6300a62a12078c04f00a22cb2077c5c7008e174402180030e561c9c22a85eb01de48a430d80f10ca5186e1c685d10b7e187424683b881e317ac1c686410bc103be2e385d10c35039e2e885c7038e115422984ef25410176077805d0e4a1cac0738b71248e0dec2e38387030a28bc3938a310e5203c46dd86be81e31c9439580e716e20dec02e85c7070e061495780ef248e28bc51885d101e249b430dd2a108a903be392872b070e01742e3837b01ce2dc40e3818481cf0174392872b0ba20e1c1c2838106f60dcc07380ef019247cc54f8af50c3606540278d770216071c6c846778cae1f046d9461b8ba201743cd85c708aa189439287290e5635ac1c2837306f60e0407791f315ea0b6c28d87271ada0c6c2b3871b0ced03be3cd87270e4a1cac6b6831b0ace01743948d6b0e3617442e380210fd2354c0778af50a360b6c30d8bc10f4a115230dc1b10e4e1c943958d6d0ace0c6c01087e91aa61e5430d816900ba0e141bd805318da092c392872b0e4e35b42b3831b00421fa46a980ef15ea1ca46b5851b05b61c6c3d2c6250cef1e94382461b8ed61cd441687250e5600843f48d5301de2bd43948d6b0a360b6c33b40ef8f2a1e6c39387250e5635b418d8567036201743948d6b0e3617442e685c7070e0e141c0837b023603bc0698cc102ce1db43b887370e761e9c4238c1d0e0a070c312824f0c351e563cd872b0e4a17342e385bf070e0e041b98121034e2f540928d610a921e5457a92db02351fa63cd87250e56171c2df838706e61fa409081a717aa049496747e98e4a1ca43958d6b0a261c9c6b6879b0636159c0d8805d0ba217342e383870702345c57a811b01a6059c3b687370fd613541c98453038d1e6e39387250e5635b418d85670e5235ac2e6838707021fa4090879b004233ec6a98d1715ea046c0658df09a2f144c0d882db01ae0444944816699f71e6c3f4872b0e4a33ec6b0804701ce345c39587251bd5345e2a2872b0e4a28bc51885cd0b8e16fc1c383810196473c08d84f117aa2bd42f881011ab2141c2f083d908160e923cdc7e90e561c9467d8d610a8a011c090805d145e28c42e885cd0b8e0e1c1c2837b01922a7c3cd8d531be2032c8e784f117aa17c42f0861f0822102c1258d47013206543e0807d1ba91e6e39287290e5635ac1c2837306f60e048f98af505b6146c2e8838700ba032454f87271ada0c6c2b381b10e36173406b879b02ce1cd43b6875b105a1cdc08886df0fd6009c2fb84d51a2e0e4c1fb4df18e4a1cac3f480471bd728bc518800a9bb717342df83b90a0d33ee39387250e5635b46bc86f519f5365612286529af30dec1b982fc8fd33864392872b06e616fc1c381a717aa0dec091830119f51e56392872b06e616fc0738387034e2f542e387948f4b38ec41f47958202356425f854a81d30dec1c282450e561c9c0ca86570f824922073c7270e4a1cac6b6831b0ace1c6c0738735107e4b546bc87950e4a1cac02e837b070a03a41278c6d046237aa3cac7250e56039c39a883f0e4e35b418d85670e36))) (q (q (ReplayFast.packedGroup 6 0x17438d830f15f2146c20685fb184600c455286db00ba129c14687270e4a1ca46b7851b036220bc41a8831100a1d343af80af0222013c06b8d37073a355a206c7951d790d062838d5a861f00840d880650e4e1c943948d6f00ba1c6c0178033154a308c14684a70bf61b6441786bb10620e743a68d37009e02ba119c4a30bf2145c93e41c780ca1ca4393925e80cb1c9c39285f30bd601949428c7280cb1c9439381c70d72330c2f985e5046601942f8805f147228ec1c385c706f60d041878181080f00fc94a43418e4e1c943948d6f0ba217341c28381043a0fdc61192b106810c3e11985f30bca089c2f585f10ba2171c1878451008201bc393872516ea071c35c8cc300be1ca46b7805d080e34742fc8e451bc2071406a8c23005a2be2203c5f30bca1c9c39287291ade017401881c718461ae42fd8cc306830714722430f844e1c9c39287291ade017469b8a0700ee18ac76385f90bf634740188c22846717c402f87270e4a0e1c2e3837b046628c40c28c731a6e101c0298b74838f0dec02f83810be61c9c394834080cb17cc2f8805f0e4e1ca42e685c707020dec031c4f10681017e39387250e5235bc51c8a3b00ba17442e685c7038e0194031805f0bae17c42f585e50ef211441f680411a3a002c2fc80cd1d79017e03287270e4a28e439b91bb0cb617dc3938725147601940e3840d1462186c02580d314721ca42e385bf0cee4aa4020929300be2dd42a48bd7154a0c3c6b3465b8e4e1c94032840d00c61ca46b7805d0ba217341f68d1d0bf23a2a206c7270e524942032c0650466071c3938725147228ec39485d10b8e1cd427784530cee1c9c39283870b8e16fc1bd8373008a103402382fb0352060c680865b16e91cd6032823324e101960e3838506f60194222929f048d19de35e91cb0d750bfe2f285e080cb1c9439381c700da2dd40328a3914764b9c3938725147228ec17f800a861f0174253828d036a1c9c392871b0ba216fc2ad812502ca38843b8876b100a2104412874b0d2602ac32e845f00f212346a642ff8e4e1c941c385c70b7e0dcc0668549034e359c1878bd680c7071c024804b071a186c17f804100c6017c33b87348e6f17cc8e947358e4e1c941bd837305f603bc680467780ba1ca4392871b070a0e0433b8b73165a298c14383190c5206d42538bf3107e211439a87390e9620743cc80af24d208dc01085f70bf6070c10e8b1a8cef071c069805d0e521c9438d85d10b8e06c42b3831b02d61cec3b686250c521cdc2288c710fd60e4c27791f718c90bfe33b838d0092186c2e385bf06f60dcc00580cd0f5e1f0417f854b0f491f06760929f1c6a08b473447af8e521c9c2f592a123961af239dc56725761ebc38246778382471a30dc0d300ba1c9c392871b024200fc0b692e7147223d44bb81b10c521fa2024c7290e4e1cec02481c7146217c492844078e561c9c33b819486830aec35f40e787020dec0df82bb1af901261bd85c7070e06140248dad0b8e174439d837b070e061402480e7071a495c1c08a3124ee07043bc87290e4a1b342f887270d760e746ed840708aa18941c286bd249e076410380c90e5618446ee85cd02360d0430d8a4b009a1f040138c5094970174394872516e64aac5ac461b8e4a2a1430d8a628f831cec1bd85c7070e061402480e71462495c02e87290e4a0e046388b2d01aa035c61a8c65073a31442fc8d8705764a6c93b434195c62aec0268a4a81cf1cac39381950cae1f0476040498e76039c024872b0e4e16fc1c38373019e1e5451881950cae1f046d98e9b084a3adc2a2814d068206aa518c5d10b8e114c22b861f25711e562f891c08e771c941c38381071a0124073837b070a091451885cd037e08cc005811b0b8e06146fa8a91157606c43938af90ace0c6c090824b0c4a1c6c38288470e761dc40b480cf0ba21e5401085e101921904525804f03292a46084837b070a09141c6804901ce28c40df800b019e3774085879584661ca439385cd0b8e1af435d91f509e21e546c24a31837e4b9a3f4c56706361c140b387af908e1e5e40287708f2b0f6401d40e786f60dcc18080e68ef317442e392b90bc217c422b464d8c9a2dbc5aa8129162119365188bbb024a33da207ce2b0d0e3892119c38506f617cc2f5824e81d336bc71281591bc1039e2e38049071a1ca439387250b7e039c2a6854b01de276407485f30d76130c00540e986f60e14122805d0e4e1c946808c490c5203a4924840b2571039e2e3837b070e060c1c687250ba20e143d780ef19ee276407380c5246a2a445dd81251b32013402787a51782092c320864d0bc1039e39280ef0b8e0dec1c381830f5e01242e685bf07020dcc119834101ce388c08d81a71bce2bb45dd81010a0633ba1a0c38d0e521c9c2e885c708ee105420d85d70c3e0ee435d839d08ad08ce3928cf70b7e0e1c1b98125034e2eea077ce1905f239a2024c7250b8e0e1c1c2837b06e603bc0c18049008a039c119824b0bd60bec3bc83410fd22a4c3ca808f081e2dbc5aa8b1102523862207c37b070a092c1b982fb0ef217ac392865b19ee2eec2078125238238943cb8af495270dec1b982fb0b8e0e1c0c1805d0e561c9412886810f5e2a8c67486631b6e2a4c7154aa38b8e0dec1c3818306e60bec3d7872b0e4a0944340805d1c32049c6a086631b6e) (ReplayFast.packedGroup 6 0x7ae0e081ea882b0e3c20a4419871e10620f6c1c103d907be0e081ee83d307040f441d9837e07620edc1bf03b507560df81d483af06fc0eb41dd837e07720d4c1b703511c6639287188e1b1c9c38643f3837a0fca39ac38b0e691b7e0dd86de8f6308041b487b10f0b20c43c247b786d216dc90587b68f5b1eb41b44c9d86d21ee43db449189060ef2245c03d016201ca13bc4910b7a122a139c27306de09da64ac4d1073121366838d308f3f21343cf4c9383ce184a643c7290e4a01746a585f91a1d320e5f4845b1b9d31ce2e685bf0a0d2be62f883ec95e32bc45aa8af898e30174395872718e12be6393872515f131c667286ef1a8931b67368e73078a39aa5e2cbc500f62a725e0c72b178231b42ff85fb1a1131b639587291a8617f46854c0f8a8a106a5f5c05d1a9617ec6094be58e522f925e0c72b0e522f025f4cc7118da3ab25f2cbe9181e2fac2fc8be498e3117c2308ea098db117475c4c498e521c9402e8d650bf63062615c5c70b7e1534067854698531cac393805d1abe1bbc67848198e561c9440c4c238c4e0652610c5390805305639587291a2635742ff8c1497d31cac3948be8983b08ac1114c11803e393a5acc72b0e521c9c5ac4b758e521c9402e92b116ea17f468d4c0f8bf617f46434be9993e2fa42ff8c84980328c4395872519ca19846744bf38e4e1c9464c8c9717af1bbc37687d097ab007c7314bc1981e30442fc8c0096eb1ca439292b118412dce3958729192a324c2fc8c828fab1f543fb87931636089240ac83b10292d666b48c1b0bfe34525aac6fb0dea012258dc6f90de6012257ccaf11a821bbc69f4af18e4e1c946718ce90dda339a552c6eb19e92a8e393819519ba1bb466c4a9f88463872549cc2b0cbe30a2548c7951d652a1e213822f1475292e1e28396947747541114a318cca198c02e4a078a7238aa47ac2f91c5520fe03e807f173120be0ca872b0e4e347c32f8c530c523482416c44d0ca120666418d0f0cc23422145c723051617f434a41858b9e170c19381848f830a6406247af8cd20ffc8d688188f4b0e440aa84cf0b4606aa1f9c4bb0542031a1f8c3f10b960fca3bcc32f0e191dce258856b0ba91a4e39186928ee312e4062476b85021a423afc1b903091d4614c824a8e7334b43ac47358bce475a36fc2e106811b662f683a48daf16e42de84548cef147c2cf84ab0ba9196e30e86828c370e5424e84328abf06c4186812702cd15262a48a8705022a7a2a4c28d04fe328a261c1b1062e01340b5440d8e3e157c38243d7872203348f243a7808210521a0c52302350c3e76482591cbd08ce12a91dc83a70e8c1d385ed08a9071e9478398832f0914229865682c7035c2b0919681d32094032c8050ea1017e14684a70155012607485f700ca017c39387250e5235bc395871b070e171c1bd804902c6071c0c28b7503a62be416d851b0dbe20bc418874d103e065c94b8612832f06c401085f700ba1c9c392871b070a0dec5528035051a129c9348213032e02ba0e9c05f24f1071e02f87270e4a0e1c2e68381061e012c024802101d217dc39387250e5235bc02e871b03660b6c28d86df105e20c43a681c724d62a920e3c729009203a40b180650e5600c43094197809a18941278c728093058c39387250e5235bc1c3838100be173408f8af905b603a42fb871b0a361b7c41788310ffe06cc0328a39147601742e3837b038e01241eb8197076a353424c86bb09e212fc2608d670016160c01f85b70302156c5ba41c782c617342e885bf07de1e5428381978e521c9436641638e5203a4032872b0c2103a602f87270e4a1ca46b7805d070e17341c08197023e2be40b187270e4a1ca46b783870702017c2e68197023e2be428d82db06f6171c07481850096060401f8065147228ec02e871b0ba20fdc1fa8393001604ec6b386db0d761b34416839d076a210469b8d4d0fb2127c2ab91e2832f0dec02f85c7070e03a40c28181007e048403287270e4a1ca46b78a391476017438d85cd0b7e0e04010800b0272033c971813b1a022f5c6b3811b066e06bc2c38af905b6146c36d86bb105613c442683930ee608cc0cd8d1d02020f641a040e98e4a1c9c02f87291ade01741c385d10b9a0e040e380e9023e0fdc57c81639a3a17e430d40e9838e1c943938b7503621ca46b7805d0e3617442e68021081a0b6c28d80e90bf217ec68e8c2307da00c40248aa500960a3425381d281d31c9c39287291ade103428d82db00422dd40d8805f147228ec38d83870b7e0dcc6f08ebd0dbe035c41a8d57100a1d7c08780e902c6002c06784c3034e38946b3812517ad058e3938725252600fc01e8bd715e23892074c7270e4a1ca46b7840d05b62dd40d8805f038e3af474c8de1147228ec2e885cd009203a46d783ed1d4e033c0b18d1d078248fc0cb440d8e4e1c9402f83870b9a0e04187c11b15f1071e392872700be1ca46b7805d0e360e4c0e38d1d094617e428b830f00420f443e48805106a1b5a187c05d0e4e1c943948d6f0bf237841c385cd0702047c6c3854915f1071e3928727038e330c5ba805f0e5235bc02e83870ba217341c0830f023e0fd457c8049081a281c90b8c230bf6186e6f08d870a93042c703440d80ca1ca4393924a861f1c9c39287291ade0c3c16c82db184600cc57c430f80421c9c39287291ade)) (q (ReplayFast.packedGroup 6 0x2d8a648c7310ba238942df8e3b090e0e2c404c727192e1c9464c898506f60dcc37786ed18f632440a4c30118560524005411f9c76174471285bf090e0efc64f845b023e2dcc5f98e72823f327c22d87310726174471285bf1c76121c6538e73061e07ac6508e7304a6096c6ba8ca90c4a1ca4392871b0b9a0e0425186610fee352c4128827103a207c28b87ab24c2481c1e88809004232ec92e9217023e318c579831905b63272653c5d11c4a16fc71d84871952327c22d83bf0dd6321a64fc3bf0ba238942df8e3b090e3a9c64f8e6299430dec1b982fd18e1327e395872714622f965f285f900ba1bac6504be594621cac3948725193e197c65347318ba238942df8e3b090e17341f6873110322f94642ceb51d420f1474a4be58e6239ec6d4845b17ca321474c4be58b9a17441f68e250b7e38ec2438731103249bc5f28b7323263af48cd4da98b9a17441f68e250b7e38ec2438731103249bc7538e93231a2dcc212845f1b5246dc6e6519b8b9a17441f68e250b7e38ec2438731103231b42e3825d231a371c1e28dd2a32f17bc3284e7b8b9a17441f68e250b7e38ec2438731103231b4937872b0b8e39ec642918d17e6117c6e691b708a6065432f8c8aa31b17342e883ed1c4a16fc71d84870e623a9c5f2881918da49bc12e91931b9a3af61038ebc990b17342e883ed1c4a16fc71d84870e622064636926f08b60f145f9830f190a09741038dd31d7b46dc0cb4e7b8b9a17441f68e931d32116c731cb73190e1bac65447319c76389474e8eb91d5a3b241e287311c9a398c1cb87bf0f221004734c6f10dee0122731c72b0e4e10742128657048236da398ce251d3a3ab41e287290e4e17ac7318730832f1cac39385d10b8e0e141bd81969cc707e40f881eb1cc5397e62f8a93185936a61c2838106f60dcc6d78da9078a368a62fca310e561c9462f866118c5322630f8041088a105a642c1eb23252f965f28a31178120663958725103228c4642865f191138ee2f5838f06f61cac393861f0ca60e143288445048a06fc2f04e358bde1782712c72b0e4a187433e4e238c3a19ea70ec61f082d38662ba83210305381e2b4854c9c0b0cac1254dc9852a1aa26e3cdc71b9217526f8c45b07fd19a612886689bd7381c70283889bcf067c133809e9bcb108c1cd840109a214cc2664de38bd2084c1f18d8703b20ee414d8d5a9a63089c69844078722101a6f0c39124813776192828f0711376e8038e7b04da0e226ddc42708463eca6d6c5290235366614d86a89b2308240f54d8d8cfe0a8404d4057845e015a6c3c5e904260f8c30a4d479a8e1f5a6c2c39b09a213326b6cd6d00e135f61ed83b89aef46641114d6f80e20a3c6b6c32b048d35ae270921889bf033426f84cc9acf17c48d24c83877e320a6b2c1f91db9358617582169abf17c41d24d5d845e3e4a6adc4ad0d5135663a387c29aaf0ef41dd8459077e354e8d883fe9a9b0a4c1384d478e6608826a1c3d9243135061e983b89a7f1f943fe4d37a3520ffa698c1f103b10ad610381d4855f4a8c10382b503d607b41a78388840b0abc10282a89a3f14bc07b4d1d8af60cbc3af444b88960ea268dc3510355345e2568d169907320c1dc4d17853e4892689c7450f25342e13581ea9a130ee41df83969a0307bc0f6825103e233ee39782208d0b1a1433f4cf7841607aa677c7810f261a2e0e4822103e209440f542298d1608a43194ce984c21e843d94c8388b20ffa607c03f019605b40a947a5819e1e92420c1b1246d074e1c581d28e7706c439d483b862647c2418c71f24c920a639092ca90470b7c90448178cba320a0b1c51502c5203e2b08d168fd306c43f448098e424af2403c047181d1dae391876a8c37157430d48058e42499a3fbc72325891f260d892ba8f7300fc97346dd8e421b720b4c1b102d1059e0d8816682cb06c40b2416b836205aa053c1b5014d02a60da80a88db71c8436d40af836a02ba055c1b501551a3e391868e8d1b1c8c34646958e461a52088c1b3022104360d9810c821f06cc08747058e3e1c12348c7230d211e8e3dc87a28f3b1ee43ce47ab900a1f223b3c7ab0ecd1d1e3d587468f6b1fdc3da47658fee1d923aac7f70ea91d163fb87448fcb208c3f247dd90461f723d0c8230f411e6641187988fe320c43f847eb90621faa3ecc8410fb11d8e40b8762900320a4407474190521d023ffc83b101116de40385b68ffb20042db47fb8ffe16da3fcc7fd0b6d1fd63fd85b68b2b1fe42ca47b58fea16521b4c7b506d11ece3d98368833706bc0cd419d835e06720ccc1af033102b60da80ac8517128c14547798e4e1de23e0c1bd0f811dc60de8770868306ec1a046d987161b621d3c38f074d339e0df922a881b0c54206405f836a017a2afc55b0abd33961c5922299bb14949094cc3837248ea595c2e5165533062589228995328c48e840c9837a0322061c1bd0185031e0de80c6830306e40c043a587160e92062c1bd018905fe0dc817e82fb06e40be41838372060a20bc38f082d06ae0db81aa834f06dc0d346ab8e561aaa354c72b0d511a9e39586a687470e2c1d143a987160ea2265c391099513261c884c8898f0e442634ca38e4646321d0c38b07410eee1c683ba87730e341dc44cd87221332267c391099d106e1c7841a823f06ec08f41198376046208dc1bb0235) (ReplayFast.packedGroup 6 0x49bc6388b2b192209d401e80b1001600dc04c81a70196046a595c563032e0efc71d811f0ba216fc1c28381091202345eb821700711ebe5958bd71922158c71d87af19024afa578c20703b11ebe08f82510e561c9c3d78ca70f5e2cac08f8bd704a22f0411382210f2646b420185331af22bc25e0c7af16562f5c08f82510e561ca439387250cae10745fd83ff0fae1ccc11282f1182e30441158bc11932076260bc11f070a0dcc64882751c762bc461591a09823158c0cb83bf1b5e1be46434bc18ac6065c1df811f0e521c947228c9917811ebe5958bd71922158c0cb83bf023e0944394872718da39cc36c841d190e39e43d785f90dd635225ebce3b0ba216fc24384890c3a4b02595c11f04a21cac393838507020dec1b982710c3a3244921865308b210741138bfb182239b22b1c197077e1cac39485e30c21065e0cb8bd70bda1cac394861107d2184c08f8563251a2cac0f3925697af3204745430f9d4e0e141c0837b06e600746f54197823e17442e68ca117ae0e346248c17061e116464883bd07720fdc2f58197001631ee39487270b9a171c35e86bb239613042784197823e0e141b982751c7600f4042819718e2081c9298c7b0dbe00d2187ce3b1902328475a8e73061e1efc74c87290e4e17ac64a86ba861f047c128872b0e4e46643c88221061e0ffa5ebcc81194233742f58bd699bb38ec22c8c91257d2f5e6408ca11ce638ec75a811f04a21cac3938bd7194f194c3288227083a2fea5ebc5cd0ba232841f68c811ce638ec75a811f04a21c9c39285bf0c3a121c6878bd71a19328608f872b0e521c9c2e885cd070a0dcc2f186130c2207c4650884d07de09c4109861d2486194c20e8227194e4a44716801f1c7d329e4268e93003e395a650c7290e56178c309811f182e079c92a4c9f872e1eec3c64c9983ce1b3a640ce3b023e1ca43938725070a0dec1b985eb24ae1b3435d8c810c3a09c40f382fd15ea325e2e385bf097e151a640c7290bd61c9c35e92570bee38ec08f85c70b7e320495c8c970a8e0dec1b982fd15e9325e0e7918a99231cac3928e2299030e442f580e7a372039c2f04c7f8c3a17825fdcd4707fd158e39587270ac6195a57acbfb15e9305e08f872b0e4a0e141b9827104de187460b4c498e561c941c283730bbe07048c88271182f120c33d4af595ea2d546244bfb8e561ca43938c1716aa1bb467c8cfd0bf62fea60bc727185231fc2fd8c170dde2fe263fc7290e4e358c3778cf298f70e141b981ed04e131c671d872b0e4e17442e38453232e065a5f9cec9078a3ab25f5c72b0e4a0e141b9827104de11f433d4be98e561c9423a867a97cb25344a9866112552f564ca865f131d2f161da86cc96e706fc71a4af38e5e088a187c227061d281e93087f8902f469c738411f823e20268d38e868e6310142a3472d98f61cac3928c810cbe31fa320c84b23c1152602181a6823f15247128ead17aa389471d85491d7239e4394872b023e178c30986110ba216fc24385c7070a0dec1b9929b1c9a19045f48dd70e6236dc94b82450456026c0218a0711ea15341808c428c8338942a4811f253639342f1884d1c763ae4394872b0c2607c41c2837b0e5a1904122472d9cf21cac3938657083a11341ff8db70f9a08ac3964549823e178c39587290c2238ec393838506f6202440b83e90a924a6c122865719ba4a822a4c11f0bc61cac39486111c76202440b83e90a92007c416c0131af51526712811f0bc61cac39486110a92202471d881707d22bcc2e885bf090e20b2579c45b1cb600446bf4a9d84ba09646df482d9cda4b1c5f948178e521cac2f186130c2217442e683ef0426065a404c7290e56047c2f186130c2238ec2e88e250b7e121c3988809236e470c08f85e30e561ca430886130e6220242e88e250b7e38ec24391b70a920e141c0837b06e6396c727845b1b7e09745f948098e561c9c2e885cd070a0e041f78215089a090432b4731823e178c94d884d0c8311341d4924f2519152671d811f1d42178c00f8e5d1a0e004c6c042538e561c9472f411f8e620e2c2f682530bc2047c71d8e251d7239bc2e885bf090e0dec1b985490c82202462f821f05fa3002404ce3b023e389475c8eb50ba216fc243872b0e4e202440c8be516e5202639885490ac70e7495045499c76047c2a48ea10ac607ac3a6c01f1cb9158e39587270cae47d494645499c4a38ec398811f1d7239bc75085ed071617442df84870b9a11341d283f5236e373c40b825d1011094e2f6872b0e4e177c4168252861f107432b411f823e3894747411f823e116c74042538e561c9c1c2837b037e177c6ca4149840e07aa08fcc910e6217442e68e250b7e38ec243811f10320fd41c587290e4a094c739830f02922faa187c8190e4a16fc1b9803100660524187807903562f12187c72b0e4a1524654802106f60dcc6e091b701361d340218335060230020a4cca90e560dec1b986610dda282c63881491a79094e64885d11c4a16fc71d84871952173408f881907ea1cc4394872504a607ac18786eb17d5094e12e825304b6174471285bf1c76121c654802107261894392803100661bac02e8a9d0e9a129c025844d015a06543a585630fb210ca3a6c7290e4a1c6c2e3837b00ba352c54e8af3036a129c05682db0a361d34032875d06d2044418d80d30ebe)))) (q (q (q (ReplayFast.packedGroup 6 0x16fc8d385470e4a1ca4366805d0dda1cac2b18d3c8e37104c0cb86b9a34e3aca2b1c3b5182910a62f884c5032e024c39587270ba2171c2288429032a158c32f8d2e885317942e881970b8e024c22884c50852117c22c84130f3617cc2e685bf070a0e041bd83730846109c6e38da3077200f41fb80b1250a01ca215d2070ff510a6262845908261e6c2f981970e561c9c6b98e410f4a012432f858f18360ee41df88f51d2a1cac39385d1032e171c04984511a5e10a421587291ad20b6438d84d10d720e6465f87bf038a2004318471b8e4e1ca43958d690e3635442898af5900620d436d48f5832e179c1ec8eb503fe36023d2c5f10ac71e6c2628197012617442e384510ac6197c61144138be60dec1c28093048e065c2e885bf090e1e6c393872506e6104c7208e6f045a1e946308c630dde0bf461e47a58f36065c2098e6f0be63904116837b070a024c12384c50e5617442e685f10bca0fb495f8c850d0e3132209c5f306f60e1404982470f36131439587270f4a116c7368e3f045a104c024865f18d5104e0cb879b098a179420992be8f4b17cc1bd83850126091c0cb85d10b7e121c3cd84c50b8e1e9462f8ca90c5a4b6441747a5870a0e041bd83731cd22c6c3e88e508f37024c74644c58bca103e0498ecd032e3ae42e885c70be217cc74e845108462d5474e80931d9a17442e6838506f60fb45f982471656312a204c16d019603e20cbc1971d0d0fbe4008632870f011404f4197a34e024c0cb838707de469c34385e5061d0fbe204818707de0dec1b98b8f0602103c2028b1b01261cac393838506f633e466d862d0f363112207c187171e0dcc1bd830101de0174395872719f21bb467844098bb616fc1b98409081e23d41bd837315ea1cac3938bd306f60dcc18086ef1769103e26283870cba1e942f2840e8f4b1e945c7c37b06e62bd60238545019e0bf40aa47a58bb616fc1b988f4881313141c3865d07de176c2df837300ba01243138195080a10243d288f5835637840d347a580ba012431381950c52024c392838506f62e3c123824b00da17a420780cf0299131639285bf06f60dcc09081a7060213140778bba898b0dcc1bd8121060216fc0d383870e5613140778bb4898b0dcc1bd8121060216fc0d387270d0e13142f28e72898b0be43758bb888271a1c2b1438787de0e1c20985db0bb21ca4392800b098a1b321c3c5d7070e1e941f7837b06e61064022830111ea11d45f58af491eb16fc1b981a71c1e38ac6eb818911e91e96023854508310e1e1f78bd7070e01e423b847d17fe2fea1c3c3ef080a033c20485db0bb20e1c2df837303561e9409c814c97af2f5c5f5c0151be92f5e1f78bfb17ae10145ff8af58e521c9436785d706e60dec18083ef08fa179439585d1241e374c5f581e715e92fee707847d1b712fa65d88ba502062b125ebc3ef0bae2fa423b8e0f002a375a47ac7270e4a39e447a8bb31772201e3768bba8f3717cc12343ef8bae17641bd8373100e0c042f883ef0bae176440380ee87df16fc1b985d70bb2201c0d3879b0bb6024c39587250ba217342e3838518061cb413a80450132106c20b84570162002c26283bd07de2f5c5fd8cd29807175c3cd8e0f16aa2ffa600c4c507792ffe00e8eac8e5b30043964bfb999e197c66a4bd78bca49ba5e0c02725b92dd6123806e96ab469c762411f8126047c0cbcea9003a383208fc11f0bee024c39587270ba217342e381971bf21e5422883ed165618ac3168d1496571cac3938d030c5234120cbc5f70ba217340cb87af07d92a76049838506f6094462f8247049605248db8a9c832f047c39487270d7a2cac3958b55032e1bac68a4197823e1ca439386bd01260e141bd85fb16ea313c0cb8c0296eb1ca439386bd01260e141bd862716ea312c0cb8bfe96eb1ca404987250ba2171c22886cd0f2a31ca5aac7290e4e1bac68c4b2b81261c941c2837b16ea065c6284a9f8e521c9436687270b9a16fc28387950d76325474a4a918382178251ad249146a38c41178d9c946b08b41188d9e8f5f1e546fc411f823e017437587ae902f2a7c71047af823e1c9c3958d79163633e22b1c6eb00b9047e08f85f90e521c941bd837316361bac17e8cfe823f17e41df80930e521c9c2e885c717f6158c08f862b1a66114490c87290e4e1c941bd83730d9a325c6b18b5505fa33f208fc7290e4e17e451a8a33023e0efc04987250f5e205c8d38ea90bc21b341e28e9b243213048d080191ba9205e04987290e4e17442e384551b6634cc21283a51d351ebe0498ec08ac71c9c3948c6f01260e141bd86bd032f073c123411f8bf20efc2fb80930e521c9c2e885c71522321474a8451071a0f2c6c083bb023e34cc1ca8d55192e39a46b1411f81263adc39487270c52189c62b8a01032a1bb46948c2b192e4a1c35f40939c76158c0498c811d69024e3d7811f1656024c24191910c3a2f02049c7af165611640cb83bf023e094404986d9083a205c3eac7d507fd1dde3a787768127047c3d78c491656174471d85bf091a024c1c68bd700152fee1df87290e4e2d642fe85f9183d2f5e3d7811f1892065c1df83bb1656174471d85bf091a024c1c68bd70bae31ea5ebc7af023e31245e0c38d24b12cae0cb83bf07711ebe2b18197077e047c2e685bf070a0e041b987af0bae17642ed85ef0bda) (ReplayFast.packedGroup 6 0x402a54bc293011a0312549c67b0d0628d614a922494630ee41de83fd8b2e0ff247ac6870c6521362128396905f34dc1cd482d8af21d7a40cc74710251d9e3b387d6902f12dc355480984d607ba3ead15d078e454a3e8c57106e51f1e0ec832503b51ebe2d287188f4b0f1c1cb479b8b32167c26747958a760dca1fec51f07f91dce21d83d506e51d361a885a303551cb61a581aa8e57169c2d486828e530a5c18f83048e4f06f40dd820700691c9617e814a8e371ae425686ab090e09dc15085a7012d1ae62568675052a1aaa344c59f06e519de33e86831a2e07aa30cc42307fd181e01e80b1091601c419581808c0b19ec046867c8bab0ccc164921e8ba3159c8ef920502d20be411a4549850e1a420b2c04f02c9027604e809b0b460d442a445cd887a38722e3c32d0c9e1c322dfc52f0235158e11780571a260882262c5db0c2510a634b842908ab0d5c33d44298d2e19fa209c56b0ae21332024c0491bb9103e0248dda855f012415743fd80921dca1f4c0490ced0e260248da482a301240a8437b809248b21b9c0490ba90c16024838886070be481740e786060dac18240938f06072202ec05d179d018e0928b528093018c02480930e521c9c392837b06e639a43668e8d1d0e469c8e380e70f2a1aec4268621097e0bf47458e8f0d0e30a21e6cd3507310e163028d310c650e0610381ec81cf018c1c7804901cd0c3e2c983450f6d0c065ae8bbf02463362129cafd1712049c5bf424f816200da112c16900be072e3a7876e832f1b7434988211065018e4048062823f0be411240639bfa018a077c10b15d1018e024811f061e03bc0318e5b0e521cac024861306e60e041bd83851c9e065c109882c832f024c73080490e561ca430883bf0c2607c41c283811c5a085411683e90396395a077c0490f5e2132031c04900c61ae408f8eb50e561ca43088093253639041df861303e23adc737822d03921e0492d8a9e80c7397435c91b280bb33d40918b6c8093065c02e85d70e561c94024867b00c6373c24192c10e9a3a82031c19700ba0054700405d81de175c392872b009219ec22c867d04a21f542f980ef00ba175c3958725009219f4128867b08b2065c0ca85f1049e018c40b424f8e4a175c39580490cf6116433e825101de065402e80931c52018e2ec85db0f7217c439487270b9a171c1c0837b080e018a0cac53905f21f42077c05d01de176c2038e7081df03bc04981970ba2171c2df837b06e6384c2a683010a724b6439381951a561bbc55140ef812639dc21185f11cd5017607785f100b903be04985f3032e17442e3845501de024c1bd8385049e1c9c51a8c5881df065c04985d10b8e11543d2405d870a0e041bd837300ba109c6d1842300b901262f9804880bb024c74d84251b65012602e80490c0e17442e68af906f60e14049824700ba01241c08607043a00c41e683bf03e2065c2ed85d90e521c9c2e685c707b20ff40779233146a094c6f080430016032c03143fd81263ae47668e4d1d3a39e40e8c22d0397108c94840ef86f6017402486070e521c941b983010d9a1b3c1da918b01de1cb4207405d809201740e8856280bb17cc0cb805d1cde024c75b8eb90ba2171c720822d04a64b64049819700ba3adc75c8049070a0e042f28eb5043a1a1c24584c5039636aa129c5d10b7e0e141b9848d04ea094a0e5c093032e3adc21685f11d2901762f281970092024c39585d10b8e0e141c085f10be6114410e82170ac6017473b8ecd1c923a6c0e58a351b663404212918b032a309c3308c548397024c7638ecd0ba216fc1c283730916104c2468275103101762f985f100ba39340e58e9c80bb0ff4343805c87fb17cc2f88e4503963a6202ec049070a0e042f985d1032e171c04985f108a2158c10e872b0b7e0dec1b9805d098a108c2138e391cd6368c116848b091a09d454e8a92839717cc2e881970b8e024c2f8845108461ca439384290d7e0a942078195009207c40e587810efe46b440086190cbe39a41fe4619898a089c3194429809217cc0f884d10852393473c822d251e4672214c5f10be6158c26884230ba2065c2e3809308a210a42624563870a024c94144c580920e141c0821d032e024c39585d10b7e0dcc62a8a350916123413a882f1462322a214c5d1032e171c04985f108a2108c0ca865f1a6e4672209c0930ba216fc1e283cb1d5236241dc848b091901263cd87c700921314343871b084617942f88e988093158c21484130e521c9c3928049079a2f1469043cd832e024c2e885c7073e1142024c563009213143e386610852065c39587290e4e17442df8619079a352460f8ca51a3212340468039255a2a821e6c563032e024c39385d10b8e0f3496c8d04879b13143cd87c70d0e158c02486610d1210a420983ab032e145c1e687ab106a17c40cb80930e4e17442e3845118120b6436e43cd81261c9c2e885c70b7e0f341e7839308a234846468c09091a02340148a968f8f158c214841307561e6c0cb80930e561ca439387250ba2171c6b48d4518360b6436683b50c3234545ac85171d6a1b7441987c711ea4b6469748f5893a108c1e645638f36158c31385d1032e171c04985f108a21e9637581948ac71c6c2f8842908261e6c02e85e50ba2065c2e3809308a21cac2df91a70a8e158c74c84230dda349a2b1c5c7032e)) (q (ReplayFast.packedGroup 6 0x159c28a80d70e0a1cec423804d009e200c6218301094e1924678415b829e02941ae835f062e057c189815b0636310c6588cf50c8e33c40e781bd151e129c0dd8ae925ba145428d8ceb0d6a1ea20e7cc43014a18fc65881bd151e06ec57489cf13a20dfc1c18021004a009c5fc8cd1039e489c10e4a078e0a12845034807851a129c5b847ed8b820dc463f871881f719145dc40a3836e06e40a780a516da1d84092890b12122d4432685850e3a06f4536855b031e06b40dd86b10d6603ec5d78b9b0a2a035c16980a28ec3053c5b6818f014a06f40db81ad037206ec46a88d714aa2c045a885870c9a1c745dc86b10d6603ec5a48b3b0aaa145416980d9014714e46ef84d30c3e201c3f691ff1b1e1d843fc80a302212db6052814f036e06e409381291182230c5a886fb0c992da60db81b916d2048c5e54b6b8ba60e0c3708b6798fe1aaa5a8c5c106e22cbc38c47a9829e1ea4679405d829e06dc0dc805c8f5306dc0dc87a8967f053c0db81b9198a2e940928b3e9683010420c4b2f8c3a4962587c503099d2bd630e91ec954b11f46284a83851a1a42415c61f100f01042228418814b02940a7c1b70372053c70a42d78dea2a0a0e5c1cb015d0afe16b82be8feb17943f9c6e10c211d762f286e10c251c0e16d851b247114d629a86f50dde2f4229ac8071765064e401883517f506363b087530a69058616d851b0db904360c684a7051a1edc1b4815d02c20194964805f031204320c6c28d032606440c6836900ca4b244154537836e2ecc0dc8345067a19343638cc489374b2403285190a6d0a2616b8289004a0da415f8065093514de01384a50a6b044424dc159015d0afe01282890eba04420c5c51b17f502960dc8aa503161b1c36280a5057e0be464b849b02462d9c5a081051bdd126e0db8ba71792040c6f742bf836e06ec2e483790e1a06f40d681b90ba60e0c5d98a8f19ea2d345748ced198a1c7c2b3831b0a1e1634166833d0dc24894678828d094e1eda052c5c106e21c642e483790e1a06dc0d681bb0a6a14dc24d818f00c61c7c0528125057e2fa45d8850f0ff61fc427b40a58e3e06dc0de81ad03722c0452a8b3f169603fc166833d0a1e13dc70587f30fde1c0c3b087ad0fea0294087449b836e06e457a418b954a17241bc870d036e06e40c5849b15eb04a409386f5161d126e2e083710e3206f40dc82f315ea0afc0928a55094e126c5a78671168d2bd60c7851b05b617241bc870d00c61c7c29b8535035a2bd2380c1bd036e29b41468bb485e706dc0dc8bb7024a2d42031c1b70372018a15fc1bd036e29b4253849b176a19c45d6418f836e06e40dd8aad024a2b120c5c5c906f21c340de81b7035a174c1c181bb057e489459782f317662a3c67a8ae919e633c438f831b05b6146c14687010ea61d8464e818f031620ae02f815902190bce0de81b7035a0bcc17b8c9702462f345e78a7510562f2a597c1bd035a06e40dd8b4d16da2dac52f8ab516d20bcc17b882b8e3e0b6c28d828d25311c0641b86da857f17041b88aa50e3217241bc870d036e06e42fb8c9105e60bdc38082bf0f532dac0918bcc857f325c0de81ad03721c8416d851b0dba20ac41988370f52208464e8ca1192a2e6409185910b1a063452f8b6116ce0afc13f86790d962cba5ccc65d037a06dc53a842104fe2f2c3398b98994319740de81b71942048c53a842109362f2c3388bc2994319740de81b914be108424d8b690ce22d82380c2f90b920de438681b7037232645b687011ce932660918567179d325e0db81b903762b340918ab4992b1c8416d851b2549324632e81bd036e06b40dc81bb17662a3c67a8b4d15d233cc38f856705b6146c36e8833106a20842108cf10ce2338c2c8849b10052a960db81b90c9a17241bc870d191a2ee45524c8d836e06e437d86ef00b92ee60db81b90dda018e0318bb881c7038c08d4c8b841e07b401d861705c216fa643cbeb06e52dd61c18379037206f45ba4c858456072258dcc6d16352c0e0d881b5035e29340178b029903007c00e8dec80ab06c40da805498f715bc0c14c738b46069a638c03b018d139e27384eb06e531be21e841898db0eec25583bc98d747341114c61864a0aea62fc32d051e091262cc4190952106a62bc3d907753156124896098a3188420d45f5871617d2627c5d30b9211440de81b900e131360de81b7189711dc04c4c498a060ef2622c6f30c6930ae37086bc8ebb1d749724c298b260d140ce4c2386f20dc417e4c1b8bca306a60fc0d701aa0f3260dc6e10c2d2a5e2578a96982f0b9416e81ec982b09040ee4c118ade1d7a126c3e3077109261248377049930261be837505ba076c0ea85ef0495300e01d80350a3e12e41b94bff800a0a74148809a88430a342538692883f107c21087fa97f70b6c36d4bf38b5206aa5f5c5250a3a0eea5ebc54f0a9a16645e9c4ff077912362dc85c5091908e611c823d06092dce30f8b72978b00f4133809706a207ba5ddc04508ee105a5c7c3b9077a147c1fb4b59852a1ae440b83b896ab188423e841696a7081c2f48d9103b62bc4024c1ed069e0b740244a9f953e403a595c2e103d92c6e1fb83ba953b2a7458d845f08c2456258dd16908ba458257cc3590b5206a2551d0c121861a1c85f4aa18ada1c321c0c2b505ba0e0254fc68720212a76809900908b6) (ReplayFast.packedGroup 6 0x16f42dd860703760e7c1f685e308a106ee05881ba974f00040588ba7012e169c0d3836b06de091c41f4ba781622eb425484510b862e9c1f6826b04ca093c6b080388377093c0dd8038975b02c40008d6f09152e9e2dc85c5090d2e96503803496d700045b543ef87de1efa5d1c01d21452e66009801d1e252dc62b7807096db007484f4b6b81622cfc2ce809896d30a4c1824b6787d2093a59fc001167d2d4e31985fd03912d46343822d0c652d2600e9066967f02c48db8b0101312cee00e906496030d540d34a8395063fd400d8fd89507007400f8fd294630604036856f1681281e08b811b0a5a00e246bc5b90b86141a41fc06f00e615e40c04837889e0dca418c5991c0d20a60b680f4900f0a6c150807290070f8c01d47ed864a091a3f4c52302390c3e0d7830e8fbb07343e4c6350f6720043bf47a984d207ba3bcc3470609174621c85d08ee711cc5e9476187ba00da3a9c3470ea51d6e27c8beb09951a2620d8c590d111d4e1a481ee8e7b175c13481ef06a61a0a39dc071065601ca39bc35503551c0e3e1839a8e030d5c38c42438e7a20da11dc24304760c12326c4af091d190e23a863f883628c420b463b85f2465231cc5690ae2106230ec56906e5175637386cc8ba3110c1b945cf87fa106a2e3c29504dd16fe07991e701f116de40087be861f1c7418740fb8a2a03ea2d7c1b5100d16ae0d98702857f06d415f40fd866603f22acc3090ba90f4e1e987728aa30c6c39d454f836620a20c6c4a903190576146815c814b0a04052453785be302229ac1bf18a905962b281648a1f1c7c3f4449b894e2a0a071c52901c5118e30f8c6e843717c427792188433086c1be821888670114625442985c2046a1c1c61d08510dfe117822086cb159c3e4435f86a231ca1aec04518990d162f78c1486030d645f942f78e4e2d4a179c2ef0b7d0a262bb85c684a715ec3bc41cf837e1cda0dec00b006e032c0ddc2eb0235064e25780c483230e34548418f8d2e184a0c6c4ab1abd057e1b7837d0589057625380ab01d22a0a0adc5510b72153a0a7c5170bf21b72086c28f04dd03f618482c90f650296331869281474064811845b2039018e148834f03ce09ba02ec37d06ee0aea011c1b70372053c031864d00ba008c0948127014a23044618b5080c7017437d802380ba06dc0dc814f014a17ac03181251212242c3f6864d0b0a06f4536855b0146063c28d8721035a008c2508192804701740a78063024a06dc0dc80a50bd6242448587ed0c9a16142ad80a3031e0b6c28d87211756008c07e86390bc103f60db81bd14da06b45da8701094e057207dc0d7022213548ff875a804706dc0de802314d9018e0a7805d031e06f40dc8a55004606dc0dc814f014a17ac46a88d70fda193402e8b010b0e06f452a80a3031e0b6c28d87210c4a06b407e810d169e03ec1af8285163a19243238b45140e018a07dc1b9035a063c0de8a55036e2c042c3810d169e056c25080fb1689043614684a702b503f60db81b91602053c05285eb11aa235c3f6864d068a01740de8a55031e028c39081ad0ab2155c2aa815f00c62d145a48b4f0c9e1adc1468b1d16760c4407e810c82bf06e42ac855700c619145a2415b82b616dc3a980ac82bb06342db40a380ba053c0ae8125036e049c5db890b121202940dc85eb0fda028c5dc864c82bb01740a78761036e06e417981291619056e0c48191256a043a086c51b05b64bb202ec1b900ba2d340a781b711ce23a405285eb0fda1be4326405d829e04340ad815d05ee01720aec1bd036e053c086812314ea02940dc87230e3e2da45e786450c8e2efc03b804f1ae1056e0de81b7029e04340918a75051a2da405281b9050a094c321863b123a247c2f0405d836e053c0868123192e06e402e850f0a2a146c5e48bc70f521b1432686b1191901760db814f021a048c64b81b900ba0b3416d82d3174e1ea45d186c70c9a1acc646405d837a06dc0a7810d024629d41868c97014a18942e781ad0372174c3d9921f06d21e643ee882123be4b2424d8bbd02b60a240af805d0f6e32642b2815d0ac20c040888bc70c8a00841ce8b6907ee17dc403405d829e043409181b716f62ef40de8a75014a18942e983830b5606ec3488b690c1a1aac0e7805d0a6a19c4339883f1785073e0de81b7029e04340918a75061a325c05286250372191c3228253177e013411b84c3183e10ca0ddc079036e053c08681230b8206e42e983710cba118c5e1848f076a2f242c587190c99057e0d6810d061a487c0ad87b310421d3c0de81b7029e048c53a80a50c4a17040dc83710156013402782530602193c324805d16d22a0c29a865d0e31056e0de81b7029e04340918a75061a029431281b90942129c1808b690c8a192402e8253009a1742086c14f014a06f40db81ad0372174c1c181bb13a2273c5d98ae9151e056c0af81cf0f521c8428d85eb0fda19341a2810d19e20d742fb8b6686bb1c8431288310dba33d441b8647193a0a1462141cf829e14dc0af815b037a2a3c0dd8ae9036e2ecc4e789d1014a18940d681b90bd61fb4326871d039e33c4146810d193a16bc28a884919d61c143588cf4839f02942f589cf13a22daa0afc15b037a2a3c0dd8ae9036e2ecc0a780a50c4a06b40dc8365059a0b6c1698b3f0f5232c4363864d0b261acc35a805d19d6))) (q (q (ReplayFast.packedGroup 6 0x8c47d3817b9a4202c466a883f00de06ec0bd83dd08a119a622b821d073e005404e81210386402c88691350e1e08b400791691e961a1c31f8b53198918fe312841d085a34847db4457873e2f0c0668c8d192a338c11684231906003c3c08793102207240e682230442343c8ec82d1054e0cd413e8e530f6108761cf8625002a070c1c985d700020fe4683845719c6370c7fe90130bee08b454f801b1fe218fc22c86691a1e07243c781f1102a0872334c5f70c4a2a7c3be877f102a466433386f904450e7e31280151786033404e812103860e4c0599133208619a480485e5045a003c00d8f49221619dc8ac839f08463ed45a991a30f1a1d043bf8d0e8cef17940598e7f019a410c312812116ce19dc7da9161085a0564343881896e317ac89d4b67819a175c5b38b70975b2eb40dd4d2b884634562818d569923108c64147958a060f843ca84c6978702745e18c910036443a648c5eb22da02cc8ad81211922458c2118015201a1c3c6954c918166456c683801520191206240846f06e5173e28284810779027600d809d215a033c887409d813a173c68a4aa389ba0dca2e7c09d0b9e02cc3128423002a324485c90b11fbe1794116870f16a62a8c662c78d0f66343a04ec0cf013a3312694c7811907496c8d68c83072d027606785cf038618942118d29002a324480685e5013a34ae89b8bf9102633d63c187331a1d173e2e78d2b19ea42ea695c0b32171173e69480cf0bae00542e74d29819e02cc8ad45cf80023a1463985cf2019349e2d18098825f10043b3812e975b0ed459f41bd837a00e2303c001175a122c30380b10b7201c404b832b034e0dbc1234d21800202c45d68bc5012e2ed48db447f8a0a11fc1de4d198bd63fb268bc5eb202134562f590c09a2717ac8af4d0f845a1a2a40cc63310320162686c01b1ff50fbe1f7839a9a0f175c000873c9a0b12442418505167d2d4e3dd8397101646fc5a94d03803642b267ac5d700021cf467a4cff8036443267ec015201533e600a901299eb00547ef4cf3816201c2678c12101a133b638c86ce99c7175c00085e522ca3a2400a85cf201d19a62f2915c843b19a40f5409d8922120c13588091a16337410e809c99bb1244241826b1012342c04e803107710f8627e83e107752dd61a7826e8e7b0d742e7470f80021244135880909060d7c04f46778bae0004135847d0cee1cf404f84758b52069a22bc00108ea190c20b85c90ba62dd422b46018c02199c36a870f0d992eee2eb80011775336e3688cd986a61eba1efc3df190f13f41dd4bbb8c72321a2e7cbbb08ee0ee42e783bc99ab170c2e584510c0d334e8a880cd208133468b180cd208902ce2f980b3003a333e2f5908e998b17ac8b64cbf8bd64552654c5eb22cd02ce0598c14994f0a8414f8038816717c40594ca5a2d603348244ca1a17e033c8b540b3803a02cc8424685a116033c82c40b38166108c2eb85e520fe08b48468a4b0f7e46643c88801044218646f8863304a2116434290909933422c066902a816702cc8444c979732033c066902e992b17948244c919786033c2f290be991b179489c4c73a2c6033c85d4c6fa0ce033c82a4c6b883a122a62ad079019a40a25d3d09f019a40b21cfcba7073d314684f80cf20b9312e81380cd20cd05869038160983f1f5c6f84b6b803a41da059c0b3183e00745b54c15803a418a059c5f3189603340678c1f016600747be902720aa41840ac85e520d230542f5906a989b08bc1114c4b983e00746254c15845e3052625c5f320cd307e00e8bb701663e041158c09019e033482c902b0bca17c42f58159211a42148478c15885a19346ac8058981300748454bc38bca45aa5dac5a7034d2e6682380cb21792dae2f885f320c92d2600e8f80967700d43b8803a946317cc2f58f9a8c9b10b452540b38be217cc0598b3b16d617942f585f31692193421c86a7019e00045ba80b3075628c41e2801917862d9c5cc8bb5003a41aa5dac5f30bca0eac1f880cf0d0e2ed40738cd317a70be48534bb58be6435a5ccc01d20d92d262f980b3169128c62f985e5173102ce5b585eb0be6000405980cf0c9a2dd46048bd28c9b03341d585d700022d0420b8bb5146214fc03c864c974700548424b6d803a41c25a8c01d20f902ce5b68b6b22a217ac2f98bd30166107452587bf10022e8c00e908316a242825fcd16f22da2d4489b4b6d8be60eac5fc8b6d00322f0c5da80010be617ac5ba8c0996ce2f1a5d8c6e30d992d9e22185d700022ec420d847b0ba21364263852316cd2db62f28b6c97f317940678b6c973300748344b6b8bae00041d58019178611f420d8b9916d62f1a5dbc01d20fd2e662f983ab00322f0c5da80cf176e2e625f9c22d18d52fa61168cee97a700645dc421d853a08725e8c2071a152f3e2ce81a6979b0f147944bb7816200042eb847d08362edc5d84bb5978602ce2f280010bae105c5da8b99019a28c404680b3043a004c00f801d1e0d08760f581ef05be08725dac0010bae105c5a0859901622ed40388a3102ee03342a54bcba1ca07ec8674bc980263d425e3c013003a3c2a5e1cbb920112efe01a83bf03e24a423d9c7b30c652ee600e8fd6946300045da807300e20cac5184bb7800210140a18098976b00045a0813b00e12ec62028b6a96e302c40008b4116e2181a1cfcb3f0b72) (ReplayFast.packedGroup 6 0x2eb47c043b581c208e432183b5220d190e2238733045a1e9a11cc601221e038411c916283fb09640fe46318b421c62223c7c30fae111a2e9c0e119ea44da219c00106ba11dc2e783b9077a0efc28f8397083a105429e814306e612e421943b581c208e611491368063000423b803107720ef4364835f0472027c6e48c92870b0e1437083b507ff336c36643858dc21fd430b829f1ab500c60f781ed08ee173c13383b9034e1c6421986cf0062183c1c243df8dc21b3a1c2c00107722e3c11cc5c50b7a12c42a584148427034c06842098e4e1e52097c6e10d81038611c8209070a04bc04e821307be038462a8e030091038604e800f01c219da1efc09d0ba62e9a109c23904120e140978625013a312c87c90d3001e3c9c12683e3041e084c0f586750c29084e1f1820f03d6185401c84bb1b91038610983e301c20f7c401423984120e1409783ff0cba08e400d8643174d181e29c840081c3084c67380e110050ffe104812f0c4a08e400d8ba71bc6004430342398412006c6254209870a04bc04e800107fe082431886d50472380c2eb4239813a04bc1c283ff0c6218941c986ff00023144637823920f11bfe069838519e11b568c390fb1d86012489646318c6208241ff8385025e190c84f42098daa19741ff8385025e189404e8631213e082483c46d587fe0e140978631213e189432e8de300223c4a318c3ff070a419a1ffc385025e0ffc36a86310dfe006c312809d00021d042eb835d002a37423a0c20922591bfe00091871d76175a318c01b0dfe189404e8001072608e48968015001e3fdc3188f368dff027400d85d28c871bfc04e8009000e178432180111e991bfe3128de300223d9236ac12f070a1b541ff45d3801e174a36ac65d0c4a027400d800f0ba6378c33bcd8300923cda2e9cebb22561e547b143ff870a04bc87c80d3013a006c86983ff001e3c9a1ffc3e319150f7e17986168413082402481d90ba636643ae438587fe0f7c1c2812f19490ffe04e8385019a04bc31283ff18963764816804918aa00443038de30012001c32185e087ff0ffc04e8385019a033c097862500020e4c33b86d50dfe08e4066809d0012001c007801b0bc2190c77b46ff802a006c7e6870f20651b5631290391bc6003c7804677a0a6005400d8fd10e1e40f21ffc65d070a03340978625206a41246f1800f1df10e161c2809d025e033c312800107260ffc34290a7194208e4681462f8dc21b321ffc62f07fd190e126866f1b0d18c6241824c8473082411c40499b2208240ed804903b118be1c2862e87bf1dcc067809d000e002407385e10a060f7c1de8c6d0822131c0118aa28c5f18bc6958c728c5f04bc3be865d0c06459230cc3530589180e370850304971b443668cd9077908e60ed81d90f8e07b40f58c17051e092c1a78c4f0471111e30c8423088d175e310864287ff140c3be916910324222102c4231aad04be1ff812f013a002400385e10c4245bc04e83ff040a1a1c8718c97226e411c17c82b9039e076c11381f10bae088a102c3ff040a438a300c01b0d090abe00d9082840b02740698e8501a20484342801b221e08141578473801e3d321ffc12f013a002400385e10c420ffc8488503077a11dc67c43ff800e027400485e10d0e140c1dd83bd077e116420884c709a20e643de87ff102a18021c2c0cf0313027400480070bc2039c28183bb077a31b42398411098e008c2928aa2825f0ffc668812f21c6108c8238b99226e14e417c8a3b044e073a097c3ff19a2033481a80cd1932108c067902f001e3be41c2904b207e14e417c8a87025e3dd40c48d051f9d0e16343850308460eec1df83848baf1e3c3c687ff1016180c31886d50dfe1af21ffc6770f62175c21183ff211645bc3a0800f003600547a6910f19ba115a1ffc4230d0e0e141df83b908b20ffc3e787cd102a202c33386eb0c5d175e06785d68f6319dc8718423019e1d04853467798e6422409080d30cee1ec48b48819892233f23d8c007013a00242f086250cba188a3cac205055d0e1604e8384855f2bc40a4828f055d0e161cb87bd0f7e1ffc40083848baf108c0698d1501a1027605985d7013a421a2ebc09d1932175c04e86848eff096467d45d7813a333c09080d301a2175c000877f0f2a300420d4795813a37cc6838fd708e611a45dd800d0f2a3c2a3bfc09d1a56422233cc3570cf21eba3bec4230e83355c06981210cef140c06846079e2603347794457a01a033c7ef409d813a115c05985f321bd115e3a085f3013a005468c87410be619dc22b8d15083a109422b80cf013a03342f58a310c0e003c79547418cee34ac22b4677802a17cc04e80b30bae000433b90df0e7a3f9233bc09d21c119a636e927b079d115e2f9809d21c5111e22c8d08873f111c41b422999222fa210ec5eb1f9107f6116822083773ee40bdc22b0439027604e8bc3002a07f468b800f003602cc6898d0719522dc406681210bd6341c1c991131ea205ec68081bb1f7608762128c8319dd06ee0e183931a4202c466a841d037610a45df417b8386089c1158fbb000205ea0fec01b08ae08741cf80151786033404e8121072619a42118c83001e1e043c988110cee08b468782290392073411182210c664764729903b03fa0a9c19a868719d119de31281c300023ff48808f3f0e1e44f43438633044e)) (q (ReplayFast.packedGroup 6 0x29b453c821f14d21d0c538857902fe1034411822d045e07546cd4743835e06d40308055007a0e04190832f14f20c9c3168cc5081b06bc0da8e6514da087c5348a6b06c60d8406980ed104629cc532840d038a1cfe42191ef05590e062d985b106c60d840da81af02fa060c06980eb01da15e42bd8a6b14e629c453c862d081a210c8f787eb055a13540e2839514ca00cc537405580c200f40da81af00aa299c1958c2a80ab018401e81b3035e02dc02a832b0f3238141228cc3030614dc2f7857b06f604ac5668ad1057b1bd4562412b805a03ac0ed405580c2021c05c8045007a06cc0d78abf005e0154083c57902fe114c07681d280ab06bc0308045007a0af45c1812b020e06bc02a8b848257365c70f8425084e386c36c8e26820f364c6ff8425084e37dc36c8e0880ab007408380550772369a083c1b3036206bc39f87430eae1d8c083812b09e60fec1db8e9e80c339940d7838100c2339c016802f19f603ac07681d5120a016c66d8b81170e33741d18b83072a371400a8df699bb12d42a483770189336e66d822b19b92416030838119ce00b467d80eb03aa037c0d78d051a1223ec67189049a1306bc030838119ce33ec06f8d05005a03ac0ea800b1206305c47c4d0591fa23fc0054d039212242c0054cfb870233fc193838119f633fe1708ca9030133ee1c0832f05c236b417986be99cf06d40d78ce7192229b267cc1c51c8533a61ca8dc504ae3952673c061036a06bc53383811cca087c534806314ca00e4296842901d6339c5354acf8cae3afa030c38105c20cac5678c2b00c233a42e18177023533a60da81af10be21740c080df001530ae0da81af18f6060c53a857b14f21bd48f58a6c870306cc0da81af147e0e04567c32b00ce2b3c2e28182870306d40d781b3147e39940d68abf19222b1410f8ac100c60d3c149826f157a0e0418283271586071415a82f91c210e060d781b3157e0b741c08ac3182f07147194acf80ce1f0211bce65036606bc11b8827843e2b023cec17d1c3203da2a4c069185508de7328549036a06bc0d98a3f05262a5c0258069046e2b222a4c1b5035e06cc51f84af06d60ddc1958321065e0c9c0628abf158a2b445618069043e2b24560862d00c609d433a8abd03aa195c67442378b6a0d9c1b081b3035a06bc031834f04ea09bc33a8abd060a197460b8acf158618ac2a481c5104e1e7411b4bcf86a204dc5e74cf5806a0b7c3f44cf186a20692677c351026a0692402c80524c61b72674c1c51c8d339e0ea8ce3838a336a66ecd8b002a364a66dcde9177b00546de4b79973a2e045bc8ca5177933560f582c497f312ec5fc4cd1872a3a5a667c0cf09953316170817f1953170c08d4ca5838a320a650c57b0d85325e12986c28fd30cac18282970fd1325614b8e04992704d4648c32123d51fa614c80348f330cac030817c8ef31374266476b85c21fa2143c1b303622ad455c86ed157508d61438799104208d412c876a8bcf0b743bc40f381e603dc2ba818287cb179c1f28614991b15a42cd83729917431c29c9176990742a429c90f498e744a488b842d1f4131be28084ce98ab42bc29c9126975b18e45d64c518ad610142a64bb5812e2ed404d47ad86121eb2627c4bb0d55312e2bd8182985715e40c147ad85a21eb2600c0eb03012fe615080c497870d3c14a83048d2f178c34b4bbb89c2132a5d6c51d0d112e9e2b4851d0b2e0dca5ccd06f003a44125c7c4af07712dc635d83290575206640c921896cf280c29a862913fd2d4e68f86c0967f10942004af183824402551c1770af92a7e30b8611053e4852518cc59247a106a41fc6bd0d761b4419382dd251520de07382fd0696053240cc3a907fa1332405c2df0429200e2ed82e505d2185a3e8d219074a14743e847ff846225723e7c14b0b3a054a3e3d14304be440a3dec98f12aa18a44c947b38382002a3d8c22d1f611e5612b825f227903ee2b080fa8b5f1c8c2d745518e3e154224cc5e5185510ce2f28432814b1264052478d8be235aa0c7c5e3031d1df605880388ee705b40a547478a86106a3a0c38d233d17a6058803d0922120c04c91b70b462c02024c5e900910ed612683e3041e0ed239ec1c10e5f0e3c961472788ee0ef237fc0450e791a5e34b861083fb08b40fe81f90e5d1b5617286c08cef007c88046438a3a1b42133c2c304ce07ba31fc00f1eb5174e8738f931912438222bc7f50c2e12cc14f86a888671b8435d43b583d60e1654b803883131b0c35e863903110abe01d8037053a085a109c241073e122a102c425045628ea0c4c52709e1034616e86bc806300c40678189040900c601880d1055d038614c87ec81a300c41028007013a00242f0862101c2189411680d105f2088c3c691bf003600440e481f9213e0e141268f1281a31804018d13701c20814003809d0012178411680d10242084c17c8223002a1e34405800f0c4218941c9900d221e3d3423b85cf00622cfc8b58fb9085a2fe2109c2131931034610286851732443c2e980d3002a1f0c22b843301a1081610283b5088f42240ef8cfe840b0ed48868205076a140c1dd83bf226a08141da9089019e03840e18cf5002a003c3e1900b1e9618fc1cb43b58846345410242398f660722102d16301c208e42238747040a048427e8505076a006c00b801119323f6c78980d32346) (q (ReplayFast.packedGroup 6 0x33d401a8a4100c6290c10f8c93148901560d98061035e06d451f806d00d22b240338abf016201544498891027604e45668ac5046e2b2c1d383fb1d0501b60d981af00c201b429b81b5147e04ac55f8299035a0cac182835315a60dec56288931122015409d86fb159904ae0d781b300c2224c44880551cca04ac09c8ac51046209a095c22700da399429b81b5035e06cc0308a3f1126224402a81ad03aa0c9c1d18ac1043e04e4562406d835e06cc03080551cca01b40958abf027a0c841978327158a2b44561821f1582208c09f413d80aa01840d781b31126224409c8e6500aa01840d781b300da04ac55f81b5147e22440d68ac5043e2b041d182dd05be2b0c55e81c5027a2b1c3b88de11c8504f61df803a82570cac122406d836a06bc0d98061147e399414c8293157e2b0410f8ac500aa06bc0d980611126224409c406180aa06b4170806102de01b401683a30702399402a806100da05b40b7812b057a10340d682e1074600bc07680eb022a05c406f81af06f62de40e984df02aa12d40a8809f018904ae01680eb025607542f7875080db0184075828b05520d842d8806101d606bc0da8a6b00da29e41b180d30516070c15691ef10861c14312885f10ba01540b682110272381409e8a668517018407581af036a29ac0368a7910be217402a816f02da034c1458139027a299c1e8c29704890a2e73285b106c60d840da81af14ca0a2c5338743038a1cfc382428b85c209141b7821b851e3352036c06101d601540b7816d05c206d40d7806d0436299c14580330552317c122838186de3352145c1b5035e01b410d8a6700c203b453980eb00aa05bc0b680df1cca16d42d9802114de0a2c2fa82a9052e081c1c08e050086208c3278a6919d229c2145c24504920a6c14b86250c9e29dc532828b14e217f441283950f560f4210dc1b5035e01b442f885d00aa04e409ec227036a01840d780eb14d6015406f8e6514da087c534882314ca07540e28de90702010c5de406d80c203b4075805502de05c40b680df05c239940d681af005a00bc03681d5081a0e8c10d813d03a62de210dc1ad05c20e8c017802d022a399426f84b506e6086c0aa834719a9086e2a1821b0a59074e0d7813d008e074c482852d0ead0e8e1a78b6883a70e8c25a81d2881b00bc01680ed02e205b406985b50b6616c40d78021081a011c0218bf916ee2e045c38b8b0bfa192c1e88d110f89192e1c98395170614b625a845280db1d4414c864b02560912030c0611a3a01b40308055035e14b43af832b064223f447f8b8d16fe04ec37a8b888a5b0b8465442bd853209120bcc2e102f101b603082e100da05e60c2811a80db089c036802f005a018436f80551cca06bc0ea8179064214b45ce8ba11736087c5c88a97173e0edc15e417980c20b840bc47578eae0e543cc452d844e07540d7852d182e2df2296c321035e04fc484890b02761bc45d942bd875a369c1158e3c827f089c0ea81af0dea38cc0e288f911f604ec5bd406d80c21b7c1708055036a06bc0368a69057a0c841978a6d035e06d453c885f10ba04ec37a8a74827704fc09d800a857b0d3c0d781b5035a1d7c4168c1117860c142ba857b14e229dc14784c714f2189c567406d80c20b8473281b5035e01b40bccca90ebd01b6195832114ce087c536406180aa0b84030806d1cca06d40d7817910ba217c09c8a0714da208c10f8a6882f30154170806100da05cc0d680b1005a00bc05e806906f60c141a781af1cca2de43ab82e102f236b43cc4179835e13441ca83a31b8a05e448084071d2d05e612b81eb1ca901b601f81b5035e299c47e88ff005e01a4203800b17022e0c0718b8707463342030c0550dbe0b840da81af00da019c538811b0a5a14a453783a3199e33445394055836a06bc030805502f20af4206890f0162299c1958cfe921f01540bc82bd198a10360d780df01d634141c0832b0532019c0168751048a17bc0ed42bd82f201840d981b5035e28fc55f8067016e0cac63d8183048a2b342bd853715a20dec15e417980aa01840d981b5035e089c0bc8327081a22444498a3f016246f40be440d864e03ac600817d0af2122a0bcc22700aa01840d981b5035e05e4058848b147e0e042bc82e101be038c1798181065e1afa0bcc05500c2399420682e102f205fc0c180df01da0e0405c802f09be041c39e836b05890e060da81af10ba217c0054179881a015473285750af2243c06f817909be0e02487c5c30852103226fc227035e00b401781d50746241426f890f072a2444489800a921f246448b800a89bf2434487800a881b01840da81af036628fc05b8e6519222b1410f8ac1069e10341ba8ac3044e0b1441182b5182e2af2206c1ad03060c142ba857b05c61afa02ac0611cca06cc0d681b5035e000401e8055081a28fc05b80851582087c56283210bce1e72206c055044e0184022803d1cca06bc170840d016e02e4042802d005e0dec083875709be05f40bf83270aea07541d18799120a0e545bccba9043e2e4a26fc1af1cca0154030840d010a0b8405b837b007a011405c802f020e1d5c016822701d603b40ea83a319aa0dac66181830f3224141ca84df16f124166d0822b1c6d1e665d7821f172d1d5e5ca821f17551d0e116822f1b35103602a822700c200f473281b5035e0e04190832f064e) (ReplayFast.packedGroup 6 0x5ce0b9885b14c6297c005814502eb1bec52a4173805e03143e088db05262c7c0058b31043e05145a141318e9a0d440d585a7077a16f403580551cca06c40da8131149e2c5c58a80c5075a0a4c6e580df162504c61df805b06a206940d585bb0852032c2de82e1027e01ac02a8e65036206d42fe810717f200e2083ca6111da03143e0800b05262ca40a28b37043e2d3a035c06b020e0d442d381aa820f01ac02d8055036206d40d78a4d11862c0c460802d017e02f457d81070bee17f4585812b8d5648943379258820f06c402a81af00b606d4526802d15f602f4581812b0042041c09840418082002a098c1b1035e2bec2da85b306ce0d8c10087890f560ec41e7412b80d6016c02a85b50b660d9c1b181b1035a06d40d78021025600b405f80bd02622c0c57d8b090282148c2cf837302e608043c487ab079e0eac244848f0a0e14ec3108443168105ce0d881af020f077c5ba81e315fd01ae02d8055036206d40d7806b025604c40178b03077201ac08381b1035e015402d8131075e2c120a0c5ff0d922c32099d1e1162104c617083510e9a06ac0d2813f11ca16ec3dc8428825729343a68a5c80d713cc1de805b00aa06c40d7806b16062c141d681079b9600546fd40df84a2095c0f58e5880d7016c1708055036206b40da8351027e06ac18081a50b7616742148c0f0f7223dc42d88e9017a0c1419186ed11e5016e02a8e65036606c40da81af154e28f41a8805b03560c040d285bd0b3a169c55a8ab301be041c554806b15620e9c1fd81b3036222342038eae820f06cc02a81b1035e2a9c02d8351034a399418081ab0b7a169c06f803f036a28f405e859d156a2aec4478107155609bc3d981410df62ab2083c1b3036222340d78aa7111e087c5568141001503ce12b8e5881bf06c40d98ab3157606d451e8bf9018a1f0455b829d05262aa432f86811b6a08ac1178e4b1d9617bc0ec405b836206cc02a81b5147a06bc55380891556399402d8aa9043e2ab4041888d111e002c0a080e680c30dd417e405b836206cc0da8055147a02c402d837501bd016e0d881b300aa06bc5538351036a28f405b81ad060a0c7c556832d1572020c446888f0016016c0d381430dea2ad202dc1b1036606bc553859d0b520a1a02ac1b300aa0d4402d806101e600040988bcf034e06942dc85a90b4e060c1ba832b06420b14095810715c22b7c37d8ae2825700d40f3809a820f399402d805501e604c41a881a70b72060c5e785a906420cbc0d2806103660224083821f15ca1bd4573410783662ba457586ed15d903ce030805b00aa0d4473281b3035a03cc16e8327060a324c0838299016e05cc099812a82e706a42dc8182820f018402a8327036606d47328c9306a206b416e830502fa1fa40b940f380c201540d981b501e60c841978107148a29245e786f5148d041e083817501e60dd402a83510279041e0ba80f3064205e4083806100aa39940d981b503ce05cc041813882eb03cc1908377020e018402d805506a239940d981b502ea018c0b980c50b7a04e409981a882eb018402d8b3a81e7041c030805b00aa0d4473281b3035a05fc079813303aa05d4095830482eb0d441be82df02e9075602a817906a206b416083050416098c66a417982f201540e9c351058904ae036812b052605f6148803482f3041c030805b00aa39941be837505be2cec0bf817881e703cc0be417f826a1e720bcc0350112020c0d9813980da04ae0958139001505d60d585bd018a00d20b9ca431482087c5224107835a01541a8805b0656037c162832b060a0a3c67b40df86fa14dc122406180aa0d440d682e1058a018419583050416086a030c05506a20b84030810700b60b1409981ad01be06d40b988670f6505ce02a805b02f20d441708061020e0b1415a8133035a037c09f81b502e60cbc18287b3041648444378863038a38f400e8de882e7399402d805502f20d441708061020e0b1415a8151026605cc0ba417981d605e20bac35105c204fc0054173871e17742ec838b0ca619642bc84b308a5041e0d6805500b6037c1a882e1027e01840da835f034a069c2dc859d02fe060c07580ed0656132416281070e7a0ad404788230016218c442886f194a219a083c05506a20b8402d81a70b72060c19082c5065e0cac1bb85a70b5216742de81a5035a037c7328cd5013600cc0228107041e081c0b981510cae196c3554173836a2a0416b8a7e82a31d0c723822b1b61037e1708351005a037c0d2813d8112335206fc02d05c20d4406f83a319a9037e170835106ee05bc66a84290112172c062405b80aa0d440d6805b05c204fc06f80b1017a04f209fc1c10589037e02a805b00c20b841a88e65035a06d406f81a7035604d40b9816d233e21cc1828a07052e0a44433821f10d5037e02a805b00c20b841a881ad036a16ec2ce85a70b4610a40b680eb01da05d40d284c9060a467c8db85d917fe21bc14781dd10c633e4433406186a2037c09884290b76069a02dc05506a206cc0da805b016200f442b803510aa002c09881a70b4e208c8db405b80aa0d440d68061017a016c09ec30502e6069202dce6500aa018405e8cef00b6019c1a881b319e204c4036813d001604ac160826e827b463c09cc899043e2272095c89b043e227a036c8a5114e002a030c05506a239940d981ad036a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13b42b985750aa606fc15d82e708ce23c4477888d06321c1442192070315119e27684c909ba177c2ed85730ae21964001857500ea15a426f8fc900a6119c4fd44df9406014c7e444c989da017435a840d0bbe176c2b985710cb2000c2ba80750b8a154c0df8429062e13245018a3300a618ac51692250bee137c18e82bb06da0b1c17382fb117a048428d8169249a1b7226fc5690ae628942b88a0309ba15d42ef80030c72001c0a989d71916049c2118f8c899315c427685690c5a27ec233831d09031bd44e34467837e0aec1b686f505fa271a02ec1bf00b910a6478862d11b910362e285b90bb60a1c1d485770d75101e2ed86c087fb0a3405643e985ce045a1e9c0cd09c6008a1e7c3bd18da166410143a7800e02cc2f043a3829a0c8417e420d84160834100439f8af60cbc0c043898b3e0e9425483628703132c41884ce86f31c1c361437389c2008a1b8c3dd171e1d82011c02309950d9e4ed89dd0bc1008e011881886c7008c3e840e38046038a1b0c02317850d7e0118bac86bb008c518435b80461a221a0c02319190c160118ba685af008c2f342138046084a15ac023073d01260118048855b008c24042ab80461742145c0230bad08ee011823a850f008c27342758046300a131c02307f908de01187288447008c1e9422180460fa210dc02307110846011923c8407008c1b9420180460c120f3c023077a166463684cb0eb618720f1c045154906b622d8c2082ff01145aa40239d0a37cc011817f0359008e0118df3002a370c1ae801d1cfd076612b895483ab1e4c4088c45044506f611582208373035457741b78e7206620d6c0151b8505fe021817e834b10f436c4193883a28ea0bfc1b703720de41b880cf0e49008e2e085c90a9a308c011417d8af61d7a0bcc2eb068105ce2938d1e829f149c26541458416098c0f5414195421de4386413d8a4614a4265413389ca03e2098c77b07d904ae28f918881e71aac597922481c714742b98372814b163c38e828d0cbe47f2048c317061a30ea047c2e701d6046a041c2c9055501ae6af84f080c703b41a0405ba2fa14e4865405580b60b840358351058a016c035835100c60b8402a802d0279015602d806b05c206d40d8805506a204fc03180a50106002c0478a0719aa032c066809506be296c1de8a5d07663a8a047c05500b601ac17081b503620d4409f8063014a020c005803303ce295c04d85a7034e378406581bd0dbe0f8452e83b11d45020e0ef805b00d60d44031807905c201542da836706b616b40d881b5011e0244021808314a6335452d835f034e297401985a914ae298c1d6866508ce09843d187e681bf09843d0885323c1029642d802d011207aa035c06300b601540d881b5035e008452688c316062304016802f016202dc05c806b152e0214582800b014a077c68581b1035e2bec2da85b306ce0d8c06f8b0b0d521aac2f185f70c2e0804364878916121eac1d683ce81bf06c40d782e101c62c1c2d9836706c617f406f8201103e1e1c65188330cbe1b7458886c7161902961a7808785c20b12035c1b100aa06bc02d81b5149a00b457d8063017202dc58180791cca16d42d6802100d62c2c04387e3014a17dc0a080f30d562c24582865d020f0eb423340a5810e21440d781b100aa0084732805b160606d4526802d15f62bfc2da85b306ce0d8c1ad85ad014a0f3c0f58c80814b0b843e5878b0402077c12c91e10c322c42043c1af036201540108e6500b6018c58181b5149a02e40168afb00d62c2c05b85b306c6481c0438b05014a2c443638b0d0bfe1b72043c1b1035e230446181b5149a0b84043800b01c62c1c06f80f39182230c2fb812a81bf1fac90381b1035e16cc2d883630dba2c3417980d309a502969038055036206bc57f805b036a29340168afb00c62c0c03c85b50b660d8c1ad85ad0cca478442987e508ce0eb458481410d921b74586406b836206bc57f85b506ce0d8c1ad85ad0bfa01ac10082590d26206c40f884b240e096409986c7029e2c32035c5fd0f0a207c0528ca3160a19743308cd91621018e02d80551cca16d41b381b1036a06bc010806b00c62934581802d17f22bec58585fd01be2c140c98a9705322bfc57e80f30f0a207c651869504ba08bc6c540f386ce0d8c100820304ae08ac6c540df8bfa06d40d781b1149a16d42d980df16220d4c07980a519462bfc32e829304e903ce41287ab079e0eb43658b0881bf17f42da836706b616b432f86930c82206a031c06b00b60b8402a8e65036206d41a881ab0602069409f85bd0b76167421480cb02e6016c1a881a5035616ec21480cb0e9a169c1de85bd05c204fc180806b00aa39940d881b500c600b45fc80c50f82041c149868101e6037c46f8b331646002c10f8145168d037e1d680de81e723945928b350016087c0a28b4a81bf06c46e58eab01be197c59c4063877e04c41a881ab0e9a169c1de8055036206d452e8a5b075a3a9401c8dcb00aa39940d881b500c6083c0798a528263016c1a881ab0b761d342d383bd0b3a16f4170813f034a0c0402a8e65036206d42fb8131005a00cc031885b14ba296c5318a5f14ae294c0de83ad0cca05140238eab1d3e295434083fb043e0a7c52c8a510c924892098c05b06a206940d585bb0852032c2ce85bd05c204fc180806b00aa39940d881b50262) (ReplayFast.packedGroup 6 0x1c2b684cd0bb615dc1d4855300be0ca42bd86b30b8a1c1c03681bf0576034c07a80910bbe000c20c82fd02a6322c0e08c551906080403a82a50b720b6446488d503ca04a40d388c085b3062c4b3897312b608d6289855f02c7058c3b6418b8316049c0f2c1e5046208ac85a41e59f2208b47c441638fd6481c0b184d30799062e18b89c713aa272c029851302d61db43b7920702c624dc14e829f052221c44e9897d094218ac11a416385b207e436e409192da288c50989fb11ce0c5c2898053036205ac3b6876f0f2e481c3f5882109aa0e544f380910e420cc41b780e112920a0c16c836881c300cc90a4091838206fc10086db05b2252414e8033053e0a4444182191442262c25085f70c561fda036c00300ea177c20c85db0752001c266836d06fa0b1c17282e705ba0ac417e815300da25b445b8a1313f6239c06b80531ef23dec2118f7680db000c03a81c1037e320c62a806d119223bc462888d11a62354390828303f20ccc18585aa80db176c1d48c8b02c60324010806d01c2062c50088ad0122271c093880e8317014c212842d1132035c82840e192ce014c4fb406d81c201b40c589ca80db001c00180d700da062e0938f8e82c7070462a81bf190600d40c5886510f221fc42a8861062e014c0fb81628317070462a81bf190604ac070818b139622c44a18127004a3b420c5c0d7112a07dc76d412b809a013c4b040e19ef214e47b9405f837e017c2bb857b0e0e13c202fc32501ba176c0df86bb05d20aec02f853301c22a8c0d440e1864a170c2dc81bf01c21fb415a824481c303740df83250bb61aec17482bb000e15e407a805f0b860dbc14c82970256038401c811c8257222c37a82fd10e1038606e818b037e0c942ed86bb05d20aec069805f01c2079414c828f052e0bc42dc85c3056a0bec221827906de06c42bc841d000e14cc2668227000604ac1b2876f0e9e1bd417e89d302a6129c27380ae8257176c06e844b054a17142a98a19145a1c8c2538467143a04ac4c98a2d0bbe06fc33f8a0f236a01fc33187dd1fdd0bee2ed844b0362154c2ef8551143228b444589930e46129c2338a1d081a0bec33f8a0f236a01fc3319024881b25444458a2d0bb627bc01c8615005217f47b342f1852e0a3c14c81b10aa6176c0df82490c4a11242a88a19145a222c4a88723094e119c50e82f105f627bc01c8615005217f476e42fb8b8a04ae3ae812a85e3264c4458a2d0006177c33f8a0f013601fc3318f7083cb15e402f8533064a170c2dc81bf05e20ad4122836f03c90bc62bc88f1037e0c9402f87ed06de138a070c1bf053619243f6405f80be03842bc856b11cd03860df832501ba176c35d82e90576034c0c58553000e000c2ef83a9035205dc070807101ea238446e86250ca20bc417d88d880bf06fc19280dd0bb61aec17482bb01a6062c2a980070006177c0ab80f500be289450c856b19ca280c0d480e100e2189432882f113de0bee28883950c3613543f587da85e317142e1802f0c120fda0d4c5db0bbe06fc178824880bf055c0c583250b72001c00181bf0aa20d94312876f04921fb43a780e106de0a64147829b0ad6220c4c58a2100be0bf403c807b02a606a448e418b864a16e42a985db0bbe06fc0258249057a0914312836f04f20a3c14d87070ca215e42b581e503162884512888313160c6c2538705108a2084348865d0cc21c64513418b864a012c8fa81bf04921894122836f051e0a6c38385df0bb619442bc856b0882079402e800701a6000c0c5850f12a2264c17d89c103c2103417e815288cf160428592b30ff5103600384130382315217dc1c102bd062e00385b900060484093812505f6069c68140dd8bb6177c0df85710ae607340c5804b01ba092419282f18ca20a6c122418b85e215a420685750ae615c42ef80030c72176c0df84670cb213b435a8c61064a0db416382e505ce0b740c581e591ce138c478418b8aa614b40c58a330e420bf44e08951144a06c42a980070382000c0df815313ae07946418c55061a0ccc0b481f31ccd062e2a9831b0e0a210c42392070f2e05a409082fb03ca062c51141e5824207040938c551362079449b452d800e000c45b88bd06361c14423879702d2048409382fb00d90bc62ba8571037e189417884f181c20922273c1c1037e1bd46418c5503ee24da271c6f505fa2352264c1c10cea09c2233c5750ae2119c070c003037e01c4070807488cf15a47e4840d800e1de20e6c5c50b720a1a06ec4670aea23242b88961009e2194178856912da177c2ed85730cb2000c03a80070382037421283fb223a45044b28a9712aa095c80a808b11fa053409290c881bb06fc2ef80030c72176c2b985710cb20bc42338961099213441529179039a1e043aa925b0732177c2ed85730ae21964001863905e215d423388c912ea0c6c26882a50aa613b435a870520a225cc42180dd0a2e481c5fd42f18aea119c464857112c2177c00180750ad218e41528007037e13b435a840d09ba138c2168427209a43a489f815917e64314178815289c73f142118fbc89bf06fc264822b229210948a044c9a1de109487b44678bbe176c2b985710cb2000c2ba80750ad2001c26e84c908ce0c740a984df09c6280c51289d700a6049c7c844e39f92014c240c48113f5137e47388f10dea2352233c4c90d6a)) (q (ReplayFast.packedGroup 6 0x54c15b899681bb15b4053c323054901b602f8553000e176c00185df01ba038431c85710ad2049c03689ad119e24bc4ce89a7063607cc0fb80e7054a04840a6831f0cb201d44ab822b1f8e05a41fd876f002e26843a780a71ede022c436406d824e03842b485710bbe03742ed806d03e607d40fc81c5059619644ba88c912c225b40d8823303ca0ddc152423392da25d4376897683cb0c5438f85c50aa60d340f2865d046625c4339867112aa259412b82550b0612541fd8c9d0fce1192119c65d062a1a3c0b1c163103907960e086a904e225c44aa849f04b208ca036c06d03ca0b2e18f82a5800e000c41b41e58bb6000c2ef865900ea3eea036c04b045601b4493412781c215a406e812712a224dc37a8948824f000c2b485df0ae2017c2ed81270cb201d40f281c512ea08d6152895a83cb255c094c22b1f75049e2b8856903e607d40948003000e054c0f288f113ae289409384dd217907962b485710aa605ac0d8831b0e3e07e40fa81f303821c1441e884510921f844108c9d04aa0bd44e789c712fa0494086828f0cba01e434789d3099227240d4c583033712541fd846482d715a411a412986620dac0d4804b025208d438f855303620c6c90f8163a4c21c12094c003000e054c02f8553135a23c44eb8a25062606c40938e171cce05a2092c1c1051e09c2091c6f5132d038602f809081bb017c2ed81c10d86137488740918bb61b0a036c31f0351017e02f81630ad6038403680dd0bb61aec17485b9000e000c2ef81bf02d6054c0cd804b05961c7c18c82d905e2024437a88e7009a220c09282f902b2048c86b903f123a08c407a8af906b2022c044913b0e3204a434d867e824b058c2b580e10006001c0b58153082642f2048c0e102c615ac02f816b03360b2c16c82f10096000c0038153082616e40df89cf11aa049419984410122079411790a4866706fc641822b216504964e78007000604946818359034d0bc651386f513b10b6616580e102c615ac0b586ef0dda273a165c06d02c615ac5128003000e03840b581530826275c15b88f08337000c00380e102c615ac0b58153082601b40cd88f113ae289415bc1272179066e07081630ad605ac06e82b70336272c37a8a12856f03840b1856b02d608d646a86f511cd066e02f831902c615ac03680dd0bb61aec2a98235056e1bd4377891d144e0cdc09181690d8a1b1c3b48a1b137634b42c6810503350ade03680dd0bb61aec11a805f063203840b1856b02d6154c4e789090dda161c09289d902d21da436286c70fde27344d881050a1613da11ac003000e03840b1856b02d6054c02f806d01ba176c35d82e90b8a16e411a80d3056e1544312862905b21bd43778a210596289a16cc003000e03840b1856b02d6054c03680dd0bb61aec17485c50b72273c4e986ed13b20b2e57c83590866080438c8a35054219c404d42358006001c07081630ad605ac0a9806d01ba176c35d82e90b7206fc15d836b034d05c60b88fa680bf058c2b580e100da017c11a897482d7001c001816a846b001c00182a512b605ae18e883682c701b402f816302d625d4379895a83174554212916682e30be47c5416b82c6177c2ed805f00da196400180e100ea03742be83a902d623c450189d700a63eec0bb853d02e20be47d34177837e05dc1168fa908463eb20bbcf9508463e620b8c1bf03ca3e1a0b5c16302d61bcc4e3416b8c5a037403680e10006017c03a85df0bb619642be8163075205c40b588d482e33eec26f853d01220be489d416b80a63eea0b3c9c70dde28120b1c5df0bb6017c03686590006038403a80dd0afa0ea4073853d02c6059c46e842909be3eea0b3c163063a0bf41a4834d06de01b406e80e10afa039c0a38121037e176c35d82e90576034c001805f00ea17142a9831702ce1da4696816b02e228e44928993185201e403d80c5111505c6316850e82d728144888983185201e403d80c510f1058e18e82fd06de01b406e80e101ce04840df85db0d760ba415d80d30bbe017c32c85c512c225d4464850f0c4e25c4370922481c301b406e85db0d760ba402f81bf064e15e42b782bb02e205dc07385df000610642ed86590752058c4e7895b138e038404884df0a723f1a0b1c007099a177c2ed86590752058c4ba82350315058e2ef85db0cb2000c20c8007099a0ea4152818b02c6137c0b542a58dea25b211ac5df000610640df8a03144a137c1188c828317177c00184191f76062c5018a251916108c7e2418b8c5a05ae37a89fa82c7177c0018419037e08c43168c8313f504a60d880d30b8a16e42a981c1019200b416281a7129226ec48e828306660b2c09183690f2e059a070c9d70c5a271a048c1bf03ca42aa036c56d0bbe000c2bb841901ba001c266857b0652017c15285c50aa606fc359870700da0aec06980f50122062c070814d0696054a070c36f000601d42ed83a9038206fc0738c8318aa322c11a81e502c62354178812911b22304070835106aa231446981e11199058e18b8127138e27544e580530a260e540b1816a846b2584464896712e6256c1ca82348317154c06e805f065215b42bb857b0d661714383806d037e0aec069800701ea024400180750bbe10642ed83a9099a070410082fd02a6320c62a8c8b05b20bc40c582fb92c20e544b342f191c20e5446e42d981ba) (ReplayFast.packedGroup 6 0x148c07a41e783ce133a244c599091217142a345d1843e436a23ac35908e9072e261804d0395173614f860b01e5041e24b81068b93136c2f883a88b83194462f8654884330a473e84208b6b013c06a8ece8b67108407483fc8b630a7c30688168b5f14441ca92008b5b1ba41014337866e06722b2c5650b5a2d6c2aa8b5c8b5b155c2ae8b648acb15842b2855b1a45043e07f82cd021d16ae177852f023915c62b885898962080a195c03d09160cac03841078b12041a1fec4a707f916362d5858d228e08c47d545aba1e63e5c11790d88b1b08b41158fc28b0f02e40d545818a46080a2bec0d9094a0b4c5e04463863a0d2410042398462109c3438238843717342f68463043606922bcc52b0956080a269c41309a62152141c8bf1132224438e833f0e220c4414181af23f515d62ef87130cf515ce4c28a0b0cc228422b7c5df0006106c54e8a088273001c00181388abf26dc0f08984862f0c5c45145538a0a0ef22a8cc5503ee320a29ec035097200ea29bc5db0d3a1852296c89d004a21a228bd12f03fe435228ac5df0d3a19fa289c861006a250444a8933000623e404c80ff00fa3b82287c94100be080c00380030bbe0ef4369894707ea166c2d4893905fa106c4a484cf075a055402d43c9878e0f2484b44ff895e12ac27bc86109e3009c49c44ed927a253443085db0006177c03989270caa01443158ede89d707040df8f151e0a07e478344e783fe41ea271c9df097221f226acbcb03ee07fc88844d3805222a224fd03303f640da0b3c167140511960fc8f2486f306fc1bc444983f23cc41e28f32888707e477b44339e462f34790437986f23c7a214c94112720eb44a34413804a00ac43a440d9e223c240f28f0281070c2404143db8a2a14644f0437983820de21e6c3a31e8e3d241e28f4e87471f541e483cb22990de679781f91e9d0da6499802b13650d964b283ad12d5040e08189b901fe246a199c3b90bb60e9445188a9115a22c445a88af11220e541d681052125040e0808103120d0c6e849909b07963c3a18cc0d901aa238218bc89503c2227218ac8c9119e231447381c5024d0c361868317062630ba181c1c510750bd60df80eb05750bc6003800301ce0d241d142d5800e0b52174c3db04050b6626c84ca85ab149428f84ca859711341d442b7800e132c2cb84cc854b001c27f83bd0b32133a12ac60f043108ce06d80d9111907362ed81bf05ce2dc20c4c5db096212cc308416b929a253c2fc893882d30a5c90a40e1800e000c0d0809f02960d24053c32305f9017e0b585df01c215cc2ed8571014e05a432c805f037e13ac86b90e7014e05a42ef800301c218e42b8805f037e08bc4b0842d084e43a20b5c0e10ae2029c0b480030aea01d402f81bf1f25029e00380e10ad21de4053416981c215d42b482ca814f177c00180e10c7215d42b4805f000e06fc0a980a7139e058e0b590d6824f001c00181bf02d1038600380e10ada13342ef80030aee10642bd805f037e049c3858163054a09240a98c8311ce27ec4b689cf00a605c20b5c1bf17a505a664182a502a5029e0038003037e054c641406d8ce21eba02fc06d0c4a017c00380030bbe06fc0b580a7031215dc2b685730af6058c20c80f9049244d4822822d0399029e0b4816b00da189402f80030bbe06fc053856d02c610641249135045a255a053c05f133a01b431285db037e26b4313862d1356255c14d8247063e029c2b486c282d701b431285db02d205ac0fa8fa7045a14d46dd84eb075107d63128231084e14d20b5c16900da18940038003037e058c07084d10ad215d403a80710532091c18f815309d6137489b81e502d642da0f2c53903c9058e00181bf0af601d4038832d02c505a602f85db0aee05a20e6c96701b623220c4c1cd01a6017c2e285b90bb6000c2ef86c3050e13740c4916283cb0be44e741cd80be176c361806d0006177c26886390ae215a4276903f208a05ac0e6904082d708b4211919d140627ec3df86f51aed058e14c824680db058c03684dd226d058e036913b024f017c2ed837880db017c2ed806d0aea3282091c7930eca04b2053c9a7024626b2048c1bf063e0912036c127014e017c2ed85df02c605ac02f8127014e01b42e285b90bb6070400185df012218e42b886bd050e0bb40f2807500e20a5c90a80b12226005c80841f385d6000c03a8071052e00b490a41e59f7608ac0c5853482c701b414f8127014e017c2ed81c1037e07cc0368127014e017c2ed860b0d79049e036805f0aa6233c0b1812711e207d42fb860b0c1a23bc46c851703c907d60368163024e017c14f85db038206fc0f9c21705da1af20f2c2d5100905ae32881698ae21b0a0b1c05f119e049c478831511d601b42a981c1037e02442b888dd02d2127c1b5837706ea085c2fb816303821a343fb865d04e223320b4c05f024e23c42ed86c30ad20a940b54127800e15b42b984cd0e0e45b2036c05f000e070400185df037e01b42b685730aee133420c80a7119e231447381c505a2232419682a502a6235462a830903f20bd406e88eb0b5e216414c8707048d037619681bf0c8e0a6c12340a781ba15b4053805f000e15cc07c856d0006054c2b985770bbe000c2b684190e0e049c06d90c105f2272a093d03120a214e418189ce81bb15cc02f8007000615b426689a701ba))) (q (q (ReplayFast.packedGroup 6 0x1b4a0c1c6e5000e05cc02f82030d6203e4093832f0afe03dc06985df030611fc0f483ed03ae268c4d7899912061c740d7833b133a19142288479152507a602f85db0752191438641d780be080c372847f024e0cbc35882b70afe0fb40eb859f0b3211e40f4827b8c8a11420f4c6d3038207a40af922483d306fc0e086e50a2e037400380030d360dec0aa85ab00aa0a0c0f48953128624e413d893c8507289c4fd8a1313ce09ee38e833a83af0adc2bf81bf0382145c06e80070006177c24a865b0c8a1a6c1b0841709421b4c1a4859702aa075c0f48a2713f6284c48e89e70e3a06bc19d41e9837e322c64181c505f625720ebc95312921bec49b418380be080c00380f9024e0cbc0e080030d561a9c1b78645100e0bf462581550b2e0b143694127865e017c00380030e26166c2d4871704a60bf4355864502aa201c0c14109809e06fc0e086e50a2e03742ed8127021207a429085270a5e14ac4508899112a0eec90c88a90076075a0f4c05f0d62080c10886c50d8e1c4c2d483bd0d4e19141798131066504260df81c10dca145c02f80070006177c08486e30d62080c10886c50d8e132c389859b0b521c5c1de86ab06ba040c1bb829505420bf404f803502aa15bc28785510819075e0e28466824f013c13d86e3024e1b4c0e086e50d62057c00384cb00be080c36981b3021206fc0e0851701ba176c00185df244a1aac25086250c8a1c2423f834f068e0d441d481310d06179c1ed8599090a11e40aa8c71073e0c5406b81d7124e24bc4a18861128e24f449c82850619075e0e081bf08260d0a093c109037e0704372851701ba017c00385db0006177c29086c90d62080c2bf859f0a0a168c2cb82b7092a0d6c3228709075204c42f381270d56128432d834904da0554638839f062a05d4209834301af035406b89a282eb042427b8512824f19140d980dd000e070400181bf06de09e414a82a10d36201c17e809f1a3a15bc0aa81e900b6049c62a871d050624bc0eb8943127a24e41698174850707040df84130156157c2308eea84f70bcc02781bf03821b9428b80dd1142226444a81c504f60a5415084c3006a225402f81c1037e1b4c18b86e31e36080c90e84d284f7013c45081bf03821b9428b889505a2037402f86ab0cba09ec36988a30dc6080c2cf85a3050622ba13dc8bf0d9209ec2c588b48acb1b8c1014517853e085a261c0dd00be1b8c101857f04f512869128709040109ee37281c1037e0bcc09f815f114222fc44c8331069e0d4435582170e3a0c4444e88910cba225413d81af23c20b448fd44958bbe2a4c3534467888610cc1e583c721e1110e79090ed03f643420dcc1c51dea06e45ab80d9155d06e606d81b886873bfc2218ef4867f3b4c76e8ed703f20f1476a81911db10cee24e855d0b5d0c36028855d093a15f430d8add0fb21c742c587f881e32f7456d8bef01e229ea181c1b315ae2b6456a8adb072a0eb474842a785da077410b41d797c60cfc19d8bec82eb1274288855d0b5e0a9c3db4151803a3cca078c0510af9037e0fb81f91e8502ae03b85171e7901de0fb81f91ed1013e35986af0d6203cc2e685e106de09e41bb829b052a0a8431b863d03ae1a9c1298aa10cba19b4901866f01e21c740278077184e30c45908bdb18a60d0c0d8831305a248ba03bc56501560bf437d8076815715945ae8cb5180e348c39c8a9480ef32b45fa8cd7168a1ce4545404f80ee15940eb82fd009e02ac0a883fb0df62a346578ce1168e037c5fb41518e4a014c0288174815705440558339068631f2055c71d0e22213c05591df169a32c46758a8f01b6130a0a8ca9b16c232e46068d3901bf014418140ab90a61d3c425849502a2037c58c8a7d01562f9a0a8c495167a2a2463a80ab80a601fc05540df838a1eb40a88e2e809f1c740278b27188630cc5ef8c5d03620ce42c786410f59013e2c2804f0d921bec53f8c3d186e2f64612807f067e078406f404f8b0a1c7437d8c4114fe30bc58e8c3f0a161284186804f01b62102078c0770aca07a436484c708ce0bf4078446798162d7c39f8cb681e303c4394846718691ca639687250e520fec5b78d4f06063062392c7251f591cb66598cbd18ee32ec10f872c8e7f2a6462d8d250e730b440e280db009a20ea233ca85165a31a46338c6518c606d425080db07f63ac4233472996c634ec609830381b60b4418147259f8e08b47cc41e983d20bf439280770e52331c6648ccd1872332c63c821f01e21cb61fd8fac8e5301dc3948c0b17c22ff45f680f1043e3e9a394c0770aca1ca466f8c5b191e087c0e290d68e530b24078872903c23e7a394cc2d1672326c0e280db10751c9603b8bf1196e32f46558c77197603c40f083fb1f4118f62bb863d0e191c2e28f85210d2d1c162de85cb0a0d1bb63df87911be11ba61e289388dbf0e4459746d98b32167404f46318da21b3c1a686308d6b12ac25c80988d2b11b420b45418a8231ba349c4b50ca91a3e28181e68acf0ef463685990ad22fac101433781561ddc19b41cb850a159c0e542d7863a0b5a344c5990952080a340c59f06c5190e29386428c970dac1bb826e8c6b10b411786348c931334265853b09f6080a314c42d0f491876148821506da09ba30cc4251aa518361f580368bcf00ec01a84b907d9178e0a6872d02a5175e2998d848b8b) (ReplayFast.packedGroup 6 0x41c49c44c385d600dc10c44a192e2189c4ba449f8976177c2578495011219fa24ac1c10bbe12bc149867e8337066c2ab8d3e890b11c400185df013612ec33f40bb88e2000c13280bb013511fe0e08fd51fa609647ee447988f2240403f885c88f3020403e886888a305d444a44498dca07040df860b0a2d10ce25d84b7007110be0018097095e027a209c55b0aae2372207c83f029510362ed85df095212b43284293852609ba1e7c3c712710f36360811503990e8e0e0800304e209cc1498098855f07040df82ae873f070427583a3073d0416082810311210e8e0fb84e682032404080889c873f07040df84eb20be07ec83440df81be3c740fd90da86f7176c30b84b709890d860e081bf06c207ec0ff8fe086e7095c12e912e86c307040df8feb03ee3fe219fc36103820cfc7f843618382095c12e911486870d0c578434b800602e404b43438f2a3ff219fc25920250cee2ed81bf064e4a9c15d433381da1b0a18ac3bb0a56017c1e7430f8bb61aea186c1c108d611b413943098dc2001212ac1c1037e0952181c62b0c5a28b217dc4af00710bbe2b982ed97aa19943318a2e85c7176c2ef81bf085a05dc19f802910c90b4e16e813e8397280c4b081cb11b90b46391872114550b0e0df81c108ce0b0c0ff81f722350b0e0e081bf1eaa0afe224843285530d6404f42a79dca3bb40fc8ee28543134c275429b9dca3cf42308f3281b70d0c06d849e830f01ec8114105830e13cc081810511450a1638e82838b260cea13ec0390b5509ee2d686aa84d315ac2cb8202843f14ac1f641ef8b3615920ebc4431eaa07e479841d385860b0410041c59ed608bc7f641a5887a17b40d285250751048e3d382f9024506e615c80f8830700f40588bb482e705b4906412781322c0404d4109872231fa07dc00101e317c41b940db83ee07fc81e404f8aba013a06cc5bb0b861cc2027c49d072a10ba002c6e3009e0e3c1c581ef0bb21acc14d81dd00120e3400283ed02e61ac4093803900e606e42d580f71a3a04240c180d903da07144988863126a225c46382c9004e03ea06cc0db0b72036419186e5009e1acc1c586b1024e0e341f68009000a0a6c3868173007216ac07b838f03de01cc68e8109030614440dc86250bb2077436386c906c20d1c0f584a104f21a6c38d81c5126224fc494830310c60c3407841c587160e3423381c508923d520e2c0290056215a0dcc0390d6216ac0028073007217640ee800907160e3407b8d1d0212060c10f8285072a10cc014887a8307002407b80390bb207744cd895f127621dc0dc80251155049e1508c4f01b616e406c83230e1a1b9438984a1068e0d24369859f0cb5036e027800505360e3c1c581ef040615ec03a86b100121acc07c8173071a0fb40c181271276251449f8929043e231c06d80531eed060e002807507220e2c4cd89a5133e2564468839500a63ef2093c04f07160e4435880090d66080c2bd80f9071a0fb41c781ef0536049c4b4895f0506232c06d904e824f0364101857b0ada013c004800507221764359829b03ba0e3c0e2838b03de0e341f686b1024e060c641814d0696029a0c1c26913d1049e1c8838b21d50366027838f071607bc2ec86b3053607741c88009071a001437183ed02e61ac409380d9040615b42bd870702a628d49128c8b03d60a844d4894b12de00e40e2844281b3013c1c7838b03de1ac409391530dc605cc027838d07160fb40c1803905421b94627871309421ac406c838f03de0a6c3598009000a17740e9834f06a21a0c2cc815503ae26344d4894b13fa25bc50a891f145209f418882d1093a1574288830e8307013c0c180d883df15dc13d41278dc605cc06c804f071a0e2c1f685d90d660a6c0ee821f050a049c0f78295054207ac01c8466824f0bbc09341ef8dc6489438382030e121aac02786b301b205cc14d82850bb207741c88009000a17741c784a10e2607bc1b083510d0616640aa8c8304d327f41ca8a1483df074c0b9c29b0d66013c2ec82ed053e0a9c25086ab04d205cc0f7429b8536191c9124285843e0a0c0e289a5072a267a141c969072a258a10fc945072a24fa093c5d903b60e2c1c685e7024d07a600480050f9d075e1c8838b071a0e3c64583c500b5074e02780d9071a0e2c37183ed0306179c01c82ef0542313c250922506d61c5438386d30406167c32d826d03a6075c1c583c50032103a0ebc391071a456a0e9d00f002a42320c1c38b071a0f3206cc04f0dc61acc06c85d903060bb414f84a1244a1aac32387a9054d060e1c6838b07da266c4da8391055224ec0f684d503064894323895f038a438a0c1c93b052a0a844c0803903c23cba06cc04f071a0e2c37183ed0d66266c4e2830905c61ac436386c913c627cc4f283390a1605cc154893b01b2060c14d82950542257c0f589810072071410f85d1219a07ec78e4183809e1acc4cd817312760b4436489e50d8e27cc2c592250d56191c32e895f23c20bcc0e2884f01a648c206cc38d07160fb449d89f30e3a177445580d9057e21dc1508c4f18e24894250826d0e0e1a0c242820282e70b8c359804f0bb20a7c91284a10c8e0b0c153412787160e34219838b071a0e8a084c03b11c6278c45989f9134a2514440802b0b69013e359804f0dca017c00381c1021205cc358820301f2049c0c185a303a6)) (q (ReplayFast.packedGroup 6 0x48621adc61f088210dc134835a808b011434a41ff8fae1d6a0fbc3010e49075e0eb844303ee07fc88d4777885a1dda29dc53f0a751e06220843704051de689882f9216d1dde64f837e83ef07dc22147159e7e3b9c12b8f2e838b07147b687151fc51a2e11587830e661a2a3b9c0b106551dbe01d80c88c7318e429282028edb08b457945eb813a17643d9421d8bd608747e185eb003a3e123b4c09d0d1d087604e868f04391d962668533167d1d862128d2919091d6e3e18de48eaf08c43d847558a4609a23a8c4b504d111ee496892b001506762c8819c888b010c04f417f888a05fa01fc03f0ee501061c78040832701bc03882270325105623d820284471d4404e80010772154c111820319ca10521eac3d509f20eea08bc70f022d02762f8809c8473005484341bd8472006c0de423984723f4c0088ee08473005c00a82388ea30f54643470f85d62caa313c53922c508e60068f06837b00540078ee48167006c84a409d813a02cc5d1900681670274059910900364212059c09d016642dc067915081670274842809d016645348988d07229e17cc86e8cd3047209443138fb3037a1e4c3a291a3197d189e04e800f1e8e02cc8a68d07229e0484058862708b2065211cc09d001e3d1c09082391f66060c0588bc4847307ac0f8809d024202cc8a6870f22ae1d442f98d07229e437411c8cbe8ea3179404e91528c4f00041de8d27024d097612e86271fe509763e3825704ba447a29dc53b04051a7e34f8612868314941a0474386a2069a079c3770c1203ca39fc4b70c1200120c6cc5707b2063434083b8831b06346a040a5836a029231bc4e916a507d625581f484ef09dc31b40ab838602aa06cc0d90d11132614a84c8874f00241d347398b323142241c48307711a262b586888ae314942b8412f8dc2179435d8329025d168636885a10d9d1cc612482971ad91cb65ac81ea8e530e2c00547258da61b3c46b87050b461c7629082028d5f0004135809e8a2315ac2cc84050a8e033c62842838d5e224445488b115ee22fc14188ac89470b3416d89be832f05ac49c894f129a0b6c251819688cf07040df82c30a22119a03ec9f5122201f443c471b91fa259403e88648b8f07042e345d189be04aa2e3c3490b8d07160e2822b045a3dba1b0c1c1037e249c4ae85d106c20afa2c2c00300e624ac4aa89830b0a21a238ac22b04624012389c3c7078a16ca388d0ff21ee116c87946af835e06cc44845c58a3a17122b1c42d0ac50c464aa831112f11a9e01c84330d2702e424a41f5895e12a425681f48cdf070404682728cdb07040df8291042a0db4138466592aa21a402889828b0300e413a84af0b01191e2cf820309fa121a320c4bb0d25189e3139016868707040df83431fdd0dce28f84b90405097e12f8373229518f629086ce8c6f2a7419f89848c5b097c03b8941010223e2315c5db038206fc10c81690dca1842313c2591ffd186e0e08ff504b240022adc9eb0cc6277a0b5c55b02d5182e00b8eec8bcf25fc4c885ff12550d0e7f182591fc10cfe19f834289c72a7427145dd83823fe48118259200511e60e08003013209cc0df80770bba0d842e88ee303f23b920c3c479030d131627e820288f300e42628003012e177423c892b129a198c4a0436386c6114a23cc55b0ba101ee23c891510fa01ec4c245dd88f2097c4c24077838206fc03b45d186c23bb20c3c5db0c2a00e40e081bf030e156c05590fc830f176c30a8003012e23e4430892b02d6061a2d7c2490b5e19422e6c05d0d8116e61018523018a030c14e82748527070414945b5856208022c9c3170b2516be0df832d0579164e09c8af089ff176c4018a9e81bb000c06e864500e5130e30884c283eb00dc2ed81c1037e184425e821909fe156c0fa458f84563ca228dc1c1006e06fc2ed8611043224e444a886102d6009c7a741fb838206fc0fd419b8a36160c0cd428185020a34434458b92ca25c432f897683b306fc12481c11ee23ec402981d91f4903d635b80f48aaf0704119c5571edd035e11980d7119d16160288177025515f60e0835504e1134e0e0839f09a6006c76a457b8bb614743604577800e0b6214fc5db038206fc90a8219053e18422b9c5290bb614bc360456f836a06cc42a429980060a64147809a84cb000c2ef82651b19097e12f825d15e1035e11980d7114109ee13d82ee89e3134c43084f11129154612b892a8633154449e423384660c64458446585be1b420fdced51aca3b4a03bc0ab00ee43540fd90fc80a706fc7ce8fb1045a3f2a026c04d00a625820fac4ab006e176c2ef8655000601cc0e081bf043213fc26984651e523b740fa8f6689ff12ac257803909fe22522b6c9f113d619844bf455f83820d546a6455b8ab628ac2fe89ec8ab717ec2ff89ea88cb07040df8f5f08ca3cd203bc1c1037e3cb403b8f3c89ff12a427f84ec8aaf005c7d140d59192255c06a88988aa32534315892680a7013402988c88943407c80a84251edd01362a8804d0941154642c805111b9144e13b8a9d141514461e381f722491286029887886070c0c250412b838206fc7d18f9b03ee3b7a029c12b00a62192112c12b0449072e0e58878805b07040df829d005a0852287c6e1042d142e0e0829504e113de04d830089e7012c0ae44eb80a218ac0ae44c3838206fc26144e79282) (q (ReplayFast.packedGroup 6 0x8c08f864884d3035c81f903b04b2412a131c5db0c2207040df8037043204a60b584f11e9d047e00185df082e0114235833e804707940d780e70006177c0df8023023e165c14a8417025214841ad82ab061104a601180e703ca047c00181af0bbe0a5420b82631386165c0df89d505da0d6c13482ab0966062412489d312b617e409490e485db079408f805f0b2e13ec2a5429581ce008c0f2811f00be165c2a584bf000e25f417681ae823f039c011897d03ca06bc02f8007052a047c2cc830d0a96053e0a78202823f039c01189cd13920ecc08f43098492256c09490d71aba439a094c129227608c47d34129845a04a208fc35f077e000c0d785df082e10740f28295062a008c07385db037e42e4899811f0f26496c1cb835d229a10fc21e830886bf008c07389c9000606bc2ef8417139a079414a8315000e270c1d690b92266047c3c9925b06ba132c8ad435d883a1344293839b22b6453421a853a86131634124895a852b039c01189cd12fa07940d7805f000e176c00185df13aa1b342cd86790e0219cc2a58417077a27244e984cb0ae2270c30883ad0bf24572011c35f00460e0420c86cd000606bc2ef841706ba16ec2de83bd086e0a541f68309077a039c21c87a887db18241f6843d0d5910e63ad84390dde1eb450e4439943e0eb44f8443783ca000c0d785df082e0d742ce867b0746107e1a786d288330d7c37c89948703008c1af81e500be001c2cc854b09960e044ca86ef13261ac4011835f0d990e060f281af0b32001c02f854b09960c340b1c4d90405008e0f281af00be001c2ed85970a9612fc011877902c61ce4110836505db0c3432441718bb6184430b86750cda19bc01b416383ca017c2cb854b000e176c25f80230ef20d7c0b181af0006177c20b826307721d6c0b88683130a26544bf86ef078a264c20f828912aa0a9429082030f020aac259879705da1d5a152c5db0c22191422b417183ca000c0d785df082e098c0b1805f0b2e152c00385db097e008c3bc835f0c920ee43ad80030bbe105c0e081bf0b9610e421b84b3096a0a940b882490f2e19ec1e283c7046225c443282730b1601e42d9435f82c607940d7805f000e176c00185df0b36152c1af84bf00461de41c0841704c60ee43ad864909f61b141528189078a107a1c0c05f0b36152c25f87390cf208841b2c983130e0e544bf435f83ca017c2cd854b035e001c2ed80030bbe132c2b3875b06ba105c33c838106ca0e944bf835f0ef20f1417c90bf083204f420dc203095a1fd220cc989020241621b2c0030bbe12ac31c435f83ca166c02f854b000e132c2b3862f0eb50d760f2805f0a96001c26585670eb6058c0d781bf080a15c42bb878105560a943cb8171049208c41b242a5837e1e04155879702e209243ff41e5835e039c0f282a5139e0d7c1ae42a581ce06bc2ef800308360a9420c86790dee276220cc2a5035e079489b85df0006106c07381c112fa443c12c825722de11f4806438186b22be423e87ae86bb06bc0f290bc854b06bc0f291370bbe000c20c841b00be07040b186fb0dea0be4856838109ea0d7433c82a508fa3f7c12b89930512255227aca39051225da1c0c22b045a05c44158796854b0a940d785df0006106c174c6e307fd0a960d780030bbe316402f82e908860a92174c1af03ca0ba21afc2f9226d0ba60e0801f221d0a960d7915b03cb001c00185df06bd06be07381af07020a9417484f50a1a42e40f291328a1b001c58742e980be16642a642a58702017c8ac82e9054a15343d04381838219dc0d7805f000e13d41c0859f0a9a007c3d244f581ce13d20d7c0e7035e13d60ad82e90f5642f2174c15b01ce42ec27a8627139d06be0738007035e1e74266850d0f421e9417489c9139e14e41fd90b9138e0a942b883b885d3001c26784cd0a3a017c3ad86fd054a0ba41dc47a581ce070485681e515e11bf600384cf099a147402f81c1037e1d6c20f82a5077207e410183dd04321bf44a447a1800e2c3c8ac450d835e039c0e0850d0c5e079433bc01f221918be0e086768a1b070400f90ac89eb42ec17c9134835f1e84073805f0a6615342cd859d0b2e16f42dd82a5056e06bc85d913522b20be44e489cd075a270c31783ec835f039c0d78a1f0df2273220fd13905f242fa0d7c4d10afe16f43d287a101ce001c00186cd0c5e1ac410f87a90f5a1c7c3798d03138606bc1d6850d09ea1fc420f91aa8f5b039c4eb89ef075a1d6a3d4c9c914221bbc50747a58f42039c02f85df0ef242dc8a79131139207940ad854d0b36165c2de85bb054a27348a6845b075a455c4e1867b07da1824366458980be176c90c83a90a3e16220b1c1bf02c51e8e29c90bc8f431e843d187a501ce1ea43d5c1e5226d1ea685e87a5800e47a23d1c0e7000e42ec89a82f9139e47a431347a180be001c0ad854d0b2e2eea3cec0e7037e429c86b81e521c11dee2ef868304ed13be277877a86bf13341af84ce8f3307045974797a2760be48604795806245b23c5c32f18951e2679b8f6303f23c9a324c6490a7e13323c3c34d0e31105623684148f0b12ec04d47838c42105c20c846b0a751cee123873b04911d6e89982f921711c960ac81228d2b13842634505811600da225c5f109c2359c2258589243113160df81c10431112e26d844a888714142624441813a) (ReplayFast.packedGroup 6 0x167c0e081bf09fa1b3c24786710c22086436a82ae80ab00ac2ed859f0046017c00381c1000606fc3a6815f0d920eb416f81550296085c30884ad08860c14247869704a61aea015c023000e070400181bf011a0944015815f0d961b241d68419021e0b7c10a813f00420154282824f06d6027c922814b0a12147427d80d91822034c141854f146e248c4f68a17050a2802087c1c100561b240af8419011a09442cf802300be001c00181bf009e080c28e857b05ba04fc1b5819f0576025c414876e809f176c30b803b095a12bc094402b8b3e017c0158581005600840a3808d04a201e42cf802300be001c0e08003037e047c1ae8449194e145c10186cf0bee1424291851d09f619c40368505049e191c31886a906d60fe4922814b0c4a036460880d3021e22a445188bb11620b3c36e8835115a1f7c027410f804604842a78923021e26fa08fc02b028e167c02f85db023e080c29085230c220aba08fc02b0042051c04682510bb6008c02f81c10bbe06fc24985cb08e212a423784af0e0a10bc01b819f02361ebc06983df042e0f5c1bb8297026e122c32a804d0e1a072c1818faf1f4609647e5402b811a176c1c4859f00be089401585210d8a080c1568471095a12bc08f85db038218542788f4f02ca05e40a88f0682f3176c30a8f4f04a207847a4893917ca0f147ac4165936624cc2fe89bc8057051c04682510bb61b3c14f8617005603fc0b58f4e81ff0d7433886ab06de01b2015c5db028e0a7c30b8225011a09441c4805f09e20594257808b088605e4015893911f203fc1e4831a805700ac1cf80ff121905e62ed8617038222a445d8317112a17fc88d83c7224905961b488a2828f0234128836d0dca01840a3859f0046017c00386cf0f5e121423e82030a4613ec28285472489051e372836d0bb61b3c0a3806d0c2213120a3c6e50bb6185c112806106da0234128859f0046017c00386cf0f5e01b4242847d02d6080c27d8547248a022c07ec4f11ec502362ed808d12fe07d407e8225113a05940a384c502f20db4372861100da1b3a0a3c97f0b3e017c00385db0382000c23d81470056148410184ad131e18542fe8f3882f307040df921b053a21a40138f2e82cb07040df815f0d92202c0a3c97f000e176c0e0800308f6185c2f3802b1e7103f6046897f00f2008c09081c1004203f4282803b113a240428c810f12f6090c1a382df0589043e19e80ff036e043a07ec021011a01e42cf80230242017c2918147040625f412184ad095212bc4bd898f130621a401c8723051a0ff40da81790e961d3c06991df01fa05944bc80eb119907d600f81f4811b07d400f808d03820f6c112817109e23cba0b8c1c1037e131414881710dca0852112c76b060d07d611283db07da089404a82db08fa177c37f808d038207d41838f330cda13c216dc59f00be07042a3910b09f20ab204ac0950046001c16d9244844b0fb402f897f044a07d44bd8307113a0ecc0e090751e6603fc0138901011621a2183c59f00be148c2d5811d04060db42388cec844b0fb402f81c1044a148c156910a844b0fb42cf85db03821414127842f013e1a04885851d00be176c0e085df0dfe13e41b183652231051e03c859f0046048402f85230406027c25684a9095e067c0a38135131e00e443482fd1316233420982eb046e0c1c11243db8b3e017c0e081bf011a00dc01c852305d60a4420d821680c30db403042db812a0bc20fac05f0ed61b240fa844305b60eb61a382fd06ea04fa0fac5db08da12b423784af03ea184431584f108090b6e12181c102be1b2420c86cb0b3e017c10185090a3a13ec1ed82db075a0d3c0b884f10992101216dc023000625fc4c8889d012e21a416d819f094a009c09f866905be179a1edc0790046048402f80070006023404580c912fe26544808987248a052c02580691852151c4c183650eea0fe424e855d0fb210c2121c1c102be1b2420c86cb00f2008c0908007037e141401d8037248a208c16f8217095e0c144c8889d132a24042fb83db05b630a412186dc8833167c02f85db038206fc291876b05c2080c05c84ad180a00e21f6c3ed080f006c843440582d63d721f6c05f076711bc22143ad90461b3a1c0c4b90a6d0d7e4a689530cbe2502187c329061d0d7600184ad0f090aa600187190e020aa21adc10504050c5630a8076861b0b74203409f80be000c04f842f0b3e080a022c0030bbe011423684b50135041637186d08207040c08288b4861319e40d786d285db0b7436042d982d60aae3058f38852b080c29182698a5e1b320f2c0070f3506be0e081ae820304044c441af82be2dd20d3c1c1037e036c77f8efd0dd23bea08fc6e10989008e02f80070006177c0d781e50046094408f81a7067e09a420b867f0d0612cc2cd820305b2152a134c023034e0cfc08f81e5035e017c00380030b321ce42a582d90f05069e08f81e500be008c12881a70a9606bc1348577082909a608f800703ca017c0118251034e152c26581af0bbe000c20b809b096a058a0d3c0030db1047e011825103ca06bc02f80070382000c2ef81bf0b2e152c25f811f080a0a5404f809b08ea12d43a886830eaa069c1b5836d0a92171415d8268852b06bc0f2811f080a008c02f85970a9612fc12880070bbe0cfc33f84b30c91047e0d781e500be165c2a584bf000e))))) (q (q (q (ReplayFast.packedGroup 6 0x87c327844d00da00bc0a78273054608040d1871700f60bbc810406d8056008c003800301ee00d441680e10ee20dbc17e87ce8067017c29582030dca00ac01180070382000c0df82550c1e085c2a98033043e0dbc09880f7089a0bf441687ce800b017c082870d0d6206fc35986e50046176c0e085df243201b42978203012a1b840028129042e0a5c32a80d708a504a602f852f040602542ed92190bbe06fc09484530caa0af413e41298046035e20482f2812b00ac01180030bbe1d1a036c6b3000e1ac407b810501ae05f42ed921900560ee402f870d0dca008c0e086e30dc2080c15784c5000a15d4087814f04e604a4144823b012a068c38b862d08f20d7c036414f8056008c00181a1013104a60158575098a0ee401181c104e60a8c10081a30e2e11e403d835f00da24aa087c5db0bbe01a4033865481af06fc35980070d6203dc2ed921900560ee4372802300be070406b86e30dc2080c15784c5000a036c2bf80e1034e250444a88c5128624bc49c894d09e2125c28c856106261c8c061804b10810416011805f000e000c19783230296054c080c59d0ac903fe76f8f57084a3d82074c5df0cfa0f2c1e3918308ce2f9206fc5df0cfa176c30a89390ada01da06cc0e9015d025e07c8fba80db070412e807700da3bc41e58938812b176c90c8007000625fc23d83650585023e16f829e80db01dc7b4917b079e460a02ac36f06ee0bf2016c31d05f900ae02f802d005608841d680550af21b341a9813f0bb612ac101852505d9013e0df80df15e100b602f802b04421b4c36885a50af100ae016802b0da6013c03682eb005a00ac0e081bf02be1b3410b84490fe901b6016804f0056017c134806d075a0b8402a808e80db03fc016c04f0056008c00380030b4a00b4036836b06da0d641a6814b05ea15cc015804f0b4a00b4036836d00be023e10182fb023901b638c806d0da2022e170813e80db017c29785ab0d4e080a016c04f0056017c0e082eb005a0844297806d058a1b42036c3530da100b6016804f05d619e401180070bb6070400181bf0b9612b408e811b00da0dbc1ac82170696052c30880ed01b101b602782eb0b96046c01686790b4a00ac01180070382000c16286d10e3212140d580d901da052a016c04f05d600b433c85a50056008c02f85db0bbe0eb41a68787046e1b4403682fd0a5e0bcc1908323040605cc32984a9090a013407c8556809f00ac0e081bf009e023c04584af053a085c04b8101069a0252080c097075a03fe01586d2812f0704047804f037e022c14e8217095e00ac02f80550406175402f808b095e015410181c1011e013c0df829d042e00ac04a8353020902560e082c502021b42045c08f0116013c01583bb0046001c0e08003006e13140b89215053e0dbc1bb815f05fa015436981010e32121423581ab09120552047c02b0dca1194027408b809e176c045808f012a12b425784c2812b00ac00384cb03ca017c0b1408f8116001c01584cf004615140f2804f0776176c14f82af006e184425784870ce21b32045c08b009e00ac02f85db0382000c2ef86e50892043c25484af006e48540b483770caa01cc38680f91e76006c78b408b809e008426286e1009e008426280070056132c0f2805f0bb618442568162809f022c04b808f0056025402786e5021e04fc1a7842e809f00ac003808b0996025c1d6805500be013a04ac02b000e022c2658097075a01540e0808f0046017c0cf82c50dca013e02781628117025c1d681c1011e00ac01180070bb604a49228095033e022c16286e50c2e1b3407f8262825300ac0478097075a015402f8547082a11f417440978056017c04b84af0da60414108410f80be001c0f2814e8203017c36986e70421025e047802b0046017c0018101012e067c0d086d10da61ebc2428564820300ac33c86d2811f00ac184803b011e13c401585db020212b408781290c2e05440818f0a82a3017c2d385ac8253043c01d808f005605bc278803b03820a847848f070aa23b82087c101095a00ac1dd805f075a0154101848f0ce22ec2080c03b011e13c401583bb0bb6070430a809f021e1b940a8812909520e940b2816f027e0d4438a810082df1b4c180810282cb13c401d82a11e1e1ba478641518b4a01540a3c3ad0da504a601d808f013e00ac1dd805f0bbe080c247867d0d8e0412047c02b00be070425780c706de0ddc0af82fd06b601560118007000616642d381548057008c02f80070bb6167c0158055011e080c29085230a3a00ec09485b9018e20a42e64129838200ac02a805f0b3e023c10185230076176c290861709e2027c35c810f0e2a179a08fc1c10e29043e0e082aa813f13c401d85db0c2e070416c408f80aa00ac0e084af007206f202ac02b0bb6167c011805f000e070400185df037e015429182eb040612b4254809f01b2184410b836f06ee0a5c0d582fd0caa052c129808f0d7d0366175811d004212a4256811b004606fc06c808f02de05b41e885db0bbe195464b40f98bbe176c32a830316cd036625484ad0926034c175802d000e07040f980f90d6647d420681cb009a0c0c119409f80be167c29182030046001c00180630bc612fc28384690a8d01562cf805f00aa080c25684af006e1314046c5db0fe5009e4bf889d004e21a202ac51d0a42172c02a802b0bb6) (ReplayFast.packedGroup 6 0x1401580350112154c10f808f00ea0d341a4877a80eb176c00182fd005a0ddc190831f0d861dc41ce8074811f00bc372805f0a56080c044805d012a01a4002802b0046176c0e085df088a02c405b834908c60bc404882710d86166c5498cc10cb10226370802e80d3001c011800300d2055401786e500be022402e820281131b8c0174069805e017c080805f005e021c3728069027e00cc02f8565005d01a6011805f005e021c01580e100be00bc0f7805f005e021c01583bd083e01a2043c5970e3901a61b78003000e008c0a5802b0bbe021c03d80c500d2105c3bd40878056177c341836f005e008c02f877b2026150c13d406d805606fc7f783431fd23f9c22d898480bb019c015855300ba008a033c023000e150202ec1a3034204fc0fb40338b361b4a017c0050bb60704017803306a203441624033800a017c2ed86bb0b42190c101402f800a008c00385db000600bc0a6815500c200ca017c0050bb600bc0028023000e176c00181bf0da20eb4207403386761af2017c3050d750016011805f000e001401780d70206080c019805d00ce03d49104067800a00bc02f80d70206080c0018007014e008c019814b00ba054c38c865d0a1200ac0e085df037e019c35b864301c614940d5815f027e01e41ba82c705be1c340c7803b022201b42a380db009e105c0bf82890c8a032426980d502d613c42c74067800a00bc02f80d70206080c0018007014e008c019814b00ba054c38c802b0bb607042ef81ab04ca019c1ba830d0e1a1b4438581110d82147c2a380f7082e05fc13a8645019205ac2788f3900363c52033c5db04020ca4360405d8382148c04386d08067017c01780d70206080c00285db00ba14a401986c101d60fa202ec00500be00bc06b810304060cbc08882530e32197428480a70056017432180e30a4a13a434b8d1d1912019c10082af0d36023c087816b01f9019e00380230006017c2a38155058e0b7c0d5803b00f201b4033839e80db00ac4a0894f1272251c36d81070fca20ca033c03b038206fc06d804f06f213c4085808900ce04e202ec00500be00bc06b810304060cbc088825300da1c64053802b0046001c2ed80030d8203b4365851f0e160174100810505ca061413a8c890a8e05540d5809f0112019c034859301ba030c1cf40dd928624e41ca893c818707040df80db02161e2204fc0dd04c5017601780d702061c64002802b0046001c1be805d04ca1a6c1578829098a030c04f40ed83821b4416e82c480db035c017810300be080c38c80a7000a00ac0118007000601b40948153065e094c07686b70262080413281aa8263142438c802b00be07040df82c705ca0b9c16e818f0da2162428f827503ae25044a78895128624e44a484970e421b6c0d985550b0610aa076c05f000e00bc0538023000604a40a98253000a035c08182030e3201b401585db038206fc36086370a4a0a1c68e81ab01da190c5f585290d2e093c04781d708524532094c131005e035c081805f0252151a098c005005e035c081805f0222080a094c005005e035c081805f0406176c0e0812906ea0ca416286430d8104a601780d702061c64001828b0056177c20b800500be080c036870d034a19140d5802b005e035c08187190bbe19fc02f870d000a080c03685db04ca022410081290d82190c1a0852910461a5c01b84f102d63d52094c5db038206fc17282e70c2600d41f881d70a35041600385db056218da036c0a70056008c02f80070bb6000c036814b065e094c0888547191204140be82650b6a18da088c00705aa13ec09e84d90a61041619782530cba142401580070bb6070400185df037e105c644828b043619140be867f0c6e09bc14980eb04f20a4434f803507e2075c0cb8894820716a42cd806c81af001406b86ce81ef06fc18782e50575035e06b802f000a04fc18686cd01db168c07140d7805e001402f85db01ae080c36680e30d820b4c31e86cc81af00bc036800501ad01b60118007000605340aa832f05f900be002802300be001c001806d005e080c0768023000e000c2cd834d02a903b62d0834702aa035e2cb86cc805f01b402f836b0e1a00ac0118007000616ec01784d901da32242a380d702a903b60368023005e017c1b584e9000e000c3af814b01af0d1c321402f8a1201b4017805f06d61c341b7836d000a00ac01180070bb607040df86c1057620a406b853101da031401b821509fe13c407b83570d9601ec153845081ef06fc0e0836d06de00dc10a802b0d9e0d3c32d86ab030d03b60178023000e0dac1b681bf000a176c36082bb1052034c036836f066200ac090800300f2026422280c9069e0d5c1368021055e17dc1528283094604443ac92c91a5a20d436e8a0d033a248a06bc02b00460b5428f80d701c311141a783570da5035e015836f018a1b341ab835300f6040c7ed406d86b20d4400286ce805f017c011802f06b2068c14a402f80be0db4002802f0066080c06b8dad01ae008c003800301da052c0a6834700d9035e1b78023000e176c00186c1039a03ac0a5814d05ae01b62cb86d08067176c29483cc805f008c02f80070bb6000c01782030a4614a436081cd01d609a41a6814a805f0db42dd811c800b1acc358810500be1c3400280330a56080c15b873f0dca00ac01181c10aa61b842ba83f50262)) (q (ReplayFast.packedGroup 6 0x19fc32e8493129a2184146802f0b6602b43a480650fc220943488625007612c40b584e70d8a251a01dc05309d900be430894d000a176c2ef81bf09e212c449e84eb00c6014c31284f30b81009e00285bd0056008c02f85db0382000c2ef80450066009c01d861507ca12e4258841700d209cc01787010132067c2be812506ee48cc32a870d01f2059c07f806309be3f2c095835e80d3000c0158005008a176c013803b0c2a12e41bd8033004a24ac04d852d01020bbc02a86c50d8e01ec0b78ee08077009c02280330bee0014336803b0972021a01dc025131e00142de802b00460484001806910d2026c0d58719120201ec17784211329009e022803300760094002802b0046070400181bf096e12ec25986a30d4a01444c2809b004e0a6c029923312aa005c0e24053800606fc39d4045804a001401585db0382000c2ef81bf0432011425b84bb09660ee41d2841700a22614434892b12fe026c01482bf007d014600284bb0056008c0e0800304e6142c0cf8098808b06fc0e08219004a00142e585bd0056008c0038003008a014403b847b10c225044a68273005e1c0404c819f126e254c2be812506720df40af8927023a24cc1858895059a0292028c1bf0382086401280050b7a00ac003800300a211ec380835e80a301140df81c1043200142e5802b08f2013c02a857d06fa047402884b109e20de2028c02b03820154139857d053200142de87010b160ddc017802300be176c00185df037e105c919865500a61c346a080f902ce04ac028822b0e2221f202ac02b000613dc1774053800600ac2ef8417004a00142de802300be176c91986550b0a15f4017870106ee162c3868052808b06fc0e08219004a00142de802b0046001c2ed80030bbe12e425a8417074a015415480b500da190402282ef06be162c2af802f0296094c029c0f90ba2059a022c5db000a177c0df81c10432009425c8003005612d420b8055016a01b432083a500fd009600285bd0056176c0e080030bbe06fc1288025090a0d74154809b016a011417784b9096a02e403683a50c82022403a821900a501d6012800500060944015809b06ba01d2044c025000a000c128802b013602e425c835d090a16f415482ef0bb607c418a402584a2001401580250a2a0cfa043c0050bb612ec14e86110dca485201dc005005635f2019c0050b9604742d582eb06f50096128802b0bbe0094016867f067d00b600281c1037e12dc25d8433006e0bac28b402584a2001401581c1037e086408f802d007600cc25c802500f611e423f894d1282198c6864025800a00cc25884b904a2047c01d802d037e070410c85cb0b7a00ac01185db0bbe06ac180836d05de047403b806b10c248cc32a8927004a0712019c251023e00ec01681bf0382086400285cb0b7a00ac01984b509e204742d5836d0356061a019c02b0772094408f803b005a06fc0e082190bb6000c2ef8417074a00cc12e830101d2037a01dc02d037e070410c80050b9616f425b84bb09e204742d5836d05c233b2016c1bf0382086400285cb0056176c2ef867f0d321a8434184b7097612cc18084f1074a01ec08e803b005a0dd4122408183823bc400b8f3c80ff01dc029c93d124e0c6426f805280eb001425c808c80db001425a85db0bbe06fc2d740258056070403f88af1282009479e82571e8901ae0e082730056001c00181bf00d600dc10c807709e221844a0847b00fe3bc2035c1c104e6001c00181bf00d6086403b833f08f501ae001802b0bbe00142588417077e124c0e081bf004214f41b882970e62085c3128375048a144c271804b051a03643484069800a07040df836d06de4854306821680cf1b840c4406391322194012892680bb00ac01180070382000c2ef867b0cfe192c1ab82fd021a05540a59233182100ce2ed86150056070402a825d0066282c4ef89410bfa097c2ee403380aa176c30a802b077200fc02e893911f20f14040803280bb0704139802b07720174486855b01023fec0fc806c80bb0f142fe80330102248202ac1c104e6176c30a802b077226144c7897f125617f401fc0a3007e461422e9182807f118422f917e805b00ac1dc81bf005900ce30d901a805b07141b04005807e0154016800505e61b42002c05f00c600b408a820300aa00fc01180070006001402e80330299017602f8063005a0454101811300b9001601680050bb6019a02ac03f005a001401180070bb6000c1708055075a04fc366835105e6052c033c0eb0665015602a802c80c700fc01685ab0d9a1b4402ac353011500fe003802300be00b429182030b46000c2cb815500c2053419082f5000a176c03186c28077008c003811d0232018401f402f80aa00ac1a4857d074500b60348055037e070401786e50a1e00bc02f856500d200bc372802b0046017c02e802d088a023c1a482f1074619cc0438146805b00bc372805d00ce01d401d8069005600b42e383f309e201ec775402d805e1b9402e8067012a16ec03a803b00d20014015802300be176c00185df0c2a15d404482fd005a0ddc190831f0d86031c910806f0ca61b5c035408980ea00ec034802b06de0d1c063847908a101d601780750dc20222047c02b0046000c2ef81a1013211141a482f10746166c302408980be14ac101802b0aa60fd203ac05f005e14ac101809500d2) (ReplayFast.packedGroup 6 0xb602f8625000600843868027000a001c25884b5006e00e417584b3004a00ac0e085df037e0804123803b0f7900860138005000e12c425a803700720bac0e081bf06d60ddc32582170bee00ca001c027000a001c25884b5006e00e4175802b0382000c0df809b0522019c10b4007804e00142de802b0046017c00381c10006177c0df8417005a00bc01f84bd00420fac312804d04ca014c03980f90e1a0ca4129832306ea054c10b85470a7a04cc503404d807e0084312802b005a177c017867f0cf60d5c02f81c10006192c086870d00e603e201fc02b005a177c017867f0cf60d5c013869300090086015802d0bbe00bc33f867b06ae197400184170052009c0028023000e176c0e081bf097a0efc1f583e707ba00fc113828f021a014c03c80990b8208ec02e80710dca04dc02686d10e0a1334268802110fa221c444888307f6453c8b285d30bf6071a010c0230056000c0e0802d0bbe00bc33f867b06ae00fc0868099037e176c14780530b8201c409b865d005201e402e80270042001424980a902ba1d245058a210fc206a2026c027000a0b84411853c807f0014013802d005612f41ee80030bbe00a42ed80730caa3e1400e8fc2805f00b40148027000a00ac02f85db0382000c2ef802f04e602e404c83550afa04941bb80730caa1c3404b402f809a00b401480270042009400285cb092600ac0118003131e00fc434809b050202bc0328825005e013c038816d00a201ac348811b0c4a0df40294051804a263c14088690056261401480050b7a124c011812105de01543c3890100f625f42c88336809f00fc0178029004a21a40028493004e0084016898f050202bc03288250b7a00ac2ed85df037e0924312865109360cb4177824506de1c62017c005004e00b401584bd07ce000c04d80251306177c20b80290bb601cc32a802e807f00ac0128985005a263c02680030bbe105c0148027000a176c25c80bf017201b432083b903b2155c343803e809b00b4001802b0bbe105c0148027004a00142ed81c107d61cd425e80bf017201b4320855704e625540bb8982805b000c01585df082e00a40138025000a176c0df84b7097610cc016869d0d4601441d2873106ba260c039802f92aa05dc2ab4029804a00140df804b005e013401484bb0d3a1a8c02882490cc901360138005005e0fac25987f4808b009443481b50502009c01080050b7a124c01585b323ba01ec1648d1b12f500ce01580050966177c33f84b5004a21a44c78027004216f40d5871900f60bbc2d9402f804e00142de802b0382000c2ef81bf005a00a425884b5006e00e4175821706de0a4404d867f03561c6403d82ef202500a6014804b004e0094002802b0bb607042ef81bf1306170401980c1017200ba01dc45504e500ce02581bf049200ac0118003009a094c5018033013204d409b8480806714d40128983000a16f401581bf0e6e01f40e240298096009c002802b0bb6000c2ef81bf083a105c014806d049212f42e083dd013619fc13b4029883a00a4001802b0bbe105c0258027000a008c2ed8655006612f402683e704a6137c4ba803b013204d409b8234807700944aa80030056177c20e8417000a16f425087370e3500ce2ef85db083a195401480030056105c0138025000a070425c80c101720e9426f8955005f09cc22a826e8053012c01380050b7a008c02f8007000606fc312824901f21c34129832306d601342c3814a804f001401585db0382000c2ef8027005e12dc25d84b30d321a8420b83a500a601cc01980290076109c21680b318e500ee0148033000a00bc25d84b3004e1a8434c8053037e070434e8219127a2584117804e8053001401784bb000612cc01386a10d32014c03981bf03821a7410c84b70bb6177c01d8879127a0d9c01481fa807700cc002802f0976000c25980270d421a640298073037e070434e8219096e176c1d2802b0bbe105c1dc817712ba249c17182c28067001401784bb000612cc01386a10d32014c039802b0bbe105c0df81c10d3a086425b85db074a0ee4022402f804e197400284930056008c2ed81c10006177c0df867f005e131430e82910bee00cc03c921506ea1b9417281890c2212e435a856f0076012c91980710e6204dc312805d00c21a340ae881f10aa0584444406185a20014249802b1172282c515819b144101764ff815d10f100ee00285db0bbe062402f81bf0b821c3424c402f8056177c013867b0cfe0d5c00285db000606fc017849f097212d424a83810772105c1d280b500da170401d80f9008b011449c893d124e03fc26f858d078e3efa01dc023000e000c12980a7029500be01780330b5600142e5811d00c20b9c170811901a600ec022c1c1037e13541bc403b85a225344308933126e24bc0da828d0ab247e4041402f8056177c013867b0cfe0d5c00285bd038200bc39b81af021a011401d889502ea12c42764045800e008c01585df0cfe00142de8737000619ec1ab81c10c960bf40aa810d00be176c0df84f100c612c420b805d246619542a381c50e1a0f4c03e80f909be155a01dc1c10056177c013867b0cfe0d5c017810d0c960014011805f0bb600ec25892330caa1c3407c8eef002e3cea017c02f008a1d740e081bf09a90116017875d06f100ee2ed861506f100be0028027017601e401585df0cf6))) (q (q (ReplayFast.packedGroup 6 0x39c0168053226e056c01fc2f90c4e2742016c03f005a45148be8fc10eb6016c102402d805a44da01fd13705f200b48be8fc122ea016c1158a871476460420e84ee805b3ee417c8c1d0f2646b48b781ad22c500a611582f915e5002e021803f0122010c0148097005a002c0a2913722b6458c8a890e3008202c40b6808702e610741138083022a044c027840909a20e6c417925b08b22fa46f3823b22d901068a88fb9014601b421283c50fae45ac6f8820f1a1645ba016c0970122010c014915b22c63d348a890e3078e099c051804102da00b2051d1511f7201b43e1884c812f010c1c7800a809f0c943f68201056a1d4c0f4402d809e05b460787530059013e01681e90a8e170c2b4804f012d00b617e831d0059024682391370122039c0378055000200140ad811722c63d343d1908b05f203ba04fcf4d001e422a048c06f008600fa047c0b11749021600e908880630e3c018407b84561c92037cc0922b501b67dc868b226d00861078021183501a660a90e300cb000c86f40618a722cfc3b391c880bb140410140398a8a033c8f4402981960192000c02900720004300803900020e340058003217a010c03d403980da0004001838d217a443c8a8805d0412052404e85ef04a201848b68fb9007201a489b405d8006438c02e806f201901760008003071a42f402e8fb900c20054342406f813e44da02ec00321c605ec89b40518086002a01cc3b90292081c1c24001800200a60019162800301b4012800109060efc090800322a200a4313808e8053000c2f48fb88003000c8b780510052009409091370072443c02e8795000202147dc4001800202c41208345091601bc227832701ca060202ec00322de44dc012802900a200e488783ab00ba02160428b3f0fae1ccc31d40858006189a01cc003075608240a48207013a17ac2f78251010a01748b6803900d30efc3bb4051800644dc001916f004a014412684590122443c12c819480a3000c8b790e3005200948b5809f221e07e40fe80690ec245b411380511f71027e1f085cf00060514114826722da027c0dd82b50ee502461f1820f0efa0ed2014c00322a10096001900d002a422a001c0250a061c9c24883bb18920ffc29580030c0600a458d80910047111c8864003804a140c2488603004a140c1dd84911892000c1ff852b00522c6a001c025009a312422c850309220f8415684dd098e14cc20187d70e66000c00d905920fe18ec8484003871a00943b4803b009a140c39384910c46173c1f08c4907761a3c06682ad07fe000c10984dd098e14cc048800100460efc7cf808f2211000e37284dd0e0e131c36187390576318400186568123009462483e1055a0e343b4803b0d1e033402685030e4e0eec2488267028a0824048809f06ea188c38484dd098e1b0c39c8c610cad027e0e9820d03d9026e29c82f9150d008e032809d004a0f640328d4309b6135c26080228133187c37f408f884a46c459f404f8e1e0472012c029004900c630f804e804b0094018807f80fe3fc2018c025002e023a012c0250d1e027404d900700620264808409b813a00548428031211e026630f8190804b0094844802519f9009e0ed8c9503b900961fc85030d1e31243b483bb019e11641df80050052026461087cd200e1eec0128399004e404204cc02907f21a3c06780050ed2140c1dd83bf1892116461087cd002a1eec84280250732423c013c4d100c612340134097819620a2001c4b7000502561c88798812710ec2e440918b621cb2047c01520e102362378d408117014c7da4089803e101a043c04302da33ca02ed15b00ba3ee2041c0b1177e093a03ec01f00f901161c8804481031094381407f80363f5a03ec01b210101ee00b900c800b001482c801d217100160028029217901de82d800f1e3101d62f883d280e700747814005800a42f2028c3e10b9e0ad42454005800a42da01ac6ed14950016028803500e642ec85c868f004a140c624809d019a43041dd8c6d08b2018c1df8619049614ac17983f720b23e2c00a86e5000a3f7c13385cf0162080415a832a80430fac010405180e60e4485c802500a24302039c01d20b100d601a90ac80a3014430140718be200ea036c5f1031901ae11887c9039100d601a90bd0c021a3a034c1f90efd019e12881828007000c079406580061ca2031c0030211018600192f080bf000c09d405d80061d0202ac0030e5d014e001919e80a3000c57a404f80064962026c0031bc1011600182fe8083000c3dc403f80064842005c003001500ee00185e0806f000c36f40358036007c82d40258a060092019c01d20ad00be116809303fd00b61ba85be805717cc10440298a061a546b383d50d120ef2013cbd7098d009601881e680470ab41db402183d637243ae400780060102002c0bd041600d2001c003005a009c0028007096212d401c84b3005200942de802b0bbe00841b782910356263c33f886900a201ec0ae4021800a16f400385cb00460ad40108027096212d401b803905d612cc012802b0bb607042ef81bf042e080412285f703120cc41c1865304e61acc4c7805112f20c440224023804200b40138005000e12c425a80370b9600e4175811b0052008c0df855702e60a5c123402d804e001400384b1096a00e4259802500be189400180210e1a00b414882970f79) (ReplayFast.packedGroup 6 0xbe400e908f00be3134017879324b61934314908d05ee3c2a00acb510023005403d8015000600941c8801100960152008c0150006004489990df000a4534011803122b1004600a805d000617bc008401580e200bc0438bc6802700647fe400d805a004c00d800d0be6010a006c00d0006013400a401b8002000c88585f30006082401440138036004c001802721be009c00180af0066009c012804f00060e4402a4033800a009c001914c804f00bc0384023800601ec0278fb4802701e40098003005e44ca009c001220217cc00182091e7e004c899401b8046006c001802f22b1006e2f9908900360824001801d0c7d0036013808500ca009c0068001006e00cc5e8801300e500de013800d00ca019c013801d00ca009c01b8001000a41cc83e842300b641ec03584d10131016e002800120e641f42118a4b0f7e1e44303402780f601f40068065000a000c1c8809517a2014c013807700b6018404b909c80c30be40078efd1ea6018476c407d801a01940008003014e42645e8863e801b01942f9800300fa0824006407d80060052032c0650049005600a8a8280f7000c05740658006018c04a8d0b005e07c43ad8065005e000c899876d22bd01e603c800300f901c600e805e80d7179403540518026014c76a400980120142037c0090121013e004804e80d7002403740558012022a029c00900a500ee004873c80730024052401780121332003c009000d005600b801480370004053400980aa006c02a807100120074001910b21be000c02a809d002308240204009807202740048071038600ec012802f019a033c001805500d644cc3ad801122b2187c8af822d0eda003c68081f11e920b040f5808f174a09447da80a10ac5004600180cf217214e40668055226601ec0088040807301c402a8003007101e60018b9880eb443c00090e280e301c401e910e80e3002c02a809d041211ca035c06b00060154002801d229901ae0e1800b00d644640e1800b00aa0274007801d1e6e0634891406b80360152033cbd1178d017e01e9070801b0034033405580aa01768458003210d015604e801f20e200bc021c209178d003603c801900860032002c00309c203ec02f8d67000a00042fa851f00ba0152002c00500c7000c03180548073007488540058072017c03a800303be00bc012807122b2437c899850109f6112c7da806b009a001202fc5f109c21a541d480b11776033c27085f10752018c02f86950ad615342ce851100060154357802480e340ec017904280c7000c044405f800602242f8838b00be188c01d405f9776033c02f8005000601d4034869509c214cc0318071005e01ee899904300f63ed202fcbbb019e1e3427085f107521a542b5805f01f6000c02e800100e3000c02a405d8962012405183f4807313840498071007211046b384b10816131c28f805c807301c401c809301f617c427091e90996102c29f8411004a0e841b981268163102c03840af807a442a054c1ad235e1e9a053d12700062dac89040a580a60e4405280a7071a0152053c01b0722422a052c5d90412002a051c5eb0411019e02180671fb10236343822f085a0fba016c02d0049021e2f78208802b006400a907480ab2db4885403f803a41ca01ec08900060232008c0b1007a14e417c819302ae04b40918763044e1f4c01f400180020e3c5b98089002200040019151010e005c02a900c802317cc0c6801080030224000801080b7016c840409f8032404204dc6f31899026629c91aa812f026c7c1405f8b76147c2a686948023007c0088f4d00063d22013c5f3004e026415c83d7013e0d14550402787220f5c04b805f004d027e27282b90d85009e0e783d7012e009c11f8c7a804f0ae4013809681330acc11e81dc8123496c8d68090812f033427281b8812310942eb8b3e811b006c8454043803a010a043c0030f2900be01780248017002c0124083845e0752040c37f107218d2038c39100e1016e0078f40804b016c5dc802480df1b8435d812f028101b631485b70c69019e0098ee080b70064012c02500b5018e2f682ca80b708e4804400d801a3c3a021c015001e3ba2017cbb7001600bc06782670086016c1358b4903062f1a02dc043001600bc067826700b60fe40028b49003a424422d8013032a019c785405b982a010c005802f019a016c03183a680b72d2400e822d0d0a0be4680876d178e0b0402d4043801600bc067804307f2001460a801d193201ae29c807a8087002c01783a7019e010c031c01d2112187c8474043982a012c3128249003a08ac02580e70d0a326417c815900f61bc458e878b188d00be5db800b072202040368c150086342c0f8805300d63ecc01780631f7501ae027806b00dd010e60a806d00860202027c04f0d1613443eb87648087002c1c88053003a424484280431f0101ae5f4876d084e46b403586f50801020602a808480c70874031406f812a4552036c0f1001500b6016873c80b707c4047404f8d160202021c68b084a307a020c00f1e9100a67a4800f210d002e005804100de010c04c802880871e548a84041801601bc014808d08ee088a01fcc6b080100b6135880903c611f4310838702861cac3a1400b80160154014c001013d002e871800b0e7a0014048815b01ce00b40148053007e44da014cd0b03e244dc0148fb8805b)) (q (ReplayFast.packedGroup 4 0x92004c00900020044001915f229a3ed48b0915d045e10b404688f509a22044409801700de1ccc8ac8c4d0a8a1d6a004c003226600060048001000a00648034009800a000400891550722006c02980150026000401d80091f66453c85b822f0151006e000803d000a00fa00ac001000a455a009c0052262000600980010722014c00c900e80030004009c0151691000600383910002014c00940018032009c33b807f003600541c880390052305400080508053108c1e281d1006a02aa013c011072200bc2f986231521006e00a801107223eec029809e802b005401780150046006c0089171218245cc013804701462f22013c393031600d48b34015802a008e5db842d045e008c02c87450105008e01184d1085a006c0d88561004e01b40408635101a204440988150e8a496c3998057072e313413f83c307820cd400e8019003e02b41d783b10e921d3c696879f0332098400b853300521be433340298e4619843da87fc804f08bc216802900ae009c31988130e66026a014c7450f26026a013c71f0ac206c4216828d094e009c314839707861bcc626878f0e66205400e8019075e0ec405687130e921d3c37886eb1a5a1ff4335859504b60662013c7bf2332026a011c42d07361efc8cc8801189a1bcc31a4015807a005200dcbb70022) (q (ReplayFast.packedGroup 2 0x70c0348005000e00048454007801e00040158f4c800b000403a4003a21e0006031800d0002007c00140018022000c0048b51000a000c004803f0012000c0008023003a001c7bf40018002004431180448013000c01780490001000e000807b0022000c02e802100810006002800100060e44004804b00aa) (ReplayFast.packedGroup 0 0x3d00060014000800a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33038 : (runProg 6 (evenMask 217) (s33038,get4 s33038 0) p33038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h61 h66 h75 h85 h89 h115 h122 h123 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u61 (R u57 (R u49 Z2898 49) 57) 61)
  have u59 := (R u61 (R u57 (R u49 Z2904 49) 57) 61)
  have u41 := (R u61 (R u57 (R u49 Z2910 49) 57) 61)
  have u25 := (R u61 (R u57 (R u49 Z2911 49) 57) 61)
  have good : Claims4 f s33038 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R Z7109 u85 85),(R u65 Z28 65)⟩,⟨Z1014,Z4610,Z1014,Z1014⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5374,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6264 u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z320,Z4024,(R (R Z7334 u75 75) u85 85),Z320⟩,⟨(R u32 Z1210 32),Z4808,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2021,Z5541,Z2021,Z2021⟩,⟨(R Z2838 u115 115),(R (R Z6500 u25 25) u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z519,Z4198,(R (R (R Z7567 u25 25) u85 85) u89 89),Z519⟩,⟨(R (R Z1516 u85 85) u125 125),Z5062,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u123 Z2227 123),Z5752,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u61 Z3166 61),Z6760,(R u61 Z3166 61),(R u61 Z3166 61)⟩⟩,⟨⟨Z720,Z4384,(R Z7777 u41 41),Z720⟩,⟨(R u96 Z1654 96),Z5212,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),Z6000,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3495,(R (R (R Z6921 u25 25) u75 75) u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3829,(R Z7154 u41 41),Z141⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4694,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1929,Z5416,Z1929,Z1929⟩,⟨(R u113 Z2719 113),Z6320,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z353,Z4070,(R (R Z7378 u41 41) u75 75),Z353⟩,⟨(R u96 Z1247 96),Z4901,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2045 48),Z5582,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2876,Z6572,Z2876,Z2876⟩⟩,⟨⟨Z618,Z4238,Z7597,Z618⟩,⟨(R u96 Z1548 96),Z5093,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2274 112),Z5794,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6796,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z765,Z4438,Z765,Z765⟩,⟨Z1759,Z5241,Z1759,Z1759⟩,⟨(R u112 Z2433 112),Z6061,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3540,Z6963,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3875,(R (R Z7238 u25 25) u89 89),(R u65 Z227 65)⟩,⟨Z1140,Z4736,Z1140,Z1140⟩,⟨Z1958,Z5458,Z1958,Z1958⟩,⟨Z2770,Z6372,Z2770,Z2770⟩⟩,⟨⟨Z398,Z4122,(R (R Z7439 u25 25) u89 89),Z398⟩,⟨(R u123 Z1395 123),Z4923,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2113,Z5649,Z2113,Z2113⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z6636 u41 41),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z656,Z4282,(R Z7647 u85 85),Z656⟩,⟨(R u32 Z1580 32),Z5133,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2334,Z5831,Z2334,Z2334⟩,⟨Z3375,(R Z6820 u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4506,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1819,Z5284,Z1819,Z1819⟩,⟨(R u112 Z2476 112),(R Z6124 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3639,(R Z7002 u41 41),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z281,Z3986,(R (R Z7308 u75 75) u85 85),Z281⟩,⟨Z1173,Z4764,Z1173,Z1173⟩,⟨Z1996,Z5486,Z1996,Z1996⟩,⟨Z2796,Z6432,Z2796,Z2796⟩⟩,⟨⟨Z488,Z4162,(R (R Z7514 u25 25) u89 89),Z488⟩,⟨(R u96 Z1445 96),Z4961,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u122 Z2170 122),Z5725,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u123 (R u122 Z3080 122) 123),(R Z6732 u75 75),(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z680,Z4334,(R (R Z7701 u25 25) u89 89),Z680⟩,⟨(R u32 Z1634 32),Z5167,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2361 48),Z5865,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3439,Z6858,Z3439,Z3439⟩⟩,⟨⟨Z941,Z4562,Z941,Z941⟩,⟨Z1853,Z5326,Z1853,Z1853⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),Z6212,(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,⟨Z3680,Z7082,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3794,(R (R Z7119 u25 25) u89 89),(R u65 Z32 65)⟩,⟨Z1019,Z4630,Z1019,Z1019⟩,⟨Z1901,Z5388,Z1901,Z1901⟩,⟨Z2671,(R Z6273 u75 75),Z2671,Z2671⟩⟩,⟨⟨Z334,Z4038,(R (R (R Z7345 u25 25) u75 75) u89 89),Z334⟩,⟨(R u32 Z1218 32),Z4833,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,Z5550,Z2025,Z2025⟩,⟨Z2843,(R (R Z6510 u25 25) u89 89),Z2843,Z2843⟩⟩,⟨⟨Z565,Z4210,(R (R Z7578 u25 25) u89 89),Z565⟩,⟨(R u32 Z1520 32),Z5067,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2242,Z5764,Z2242,Z2242⟩,⟨(R u122 Z3202 122),(R (R Z6767 u75 75) u85 85),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z735,Z4398,Z735,Z735⟩,⟨(R u96 Z1658 96),Z5217,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2406 48),Z6012,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3514,(R Z6934 u85 85),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z160,Z3854,(R Z7175 u75 75),Z160⟩,⟨Z1099,Z4708,Z1099,Z1099⟩,⟨Z1936,Z5423,Z1936,Z1936⟩,⟨Z2749,Z6332,Z2749,Z2749⟩⟩,⟨⟨Z375,Z4082,(R Z7404 u41 41),Z375⟩,⟨(R (R Z1329 u25 25) u58 58),Z4906,(R (R Z1329 u25 25) u58 58),(R (R Z1329 u25 25) u58 58)⟩,⟨(R u112 Z2058 112),Z5586,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2890,Z6584,Z2890,Z2890⟩⟩,⟨⟨Z634,Z4256,Z7607,Z634⟩,⟨(R u96 Z1558 96),Z5098,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2281 112),Z5808,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6800,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z774,Z4452,Z774,Z774⟩,⟨(R Z1763 u66 66),Z5258,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2437 112),Z6068,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3572,(R Z6972 u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3879,(R (R Z7242 u25 25) u89 89),(R Z244 u85 85)⟩,⟨(R Z1144 u85 85),Z4749,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1967,Z5463,Z1967,Z1967⟩,⟨Z2776,Z6384,Z2776,Z2776⟩⟩,⟨⟨Z405,Z4130,Z7448,Z405⟩,⟨(R u32 Z1414 32),Z4928,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2131,Z5679,Z2131,Z2131⟩,⟨(R u123 Z3035 123),Z6660,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z664,Z4294,(R Z7662 u85 85),Z664⟩,⟨(R u96 Z1600 96),Z5141,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2343,Z5835,Z2343,Z2343⟩,⟨Z3392,(R (R Z6830 u25 25) u89 89),Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4522,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1828,Z5298,Z1828,Z1828⟩,⟨(R u112 Z2480 112),Z6132,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3658,(R Z7017 u41 41),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z288,Z3994,(R Z7314 u75 75),Z288⟩,⟨Z1192,Z4770,Z1192,Z1192⟩,⟨Z2004,Z5502,Z2004,Z2004⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z6452 u25 25) u85 85) u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z495,Z4172,Z7523,Z495⟩,⟨(R u96 Z1452 96),Z5007,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u122 Z2178 122),Z5731,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u122 Z3092 122),Z6739,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z695,Z4344,(R (R Z7708 u25 25) u89 89),Z695⟩,⟨(R u32 Z1642 32),Z5183,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2375 112),Z5869,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3451,Z6870,Z3451,Z3451⟩⟩,⟨⟨(R Z984 u115 115),Z4572,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1860,Z5336,Z1860,Z1860⟩,⟨(R u113 Z2552 113),(R Z6237 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3708,Z7087,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3816,(R (R Z7123 u25 25) u89 89),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1027,Z4646,Z1027,Z1027⟩,⟨Z1911,Z5394,Z1911,Z1911⟩,⟨(R Z2675 u115 115),Z6293,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z341,Z4054,(R (R (R Z7349 u25 25) u75 75) u89 89),Z341⟩,⟨(R u96 Z1232 96),Z4858,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2029,Z5561,Z2029,Z2029⟩,⟨Z2864,Z6533,Z2864,Z2864⟩⟩,⟨⟨Z591,Z4218,(R (R Z7582 u25 25) u89 89),Z591⟩,⟨(R u32 Z1530 32),Z5072,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2253 48),Z5773,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3236 u59 59),(R Z6771 u75 75),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z739,Z4410,Z739,Z739⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5222,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2410 48),Z6036,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3521,Z6941,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z186,Z3861,Z7197,Z186⟩,⟨Z1114,Z4720,Z1114,Z1114⟩,⟨Z1946,Z5434,Z1946,Z1946⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6356 u85 85),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z380,Z4094,(R (R (R Z7423 u25 25) u85 85) u89 89),Z380⟩,⟨(R u122 Z1349 122),Z4912,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u112 Z2067 112),Z5603,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 Z2984 122),(R Z6603 u41 41),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z645,Z4264,(R (R (R Z7633 u25 25) u85 85) u89 89),Z645⟩,⟨Z1572,Z5105,Z1572,Z1572⟩,⟨Z2292,Z5813,Z2292,Z2292⟩,⟨Z3326,Z6808,Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4470,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u3 Z1774 3),Z5262,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2464 48),Z6081,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3616,(R Z6978 u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z263,Z3883,Z7267,Z263⟩,⟨Z1148,Z4753,Z1148,Z1148⟩,⟨Z1971,Z5472,Z1971,Z1971⟩,⟨Z2781,(R Z6404 u85 85),Z2781,Z2781⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z4140,Z7491,(R (R Z455 u75 75) u89 89)⟩,⟨(R u32 Z1424 32),Z4935,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2136,Z5712,Z2136,Z2136⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),Z6716,(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z668,Z4306,(R (R (R Z7690 u25 25) u41 41) u89 89),Z668⟩,⟨(R u96 Z1604 96),Z5145,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2347 u125 125),Z5848,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3397,(R (R Z6834 u25 25) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z922,Z4536,Z922,Z922⟩,⟨Z1844,Z5306,Z1844,Z1844⟩,⟨(R u112 Z2484 112),(R Z6142 u41 41),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3665,Z7047,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4006,(R (R (R Z7321 u25 25) u75 75) u89 89),(R Z295 u66 66)⟩,⟨(R Z1196 u85 85),Z4775,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2013,Z5507,Z2013,Z2013⟩,⟨Z2821,(R (R Z6468 u41 41) u85 85),Z2821,Z2821⟩⟩,⟨⟨Z504,Z4182,Z7533,Z504⟩,⟨Z1466,Z5028,Z1466,Z1466⟩,⟨Z2184,Z5743,Z2184,Z2184⟩,⟨(R u61 (R u57 Z3111 57) 61),Z6744,(R u61 (R u57 Z3111 57) 61),(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨Z704,Z4354,(R (R Z7718 u25 25) u89 89),Z704⟩,⟨(R u96 Z1646 96),Z5189,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2385 112),Z5879,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3456,Z6897,Z3456,Z3456⟩⟩,⟨⟨Z989,Z4586,Z989,Z989⟩,⟨Z1867,Z5351,Z1867,Z1867⟩,⟨(R u122 (R u113 Z2556 113) 122),(R (R Z6248 u75 75) u85 85),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3719,(R (R Z7096 u25 25) u89 89),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3824,Z7139,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1038,Z4666,Z1038,Z1038⟩,⟨Z1922,Z5411,Z1922,Z1922⟩,⟨(R Z2679 u115 115),(R (R Z6308 u25 25) u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R Z348 u67 67),Z4062,(R Z7362 u75 75),(R Z348 u67 67)⟩,⟨(R u96 Z1241 96),Z4875,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2038 48),Z5565,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2869,Z6548,Z2869,Z2869⟩⟩,⟨⟨(R Z613 u75 75),Z4228,(R Z7590 u41 41),(R Z613 u75 75)⟩,⟨(R u32 Z1534 32),Z5083,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2260 48),Z5786,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3261 u125 125),Z6784,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z745,Z4430,Z745,Z745⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5230,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z6044,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3531,Z6951,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3866,Z7211,(R (R Z190 u66 66) u67 67)⟩,⟨Z1133,Z4730,Z1133,Z1133⟩,⟨Z1954,Z5453,Z1954,Z1954⟩,⟨Z2763,Z6362,Z2763,Z2763⟩⟩,⟨⟨Z386,Z4106,(R (R Z7435 u25 25) u89 89),Z386⟩,⟨(R u122 Z1353 122),Z4919,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u112 Z2074 112),Z5627,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 Z2992 122),Z6616,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z650,Z4274,(R (R (R Z7637 u25 25) u85 85) u89 89),Z650⟩,⟨(R u32 Z1576 32),Z5114,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u61 Z2315 61),Z5818,(R u61 Z2315 61),(R u61 Z2315 61)⟩,⟨Z3335,Z6812,Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4490,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5266,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2472 112),(R Z6108 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3620,(R (R (R Z6985 u25 25) u41 41) u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3978,(R (R (R Z7296 u25 25) u75 75) u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨Z1161,Z4759,Z1161,Z1161⟩,⟨Z1977,Z5479,Z1977,Z1977⟩,⟨Z2785,Z6413,Z2785,Z2785⟩⟩,⟨⟨Z475,Z4150,(R Z7503 u85 85),Z475⟩,⟨(R u32 Z1431 32),Z4945,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u122 Z2165 122),Z5720,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R (R Z3074 u58 58) u59 59),Z6722,(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨Z676,Z4320,(R (R Z7697 u25 25) u89 89),Z676⟩,⟨(R u96 Z1608 96),Z5156,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2351 48),Z5859,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3432,Z6844,Z3432,Z3432⟩⟩,⟨⟨(R Z932 u66 66),Z4550,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1848,Z5316,Z1848,Z1848⟩,⟨(R u113 Z2509 113),(R Z6170 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3672,(R Z7059 u75 75),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z300,Z4014,(R (R Z7325 u41 41) u75 75),Z300⟩,⟨Z1201,Z4782,Z1201,Z1201⟩,⟨Z2017,Z5531,Z2017,Z2017⟩,⟨Z2833,(R Z6480 u85 85),Z2833,Z2833⟩⟩,⟨⟨(R Z510 u66 66),Z4190,(R Z7546 u41 41),(R Z510 u66 66)⟩,⟨(R u61 Z1486 61),Z5056,(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨Z2217,Z5748,Z2217,Z2217⟩,⟨(R u61 (R u57 Z3118 57) 61),(R (R Z6753 u25 25) u89 89),(R u61 (R u57 Z3118 57) 61),(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨Z716,Z4370,Z7743,Z716⟩,⟨(R u96 Z1650 96),Z5198,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2389 112),Z5964,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3467,Z6909,Z3467,Z3467⟩⟩,⟨⟨Z993,Z4596,Z993,Z993⟩,⟨Z1871,Z5368,Z1871,Z1871⟩,⟨Z2645,(R Z6256 u75 75),Z2645,Z2645⟩,⟨Z3757,Z7101,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3762,(R Z7112 u85 85),(R u65 Z29 65)⟩,⟨Z1015,Z4614,Z1015,Z1015⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5380,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6266 u41 41) u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z328,Z4030,(R (R (R Z7336 u41 41) u75 75) u85 85),Z328⟩,⟨(R u32 Z1212 32),Z4811,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2022,Z5543,Z2022,Z2022⟩,⟨(R Z2839 u115 115),(R (R Z6501 u25 25) u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z522,Z4202,(R Z7568 u85 85),Z522⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5063,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u123 Z2229 123),Z5757,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u61 Z3167 61),(R Z6764 u75 75),(R u61 Z3167 61),(R u61 Z3167 61)⟩⟩,⟨⟨Z721,Z4386,Z7783,Z721⟩,⟨(R u96 Z1655 96),Z5213,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),(R Z6002 u41 41),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3496,(R Z6923 u75 75),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3830,Z7159,(R u3 Z146 3)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4698,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1930,Z5417,Z1930,Z1930⟩,⟨(R (R Z2731 u85 85) u125 125),(R Z6324 u41 41),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩⟩,⟨⟨Z366,Z4074,(R (R Z7379 u41 41) u75 75),Z366⟩,⟨Z1250,Z4902,Z1250,Z1250⟩,⟨(R u48 Z2047 48),Z5583,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2878,(R Z6573 u41 41),Z2878,Z2878⟩⟩,⟨⟨Z621,Z4242,(R Z7598 u41 41),Z621⟩,⟨(R u96 Z1549 96),Z5094,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2275 112),Z5797,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6797,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z766,Z4442,Z766,Z766⟩,⟨(R Z1760 u66 66),Z5242,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2434 112),Z6062,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3543,Z6966,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3876,(R (R Z7239 u25 25) u89 89),(R u65 Z231 65)⟩,⟨Z1141,Z4737,Z1141,Z1141⟩,⟨Z1959,Z5459,Z1959,Z1959⟩,⟨Z2773,(R Z6373 u41 41),Z2773,Z2773⟩⟩,⟨⟨Z401,Z4124,(R (R Z7440 u25 25) u89 89),Z401⟩,⟨(R u123 Z1404 123),Z4924,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2116,Z5652,Z2116,Z2116⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z6638 u41 41),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z657,Z4286,(R Z7648 u85 85),Z657⟩,⟨(R u32 Z1581 32),Z5138,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2336,Z5832,Z2336,Z2336⟩,⟨Z3376,(R Z6823 u85 85),Z3376,Z3376⟩⟩,⟨⟨Z883,Z4514,Z883,Z883⟩,⟨Z1820,Z5287,Z1820,Z1820⟩,⟨(R u112 Z2477 112),(R (R Z6126 u25 25) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3641,Z7004,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z282,Z3988,(R (R (R Z7309 u25 25) u75 75) u89 89),Z282⟩,⟨Z1180,Z4767,Z1180,Z1180⟩,⟨Z1997,Z5487,Z1997,Z1997⟩,⟨Z2797,Z6436,Z2797,Z2797⟩⟩,⟨⟨Z489,Z4164,(R (R (R Z7515 u25 25) u41 41) u89 89),Z489⟩,⟨(R u96 Z1446 96),Z4965,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2171,Z5727,Z2171,Z2171⟩,⟨(R u123 (R u122 Z3081 122) 123),Z6734,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z689,Z4336,(R (R (R Z7705 u25 25) u41 41) u89 89),Z689⟩,⟨(R u32 Z1637 32),Z5171,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2362 48),Z5866,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3446,(R Z6863 u41 41),Z3446,Z3446⟩⟩,⟨⟨(R u3 Z942 3),Z4564,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1854,Z5328,Z1854,Z1854⟩,⟨(R u113 Z2549 113),Z6216,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3683,(R Z7083 u85 85),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3810,(R (R Z7120 u25 25) u89 89),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1021,Z4634,Z1021,Z1021⟩,⟨Z1905,Z5389,Z1905,Z1905⟩,⟨Z2672,(R Z6274 u75 75),Z2672,Z2672⟩⟩,⟨⟨Z335,Z4042,(R (R (R (R Z7346 u25 25) u41 41) u75 75) u89 89),Z335⟩,⟨(R u32 Z1219 32),Z4850,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2026,Z5555,Z2026,Z2026⟩,⟨Z2853,(R (R Z6512 u25 25) u89 89),Z2853,Z2853⟩⟩,⟨⟨Z567,Z4212,(R (R Z7579 u25 25) u89 89),Z567⟩,⟨(R u32 Z1521 32),Z5069,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),Z5765,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u122 Z3203 122),(R (R (R Z6768 u25 25) u75 75) u89 89),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨Z736,Z4402,Z736,Z736⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5218,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2407 48),Z6029,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3515,(R (R Z6935 u25 25) u89 89),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z161,Z3858,(R (R (R Z7177 u25 25) u75 75) u89 89),Z161⟩,⟨Z1101,Z4710,Z1101,Z1101⟩,⟨Z1941,Z5427,Z1941,Z1941⟩,⟨Z2750,Z6336,Z2750,Z2750⟩⟩,⟨⟨Z377,Z4084,Z7406,Z377⟩,⟨(R (R Z1330 u25 25) u58 58),Z4907,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u112 Z2061 112),Z5597,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2891,Z6585,Z2891,Z2891⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4258,(R Z7612 u41 41),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),Z5100,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2285 112),Z5809,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6801,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z775 u75 75),Z4454,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1765,Z5259,Z1765,Z1765⟩,⟨(R u48 Z2456 48),Z6072,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3613,(R Z6973 u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z247,Z3880,(R (R Z7244 u25 25) u89 89),Z247⟩,⟨(R Z1145 u85 85),Z4750,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1968,Z5464,Z1968,Z1968⟩,⟨Z2778,Z6385,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z437 65),Z4132,(R Z7454 u41 41),(R u65 Z437 65)⟩,⟨(R u32 Z1418 32),Z4929,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2133 u121 121),Z5686,(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R u123 Z3044 123),Z6673,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z665,Z4296,(R Z7674 u85 85),Z665⟩,⟨(R u96 Z1601 96),Z5142,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2344 u125 125),Z5836,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3393,(R (R Z6831 u25 25) u89 89),Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4526,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1834,Z5303,Z1834,Z1834⟩,⟨(R u112 Z2481 112),Z6133,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3660,Z7027,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z289,Z3996,(R Z7315 u75 75),Z289⟩,⟨Z1193,Z4771,Z1193,Z1193⟩,⟨Z2006,Z5504,Z2006,Z2006⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6456 u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z497,Z4174,(R Z7524 u41 41),Z497⟩,⟨(R u96 Z1456 96),Z5010,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u122 Z2179 122),Z5733,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u61 (R u57 Z3106 57) 61),(R Z6741 u41 41),(R u61 (R u57 Z3106 57) 61),(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨Z697,Z4346,(R (R (R Z7712 u25 25) u41 41) u89 89),Z697⟩,⟨(R u96 Z1643 96),Z5184,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2376 112),Z5870,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3452,Z6887,Z3452,Z3452⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4574,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1863,Z5337,Z1863,Z1863⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z6240 u75 75),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3710,Z7089,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3817,(R (R Z7124 u25 25) u89 89),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1031,Z4654,Z1031,Z1031⟩,⟨Z1912,Z5396,Z1912,Z1912⟩,⟨(R Z2676 u115 115),(R Z6304 u85 85),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z342,Z4056,(R Z7353 u75 75),Z342⟩,⟨(R u96 Z1235 96),Z4867,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2030,Z5562,Z2030,Z2030⟩,⟨Z2865,Z6536,Z2865,Z2865⟩⟩,⟨⟨Z605,Z4220,(R (R Z7583 u25 25) u89 89),Z605⟩,⟨(R u32 Z1531 32),Z5074,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2254 48),Z5779,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u123 Z3254 123),(R (R Z6772 u41 41) u75 75),(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨Z740,Z4414,Z740,Z740⟩,⟨Z1712,Z5225,Z1712,Z1712⟩,⟨(R u48 Z2411 48),(R Z6037 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3524,(R (R Z6948 u25 25) u89 89),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z187,Z3862,Z7202,Z187⟩,⟨Z1117,Z4722,Z1117,Z1117⟩,⟨Z1950,Z5438,Z1950,Z1950⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6357 u25 25) u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z382,Z4096,(R (R Z7427 u41 41) u85 85),Z382⟩,⟨Z1350,Z4913,Z1350,Z1350⟩,⟨(R u112 Z2070 112),Z5607,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 Z2985 122),(R Z6604 u41 41),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z646,Z4266,(R (R (R Z7634 u25 25) u85 85) u89 89),Z646⟩,⟨(R u32 Z1573 32),Z5107,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2295,Z5814,Z2295,Z2295⟩,⟨Z3328,Z6809,Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4474,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u3 Z1783 3),Z5263,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2467 48),Z6084,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3617,(R (R Z6982 u25 25) u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z267,Z3884,Z7279,Z267⟩,⟨Z1152,Z4754,Z1152,Z1152⟩,⟨Z1972,Z5473,Z1972,Z1972⟩,⟨Z2782,(R (R Z6405 u25 25) u89 89),Z2782,Z2782⟩⟩,⟨⟨Z459,Z4142,(R Z7494 u41 41),Z459⟩,⟨(R u32 Z1425 32),Z4936,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2159 u41 41) u58 58),Z5713,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),Z6717,(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨Z669,Z4310,(R (R Z7691 u25 25) u89 89),Z669⟩,⟨(R u96 Z1605 96),Z5146,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,Z5849,Z2348,Z2348⟩,⟨Z3399,Z6839,Z3399,Z3399⟩⟩,⟨⟨Z927,Z4538,Z927,Z927⟩,⟨Z1845,Z5308,Z1845,Z1845⟩,⟨(R u112 Z2485 112),Z6148,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3666,(R Z7055 u75 75),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4008,(R Z7322 u75 75),(R Z296 u66 66)⟩,⟨(R Z1197 u85 85),Z4777,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2014,Z5508,Z2014,Z2014⟩,⟨Z2822,(R Z6472 u85 85),Z2822,Z2822⟩⟩,⟨⟨(R Z506 u66 66),Z4184,Z7534,(R Z506 u66 66)⟩,⟨(R u61 Z1476 61),Z5035,(R u61 Z1476 61),(R u61 Z1476 61)⟩,⟨Z2189,Z5744,Z2189,Z2189⟩,⟨(R u61 (R u57 Z3112 57) 61),(R Z6748 u75 75),(R u61 (R u57 Z3112 57) 61),(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨Z705,Z4358,(R (R Z7723 u25 25) u89 89),Z705⟩,⟨(R u96 Z1647 96),Z5191,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2386 112),Z5922,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3460,Z6902,Z3460,Z3460⟩⟩,⟨⟨Z990,Z4588,Z990,Z990⟩,⟨Z1868,Z5362,Z1868,Z1868⟩,⟨(R u122 (R u113 Z2557 113) 122),(R (R (R Z6250 u25 25) u75 75) u89 89),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3724,Z7097,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3826,Z7141,(R u3 (R u1 Z102 1) 3)⟩,⟨Z1039,Z4674,Z1039,Z1039⟩,⟨Z1923,Z5413,Z1923,Z1923⟩,⟨Z2680,Z6309,Z2680,Z2680⟩⟩,⟨⟨(R Z349 u67 67),Z4064,(R Z7364 u75 75),(R Z349 u67 67)⟩,⟨(R u96 Z1242 96),Z4878,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2039 48),Z5571,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2870,Z6552,Z2870,Z2870⟩⟩,⟨⟨(R Z614 u75 75),Z4230,Z7591,(R Z614 u75 75)⟩,⟨(R u32 Z1535 32),Z5087,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2261 48),Z5787,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3264,Z6793,Z3264,Z3264⟩⟩,⟨⟨Z747,Z4432,Z747,Z747⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5236,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z6045,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3533,Z6954,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3868,(R (R Z7216 u25 25) u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨Z1137,Z4732,Z1137,Z1137⟩,⟨Z1955,Z5455,Z1955,Z1955⟩,⟨Z2764,Z6364,Z2764,Z2764⟩⟩,⟨⟨Z389,Z4110,(R (R Z7436 u25 25) u89 89),Z389⟩,⟨(R Z1354 u89 89),Z4920,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2076 112),Z5631,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R Z6630 u41 41),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z651,Z4276,(R (R (R Z7638 u25 25) u85 85) u89 89),Z651⟩,⟨(R u32 Z1577 32),Z5116,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2326,Z5822,Z2326,Z2326⟩,⟨Z3337,Z6813,Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4494,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5267,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2473 112),Z6112,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3632,(R (R Z6987 u25 25) u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z275,Z3980,(R Z7298 u75 75),Z275⟩,⟨Z1163,Z4760,Z1163,Z1163⟩,⟨Z1989,Z5480,Z1989,Z1989⟩,⟨Z2786,Z6416,Z2786,Z2786⟩⟩,⟨⟨Z478,Z4152,(R Z7506 u85 85),Z478⟩,⟨(R u32 Z1432 32),Z4946,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2167,Z5721,Z2167,Z2167⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z6724 u41 41),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z677,Z4326,(R (R (R Z7698 u25 25) u41 41) u89 89),Z677⟩,⟨(R u32 Z1630 32),Z5158,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2352 48),Z5862,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3433,Z6848,Z3433,Z3433⟩⟩,⟨⟨(R Z933 u66 66),Z4554,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1850,Z5318,Z1850,Z1850⟩,⟨(R u113 Z2510 113),(R Z6172 u75 75),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3674,(R (R Z7061 u41 41) u75 75),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z308,Z4016,(R Z7326 u75 75),Z308⟩,⟨(R u32 Z1203 32),Z4793,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2018,Z5534,Z2018,Z2018⟩,⟨(R Z2834 u115 115),(R (R Z6494 u25 25) u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z511 u66 66),Z4192,(R Z7548 u41 41),(R Z511 u66 66)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5057,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u123 Z2218 123),Z5749,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u61 Z3121 61),Z6754,(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨Z717,Z4374,Z7755,Z717⟩,⟨(R u96 Z1651 96),Z5203,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2390 112),Z5980,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3488,Z6912,Z3488,Z3488⟩⟩,⟨⟨Z999,Z4602,Z999,Z999⟩,⟨Z1873,Z5371,Z1873,Z1873⟩,⟨Z2646,(R Z6257 u75 75),Z2646,Z2646⟩,⟨Z3758,Z7103,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7113 u85 85),(R u65 Z30 65)⟩,⟨Z1017,Z4618,Z1017,Z1017⟩,⟨Z1899,Z5381,Z1899,Z1899⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6270 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z329,Z4032,(R (R (R Z7343 u25 25) u75 75) u89 89),Z329⟩,⟨(R u32 Z1215 32),Z4812,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2023,Z5547,Z2023,Z2023⟩,⟨Z2840,(R (R (R Z6506 u25 25) u41 41) u89 89),Z2840,Z2840⟩⟩,⟨⟨Z531,Z4204,(R Z7569 u85 85),Z531⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5065,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R u123 Z2232 123),Z5759,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R Z3184 u58 58),(R Z6765 u75 75),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z723,Z4390,Z7804,Z723⟩,⟨(R u96 Z1656 96),Z5214,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),(R Z6004 u41 41),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3510,(R Z6927 u75 75),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z158,Z3831,Z7163,Z158⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4702,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1931,Z5420,Z1931,Z1931⟩,⟨Z2734,Z6328,Z2734,Z2734⟩⟩,⟨⟨Z372,Z4078,(R Z7399 u85 85),Z372⟩,⟨Z1307,Z4903,Z1307,Z1307⟩,⟨(R u48 Z2048 48),Z5584,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2885,Z6577,Z2885,Z2885⟩⟩,⟨⟨Z622,Z4246,Z7599,Z622⟩,⟨(R u96 Z1556 96),Z5096,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2279 112),Z5801,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6798,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z771 u75 75),Z4444,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R Z1761 u66 66),Z5247,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2435 112),Z6064,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3564,Z6967,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3877,(R (R Z7240 u25 25) u89 89),(R u65 Z233 65)⟩,⟨(R Z1142 u85 85),Z4740,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1960,Z5460,Z1960,Z1960⟩,⟨Z2774,Z6380,Z2774,Z2774⟩⟩,⟨⟨Z403,Z4126,Z7445,Z403⟩,⟨(R (R Z1407 u75 75) u89 89),Z4926,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2122,Z5658,Z2122,Z2122⟩,⟨(R u123 Z3031 123),(R Z6640 u41 41),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z658,Z4288,(R (R Z7653 u41 41) u85 85),Z658⟩,⟨(R u32 Z1582 32),Z5139,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2339,Z5833,Z2339,Z2339⟩,⟨Z3378,(R Z6825 u85 85),Z3378,Z3378⟩⟩,⟨⟨Z894,Z4516,Z894,Z894⟩,⟨Z1821,Z5291,Z1821,Z1821⟩,⟨(R u112 Z2478 112),Z6129,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3653,(R Z7009 u41 41),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z283,Z3990,(R Z7310 u75 75),Z283⟩,⟨Z1184,Z4768,Z1184,Z1184⟩,⟨Z2001,Z5493,Z2001,Z2001⟩,⟨Z2807,(R (R (R Z6449 u25 25) u85 85) u89 89),Z2807,Z2807⟩⟩,⟨⟨Z491,Z4168,(R (R Z7516 u25 25) u89 89),Z491⟩,⟨(R u96 Z1450 96),Z4974,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u122 Z2172 122),Z5728,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u123 (R u122 Z3082 122) 123),Z6735,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z693,Z4338,(R (R Z7706 u25 25) u89 89),Z693⟩,⟨(R u32 Z1638 32),Z5173,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2363 48),Z5867,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3447,(R Z6865 u41 41),Z3447,Z3447⟩⟩,⟨⟨(R u3 Z944 3),Z4568,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1856,Z5330,Z1856,Z1856⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6220,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3684,(R (R Z7084 u25 25) u89 89),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3811,(R (R (R Z7121 u25 25) u41 41) u89 89),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1023,Z4638,Z1023,Z1023⟩,⟨Z1906,Z5392,Z1906,Z1906⟩,⟨Z2673,(R Z6276 u75 75),Z2673,Z2673⟩⟩,⟨⟨Z336,Z4050,(R (R (R Z7347 u25 25) u75 75) u89 89),Z336⟩,⟨(R u32 Z1221 32),Z4851,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2027,Z5557,Z2027,Z2027⟩,⟨Z2861,(R (R Z6516 u25 25) u89 89),Z2861,Z2861⟩⟩,⟨⟨Z588,Z4214,(R (R Z7580 u25 25) u89 89),Z588⟩,⟨(R u32 Z1522 32),Z5070,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),Z5766,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3208 u125 125),(R Z6769 u75 75),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z737,Z4404,Z737,Z737⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5220,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2408 48),Z6032,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3517,Z6938,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z184,Z3859,(R Z7182 u75 75),Z184⟩,⟨Z1102,Z4714,Z1102,Z1102⟩,⟨Z1943,Z5430,Z1943,Z1943⟩,⟨Z2754,Z6352,Z2754,Z2754⟩⟩,⟨⟨Z378,Z4086,(R (R Z7412 u25 25) u89 89),Z378⟩,⟨(R Z1333 u58 58),Z4910,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2064 112),Z5599,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2892,Z6588,Z2892,Z2892⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4260,(R Z7614 u41 41),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z5101,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2286 112),Z5810,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3318,Z6802,Z3318,Z3318⟩⟩,⟨⟨Z777,Z4462,Z777,Z777⟩,⟨Z1770,Z5260,Z1770,Z1770⟩,⟨(R u48 Z2460 48),(R Z6076 u41 41),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3614,(R Z6974 u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z261,Z3881,Z7249,Z261⟩,⟨(R Z1146 u85 85),Z4751,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1969,Z5469,Z1969,Z1969⟩,⟨Z2779,Z6388,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z441 65),Z4134,(R Z7489 u85 85),(R u65 Z441 65)⟩,⟨(R u32 Z1419 32),Z4932,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2134 u121 121),Z5701,(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),Z6676,(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z666,Z4298,(R (R Z7688 u25 25) u89 89),Z666⟩,⟨(R u96 Z1602 96),Z5143,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2345 u125 125),Z5837,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3394,(R (R (R Z6832 u25 25) u41 41) u89 89),Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4530,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1839,Z5304,Z1839,Z1839⟩,⟨(R u112 Z2482 112),Z6136,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3661,Z7039,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z293,Z3998,(R Z7316 u75 75),Z293⟩,⟨Z1194,Z4773,Z1194,Z1194⟩,⟨Z2007,Z5505,Z2007,Z2007⟩,⟨Z2815,(R Z6460 u85 85),Z2815,Z2815⟩⟩,⟨⟨Z498,Z4176,Z7525,Z498⟩,⟨(R u96 Z1457 96),Z5011,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u122 Z2181 122),Z5738,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u61 Z3108 61),Z6742,(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨Z702,Z4350,(R (R (R Z7713 u25 25) u41 41) u89 89),Z702⟩,⟨(R u96 Z1644 96),Z5185,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),Z5871,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3454,(R Z6889 u85 85),Z3454,Z3454⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4578,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1865,Z5339,Z1865,Z1865⟩,⟨(R u113 Z2554 113),(R Z6241 u75 75),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3715,Z7090,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3820,Z7132,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1036,Z4656,Z1036,Z1036⟩,⟨Z1919,Z5408,Z1919,Z1919⟩,⟨(R Z2677 u115 115),(R (R Z6306 u25 25) u89 89),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z346,Z4058,(R Z7354 u75 75),Z346⟩,⟨(R u96 Z1236 96),Z4871,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2032 48),Z5563,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2866,Z6540,Z2866,Z2866⟩⟩,⟨⟨Z606,Z4222,(R (R Z7584 u25 25) u89 89),Z606⟩,⟨(R u32 Z1532 32),Z5080,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2255 48),Z5784,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u123 Z3255 123),(R Z6773 u75 75),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z741,Z4418,Z741,Z741⟩,⟨Z1723,Z5226,Z1723,Z1723⟩,⟨Z2427,(R Z6040 u75 75),Z2427,Z2427⟩,⟨Z3525,Z6949,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3863,(R (R Z7204 u25 25) u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨Z1119,Z4724,Z1119,Z1119⟩,⟨Z1951,Z5442,Z1951,Z1951⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6360 u25 25) u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z383,Z4098,(R Z7429 u85 85),Z383⟩,⟨(R u122 Z1351 122),Z4916,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2071 112),Z5620,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z2988 122),Z6608,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z647,Z4268,(R (R (R Z7635 u25 25) u85 85) u89 89),Z647⟩,⟨(R u32 Z1574 32),Z5109,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u61 Z2305 61),Z5815,(R u61 Z2305 61),(R u61 Z2305 61)⟩,⟨Z3331,Z6810,Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4476,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,Z5264,Z1796,Z1796⟩,⟨(R u48 Z2469 48),Z6085,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3618,(R (R Z6983 u25 25) u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3974,(R Z7293 u75 75),(R (R Z268 u2 2) u5 5)⟩,⟨Z1159,Z4757,Z1159,Z1159⟩,⟨Z1974,Z5477,Z1974,Z1974⟩,⟨Z2783,Z6409,Z2783,Z2783⟩⟩,⟨⟨Z471,Z4146,Z7497,Z471⟩,⟨(R u32 Z1426 32),Z4943,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2162 u58 58),Z5716,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3052,Z6718,Z3052,Z3052⟩⟩,⟨⟨Z670,Z4314,(R (R Z7692 u25 25) u89 89),Z670⟩,⟨(R u96 Z1606 96),Z5147,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),Z5850,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3418,Z6842,Z3418,Z3418⟩⟩,⟨⟨(R Z930 u66 66),Z4542,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1846,Z5309,Z1846,Z1846⟩,⟨(R u112 Z2487 112),Z6152,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3668,(R (R Z7056 u75 75) u85 85),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4010,(R Z7323 u75 75),(R Z298 u66 66)⟩,⟨(R Z1198 u85 85),Z4779,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2015,Z5516,Z2015,Z2015⟩,⟨Z2823,(R Z6474 u85 85),Z2823,Z2823⟩⟩,⟨⟨(R Z507 u66 66),Z4186,(R Z7539 u41 41),(R Z507 u66 66)⟩,⟨(R u61 Z1481 61),Z5053,(R u61 Z1481 61),(R u61 Z1481 61)⟩,⟨(R (R Z2210 u41 41) u59 59),Z5745,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨(R u61 Z3115 61),Z6750,(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨Z714,Z4362,(R Z7734 u41 41),Z714⟩,⟨(R u96 Z1648 96),Z5192,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2387 112),Z5930,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3462,(R (R Z6906 u25 25) u89 89),Z3462,Z3462⟩⟩,⟨⟨Z991,Z4590,Z991,Z991⟩,⟨Z1869,Z5364,Z1869,Z1869⟩,⟨(R u113 Z2558 113),(R (R (R Z6252 u25 25) u75 75) u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3755,Z7098,Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3827,Z7146,(R u3 (R u1 Z103 1) 3)⟩,⟨Z1041,Z4686,Z1041,Z1041⟩,⟨Z1924,Z5414,Z1924,Z1924⟩,⟨(R u113 Z2708 113),Z6312,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4066,(R Z7365 u75 75),(R Z351 u67 67)⟩,⟨(R u96 Z1244 96),Z4882,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2041 48),Z5580,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2872,Z6556,Z2872,Z2872⟩⟩,⟨⟨(R Z616 u75 75),Z4234,Z7592,(R Z616 u75 75)⟩,⟨(R u96 Z1546 96),Z5091,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2269 112),Z5788,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6794 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z748,Z4434,Z748,Z748⟩,⟨Z1749,Z5237,Z1749,Z1749⟩,⟨(R u112 Z2431 112),Z6048,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3534,Z6955,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3873,Z7221,(R u65 Z221 65)⟩,⟨Z1138,Z4733,Z1138,Z1138⟩,⟨Z1956,Z5456,Z1956,Z1956⟩,⟨Z2768,Z6365,Z2768,Z2768⟩⟩,⟨⟨Z391,Z4114,(R (R (R Z7437 u25 25) u41 41) u89 89),Z391⟩,⟨Z1360,Z4921,Z1360,Z1360⟩,⟨Z2079,Z5646,Z2079,Z2079⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z6632 u41 41),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z652,Z4278,(R (R (R Z7639 u25 25) u85 85) u89 89),Z652⟩,⟨(R u32 Z1578 32),Z5122,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2330,Z5828,Z2330,Z2330⟩,⟨Z3339,Z6814,Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4498,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5272,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2474 112),Z6113,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3633,(R Z6994 u41 41),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z276,Z3982,(R Z7301 u75 75),Z276⟩,⟨Z1164,Z4762,Z1164,Z1164⟩,⟨Z1990,Z5483,Z1990,Z1990⟩,⟨Z2787,Z6420,Z2787,Z2787⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4154,(R (R Z7512 u25 25) u89 89),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z4951,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 Z2168 122),Z5723,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R Z3077 u59 59),Z6725,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z678,Z4330,(R (R Z7699 u25 25) u89 89),Z678⟩,⟨(R u32 Z1632 32),Z5160,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2359 48),Z5863,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3434,Z6850,Z3434,Z3434⟩⟩,⟨⟨(R Z934 u66 66),Z4556,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1851,Z5321,Z1851,Z1851⟩,⟨(R u113 Z2516 113),(R (R Z6192 u25 25) u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3675,(R Z7064 u75 75),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z309,Z4018,(R Z7327 u75 75),Z309⟩,⟨(R u32 Z1206 32),Z4794,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2019,Z5537,Z2019,Z2019⟩,⟨(R Z2835 u115 115),(R (R Z6496 u25 25) u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R u3 Z517 3),Z4194,Z7553,(R u3 Z517 3)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5058,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u123 Z2223 123),Z5750,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u61 (R u57 Z3124 57) 61),Z6755,(R u61 (R u57 Z3124 57) 61),(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨Z718,Z4378,(R Z7769 u41 41),Z718⟩,⟨(R u96 Z1652 96),Z5206,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2399,Z5992,Z2399,Z2399⟩,⟨Z3489,(R Z6918 u75 75),Z3489,Z3489⟩⟩,⟨⟨Z1004,Z4604,Z1004,Z1004⟩,⟨(R (R Z1892 u33 33) u53 53),Z5372,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2647,(R Z6260 u75 75),Z2647,Z2647⟩,⟨Z3759,(R (R (R Z7107 u25 25) u85 85) u89 89),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3764,(R (R Z7118 u25 25) u89 89),(R u65 Z31 65)⟩,⟨Z1018,Z4620,Z1018,Z1018⟩,⟨Z1900,Z5385,Z1900,Z1900⟩,⟨Z2670,(R Z6272 u75 75),Z2670,Z2670⟩⟩,⟨⟨Z330,Z4034,(R (R (R Z7344 u25 25) u75 75) u89 89),Z330⟩,⟨(R u32 Z1216 32),Z4825,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2024,Z5548,Z2024,Z2024⟩,⟨Z2841,(R (R (R Z6508 u25 25) u41 41) u89 89),Z2841,Z2841⟩⟩,⟨⟨(R Z535 u9 9),Z4206,(R (R Z7571 u41 41) u85 85),(R Z535 u9 9)⟩,⟨Z1519,Z5066,Z1519,Z1519⟩,⟨(R Z2237 u75 75),Z5760,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u122 Z3201 122),(R Z6766 u75 75),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨Z724,Z4394,(R Z7819 u41 41),Z724⟩,⟨(R u96 Z1657 96),Z5215,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),Z6008,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3512,Z6932,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z159,Z3832,(R Z7174 u75 75),Z159⟩,⟨Z1095,Z4706,Z1095,Z1095⟩,⟨Z1934,Z5422,Z1934,Z1934⟩,⟨Z2748,Z6329,Z2748,Z2748⟩⟩,⟨⟨Z374,Z4080,(R (R Z7400 u25 25) u89 89),Z374⟩,⟨Z1324,Z4904,Z1324,Z1324⟩,⟨(R u48 Z2050 48),Z5585,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2887,Z6580,Z2887,Z2887⟩⟩,⟨⟨Z628,Z4254,(R Z7605 u41 41),Z628⟩,⟨(R u96 Z1557 96),Z5097,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2280 112),Z5807,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6799 u41 41),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z773 u75 75),Z4450,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R Z1762 u66 66),Z5253,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2436 112),Z6065,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3566,(R (R (R Z6971 u25 25) u85 85) u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3878,(R (R (R Z7241 u25 25) u41 41) u89 89),(R u65 Z238 65)⟩,⟨(R Z1143 u85 85),Z4746,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1966,Z5462,Z1966,Z1966⟩,⟨Z2775,Z6381,Z2775,Z2775⟩⟩,⟨⟨Z404,Z4128,(R Z7446 u41 41),Z404⟩,⟨Z1413,Z4927,Z1413,Z1413⟩,⟨(R Z2130 u121 121),Z5662,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u123 Z3032 123),Z6656,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z660,Z4290,(R Z7655 u85 85),Z660⟩,⟨(R u96 Z1599 96),Z5140,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2342 u125 125),Z5834,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3380,(R (R Z6829 u25 25) u89 89),Z3380,Z3380⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4518,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1822,Z5293,Z1822,Z1822⟩,⟨(R u112 Z2479 112),Z6130,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3656,Z7011,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z287,Z3992,(R (R Z7313 u41 41) u75 75),Z287⟩,⟨Z1191,Z4769,Z1191,Z1191⟩,⟨Z2002,Z5498,Z2002,Z2002⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R (R Z6450 u25 25) u85 85) u89 89),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z492,Z4170,(R (R Z7517 u25 25) u89 89),Z492⟩,⟨(R u96 Z1451 96),Z4977,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u122 Z2176 122),Z5730,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u123 Z3086 123),(R (R Z6737 u25 25) u89 89),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z694,Z4342,(R (R Z7707 u25 25) u89 89),Z694⟩,⟨(R u32 Z1639 32),Z5178,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2364 48),Z5868,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3449,Z6869,Z3449,Z3449⟩⟩,⟨⟨Z967,Z4570,Z967,Z967⟩,⟨Z1857,Z5335,Z1857,Z1857⟩,⟨(R u113 Z2551 113),(R Z6236 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3688,Z7086,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3813,(R (R Z7122 u25 25) u89 89),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1025,Z4642,Z1025,Z1025⟩,⟨Z1907,Z5393,Z1907,Z1907⟩,⟨Z2674,(R Z6280 u75 75),Z2674,Z2674⟩⟩,⟨⟨Z340,Z4052,(R (R (R Z7348 u25 25) u75 75) u89 89),Z340⟩,⟨(R u96 Z1229 96),Z4854,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2028,Z5558,Z2028,Z2028⟩,⟨Z2862,(R (R Z6520 u25 25) u89 89),Z2862,Z2862⟩⟩,⟨⟨Z590,Z4216,(R (R (R Z7581 u25 25) u41 41) u89 89),Z590⟩,⟨(R u32 Z1523 32),Z5071,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2249 48),Z5767,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3211,(R Z6770 u75 75),Z3211,Z3211⟩⟩,⟨⟨Z738,Z4406,Z738,Z738⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5221,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2409 48),Z6034,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3519,(R Z6939 u41 41),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z185,Z3860,(R (R Z7191 u25 25) u89 89),Z185⟩,⟨Z1105,Z4718,Z1105,Z1105⟩,⟨Z1945,Z5432,Z1945,Z1945⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6353 u85 85),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z379,Z4090,(R Z7416 u41 41),Z379⟩,⟨(R u122 Z1348 122),Z4911,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u112 Z2065 112),Z5600,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 Z2983 122),(R Z6601 u41 41),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4262,Z7619,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),Z5103,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2287 112),Z5812,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3322,(R (R Z6807 u25 25) u89 89),Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4466,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u3 Z1772 3),Z5261,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2461 48),Z6080,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3615,(R Z6977 u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z262,Z3882,(R Z7250 u41 41),Z262⟩,⟨Z1147,Z4752,Z1147,Z1147⟩,⟨Z1970,Z5471,Z1970,Z1970⟩,⟨Z2780,(R Z6402 u85 85),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z450 65),Z4138,(R (R Z7490 u25 25) u89 89),(R u65 Z450 65)⟩,⟨(R u32 Z1420 32),Z4933,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2135 u121 121),Z5709,(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),Z6714,(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨Z667,Z4302,(R (R Z7689 u25 25) u89 89),Z667⟩,⟨(R u96 Z1603 96),Z5144,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2346 u125 125),Z5846,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3395,(R (R Z6833 u25 25) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z920,Z4534,Z920,Z920⟩,⟨Z1843,Z5305,Z1843,Z1843⟩,⟨(R u112 Z2483 112),Z6140,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3663,(R (R Z7042 u25 25) u89 89),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4000,(R (R Z7320 u75 75) u85 85),(R Z294 u66 66)⟩,⟨(R Z1195 u85 85),Z4774,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2010,Z5506,Z2010,Z2010⟩,⟨Z2816,(R Z6464 u85 85),Z2816,Z2816⟩⟩,⟨⟨Z501,Z4178,Z7526,Z501⟩,⟨(R u96 Z1458 96),Z5014,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u122 Z2182 122),Z5742,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u61 Z3109 61),Z6743,(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨Z703,Z4352,(R (R (R Z7714 u25 25) u41 41) u89 89),Z703⟩,⟨(R u96 Z1645 96),Z5186,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),Z5872,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3455,Z6896,Z3455,Z3455⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4582,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1866,Z5346,Z1866,Z1866⟩,⟨(R u113 Z2555 113),(R (R Z6246 u75 75) u85 85),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3716,Z7091,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3823,Z7133,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1037,Z4662,Z1037,Z1037⟩,⟨Z1920,Z5410,Z1920,Z1920⟩,⟨(R Z2678 u115 115),(R (R Z6307 u25 25) u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R Z347 u67 67),Z4060,(R Z7356 u75 75),(R Z347 u67 67)⟩,⟨(R u96 Z1238 96),Z4874,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2035 48),Z5564,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2867,(R Z6541 u41 41),Z2867,Z2867⟩⟩,⟨⟨(R Z612 u75 75),Z4226,Z7589,(R Z612 u75 75)⟩,⟨(R u32 Z1533 32),Z5082,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2259 48),Z5785,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u123 Z3256 123),(R Z6774 u75 75),(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨Z742,Z4426,Z742,Z742⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5228,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z6041,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3528,Z6950,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3864,Z7209,(R (R Z189 u66 66) u67 67)⟩,⟨Z1121,Z4726,Z1121,Z1121⟩,⟨Z1953,Z5443,Z1953,Z1953⟩,⟨Z2762,Z6361,Z2762,Z2762⟩⟩,⟨⟨Z385,Z4102,(R (R Z7434 u25 25) u89 89),Z385⟩,⟨(R u122 Z1352 122),Z4917,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u112 Z2073 112),Z5624,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 Z2991 122),Z6612,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z648,Z4270,(R (R (R (R Z7636 u25 25) u41 41) u85 85) u89 89),Z648⟩,⟨(R u32 Z1575 32),Z5111,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u61 Z2311 61),Z5816,(R u61 Z2311 61),(R u61 Z2311 61)⟩,⟨Z3333,(R Z6811 u41 41),Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4482,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1812 u115 115),Z5265,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2471 48),Z6088,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3619,(R (R Z6984 u25 25) u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3976,(R Z7294 u75 75),(R (R Z270 u2 2) u5 5)⟩,⟨Z1160,Z4758,Z1160,Z1160⟩,⟨Z1976,Z5478,Z1976,Z1976⟩,⟨Z2784,Z6412,Z2784,Z2784⟩⟩,⟨⟨Z472,Z4148,(R (R (R Z7501 u25 25) u85 85) u89 89),Z472⟩,⟨(R u32 Z1430 32),Z4944,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2164,Z5718,Z2164,Z2164⟩,⟨(R (R Z3073 u58 58) u59 59),Z6721,(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨Z671,Z4318,(R (R Z7693 u25 25) u89 89),Z671⟩,⟨(R u96 Z1607 96),Z5150,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2350 48),Z5852,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3424,Z6843,Z3424,Z3424⟩⟩,⟨⟨Z931,Z4546,Z931,Z931⟩,⟨Z1847,Z5312,Z1847,Z1847⟩,⟨(R u113 Z2507 113),Z6156,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3670,(R (R (R Z7057 u25 25) u75 75) u89 89),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4012,(R Z7324 u75 75),(R Z299 u66 66)⟩,⟨(R Z1200 u85 85),Z4780,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2016,Z5520,Z2016,Z2016⟩,⟨Z2829,(R Z6476 u85 85),Z2829,Z2829⟩⟩,⟨⟨(R Z509 u66 66),Z4188,Z7541,(R Z509 u66 66)⟩,⟨(R u61 Z1482 61),Z5055,(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨(R (R Z2212 u41 41) u59 59),Z5746,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨(R u61 (R u57 Z3117 57) 61),Z6751,(R u61 (R u57 Z3117 57) 61),(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨Z715,Z4366,(R Z7741 u41 41),Z715⟩,⟨(R u96 Z1649 96),Z5193,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2388 112),Z5956,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3464,Z6907,Z3464,Z3464⟩⟩,⟨⟨Z992,Z4594,Z992,Z992⟩,⟨Z1870,Z5365,Z1870,Z1870⟩,⟨Z2628,(R Z6253 u75 75),Z2628,Z2628⟩,⟨Z3756,(R Z7100 u41 41),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3828,Z7147,(R u3 (R u1 Z104 1) 3)⟩,⟨Z1044,Z4690,Z1044,Z1044⟩,⟨Z1925,Z5415,Z1925,Z1925⟩,⟨(R u113 Z2713 113),Z6317,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z352 u67 67),Z4068,(R (R Z7377 u41 41) u75 75),(R Z352 u67 67)⟩,⟨(R u96 Z1245 96),Z4900,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2044 48),Z5581,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2873,Z6569,Z2873,Z2873⟩⟩,⟨⟨Z617,Z4236,Z7593,Z617⟩,⟨(R u96 Z1547 96),Z5092,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2273 112),Z5792,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6795 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z764,Z4436,Z764,Z764⟩,⟨Z1750,Z5239,Z1750,Z1750⟩,⟨(R u112 Z2432 112),(R Z6056 u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3536,(R (R Z6960 u25 25) u89 89),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3874,(R (R (R Z7227 u25 25) u85 85) u89 89),(R u65 Z225 65)⟩,⟨Z1139,Z4734,Z1139,Z1139⟩,⟨Z1957,Z5457,Z1957,Z1957⟩,⟨Z2769,Z6368,Z2769,Z2769⟩⟩,⟨⟨Z392,Z4118,(R (R Z7438 u25 25) u89 89),Z392⟩,⟨(R (R Z1383 u25 25) u59 59),Z4922,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨Z2110,Z5648,Z2110,Z2110⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z6633 u41 41),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z653,Z4280,(R Z7644 u85 85),Z653⟩,⟨(R u32 Z1579 32),Z5127,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2332,Z5830,Z2332,Z2332⟩,⟨Z3373,(R (R (R Z6818 u25 25) u85 85) u89 89),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4502,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,Z5280,Z1818,Z1818⟩,⟨(R u112 Z2475 112),Z6120,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3635,Z6996,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z277,Z3984,(R Z7307 u75 75),Z277⟩,⟨Z1167,Z4763,Z1167,Z1167⟩,⟨Z1993,Z5484,Z1993,Z1993⟩,⟨Z2795,Z6428,Z2795,Z2795⟩⟩,⟨⟨Z486,Z4160,(R (R Z7513 u25 25) u89 89),Z486⟩,⟨(R u96 Z1444 96),Z4955,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2169,Z5724,Z2169,Z2169⟩,⟨(R Z3078 u58 58),Z6726,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z679,Z4332,(R (R Z7700 u25 25) u89 89),Z679⟩,⟨(R u32 Z1633 32),Z5164,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2360 48),Z5864,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3437,Z6857,Z3437,Z3437⟩⟩,⟨⟨Z936,Z4558,Z936,Z936⟩,⟨Z1852,Z5322,Z1852,Z1852⟩,⟨(R u113 Z2517 113),Z6202,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3677,(R (R Z7071 u25 25) u89 89),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z310,Z4022,(R (R (R (R Z7332 u25 25) u75 75) u85 85) u89 89),Z310⟩,⟨(R u32 Z1209 32),Z4802,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2020,Z5538,Z2020,Z2020⟩,⟨(R Z2836 u115 115),(R (R Z6498 u25 25) u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z518,Z4196,Z7557,Z518⟩,⟨(R (R Z1515 u89 89) u125 125),Z5059,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2226,Z5751,Z2226,Z2226⟩,⟨Z3158,Z6758,Z3158,Z3158⟩⟩,⟨⟨Z719,Z4382,Z7770,Z719⟩,⟨(R u96 Z1653 96),Z5211,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,Z5996,Z2401,Z2401⟩,⟨Z3491,(R Z6919 u75 75),Z3491,Z3491⟩⟩,⟨⟨Z1005,Z4606,Z1005,Z1005⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5373,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2648,(R Z6261 u75 75),Z2648,Z2648⟩,⟨Z3760,(R Z7108 u85 85),Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33038 ok33038)
