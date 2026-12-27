import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s27809 : Store4 := (node (node (node (node (node (node (lf 319503) (lf 7379535385880762466334) (lf 319503) (lf 319503)) (node (lf 9002857885867424759956) (lf 882794047583322132) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 801725399422943246) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69827243729007) (lf 8781532982476628590642) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 116560313385109) (lf 8855355984270085161004) (lf 116560313385109) (lf 116560313385109)) (node (lf 12685058205) (lf 1098968479837356068) (lf 12685058205) (lf 12685058205)) (node (lf 8191345281055680184474) (lf 1126027458379579406) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3473729) (lf 9003083092232709718120) (lf 3473729) (lf 3473729))) (node (node (lf 1319069) (lf 8043708259921224646714) (lf 1319069) (lf 1319069)) (node (lf 14362935495) (lf 1044943972181000225) (lf 14362935495) (lf 14362935495)) (node (lf 66527500509225) (lf 8781397861293667696666) (lf 66527500509225) (lf 66527500509225)) (lf 6346391609265000529936)) (node (node (lf 7449485359) (lf 10805583886) (lf 7449485359) (lf 7449485359)) (node (lf 131405666967751) (lf 9002704739286475030540) (lf 131405666967751) (lf 131405666967751)) (node (lf 68177573347380) (lf 7748524313849688014884) (lf 68177573347380) (lf 68177573347380)) (lf 6346436651858344083484))) (node (node (node (lf 1155085) (lf 9298086841542593069086) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 747682209196195866) (lf 135801968418983) (lf 135801968418983)) (node (lf 14967038163) (lf 1044925280483049486) (lf 14967038163) (lf 14967038163)) (node (lf 1056895) (lf 9002956961756329164850) (lf 1056895) (lf 1056895))) (node (node (lf 1515673) (lf 9298276000423524368428) (lf 1515673) (lf 1515673)) (node (lf 12819292335) (lf 945847186716147745) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 6567779561946705330196) (lf 16980353237) (lf 16980353237)) (lf 3424597)) (node (node (lf 3154452519) (lf 9150503904843137646664) (lf 3154452519) (lf 3154452519)) (node (lf 15638012103) (lf 1157560357721391178) (lf 15638012103) (lf 15638012103)) (node (lf 7583932461) (lf 8781532969282489057306) (lf 7583932461) (lf 7583932461)) (lf 8855211853688846254096)) (node (node (lf 130854635823270) (lf 738678858970333196) (lf 130854635823270) (lf 130854635823270)) (node (lf 5436448785) (lf 7748380185467472363532) (lf 5436448785) (lf 5436448785)) (node (lf 567519531733008438) (lf 9224317882944665042980) (lf 567519531733008438) (lf 567519531733008438)) (lf 7822230220953321111580))) (node (node (node (lf 2080514063) (lf 9297996775047603634216) (lf 2080514063) (lf 2080514063)) (node (lf 12416639129) (lf 1044919784603189274) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 891810587452260366) (lf 8120901657) (lf 8120901657)) (node (lf 3440913) (lf 8781596042767016542276) (lf 3440913) (lf 3440913))) (node (node (lf 14698143899) (lf 9150539919346505515054) (lf 14698143899) (lf 14698143899)) (node (lf 1548473) (lf 891810593559330866) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 8560090972305744085012) (lf 14967070927) (lf 14967070927)) (lf 3482023)) (node (node (lf 128104447402149) (lf 9298276018015710412876) (lf 128104447402149) (lf 128104447402149)) (node (lf 119860593524939) (lf 1157559260625666158) (lf 119860593524939) (lf 119860593524939)) (node (lf 132507191861423) (lf 9076843004048964386842) (lf 132507191861423) (lf 132507191861423)) (lf 5829873772398985314328)) (node (node (lf 11879686289) (lf 88520618311694) (lf 11879686289) (lf 11879686289)) (node (lf 5772050515) (lf 9002893890470824935436) (lf 5772050515) (lf 5772050515)) (node (lf 113643749955258445950943320) (lf 7305793449980110340134) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 8043744272225569259548))) (node (node (node (lf 11879456909) (lf 7527055302971760164908) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558541550665754) (lf 1157522971775352868) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626341195803) (lf 1044943972181000206) (lf 67626341195803) (lf 67626341195803)) (node (lf 3408159) (lf 9076743949046417866822) (lf 3408159) (lf 3408159))) (node (node (lf 1302559) (lf 8043618185729653817398) (lf 1302559) (lf 1302559)) (node (lf 5637767237) (lf 1157536168062566468) (lf 5637767237) (lf 5637767237)) (node (lf 1827033) (lf 6567779565245240213530) (lf 1827033) (lf 1827033)) (lf 3359103)) (node (node (lf 3020201997) (lf 9371927891819419615318) (lf 3020201997) (lf 3020201997)) (node (lf 8117504253868195217548) (lf 1044912086343335948) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007251) (lf 7231925407792333471780) (lf 2007251) (lf 2007251)) (lf 6198817663272125448220)) (node (node (lf 64325255864371) (lf 141300800765966) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 9224416948942327840780) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114833147) (lf 8560199068592405823526) (lf 17114833147) (lf 17114833147)) (lf 7600842271570151194654)))) (node (node (node (node (lf 13490135185) (lf 7896044219945569435678) (lf 13490135185) (lf 13490135185)) (node (lf 1499191) (lf 909815645347594260) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 945840589646282766) (lf 1761367) (lf 1761367)) (node (lf 115457138711704186634747966) (lf 7453376416366379712562) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14429905049) (lf 8855364991469339918380) (lf 14429905049) (lf 14429905049)) (node (lf 4228341807) (lf 1157562554194542628) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 1126035154961088526) (lf 6241869909) (lf 6241869909)) (lf 3375433)) (node (node (lf 29140078370853) (lf 8855401027962940342330) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 1098987171535028294) (lf 57729259987013) (lf 57729259987013)) (node (lf 65977744687144) (lf 7231925402294775332890) (lf 65977744687144) (lf 65977744687144)) (lf 7526983229984559317008)) (node (node (lf 4228243471) (lf 141301337702433) (lf 4228243471) (lf 4228243471)) (node (lf 8781650092566125297862) (lf 7231862344203410636812) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104933028053) (lf 9076689887159191650340) (lf 139104933028053) (lf 139104933028053)) (lf 6862963500321660567580))) (node (node (node (lf 42334217805837) (lf 9150566932148176764958) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655861) (lf 882794047985975322) (lf 3825655861) (lf 3825655861)) (node (lf 16577716439) (lf 1125990074983677966) (lf 16577716439) (lf 16577716439)) (node (lf 2105599) (lf 9224471013028577312818) (lf 2105599) (lf 2105599))) (node (node (lf 50029859676187) (lf 7896026214343152943150) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325167) (lf 1071947978161569825) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 7748371182666264117268) (lf 6376087639) (lf 6376087639)) (lf 3391835)) (node (node (lf 100067236446375) (lf 8855419050058031251528) (lf 100067236446375) (lf 100067236446375)) (node (lf 15638012101) (lf 1098993768604794962) (lf 15638012101) (lf 15638012101)) (node (lf 7516815404) (lf 7748524308352129875994) (lf 7516815404) (lf 7516815404)) (lf 7600896307069098344464)) (node (node (lf 3288719377) (lf 1157516373094875148) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 9224119711366920847372) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672215) (lf 9224443983734231646244) (lf 140204444672215) (lf 140204444672215)) (lf 7822257242551085383708))) (node (node (node (lf 43433863553039) (lf 9371846801737359360040) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622825) (lf 1157555956453589018) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 1098976173398310926) (lf 14564384921) (lf 14564384921)) (node (lf 3408153) (lf 8781695121958818873412) (lf 3408153) (lf 3408153))) (node (node (lf 33537051025429) (lf 9150666020136072118318) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515697) (lf 945853783786012705) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 7748524305053594992660) (lf 14967038111) (lf 14967038111)) (lf 3408249)) (node (node (lf 15637749927) (lf 9298239990318203011150) (lf 15637749927) (lf 15637749927)) (node (lf 5167996997) (lf 1157560360539963508) (lf 5167996997) (lf 5167996997)) (node (lf 131957436039342) (lf 9224470999834437779482) (lf 131957436039342) (lf 131957436039342)) (lf 6862900447727854010392)) (node (node (lf 16174686353) (lf 141297579147278) (lf 16174686353) (lf 16174686353)) (node (lf 14698602707) (lf 7748524300655548481548) (lf 14698602707) (lf 14698602707)) (node (lf 9445854497302812360920) (lf 8781532975879558823974) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 9371927859933582409756))) (node (node (node (lf 46731190542357) (lf 9371729710346070769708) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029082) (lf 891802896977936420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072629275) (lf 1126008766681628686) (lf 67626072629275) (lf 67626072629275)) (node (lf 3506473) (lf 9003083073541012045894) (lf 3506473) (lf 3506473))) (node (node (lf 10551816850933027127310) (lf 9371864823832450269238) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 13691846853) (lf 1157540566109143108) (lf 13691846853) (lf 13691846853)) (node (lf 1810649) (lf 7748371185964799000602) (lf 1810649) (lf 1810649)) (lf 3473791)) (node (node (lf 3020201997) (lf 9298276023513268551766) (lf 3020201997) (lf 3020201997)) (node (lf 44535523139655) (lf 1125976880843964428) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023603) (lf 8560090981101837107236) (lf 2023603) (lf 2023603)) (lf 6715326497336932417564)) (node (node (lf 64324987412501) (lf 141303216979982) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530389) (lf 693635708220506126) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144052860663316666) (lf 9224281855247157641254) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 9297942726354516951070)))) (node (node (node (node (lf 13423018128) (lf 9297996769550045495326) (lf 13423018128) (lf 13423018128)) (node (lf 65424633258023) (lf 1098966829697499156) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003847) (lf 1107970178647539726) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578889967) (lf 9002902918560800620594) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 14362787992) (lf 9298113870836938735660) (lf 14362787992) (lf 14362787992)) (node (lf 4228309023) (lf 882796790993436705) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 7231817312605183361044) (lf 6241820749) (lf 6241820749)) (lf 3490121)) (node (node (lf 3490021413) (lf 9150566947541339553850) (lf 3490021413) (lf 3490021413)) (node (lf 12101532535098593321030) (lf 1157560357452955718) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 136904835670185) (lf 8781451904489196240922) (lf 136904835670185) (lf 136904835670185)) (lf 9150296708473952649232)) (node (node (lf 91277957943850287122137102) (lf 137449759055994) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978771065200838) (lf 8560027917512914272268) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1135043461982617780) (lf 8781559996377811468324) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 9371720694350722990108))) (node (node (node (lf 11611021453) (lf 9298239963929923944478) (lf 11611021453) (lf 11611021453)) (node (lf 3825639465) (lf 891801247240732698) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 909818389160312846) (lf 5973401673) (lf 5973401673)) (node (lf 3416479) (lf 8781541999571487998020) (lf 3416479) (lf 3416479))) (node (node (lf 49481915793435) (lf 8043618181331607306286) (lf 49481915793435) (lf 49481915793435)) (node (lf 1056831) (lf 1157559255793827878) (lf 1056831) (lf 1056831)) (node (lf 6376054863) (lf 6567788569145960087572) (lf 6376054863) (lf 6376054863)) (lf 3440993)) (node (node (lf 1384489) (lf 8855365009061525962828) (lf 1384489) (lf 1384489)) (node (lf 49483258363979) (lf 1157562557281550418) (lf 49483258363979) (lf 49483258363979)) (node (lf 69826572574767) (lf 9076689881661633511450) (lf 69826572574767) (lf 69826572574767)) (lf 7600977371862391160848)) (node (node (lf 3288670225) (lf 891801246301208588) (lf 3288670225) (lf 3288670225)) (node (lf 14027432137) (lf 7748434228663000907788) (lf 14027432137) (lf 14027432137)) (node (lf 140204310192311) (lf 7231925408891845099558) (lf 140204310192311) (lf 140204310192311)) (lf 9150422815860589019164))) (node (node (node (lf 43433863667727) (lf 9150548923247225389096) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228341811) (lf 1157560354500165658) (lf 4228341811) (lf 4228341811)) (node (lf 1794139) (lf 945863679390810126) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 9224471022924181962820) (lf 3522841) (lf 3522841))) (node (node (lf 85837127663781805736280076) (lf 9372062977818008420398) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105521) (lf 1157555958064201778) (lf 2105521) (lf 2105521)) (node (lf 778321) (lf 8781596016378737475604) (lf 778321) (lf 778321)) (lf 3506553)) (node (node (lf 3959808045) (lf 9372081009808703979598) (lf 3959808045) (lf 3959808045)) (node (lf 5436448837) (lf 693631310173945868) (lf 5436448837) (lf 5436448837)) (node (lf 7584211049) (lf 7305658340891777351716) (lf 7584211049) (lf 7584211049)) (lf 9150296712871999160344)) (node (node (lf 3624304691) (lf 141298384551950) (lf 3624304691) (lf 3624304691)) (node (lf 64327403610195) (lf 9076689873965052117004) (lf 64327403610195) (lf 64327403610195)) (node (lf 9445854496202495295672) (lf 7453376409769309945894) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 9372080982320913285148))) (node (node (node (lf 46182978224149) (lf 9297969755648862617644) (lf 46182978224149) (lf 46182978224149)) (node (lf 4094124061) (lf 945846092506480676) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439131) (lf 1107996566926999566) (lf 121510733439131) (lf 121510733439131)) (node (lf 3391797) (lf 8560235117180634153034) (lf 3391797) (lf 3391797))) (node (node (lf 14966579355) (lf 9372026953419035902006) (lf 14966579355) (lf 14966579355)) (node (lf 47834058006599) (lf 1107993271278157892) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777825) (lf 9076536759274302636058) (lf 1777825) (lf 1777825)) (lf 6346364587667236257808)) (node (node (lf 103365905588388) (lf 9372026973210245202010) (lf 103365905588388) (lf 103365905588388)) (node (lf 61028197556295) (lf 9002677717688710758412) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007157) (lf 7453367401470543560740) (lf 2007157) (lf 2007157)) (lf 7600770212876601507868)) (node (node (lf 103915996995733) (lf 141303753916430) (lf 103915996995733) (lf 103915996995733)) (node (lf 117112149942421) (lf 891794094777597966) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615709) (lf 9224317884044176670758) (lf 8389615709) (lf 8389615709)) (lf 7822230222052832739358)))) (node (node (node (node (lf 1269901) (lf 8043699237328807100446) (lf 1269901) (lf 1269901)) (node (lf 12416639155) (lf 738675003700289562) (lf 12416639155) (lf 12416639155)) (node (lf 119311441748167) (lf 882795691481792526) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445881521099733975230) (lf 9002920932959310135346) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10330573028833030774804) (lf 9371927868729675431980) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341855) (lf 891803996489564198) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 9002704743684521541652) (lf 8389369885) (lf 8389369885)) (lf 3490127)) (node (node (lf 12080971941) (lf 9298239979323086733370) (lf 12080971941) (lf 12080971941)) (node (lf 128106595147973) (lf 1044946175029739594) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355079848104) (lf 7305793443383040573466) (lf 136355079848104) (lf 136355079848104)) (lf 6862963493724590800912)) (node (node (lf 1071961176731410598) (lf 1157506477490077708) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7583965263) (lf 6567788564747913576460) (lf 7583965263) (lf 7583965263)) (node (lf 66528440148023) (lf 8560235096289913225252) (lf 66528440148023) (lf 66528440148023)) (lf 7600842270470639566876))) (node (node (node (lf 13758734477) (lf 7379517376979811090472) (lf 13758734477) (lf 13758734477)) (node (lf 8120639529) (lf 1157536165243994138) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 1098969576328445966) (lf 8120901717) (lf 8120901717)) (node (lf 3547567) (lf 8781560013969997512772) (lf 3547567) (lf 3547567))) (node (node (lf 120407194837147) (lf 8855355985369596788782) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 882803388063301665) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 8781397857995132813332) (lf 6375989279) (lf 6375989279)) (lf 3539297)) (node (node (lf 10920940896786848227364) (lf 9298140910026889052236) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 120410416455883) (lf 1126027460996972648) (lf 120410416455883) (lf 120410416455883)) (node (lf 69276749652014) (lf 9076743924857162055706) (lf 69276749652014) (lf 69276749652014)) (lf 8855364976076177129488)) (node (node (lf 11879702697) (lf 1157552656979132428) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 7453367388276404027404) (lf 16174948497) (lf 16174948497)) (node (lf 66528440393817) (lf 8560090982201348735014) (lf 66528440393817) (lf 66528440393817)) (lf 8043699236229295472668))) (node (node (node (lf 10035389081661512728588) (lf 9371927866530652176424) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 3959840795) (lf 747687706754334756) (lf 3959840795) (lf 3959840795)) (node (lf 52232909905995) (lf 1107993268392067086) (lf 52232909905995) (lf 52232909905995)) (node (lf 3473693) (lf 9224281872839343685702) (lf 3473693) (lf 3473693))) (node (node (lf 8117288054694580748428) (lf 8855419039062914973748) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 46734412161093) (lf 891820483057057825) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056857) (lf 9003083046053221351444) (lf 1056857) (lf 1056857)) (lf 3416479)) (node (node (lf 475182) (lf 9298276022413756923988) (lf 475182) (lf 475182)) (node (lf 112713566560397) (lf 882782497342078988) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153054011731607728) (lf 8781397866791225835556) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 8855419023669752184856)) (node (node (lf 12550856883) (lf 141300398063630) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 8781596011980690964492) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727731871803) (lf 9002902911963730853926) (lf 68727731871803) (lf 68727731871803)) (lf 8043555122140730982430))) (node (node (node (lf 117110136348821) (lf 9297996777246626889772) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009373) (lf 1071946878649925665) (lf 4094009373) (lf 4094009373)) (node (lf 120410684874907) (lf 1098993765584617486) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522875) (lf 9003056058540317540434) (lf 3522875) (lf 3522875))) (node (node (lf 270365) (lf 9298059835337991585850) (lf 270365) (lf 270365)) (node (lf 47284235075655) (lf 945864778902454305) (lf 47284235075655) (lf 47284235075655)) (node (lf 1908841) (lf 7305658335394219212826) (lf 1908841) (lf 1908841)) (lf 6862891436130552741904)) (node (node (lf 846773498580074636) (lf 9298276037806919712880) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197556239) (lf 7231817308207136849932) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727329169461) (lf 9002893903664964468772) (lf 68727329169461) (lf 68727329169461)) (lf 8855148809891132719132)) (node (node (lf 134702859460757) (lf 738678859507204116) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330671253) (lf 1098959680723648526) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792889672658288700) (lf 9224443984833743274022) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9297969747952281223198))))) (node (node (node (node (node (lf 581647) (lf 7527109338470707314718) (lf 581647) (lf 581647)) (node (lf 9002839869819446395028) (lf 1157532866306408468) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 882790193923571726) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69827243728959) (lf 9002893911361545863218) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 116560313417877) (lf 9150503889449974857772) (lf 116560313417877) (lf 116560313417877)) (node (lf 12684992669) (lf 1157559255659610148) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675162) (lf 1108016358136594446) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3506497) (lf 9224471042715391262824) (lf 3506497) (lf 3506497))) (node (node (lf 1319065) (lf 8855364999165921312826) (lf 1319065) (lf 1319065)) (node (lf 14362984647) (lf 1044943973859000390) (lf 14362984647) (lf 14362984647)) (node (lf 65978214719560) (lf 9002758790178584969242) (lf 65978214719560) (lf 65978214719560)) (lf 6420178585559972954128)) (node (node (lf 4228243495) (lf 88521021857818) (lf 4228243495) (lf 4228243495)) (node (lf 122609439695047) (lf 9224065668171392303116) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980549845) (lf 8560181053094384680996) (lf 16980549845) (lf 16980549845)) (lf 6862945485923151052828))) (node (node (node (lf 24740957921293) (lf 8043735266125826129950) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819292327) (lf 801729254693158938) (lf 12819292327) (lf 12819292327)) (node (lf 14430134471) (lf 1071946878649925646) (lf 14430134471) (lf 14430134471)) (node (lf 1056893) (lf 9224317890641246437426) (lf 1056893) (lf 1056893))) (node (node (lf 1777817) (lf 9372062976718496792620) (lf 1777817) (lf 1777817)) (node (lf 12819292319) (lf 945847192018108454) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 7231862348601457147924) (lf 14832803997) (lf 14832803997)) (lf 3359063)) (node (node (lf 3691372583) (lf 9371864833728054919240) (lf 3691372583) (lf 3691372583)) (node (lf 128107132035269) (lf 1157562556744679498) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389238829) (lf 9002893898167406329882) (lf 8389238829) (lf 8389238829)) (lf 9297933711458680799248)) (node (node (lf 1450033) (lf 1157515273583230988) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 8560036924712169029644) (lf 7583965257) (lf 7583965257)) (node (lf 65978684325942) (lf 8781695104366632828964) (lf 65978684325942) (lf 65978684325942)) (lf 8043591149838238384156))) (node (node (node (lf 3154255887) (lf 9371783751342576058408) (lf 3154255887) (lf 3154255887)) (node (lf 16711622839) (lf 1157552657918656538) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 909824986230177806) (lf 14564384981) (lf 14564384981)) (node (lf 3457297) (lf 9002956971651933814852) (lf 3457297) (lf 3457297))) (node (node (lf 981886983952629915) (lf 9371900848231422787630) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548465) (lf 1157533967831318578) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 8781451901190661357588) (lf 14967070879) (lf 14967070879)) (lf 3506545)) (node (node (lf 11879653543) (lf 9372062994310682837068) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 1157560360137310318) (lf 1679437) (lf 1679437)) (node (lf 140203773255855) (lf 9224416956638909235226) (lf 140203773255855) (lf 140203773255855)) (lf 6862891440528599253016)) (node (node (lf 16174686381) (lf 84664610144270) (lf 16174686381) (lf 16174686381)) (node (lf 6040485971) (lf 9076680866765797359628) (lf 6040485971) (lf 6040485971)) (node (lf 113643749955258445950812216) (lf 7453367402570055188518) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8855419025868775440412))) (node (node (node (lf 936845490254913676) (lf 7600842279266732589100) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 103916399648923) (lf 882795691481792545) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626072694859) (lf 1071965570347876366) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522847) (lf 9224317901636362715206) (lf 3522847) (lf 3522847))) (node (node (lf 34636696870927) (lf 9297996782744185028662) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111747322053) (lf 945863679390810145) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827025) (lf 7231862351899992031258) (lf 1827025) (lf 1827025)) (lf 3383707)) (node (node (lf 368677) (lf 9150666042126304673878) (lf 368677) (lf 368677)) (node (lf 990906280989769868) (lf 1071933684510212108) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007219) (lf 7305712384087305895972) (lf 2007219) (lf 2007219)) (lf 6346391615862070296604)) (node (node (lf 33538661834789) (lf 115459526115342) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762089264516544363790356) (lf 9003083041655174840332) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114816731) (lf 8781559997477323096102) (lf 17114816731) (lf 17114816731)) (lf 8043564129339985739806)))) (node (node (node (node (lf 13490266257) (lf 8043618172535514284062) (lf 13490266257) (lf 13490266257)) (node (lf 65424767508531) (lf 945844442366623764) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426915254355) (lf 1044919782924828686) (lf 65426915254355) (lf 65426915254355)) (node (lf 115457138711704186634616894) (lf 7748524321546269409330) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14429905055) (lf 9298086849239174463532) (lf 14429905055) (lf 14429905055)) (node (lf 4228341791) (lf 801731996492808225) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 6051225691885624573972) (lf 6241869901) (lf 6241869901)) (lf 3408201)) (node (node (lf 28590255439909) (lf 9298122885732774887482) (lf 28590255439909) (lf 28590255439909)) (node (lf 57729796874311) (lf 1157559257941311558) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803273) (lf 7305712378589747757082) (lf 136905372803273) (lf 136905372803273)) (lf 7600770206279531741200)) (node (node (lf 7449600047) (lf 141302814277665) (lf 7449600047) (lf 7449600047)) (node (lf 999913480378728646) (lf 7305649320498383061004) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 139104933028021) (lf 9224263839749136498724) (lf 139104933028021) (lf 139104933028021)) (lf 8043555121041219354652))) (node (node (node (lf 41784394776589) (lf 9298140884738121613342) (lf 41784394776589) (lf 41784394776589)) (node (lf 3825655849) (lf 882790198017556506) (lf 3825655849) (lf 3825655849)) (node (lf 16577650887) (lf 801731996492808206) (lf 16577650887) (lf 16577650887)) (node (lf 2105597) (lf 7453376426261984362564) (lf 2105597) (lf 2105597))) (node (node (lf 50031738724379) (lf 9150404811357684154414) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325151) (lf 1157555957258895398) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 9002749779680795328532) (lf 6376087631) (lf 6376087631)) (lf 3539291)) (node (node (lf 11678318759) (lf 9372026963314640552008) (lf 11678318759) (lf 11678318759)) (node (lf 8560262142083443769540) (lf 1098993766457311314) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8322121772) (lf 8560181047596826542106) (lf 8322121772) (lf 8322121772)) (lf 8043618164838932889616)) (node (node (lf 7583703087) (lf 801729253753634828) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 7231925394598193938444) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672183) (lf 9076897052742051069988) (lf 140204444672183) (lf 140204444672183)) (lf 7896044218846057807900))) (node (node (node (lf 3154370575) (lf 9371864816135868874792) (lf 3154370575) (lf 3154370575)) (node (lf 1531963) (lf 1098966830100152346) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 1125997771565187086) (lf 14564368585) (lf 14564368585)) (node (lf 3424537) (lf 9224416979728653418564) (lf 3424537) (lf 3424537))) (node (node (lf 51129237069845) (lf 9298239972726016966702) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515681) (lf 945853789087875122) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 8781541973183208931348) (lf 14966972575) (lf 14966972575)) (lf 3424633)) (node (node (lf 11879653541) (lf 9372026966613175435342) (lf 11879653541) (lf 11879653541)) (node (lf 42336231399437) (lf 1157562559563251828) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788145326) (lf 9224480007033692536858) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 7600770210677578252312)) (node (node (lf 1466419) (lf 90162369667086) (lf 1466419) (lf 1466419)) (node (lf 119861130461395) (lf 8560181039900245147660) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445854497302812360888) (lf 9002893904764476096550) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 9298239962830412316700))) (node (node (node (lf 46732801155093) (lf 7822230229749414133804) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004373065261210) (lf 891802894830452772) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608357357961242) (lf 945866977925742606) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522857) (lf 9224444002425929318470) (lf 3522857) (lf 3522857))) (node (node (lf 10551960966121102983182) (lf 8855419040162426601526) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 14228717765) (lf 1157552660737228868) (lf 14228717765) (lf 14228717765)) (node (lf 2105565) (lf 8560027925209495666714) (lf 2105565) (lf 2105565)) (lf 3506559)) (node (node (lf 97318390243469) (lf 9372081014206750490710) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028331806795) (lf 6051198665889813790732) (lf 61028331806795) (lf 61028331806795)) (node (lf 2056403) (lf 8781451909986754379812) (lf 2056403) (lf 2056403)) (lf 6862900449926877265948)) (node (node (lf 64325524299797) (lf 134151224066062) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510330785989) (lf 738671705165299726) (lf 121510330785989) (lf 121510330785989)) (node (lf 2072701) (lf 8560235097389424853030) (lf 2072701) (lf 2072701)) (lf 6862999530218191224862)))) (node (node (node (node (lf 13423149200) (lf 9371783745845017919518) (lf 13423149200) (lf 13423149200)) (node (lf 65425170161703) (lf 1157559254585868308) (lf 65425170161703) (lf 65425170161703)) (node (lf 65427317907527) (lf 1125984577425457166) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204578824415) (lf 9224263847445717893170) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 117659959279768) (lf 9371900847131911159852) (lf 117659959279768) (lf 117659959279768)) (node (lf 8523341879) (lf 882796795087323174) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 7305604288900155785236) (lf 8389369941) (lf 8389369941)) (lf 3539273)) (node (node (lf 99517413531813) (lf 9298140900131284402234) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101532535098593321028) (lf 1126008769299300422) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 136355549880520) (lf 9002812833374113513498) (lf 136355549880520) (lf 136355549880520)) (lf 9297870661063897497616)) (node (node (lf 131403519221927) (lf 76968028651532) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978770998051014) (lf 8781388846397831544844) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023543) (lf 9002920925262728740900) (lf 2023543) (lf 2023543)) (lf 6715398554930970476572))) (node (node (node (lf 13758505101) (lf 9372026940224896368670) (lf 13758505101) (lf 13758505101)) (node (lf 3825639449) (lf 891797397272313882) (lf 3825639449) (lf 3825639449)) (node (lf 8120901719) (lf 945847186716147726) (lf 8120901719) (lf 8120901719)) (node (lf 3449251) (lf 9002902928456405270596) (lf 3449251) (lf 3449251))) (node (node (lf 49481915809819) (lf 9297996778346138517550) (lf 49481915809819) (lf 49481915809819)) (node (lf 466993) (lf 1157560355305472038) (lf 466993) (lf 466993)) (node (lf 8523604055) (lf 7305658332095684329492) (lf 8523604055) (lf 8523604055)) (lf 3473761)) (node (node (lf 57727112241189) (lf 9371900864724097204300) (lf 57727112241189) (lf 57727112241189)) (node (lf 5235114059) (lf 1157555961688080488) (lf 5235114059) (lf 5235114059)) (node (lf 62129856700463) (lf 9224263834251578359834) (lf 62129856700463) (lf 62129856700463)) (lf 8043699229632225706000)) (node (node (lf 7583703081) (lf 1157536164304470028) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 8560090967907697573900) (lf 14027432081) (lf 14027432081)) (node (lf 1144050661371592886) (lf 7305712385186817523750) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9297996768450533867548))) (node (node (node (lf 1187857) (lf 8855419032465845207080) (lf 1187857) (lf 1187857)) (node (lf 4228341787) (lf 1125988427864424474) (lf 4228341787) (lf 4228341787)) (node (lf 51133398278219) (lf 1044942872669356046) (lf 51133398278219) (lf 51133398278219)) (node (lf 3375389) (lf 7748542346939895201862) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736230924) (lf 9372080992216517935150) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105505) (lf 1157559256599134258) (lf 2105505) (lf 2105505)) (node (lf 761945) (lf 9002956945263654748180) (lf 761945) (lf 761945)) (lf 3539321)) (node (node (lf 3892690988) (lf 9150666041026793046100) (lf 3892690988) (lf 3892690988)) (node (lf 5167947789) (lf 738667307118739468) (lf 5167947789) (lf 5167947789)) (node (lf 7584161873) (lf 7453232293481722200100) (lf 7584161873) (lf 7584161873)) (lf 9297870665461944008728)) (node (node (lf 3892740147) (lf 97867339808782) (lf 3892740147) (lf 3892740147)) (node (lf 51132995625029) (lf 9224263826554996965388) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 7748524314949199642662) (lf 2056315) (lf 2056315)) (lf 6862945487022662680606))) (node (node (node (lf 46182978256917) (lf 9371765739143089799212) (lf 46182978256917) (lf 46182978256917)) (node (lf 8389107771) (lf 945846090358997028) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139083) (lf 1126010965704917006) (lf 138003542139083) (lf 138003542139083)) (node (lf 3359031) (lf 9002956974950468698186) (lf 3359031) (lf 3359031))) (node (node (lf 999903581619609754) (lf 9298276005921082507318) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 5302198343) (lf 1157560357318737988) (lf 5302198343) (lf 5302198343)) (node (lf 2105553) (lf 9224110711864247484442) (lf 2105553) (lf 2105553)) (lf 5829873768000938803216)) (node (node (lf 96768634421388) (lf 9298276025712291807322) (lf 96768634421388) (lf 96768634421388)) (node (lf 43435743043599) (lf 9224038646573628030988) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867093) (lf 7748515306650433257508) (lf 68727597867093) (lf 68727597867093)) (lf 7822131141761518780444)) (node (node (lf 99517816152213) (lf 137449758998542) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 909808493555515406) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389615677) (lf 9003056034351061729318) (lf 8389615677) (lf 8389615677)) (lf 8043591150937750011934)))) (node (node (node (node (lf 1663117) (lf 8043708244528061857822) (lf 1663117) (lf 1663117)) (node (lf 12416639143) (lf 1157515274522755098) (lf 12416639143) (lf 12416639143)) (node (lf 14564384979) (lf 891802890870751246) (lf 14564384979) (lf 14564384979)) (node (lf 9445881521099197104318) (lf 9076707909254282559538) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1261056277933719577) (lf 9150666019036560490540) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819325111) (lf 891803994342080550) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 9076491719979493965844) (lf 14832853205) (lf 14832853205)) (lf 3539279)) (node (node (lf 12081004709) (lf 9372026955618059157562) (lf 12081004709) (lf 12081004709)) (node (lf 13490512069) (lf 1157552661139882058) (lf 13490512069) (lf 13490512069)) (node (lf 1117024664621220008) (lf 7453367395972985421850) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 7527046280379342618640)) (node (node (lf 130853696299174) (lf 693631310643806220) (lf 130853696299174) (lf 130853696299174)) (node (lf 5436465169) (lf 7231871351402665394188) (lf 5436465169) (lf 5436465169)) (node (lf 69826975031351) (lf 8781596025174830497828) (lf 69826975031351) (lf 69826975031351)) (lf 8043564128240474112028))) (node (node (node (lf 112710479126669) (lf 8855256902879259574312) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639513) (lf 1157540563290570778) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 1107976775717404686) (lf 5973385241) (lf 5973385241)) (node (lf 3383707) (lf 9002920942854914785348) (lf 3383707) (lf 3383707))) (node (node (lf 12550643867) (lf 8855364992568851546158) (lf 12550643867) (lf 12550643867)) (node (lf 1564849) (lf 882803394304573490) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 9002758786880050085908) (lf 8523603999) (lf 8523603999)) (lf 3375473)) (node (node (lf 97318121824421) (lf 9150666036628746534988) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893214411) (lf 1157562558757945448) (lf 13893214411) (lf 13893214411)) (node (lf 61580100878382) (lf 9224317877447106904090) (lf 61580100878382) (lf 61580100878382)) (lf 9298140877041540218896)) (node (node (lf 11879702673) (lf 1157555955514064908) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 7748515293456293724172) (lf 1728595) (lf 1728595)) (node (lf 66528440393785) (lf 8781451911086266007590) (lf 66528440393785) (lf 66528440393785)) (lf 9371864809538799108124))) (node (node (node (lf 82209907429036952849072140) (lf 9372026945722454507560) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8254873651) (lf 1157516374705487908) (lf 8254873651) (lf 8254873651)) (node (lf 67626341195859) (lf 1126007667169984526) (lf 67626341195859) (lf 67626341195859)) (node (lf 3490077) (lf 8560235114981610897478) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615939732) (lf 9150666023434607001652) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 46184589230149) (lf 891820487016497220) (lf 46184589230149) (lf 46184589230149)) (node (lf 729121) (lf 9224443974938138624020) (lf 729121) (lf 729121)) (lf 3473789)) (node (node (lf 1417261) (lf 9372081013107238862932) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 891789696731037708) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153054011328954544) (lf 9002758795676143108132) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 9298239960631389061144)) (node (node (lf 102266796671155) (lf 108862456250382) (lf 102266796671155) (lf 102266796671155)) (node (lf 64327135158293) (lf 9002956940865608237068) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827243499579) (lf 9076689888258703278118) (lf 69827243499579) (lf 69827243499579)) (lf 9371720695450234617886))) (node (node (node (lf 98966516727957) (lf 9371783753541599313964) (lf 98966516727957) (lf 98966516727957)) (node (lf 8389107757) (lf 1071946879925600292) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855771) (lf 1108000964973576206) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375425) (lf 9003083080138081812562) (lf 3375425) (lf 3375425))) (node (node (lf 270361) (lf 9371846811632964010042) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 945864784204152902) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 7453232287984164061210) (lf 66528037642313) (lf 66528037642313)) (lf 7526974222785304559632)) (node (node (lf 1433647) (lf 9372063014101892137072) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 7305604284502109274124) (lf 61028197523471) (lf 61028197523471)) (node (lf 68177774944340) (lf 9076680879959936892964) (lf 68177774944340) (lf 68177774944340)) (lf 9150296715071022415900)) (node (node (lf 134702322458773) (lf 1157515274120101908) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1125981278890524686) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153060609606779068) (lf 7305793456577180106802) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 6863008537417445982238))))) (node (node (node (node (node (lf 581671) (lf 7600896314765679738910) (lf 581671) (lf 581671)) (node (lf 9002857884217955877012) (lf 891801246838079508) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 891797393312530446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975227999) (lf 9076680887656518287410) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12282224793) (lf 9298077842039919706156) (lf 12282224793) (lf 12282224793)) (node (lf 9298010295745849426076) (lf 1157560355171254308) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9224371956933029609626) (lf 1126030756914511886) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522881) (lf 9224471046013926146158) (lf 3522881) (lf 3522881))) (node (node (lf 1319057) (lf 8043735281518988918842) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 1157552660871446598) (lf 1646665) (lf 1646665)) (node (lf 65978214719528) (lf 9076545766473557393434) (lf 65978214719528) (lf 65978214719528)) (lf 6641539514444890226704)) (node (node (lf 3154436111) (lf 141300398063649) (lf 3154436111) (lf 3154436111)) (node (lf 131405532717255) (lf 6125057699778824273932) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549813) (lf 8781541981979301953572) (lf 16980549813) (lf 16980549813)) (lf 8043537106642709839900))) (node (node (node (lf 42333143965709) (lf 8043744273325080887326) (lf 42333143965709) (lf 42333143965709)) (node (lf 16577388711) (lf 1157522971104264218) (lf 16577388711) (lf 16577388711)) (node (lf 16577650899) (lf 1098968476816801806) (lf 16577650899) (lf 16577650899)) (node (lf 1056889) (lf 9003056040948131495986) (lf 1056889) (lf 1056889))) (node (node (lf 1269787) (lf 9372080991117006307372) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 1157540564095877158) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 7305649324896429572116) (lf 16980353229) (lf 16980353229)) (lf 3408215)) (node (node (lf 29689901285415) (lf 8855401035659521736776) (lf 29689901285415) (lf 29689901285415)) (node (lf 14027399365) (lf 1157552661676752978) (lf 14027399365) (lf 14027399365)) (node (lf 8322416716) (lf 9076680874462378754074) (lf 8322416716) (lf 8322416716)) (lf 7527055287578597376016)) (node (node (lf 3288719405) (lf 747674506507853836) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 8781397853597086302220) (lf 5436416017) (lf 5436416017)) (node (lf 69277219209270) (lf 9224416962136467374116) (lf 69277219209270) (lf 69277219209270)) (lf 6863008536317934354460))) (node (node (node (lf 25840603766799) (lf 7896107275837910876200) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622761) (lf 1071941381091762202) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 945853783786012686) (lf 14564384969) (lf 14564384969)) (node (lf 3490065) (lf 9076743947946906239044) (lf 3490065) (lf 3490065))) (node (node (lf 1286173) (lf 9150548926545760272430) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 909824992068845618) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 7305793440084505690132) (lf 14967038159) (lf 14967038159)) (lf 3539313)) (node (node (lf 128104984289447) (lf 9372081008709192351820) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436448843) (lf 1126030759531855982) (lf 5436448843) (lf 5436448843)) (node (lf 139654084813006) (lf 9224443978236673507354) (lf 139654084813006) (lf 139654084813006)) (lf 8043483061248158040088)) (node (node (lf 11879653521) (lf 88521021014030) (lf 11879653521) (lf 11879653521)) (node (lf 6040502355) (lf 9224254819355742208012) (lf 6040502355) (lf 6040502355)) (node (lf 113643749955258445145505848) (lf 7748515307749944885286) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9150566931048665137180))) (node (node (node (lf 1220629) (lf 8855220876281263800364) (lf 1220629) (lf 1220629)) (node (lf 855787295844221082) (lf 882795695575695396) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 50033349713947) (lf 1098987168514752526) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424553) (lf 8781695123058330501190) (lf 3424553) (lf 3424553))) (node (node (lf 52228882915343) (lf 8855337975369133785142) (lf 52228882915343) (lf 52228882915343)) (node (lf 116561924391109) (lf 945863684692525124) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105567) (lf 7305649328194964455450) (lf 2105567) (lf 2105567)) (lf 3408255)) (node (node (lf 499757) (lf 9298239994716249522262) (lf 499757) (lf 499757)) (node (lf 990906280989720716) (lf 1098955282677088268) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056439) (lf 7453286336677250744356) (lf 2056439) (lf 2056439)) (lf 6420178592157042720796)) (node (node (lf 29140480991253) (lf 141301337702414) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 9224443970540092112908) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114816699) (lf 9002920926362240368678) (lf 17114816699) (lf 17114816699)) (lf 8855220868584682405918)))) (node (node (node (node (lf 13490266265) (lf 8855274911780210950174) (lf 13490266265) (lf 13490266265)) (node (lf 65424767508519) (lf 1157540562887917588) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 1071941381091704846) (lf 65426915254343) (lf 65426915254343)) (node (lf 115457138711704186097745982) (lf 8560181060790966075442) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12215107736) (lf 9371873825534146887724) (lf 12215107736) (lf 12215107736)) (node (lf 8523341883) (lf 801732003941990438) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 6125012668180596998164) (lf 8389369947) (lf 8389369947)) (lf 3424585)) (node (node (lf 2953117733) (lf 9371909862027747311674) (lf 2953117733) (lf 2953117733)) (node (lf 57730333745221) (lf 1107994367903711265) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803241) (lf 7748434236359582302234) (lf 136905372803241) (lf 136905372803241)) (lf 8043492064049366286352)) (node (node (lf 7449468943) (lf 141303216980001) (lf 7449468943) (lf 7449468943)) (node (lf 1071971074416656582) (lf 7453223273088327909388) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 136905641074869) (lf 7748542328248197529636) (lf 136905641074869) (lf 136905641074869)) (lf 8855211860285916020764))) (node (node (node (lf 41784394874893) (lf 9371927861033094037534) (lf 41784394874893) (lf 41784394874893)) (node (lf 3825655833) (lf 1157532866709061658) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 882796790993436686) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105593) (lf 7748524331441874059332) (lf 2105593) (lf 2105593))) (node (node (lf 50031738740763) (lf 9297978763947629002798) (lf 50031738740763) (lf 50031738740763)) (node (lf 516153) (lf 1098969576328445985) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 9076536755975767752724) (lf 8523604059) (lf 8523604059)) (lf 3375457)) (node (node (lf 12215189671) (lf 9372062992111659581512) (lf 12215189671) (lf 12215189671)) (node (lf 1663051) (lf 1157559258746617938) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 8781541976481743814682) (lf 1957999) (lf 1957999)) (lf 9297996761853464100880)) (node (node (lf 3288703017) (lf 882794047046451212) (lf 3288703017) (lf 3288703017)) (node (lf 16174948559) (lf 7305712370893166362636) (lf 16174948559) (lf 16174948559)) (node (lf 136905775308983) (lf 9224471005331995918372) (lf 136905775308983) (lf 136905775308983)) (lf 8043618171436002656284))) (node (node (node (lf 5301854223) (lf 9298086847040151207976) (lf 5301854223) (lf 5301854223)) (node (lf 4094124083) (lf 1157559254988521498) (lf 4094124083) (lf 4094124083)) (node (lf 14564368537) (lf 891820483057057806) (lf 14564368537) (lf 14564368537)) (node (lf 3473689) (lf 9003083072441500418116) (lf 3473689) (lf 3473689))) (node (node (lf 33537051025421) (lf 9372026949020989390894) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105529) (lf 1157540564901183538) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 9224263830953043476500) (lf 17114587295) (lf 17114587295)) (lf 3449251)) (node (node (lf 15637749925) (lf 9298276019115222040654) (lf 15637749925) (lf 15637749925)) (node (lf 6241755211) (lf 1126035157578367094) (lf 6241755211) (lf 6241755211)) (node (lf 139654017433774) (lf 6567788577942053109796) (lf 139654017433774) (lf 139654017433774)) (lf 8043492068447412797464)) (node (node (lf 32439284441139) (lf 90170758299662) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 8781541968785162420236) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812229816) (lf 9076680881059448520742) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9372026939125384740892))) (node (node (node (lf 46732801187861) (lf 8855247897879028072492) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124085) (lf 1157536165915082788) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357895706) (lf 1071967769371164686) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3359023) (lf 9076897071433748742214) (lf 3359023) (lf 3359023))) (node (node (lf 10551960982613844549658) (lf 9150666024534118629430) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 14228750533) (lf 1157555959272161348) (lf 14228750533) (lf 14228750533)) (node (lf 1810593) (lf 8781388854094412939290) (lf 1810593) (lf 1810593)) (lf 3539327)) (node (node (lf 103915460010125) (lf 9150666044325327929434) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139599) (lf 7305577262904345001996) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056371) (lf 9224173767756588924964) (lf 2056371) (lf 2056371)) (lf 7379409283991684235292)) (node (node (lf 64324987297813) (lf 141303619682318) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330785941) (lf 747678904554258446) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615733) (lf 8781596026274342125606) (lf 8389615733) (lf 8389615733)) (lf 7527082316872943042590)))) (node (node (node (node (lf 13423149208) (lf 8043681222930297585694) (lf 13423149208) (lf 13423149208)) (node (lf 11437260579666835947558) (lf 1107974028952256532) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 12617996333166656897094) (lf 747687700647411726) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 140204578824383) (lf 7748542335944778924082) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 14362787998) (lf 8855419034664868462636) (lf 14362787998) (lf 14362787998)) (node (lf 4228243487) (lf 1157532867514368038) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 7748326146669990330388) (lf 6241820701) (lf 6241820701)) (lf 3359055)) (node (node (lf 98967590600869) (lf 9371927876426256826426) (lf 98967590600869) (lf 98967590600869)) (node (lf 114912455614661) (lf 1157562556476244038) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355549880488) (lf 9076599809669085937690) (lf 136355549880488) (lf 136355549880488)) (lf 6420241635954756255760)) (node (node (lf 131404458746023) (lf 88520081391628) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465229) (lf 9002749775282748817420) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511255) (lf 9076707901557701165092) (lf 69827109511255) (lf 69827109511255)) (lf 6862972507520915324956))) (node (node (node (lf 11611119757) (lf 9298275992726942973982) (lf 11611119757) (lf 11611119757)) (node (lf 8120639541) (lf 1157533966220705818) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 1044926379994693646) (lf 5973401625) (lf 5973401625)) (node (lf 3482023) (lf 9224263857341322543172) (lf 3482023) (lf 3482023))) (node (node (lf 10671595675) (lf 9371783754641110941742) (lf 10671595675) (lf 10671595675)) (node (lf 96718788214909369626001440) (lf 1125991177113255974) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 7453232284685629177876) (lf 6376054815) (lf 6376054815)) (lf 3490145)) (node (node (lf 57727649128485) (lf 8855419052257054507084) (lf 57727649128485) (lf 57727649128485)) (node (lf 6040420427) (lf 1157559260223012968) (lf 6040420427) (lf 6040420427)) (node (lf 69826438094895) (lf 8560235090792355086362) (lf 69826438094895) (lf 69826438094895)) (lf 9371864802941729341456)) (node (node (lf 7583703057) (lf 1044912086343491596) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 8781451896792614846476) (lf 16174948553) (lf 16174948553)) (node (lf 2039929) (lf 7453286337776762372134) (lf 2039929) (lf 2039929)) (lf 9371783744745506291740))) (node (node (node (lf 26939175854093) (lf 9150566937645734903848) (lf 26939175854093) (lf 26939175854093)) (node (lf 8254906427) (lf 1157562553523453978) (lf 8254906427) (lf 8254906427)) (node (lf 51133398278171) (lf 1071964470836232206) (lf 51133398278171) (lf 51133398278171)) (node (lf 3391773) (lf 9002920943954426413126) (lf 3391773) (lf 3391773))) (node (node (lf 103914386137229) (lf 8043618184630142189620) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445588753034933305504) (lf 1157560356110778418) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 9224317874148572020756) (lf 761937) (lf 761937)) (lf 3375485)) (node (node (lf 376876) (lf 9298239993616737894484) (lf 376876) (lf 376876)) (node (lf 114912724082885) (lf 747674506507698188) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161841) (lf 7748380198661611896868) (lf 7584161841) (lf 7584161841)) (lf 8043618169236979400728)) (node (node (lf 3892756531) (lf 141299189956622) (lf 3892756531) (lf 3892756531)) (node (lf 64327672045651) (lf 7748542315054057996300) (lf 64327672045651) (lf 64327672045651)) (node (lf 69827377979483) (lf 8560181054193896308774) (lf 69827377979483) (lf 69827377979483)) (lf 8043537107742221467678))) (node (node (node (lf 99516339658901) (lf 8043618180232095678508) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074909) (lf 1157540563961659428) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066955) (lf 1044950569250865166) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359035) (lf 9224471026222716846154) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 9372080996614564446262) (lf 1318945) (lf 1318945)) (node (lf 5839069255) (lf 1157562556342026308) (lf 5839069255) (lf 5839069255)) (node (lf 1712289) (lf 6567788572444494970906) (lf 1712289) (lf 1712289)) (lf 6346382602065745772560)) (node (node (lf 103365905588364) (lf 9372063002007264231514) (lf 103365905588364) (lf 103365905588364)) (node (lf 61029271330891) (lf 6051225687487578062860) (lf 61029271330891) (lf 61029271330891)) (node (lf 68727597867061) (lf 8560172045895129923620) (lf 68727597867061) (lf 68727597867061)) (lf 7895918118056491204636)) (node (node (lf 134702322573477) (lf 141304022384654) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307415701) (lf 945837291111350286) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566557) (lf 9224416963235979001894) (lf 8389566557) (lf 8389566557)) (lf 8855247890182446678046)))) (node (node (node (node (lf 1663131) (lf 8855364983772758523934) (lf 1663131) (lf 1663131)) (node (lf 12819292339) (lf 747682203089248282) (lf 12819292339) (lf 12819292339)) (node (lf 14564384967) (lf 909817289648668686) (lf 14564384967) (lf 14564384967)) (node (lf 9445881518900173848766) (lf 9224281861844227407922) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10330573028833030774804) (lf 9298239971626505338924) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325103) (lf 909818394999078950) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 9224065672569438814228) (lf 14832853197) (lf 14832853197)) (lf 3375445)) (node (node (lf 1368103) (lf 9298276008120105762874) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 1157555959674814538) (lf 14027399367) (lf 14027399367)) (node (lf 8389533773) (lf 7748515301152875118618) (lf 8389533773) (lf 8389533773)) (lf 7600833256674315042832)) (node (node (lf 130854635831471) (lf 725164211797442572) (lf 130854635831471) (lf 130854635831471)) (node (lf 5436448841) (lf 7305658327697637818380) (lf 5436448841) (lf 5436448841)) (node (lf 69277286588502) (lf 9002956954059747770404) (lf 69277286588502) (lf 69277286588502)) (lf 8855220867485170778140))) (node (node (node (lf 112711552868493) (lf 9150404808059149271080) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639157) (lf 1044919782924886042) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 1125991174495322126) (lf 8120901705) (lf 8120901705)) (node (lf 3375377) (lf 9224281871739832057924) (lf 3375377) (lf 3375377))) (node (node (lf 120409073885339) (lf 9150512897748741242926) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564833) (lf 882803392157089842) (lf 1564833) (lf 1564833)) (node (lf 4649007398023202455582) (lf 7305712375291212873748) (lf 4649007398023202455582) (lf 4649007398023202455582)) (lf 3408241)) (node (node (lf 101716168335525) (lf 9298239989218691383372) (lf 101716168335525) (lf 101716168335525)) (node (lf 14698520779) (lf 1099009158747635745) (lf 14698520779) (lf 14698520779)) (node (lf 140203907735759) (lf 8781695098869074690074) (lf 140203907735759) (lf 140203907735759)) (lf 9372026932528314974224)) (node (node (lf 16174686383) (lf 1157559254048997388) (lf 16174686383) (lf 16174686383)) (node (lf 50033618231379) (lf 8560172032700990390284) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440295513) (lf 9002812839971183280166) (lf 66528440295513) (lf 66528440295513)) (lf 8043708243428550230044))) (node (node (node (lf 10035389090458612408334) (lf 9372062974519473537064) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 67623924949019) (lf 801730896981164065) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909905947) (lf 909835981346619406) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522845) (lf 8781596043866528170054) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615939724) (lf 9372026952319524274228) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5100863557) (lf 1157533969039278148) (lf 5100863557) (lf 5100863557)) (node (lf 106390194915959185433296928) (lf 9224470996535902896148) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506557)) (node (node (lf 3288702989) (lf 8855419057754612645974) (lf 3288702989) (lf 3288702989)) (node (lf 121509793800333) (lf 909804095508955148) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023669) (lf 9076545771971115532324) (lf 2023669) (lf 2023669)) (lf 9372026936926361485336)) (node (node (lf 1482805) (lf 141300532297742) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 8781695091172493295628) (lf 48933972254741) (lf 48933972254741)) (node (lf 68177976049722) (lf 9224263840848648126502) (lf 68177976049722) (lf 68177976049722)) (lf 6641611579735509680158))) (node (node (node (lf 116558702772373) (lf 7600977387255553949740) (lf 116558702772373) (lf 116558702772373)) (node (lf 8389107741) (lf 1157555957124677668) (lf 8389107741) (lf 8389107741)) (node (lf 138003407790235) (lf 1126015363751493646) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408193) (lf 9224444009022999085138) (lf 3408193) (lf 3408193))) (node (node (lf 270353) (lf 8043699252721969889338) (lf 270353) (lf 270353)) (node (lf 117661570236615) (lf 945864782056669254) (lf 117661570236615) (lf 117661570236615)) (node (lf 66528037642281) (lf 7748380193164053757978) (lf 66528037642281) (lf 66528037642281)) (lf 7600761199080276983824)) (node (node (lf 3288719399) (lf 9372081028500401651824) (lf 3288719399) (lf 3288719399)) (node (lf 100949364644900102929432590) (lf 7748326142271943819276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68177774944308) (lf 9224254832549881741348) (lf 68177774944308) (lf 68177774944308)) (lf 9297870667660967264284)) (node (node (lf 6936804533563976614036) (lf 747678904554364948) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 738675003700232206) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153060609204125884) (lf 7748515314347014651954) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 8043600158137004769310))))) (node (node (node (node (node (lf 11342651537) (lf 7822257243650597011486) (lf 11342651537) (lf 11342651537)) (node (lf 9002857885867424645268) (lf 1157533965818052628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834291348) (lf 909811792090447886) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826975227967) (lf 9224254840246463135794) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14429708441) (lf 9371864818334892130348) (lf 14429708441) (lf 14429708441)) (node (lf 4228341815) (lf 1125990077601628196) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 1126034055449444366) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 1351717) (lf 8043744288718243676218) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 1157555959406379078) (lf 48933166964805) (lf 48933166964805)) (node (lf 61579698176040) (lf 9224119719063502241818) (lf 61579698176040) (lf 61579698176040)) (lf 6862900443329807499280)) (node (node (lf 7449468967) (lf 141300800765985) (lf 7449468967) (lf 7449468967)) (node (lf 131406606491847) (lf 6567779557548658819084) (lf 131406606491847) (lf 131406606491847)) (node (lf 16443416757) (lf 9002902910864219226148) (lf 16443416757) (lf 16443416757)) (lf 6715389547731715719196))) (node (node (node (lf 42334217707533) (lf 8855419026968287068190) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076653869361651925158) (lf 882790193923629082) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038151) (lf 1107975676205760526) (lf 14967038151) (lf 14967038151)) (node (lf 1056881) (lf 9224416969833048768562) (lf 1056881) (lf 1056881))) (node (node (lf 32437673631771) (lf 6863008546213539004462) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226783) (lf 1157552658723962918) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 7453223277486374420500) (lf 14832738461) (lf 14832738461)) (lf 3359067)) (node (node (lf 100617059377319) (lf 9150548940839411433544) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270277) (lf 1157555960211685458) (lf 14564270277) (lf 14564270277)) (node (lf 8322416684) (lf 9224254827052323602458) (lf 8322416684) (lf 8322416684)) (lf 7527109330774125920272)) (node (node (lf 3288719401) (lf 747686058225090572) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 9002758782482003574796) (lf 7583965201) (lf 7583965201)) (node (lf 16712130775) (lf 9003083054849314373668) (lf 16712130775) (lf 16712130775)) (lf 7600896313666168111132))) (node (node (node (lf 43432789811215) (lf 8043681228427855724584) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622837) (lf 1071945232335880218) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 1071954575231434766) (lf 16711885015) (lf 16711885015)) (node (lf 3522833) (lf 9224317900536851087428) (lf 3522833) (lf 3522833))) (node (node (lf 15944730714125) (lf 9371909855430677545006) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105533) (lf 1157536166854606898) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 7453367392674450538516) (lf 17114587351) (lf 17114587351)) (lf 3375481)) (node (node (lf 12416524455) (lf 9150666037728258162766) (lf 12416524455) (lf 12416524455)) (node (lf 51132458688581) (lf 1157562559160598638) (lf 51132458688581) (lf 51132458688581)) (node (lf 139654084812974) (lf 9076897047244492931098) (lf 139654084812974) (lf 139654084812974)) (lf 6420178589958019465240)) (node (node (lf 16174686377) (lf 84671052595214) (lf 16174686377) (lf 16174686377)) (node (lf 120410953392339) (lf 7453376395475658784780) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955257345633878072) (lf 8560172046994641551398) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9298140883638609985564))) (node (node (node (lf 29139004497941) (lf 9297942734051098345516) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004373065261234) (lf 891802890870751265) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 67626072694811) (lf 1107994367903711246) (lf 67626072694811) (lf 67626072694811)) (node (lf 3457321) (lf 9003056051943247773766) (lf 3457321) (lf 3457321))) (node (node (lf 52231030431771) (lf 9150485880549023481910) (lf 52231030431771) (lf 52231030431771)) (node (lf 116561924391109) (lf 945863682545041476) (lf 116561924391109) (lf 116561924391109)) (node (lf 1826977) (lf 7453223280784909303834) (lf 1826977) (lf 1826977)) (lf 3441023)) (node (node (lf 368653) (lf 9372026971011221946454) (lf 368653) (lf 368653)) (node (lf 1695823) (lf 1107962482066046988) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 7748434241857140441124) (lf 2023635) (lf 2023635)) (lf 6641539521041959993372)) (node (node (lf 64324987412517) (lf 141302814277646) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 9224470992137856385036) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846119099) (lf 9076707902657212792870) (lf 16846119099) (lf 16846119099)) (lf 9150368773764572102686)))) (node (node (node (node (lf 11275534480) (lf 9150422816960100646942) (lf 11275534480) (lf 11275534480)) (node (lf 65425170161715) (lf 1157552657516003348) (lf 65425170161715) (lf 65425170161715)) (node (lf 65427317907539) (lf 1098962979258581006) (lf 65427317907539) (lf 65427317907539)) (node (lf 115457138711701987074490430) (lf 8781541989675883348018) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 14362591384) (lf 9150539918246993887276) (lf 14362591384) (lf 14362591384)) (node (lf 4228309039) (lf 1157522971909570598) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 6567734525950431543316) (lf 6241869853) (lf 6241869853)) (lf 3457353)) (node (node (lf 3489988645) (lf 8855419042361449857082) (lf 3489988645) (lf 3489988645)) (node (lf 12101460473106039095364) (lf 1107994368642302022) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 132506789159081) (lf 8560090975604278968346) (lf 132506789159081) (lf 132506789159081)) (lf 8855148803294062952464)) (node (node (lf 61026049777679) (lf 141303753916449) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978771065200842) (lf 7748371178268217606156) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 139104664330421) (lf 8560199067492894195748) (lf 139104664330421) (lf 139104664330421)) (lf 9297933718055750565916))) (node (node (node (lf 10537279629) (lf 9150666011339979096094) (lf 10537279629) (lf 10537279629)) (node (lf 8120639543) (lf 891797393312587802) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 891803990382395406) (lf 5973401685) (lf 5973401685)) (node (lf 2105585) (lf 8560181070686570725444) (lf 2105585) (lf 2105585))) (node (node (lf 31887850700827) (lf 9371765740242601426990) (lf 31887850700827) (lf 31887850700827)) (node (lf 516145) (lf 1098969577201500198) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 9224110708565712601108) (lf 6376087583) (lf 6376087583)) (lf 3408225)) (node (node (lf 12215238823) (lf 9372081006510169096264) (lf 12215238823) (lf 12215238823)) (node (lf 50033081294923) (lf 1157560358258262098) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574799) (lf 9002902905366661087258) (lf 69826572574799) (lf 69826572574799)) (lf 9371783738148436525072)) (node (node (lf 3288702993) (lf 1157532865769537548) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 7453286323483111211020) (lf 14027448465) (lf 14027448465)) (node (lf 17114783959) (lf 9224480012531250675748) (lf 17114783959) (lf 17114783959)) (lf 8855274910680699322396))) (node (node (node (lf 5301985295) (lf 8855401018067335692328) (lf 5301985295) (lf 5301985295)) (node (lf 67624059232283) (lf 1107974029354909722) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564270233) (lf 909834881834975246) (lf 14564270233) (lf 14564270233)) (node (lf 3490073) (lf 9224444001326417690692) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280084) (lf 9298276001523035996206) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1450145) (lf 1157552659529269298) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 9002920916466635718676) (lf 778329) (lf 778329)) (lf 3473785)) (node (node (lf 8560118009301034123428) (lf 9372062995410194464846) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5167996941) (lf 1157562559697469558) (lf 5167996941) (lf 5167996941)) (node (lf 1974385) (lf 7231871364596804927524) (lf 1974385) (lf 1974385)) (lf 8855148807692109463576)) (node (node (lf 31889461510195) (lf 91270269943822) (lf 31889461510195) (lf 31889461510195)) (node (lf 48933972369477) (lf 9002902897670079692812) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445854497302006923448) (lf 9224254833649393369126) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 9372062967922403770396))) (node (node (node (lf 46181367611413) (lf 9150395803058917769260) (lf 46181367611413) (lf 46181367611413)) (node (lf 4094124077) (lf 945846087204503585) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439179) (lf 1098989367538040846) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522863) (lf 9224471024023693590598) (lf 3522863) (lf 3522863))) (node (node (lf 10551960982613844549646) (lf 9298239977124063477814) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1630279) (lf 1157559257807093828) (lf 1630279) (lf 1630279)) (node (lf 2105561) (lf 9002749782979330211866) (lf 2105561) (lf 2105561)) (lf 5829855753602429288464)) (node (node (lf 846773498580074636) (lf 9298239996915272777818) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232104534087) (lf 7453151215494289850380) (lf 52232104534087) (lf 52232104534087)) (node (lf 1728691) (lf 7305793448880598712356) (lf 1728691) (lf 1728691)) (lf 7526983236581629083676)) (node (node (lf 93091568025198314593222676) (lf 135250735710222) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319301) (lf 882786895388639246) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727732084797) (lf 9002956955159259398182) (lf 68727732084797) (lf 68727732084797)) (lf 7600869293167915466782)))) (node (node (node (node (lf 109962438312080) (lf 7600977379558972555294) (lf 109962438312080) (lf 109962438312080)) (node (lf 11437512784544570728498) (lf 1157560354097512468) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 12618104422856315822150) (lf 801730896981164046) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9445881521099734106334) (lf 8560199075189475590194) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1253401) (lf 9298140892434703007788) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 891803990382395425) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 8559982885914686996500) (lf 8389369933) (lf 8389369933)) (lf 3457359)) (node (node (lf 11544101029) (lf 9150666026733141884986) (lf 11544101029) (lf 11544101029)) (node (lf 119310502125765) (lf 1157540566511796298) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957033337000) (lf 9224173762259030786074) (lf 131957033337000) (lf 131957033337000)) (lf 6641602564839673528336)) (node (node (lf 104465417232550) (lf 141296639524876) (lf 104465417232550) (lf 104465417232550)) (node (lf 5436465225) (lf 9224110704167666089996) (lf 5436465225) (lf 5436465225)) (node (lf 69827109511223) (lf 9224281854147646013476) (lf 69827109511223) (lf 69827109511223)) (lf 7527055294175667142684))) (node (node (node (lf 13758603405) (lf 9372080983420424912926) (lf 13758603405) (lf 13758603405)) (node (lf 3825541145) (lf 909815645750247450) (lf 3825541145) (lf 3825541145)) (node (lf 5973385289) (lf 1071947978161569806) (lf 5973385289) (lf 5973385289)) (node (lf 3514795) (lf 7748542345840383574084) (lf 3514795) (lf 3514795))) (node (node (lf 102815008792731) (lf 7600977388355065577518) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564861) (lf 1157562554328760358) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 7748380189865518874644) (lf 8523604047) (lf 8523604047)) (lf 3514795)) (node (node (lf 10920940896786848227366) (lf 9150566957436944203852) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 6040436811) (lf 1157560359734657128) (lf 6040436811) (lf 6040436811)) (node (lf 69276749652046) (lf 9002956948562189631514) (lf 69276749652046) (lf 69276749652046)) (lf 8043708236831480463376)) (node (node (lf 11879702701) (lf 1044912088021794828) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 7305793435686459179020) (lf 14027399313) (lf 14027399313)) (node (lf 66528440393833) (lf 7748434242956652068902) (lf 66528440393833) (lf 66528440393833)) (lf 8043681221830785957916))) (node (node (node (lf 44531361898509) (lf 9298140890235679752232) (lf 44531361898509) (lf 44531361898509)) (node (lf 67624193450011) (lf 747687700647411745) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626206978075) (lf 1098986069003108366) (lf 67626206978075) (lf 67626206978075)) (node (lf 3440925) (lf 9076707920249398837318) (lf 3440925) (lf 3440925))) (node (node (lf 6936696433977169445004) (lf 9371864822732938641460) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 1157562555134066738) (lf 1613893) (lf 1613893)) (node (lf 729169) (lf 9003056024455457079316) (lf 729169) (lf 729169)) (lf 3391869)) (node (node (lf 475180) (lf 9372026969911710318676) (lf 475180) (lf 475180)) (node (lf 121509793849541) (lf 801717702841450508) (lf 121509793849541) (lf 121509793849541)) (node (lf 111225898279995991730552880) (lf 8560036937906308562980) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 9371864807339775852568)) (node (node (lf 102816619602099) (lf 107762944606222) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135158341) (lf 8560235083095773691916) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827377979451) (lf 8781541983078813581350) (lf 69827377979451) (lf 69827377979451)) (lf 6862963501421172195358))) (node (node (node (lf 117110136316053) (lf 8855274919476792344620) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107765) (lf 1157552658589745188) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 1071972167417741326) (lf 138003676356811) (lf 138003676356811)) (node (lf 3391803) (lf 8781695129655400267858) (lf 3391803) (lf 3391803))) (node (node (lf 270367) (lf 8043681238323460374586) (lf 270367) (lf 270367)) (node (lf 5839118407) (lf 1157536168196784198) (lf 5839118407) (lf 5839118407)) (node (lf 9445732885817342951584) (lf 7231871359099246788634) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 6420169578360718196752)) (node (node (lf 103365704188044) (lf 9372081016405773746266) (lf 103365704188044) (lf 103365704188044)) (node (lf 52232104534031) (lf 6125012663782550487052) (lf 52232104534031) (lf 52232104534031)) (node (lf 66528305913909) (lf 8781532974780047196196) (lf 66528305913909) (lf 66528305913909)) (lf 8043492070646436053020)) (node (node (lf 134702322573461) (lf 725164212334313492) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206597) (lf 1071938082556772366) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566525) (lf 9003083055948826001446) (lf 8389566525) (lf 8389566525)) (lf 9150395795362336374814)))) (node (node (node (node (lf 13557252236) (lf 9150512888952648220702) (lf 13557252236) (lf 13557252236)) (node (lf 12282388647) (lf 747686059164614682) (lf 12282388647) (lf 12282388647)) (node (lf 122609976631495) (lf 945846087204503566) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105473) (lf 8560235103986494619698) (lf 2105473) (lf 2105473))) (node (node (lf 1253525) (lf 9372026947921477763116) (lf 1253525) (lf 1253525)) (node (lf 12819325087) (lf 1157536166049300518) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 6125057704176870785044) (lf 14832804045) (lf 14832804045)) (lf 3391829)) (node (node (lf 30239724216359) (lf 9372062984415078187066) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270279) (lf 1157559258209747018) (lf 14564270279) (lf 14564270279)) (node (lf 8389533741) (lf 8560172040397571784730) (lf 8389533741) (lf 8389533741)) (lf 8043555114444149587984)) (node (node (lf 1071961176731410598) (lf 738667307118895116) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7583965261) (lf 7453232280287582666764) (lf 7583965261) (lf 7583965261)) (node (lf 69277286588470) (lf 9076743930354720194596) (lf 69277286588470) (lf 69277286588470)) (lf 6862999529118679597084))) (node (node (node (lf 112711552966797) (lf 8043618178033072422952) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639145) (lf 1044923634571608090) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 882803388063301646) (lf 5973286937) (lf 5973286937)) (node (lf 3408145) (lf 8560235113882099269700) (lf 3408145) (lf 3408145))) (node (node (lf 12550660251) (lf 9298086850338686091310) (lf 12550660251) (lf 12550660251)) (node (lf 2105535) (lf 1157532868319674418) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 7748434233061047418900) (lf 14967070935) (lf 14967070935)) (lf 3457393)) (node (node (lf 11342766245) (lf 9372026965513663807564) (lf 11342766245) (lf 11342766245)) (node (lf 14698537163) (lf 1099009159620100206) (lf 14698537163) (lf 14698537163)) (node (lf 140203907735727) (lf 9003056027753991962650) (lf 140203907735727) (lf 140203907735727)) (lf 9372080975723843518480)) (node (node (lf 11879686313) (lf 1157560353560641548) (lf 11879686313) (lf 11879686313)) (node (lf 49483795300435) (lf 8781532961585907662860) (lf 49483795300435) (lf 49483795300435)) (node (lf 66528440295481) (lf 9224173768856100552742) (lf 66528440295481) (lf 66528440295481)) (lf 8043735265026314502172))) (node (node (node (lf 10035389090458612408332) (lf 9372080988917983051816) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8254873627) (lf 801730902282879012) (lf 8254873627) (lf 8254873627)) (node (lf 52232909840411) (lf 945864778902454286) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359007) (lf 9002956972751445442630) (lf 3359007) (lf 3359007))) (node (node (lf 8117414157133615890572) (lf 9372080995515052818484) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5637734469) (lf 909834887673495620) (lf 5637734469) (lf 5637734469)) (node (lf 1827037) (lf 6125057707475405668378) (lf 1827037) (lf 1827037)) (lf 3539325)) (node (node (lf 401453) (lf 9298140915524447191126) (lf 401453) (lf 401453)) (node (lf 990906280989769924) (lf 945832893064790028) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056437) (lf 9224119724561060380708) (lf 2056437) (lf 2056437)) (lf 9372080980121890029592)) (node (node (lf 31339638579237) (lf 111061479538702) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045637) (lf 9003056020057410568204) (lf 64327672045637) (lf 64327672045637)) (node (lf 69277487677498) (lf 7748542329347709157414) (lf 69277487677498) (lf 69277487677498)) (lf 6862972508620426952734))) (node (node (node (lf 954862087519273109) (lf 8043699245025388494892) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685058221) (lf 1098968476816801825) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675210) (lf 1071984262045827086) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440961) (lf 9224471030620763357266) (lf 3440961) (lf 3440961))) (node (node (lf 1319071) (lf 9298077849736501100602) (lf 1319071) (lf 1319071)) (node (lf 13826064583) (lf 1157540566243360838) (lf 13826064583) (lf 13826064583)) (node (lf 62129453998121) (lf 8560036932408750424090) (lf 62129453998121) (lf 62129453998121)) (lf 8043483056850111528976)) (node (node (lf 3288719375) (lf 9372081032898448162936) (lf 3288719375) (lf 3288719375)) (node (lf 114912858300615) (lf 8559982881516640485388) (lf 114912858300615) (lf 114912858300615)) (node (lf 65978550091828) (lf 7453376408669798318116) (lf 65978550091828) (lf 65978550091828)) (lf 9371657643955939688476)) (node (node (lf 9002857885867424759972) (lf 1157522970701611028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117540287063797563540) (lf 747682203089190926) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2089087) (lf 8560172053591711318066) (lf 2089087) (lf 2089087)) (lf 9297978755151535980574))))))
set_option maxRecDepth 524288 in
private def p27809 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8bc315897d04fa126430f84eb09ca0b1c15f80a9014e25c448d848504ca174c2f381cb0bf2085436a86738dc619ca7a1c62b0c5218bc4be827d09320b4c77688330c5a25ec30f84eb09ca0b1c15f8a4d13da02a405380e312e2246c24282650ba6179c0e585f915621b5410f863b10e619cc11782149e8318a4317862b12fa18b44bd84ef09d60b3416385710ae615d44ab88dd08023cfe2b7820091af18ac314862f12fa00dc01a88d703dd3b6676c80d09e7b18bc31484f309d60b4c16882c706c20cf400e833b12e2018c06e8eed12961cf43e68833008e02a44e44f3b89e613ac32a894300420d9279cc6d11e6f1adc327494384fa034a424c62f0c52212427d8942909318bc314884912553c2e79a86ac8c8713ac16982c71e1601f231ac6350c853cd6371865e9e2f027c3af4ed19e2e18ac316859103f63b4278ec09d1e3a034a791c2090b493c5e0f78f231246161c78b8f33827e0462796c40907813c8e2b181ef09d60b4c1638f230b0e248c04f808d00f600d405a80dc9e5700647764f23859a0afc2ae82269e3f10b41138f01813e0242768c1ef1e2e248a499c2f505bd248e317862b0c52248c499897c95e7118c1e249438a02216a49fcaf306922c82424c4fd109124ce29088a4924718bc314851d11af148c44f484b87f60bb23ddc32905d11cd6317862d02921452338c6390c8d07be0f78f171e5507be0f7862d0c5e14543168629128618bc49f81ef109613f439a89330ce11cd633881dd0c5a18a44a1862f127e07bc42584fd0c56251439a85730f7617b459d856d0aca15ac5678b371e462c92443c47d14851eee316862f03de145239ac62d0c52250c317893f03de3c7a338c11903df041c314862d128618ac4a2862f127e187c39a8923087a13ec28f88870226235c174857504ee08d42e386c90c6219c40f780651e021d5e316862b09de13ac2c8856107fd1cd6314862b128a18bc49f8f2d0c5200343ab800b0e6a18b44a1862b128a15d43148f2509d60b4c1638ed100ca019c3dd8f318032036a768c62d0c52250c22082350c56251413b80fd020e02740f78ed10c913cbe220809c9e5718a4317893f0c563cac4a24f2d91ae044c795c51f110d3ca6317862d02821452793c14d0a293c9616382d10c5218bc49f862b128a147c0ba88869e4707442cc83c09e4310cc2e349338ac22c9431481fb141e161c176893307b22baa78fc84b09fa145459a4f1d8caa1b643244f1b8c6a1afa78cc2d1058e3c5c0898013006205d278bc2d1058e05c278ac62f0c5a145400685129e2718bc3168b3515063c460a6851a9e1f171c18986cf1deb1b0434748f180ca101a474c6390cd521ce314862f11e218ac47a851d11d2147c43980391de93c3616882c702e93c2e00e80dc9e13017c32086330c96026a783c1b5074e017a782c469162d3c0e07d809c8daf1b6436b4f018a262cd2328c6390ca1285e50b85b7141d3bfe567825b16753bf632a86310c92027277dcb4b04b62b4a77cc01904d53bde04f808c9deb18a431788f10c5623d416882c70a3e05d443949378c5e18b449b851d12d93bce21183029de307b4088429f82b6055205fc29f017e03ca137cef104e609bc3c74ef18f1209ec3d94eef8c4a10cc25484dc9ddb0afc27280f29dd713743058ed50d593b867708480935f06dc0ba455b8c5e0ed42ad49ad935a26bc16a4ee989ca139c16a4ee78c5e156a24dc49b093a0bb2772c67d05693b8e2a8853a9dbf0eac76f84f69dc30f2c2b584849daf3b5c15a4edf862e0e2a76ec6390d713b6e31986ca9db3137432a86d90d5d0f8e24484a9085e0ef426e83e30d5e1b6434f46b58c6e1ad426e4ed78cf63b5637186e09da736842328d969da31b643384ecf88720f92766c5110ba126864d189a105a93b2e0df827f022605ba544c2e307f92a1e5438a8905a93b26089827f03fd3b1e37186748c1f18843074ec58c46126415a80d30cfa3b0e36c86549d83189c2ab82b50d7e1b043404ebf8c46189c29346a789ba1a9c37186ac8d471b8c3514ebd8dc61a5275dc1fb02353ae60c281589d6f0d9c19b4ead8c5e18b475645e78bce18a408e862f1d6b0b4415f81970a8d3ace21180949d630dcc19b4eaf860a0c241748af291db18bc31684ff0a0223b2756c4ff0a02258a749c62f0c5215122f3c62b0c520b1c15f85e70bd215b413248af83ce04422f3c5e70ad6114408e82d1057e3ab40cc856d15a204743168629059a0afc2b2856d15aa089c0c388af1d260f12756c56d15993aae1eb83c28163031c05848f388120f12453c5530a05179e2b5855f0aca179c4798a3b165e0844593811d03960afc166822705a2067c4f2818f04b2229a479c8f3149a2d24751c2591d3523ce27584e509023a8c08e81cb057e0b3411388f29d53061c0aa48f388a223ca753c3d705c123ce316862b03a223cc1e148af8c5a18a40c388af11563a962ca83c49d4708445a4845107860f341eb8af3067a0bb2750c133021d3a7e5a18371162123ce2bb857911e53a761a7833480e7031c0394e9b8422075274cc1e703a53a5e0f481d29d2b056c0ab4e938b323a362cd88d090cf18bc3158e8d10cd3a461a483349d1f09640ea4e8d8c5e18ac29085231195219e433851d10c93a2e290852312dd3a260c38158954b2c9c0c38aa49d0f0e8c0d984ff0aad) (q (ReplayFast.packedGroup 6 0x96c512409981820b4415f8f0d01323d2419e833b1d26067427582c705a6037402a862b0c5219243e886618a3e1e42324c2d31dda13cc168806300aa18ac31486490a3e1cfc4698951004601244cb464980aa18a444688690fb6226429980a91491026627984eb013118fe02a862d0c52247c27e88428c6302ac053882c8743097c0ab4215954e2cdc1088ace810f0c6c17540778636004202ac2c700ee13ac16986290c5e01543e680798182037202ac05500ee18bc31482d1059a0b1c15f8179113e01e40b189a080f318a43178077058e0b4402a817900f1015604380550c621a7c31586290c5e25f424c80770c5a25ec27984eb05a20b1c10a836505ae0b8c4ab857308720f94034875d001a05d408b421583de01dc16882c702ea248a075c3491359030627984eb05a20b1c00e817501330d8c7a440878c5218bc03b82d1058e026409f808702ea227a04cc07709e60b4c16880630025021e314862f00ee13cc16982d100c61cf401189a91e8a265a03cc167113d0156314862f01f218b44bd864900aa1d7402bc4410476026a02ac6c900ee18a4316862f12f6187c04389670866015439e80eb013e001c004885b0a3608e44dc8a0f0b8a031c02b40558c5218b4317897b010e259c02a82390132216a02ac6290c5e015446e808712ce19f407c862b0c5218bc4be827d0c3e01e415a86af0132014c00986290c5a18bc4bd84330c5625f424c80f900ee187c27984e5018220cc25a84dd07420e6c792894b1e7a0cec18d838a818318bc31484e505a602144398287017e246a04cc2d30c5218b4317897b08661abc315897d093203e430f800d12560e9426e8eef096a25c441980c11dd9021e314862f0cfa18ac4be827d01f218b44bd861f010e02244198873045e0a4415a86290c5e015446e807709e60b4c168821500f301dc3178629036206bc42d8ecb113d0156314862f00ee13cc16982d100c61cf4314862f0c5a25ec02a843d125610cc4b3864900f21d7411a867d0c5625f413e80f90c3e021c044883310e60a4415a81b1001a216a02ac6290c5e18b44bd864900f21d7411a862b12fa15d40ee86c90c7e03e430f85c7013201b44ab805501d61cf4345866100bd1a2e03b862f0c520e841d28f2512560b8c79e466180ee18bc31482d1058e0afc0d781a9113e23340b78f33032d03ae00380091091015616986290c5e18b44bd864900f21d7404c82350c5625f42ba861f0d92170c33e866104fa03e403b84f305a2031c02b8967010e02244198873052203a415a80550429015e35786610c5618a4317897d093203e403b862d12f6187c27982d305a216644398085106612d426e80eb00ae0856031873c813318a4316862f12f608d4315897d0aea187c36485c30b8e192403c875d03ba026404f8a130c5618b42c884ef0b261abc34586290c5e25f424c80f912f6187c272875705ae0fbc506821505c624ac42480070e7a0e9426e830f081e0bbc2168966842b18a431781ef05d20094004873c813301dc04f899880f308d407c844100ce026203bc62b0c5218bc4be862d12f6008403b875d01f6110411d807911ba235c77e41a581f61264033894280f318a431782c700f213ac16981a51e8e285c00c80db0f9a006c2b88f2b1066008410a821f10e5285e03c8a170c5218bc27582d3058e006400d80db1e861f3250bc0791e81195650b8a1280f318a4316862f12f601dc3ae823b088203ec010862b12fa019403c809d0c92192c31886330caa19044a187cd006a00bc01b889f0e7a07bc0d783a100bd199e32681ad8d82199a0d2c1a50c5218bc42d8077059a0b1c00781ad03fa00c408b427b81f63c7203cc62b0c5218bc4be849909261f3403c8956835b0194314862f1e5620cc316897b00ee1d7411d844101f618ac4be861f058e0afc04c864b003218cc132867f123609cc14582b5036206b439e8031113d0696314862f1e5620cc7a3862d12f601dc3ae823b088203ec315897d0c3e0b347a780651e763b2444f827b0132023432581270c66233433f8295034a0ad279dcf4f1da20194314862d0c5e25ec03b875d0476110407d862b12fa026432480370c621f3403e849907f63cea7a7cf47059a0b1c09f81fc9e9b1b343254efd8f9a12640338efd12853d2e33f82b49e570b4c7954f478c5e18a416982d1057e00647a381971dda233441980450e7a00cc0188f49924607ba7a3c62b0c5218bc4be84eb09ca0b1c15f8019003627442f3826b090a27d448d85d912e13d16317862905a20afc0c2819711991b5607d809d00be18de32586cd0c8101de010862f0c5218ac4be862d12f613cc27582d30c6e006400d88d700ca3bb43e6883301f212644a186570c661a8403b82151e8621cc768808906be259c16b83fb08660f944ab40778c5618a4317897d0c5a25ec2b9857512ae01dc46e4637804218bc31484eb09ca0b4c16882c7057e006400d88d71dda1f344198f41042a21cc0448967096a18dc05480a712e2246c24282650bce087c0cb89d1119a151c31dc18d155518de31586290c5e25f413e849901f2187c16382bf01a2194c32d863b0c6e197c36e80ed0bf20a2c2e9826b1235085631586290c5e25f413e849901f2187c27584e50522085406886530cb618ec31b865f0dba03b42fc84af0ba612144b84215852218a4316862f12f6) (ReplayFast.packedGroup 6 0x13ac1638021012e067c03280df0fa2008c03388a50226237a0cfc0210c5618a4316897f010a01e43e8869f004a22944a2811305c6237c040895b0aee284a03cc2d309d60b1c03c409780420154314862b0c5a25fc02b84fb125e13f442f800b0e7e0e9c006875f088208ec07d84f309de13e419587c905a613ac27282c7012e027432586cd0c8201740b7819f00fa190c06e838b016a18cc4a8419f804218ac31482d1058e0b8c13d416f810a18ac314862d12fe0b3416386551426081c4fd856911be079c4ff4097810a18ac31482d309d60b34163806501be081c3e8806711bd015e31586290c5a25fc04b8757012e1f2402b8329007618a4315877f0e7e03f40cf86b70c8a017402f816f0d8a1a1c33586bf0d821b3c327862d12fe187c1cc885f001a05343af8441013a171c032879082df008402a862b0c52187c27984eb0aae0e440b78adc87330084315862909e613ac16882c70272041c1b2827b82f2251401388a4833f18a4315877f0e7e025c02b832900761f24316897f00aa187c33486c30aae14b40cf811d0292217c11c81368077021431586290c5a25fc02a82d309e613bc27582d109ae13541d3839f0e7e2514031800b001200f401d802110be1d7c45287d1047209e413d80690eb9015e04b87c900aa18ac314861f05a613cc27784e505a2279c1958b050722015c2ab83a707320e7c39f8951128a018c1ac838a80af025c0428b350f9218ac314862d12fe0b3416386bf0d8a1b04343866b00ae1d7c006885f047204e4083809f0f9b283c10381ed11bd015e326898b0c5618a4316805712fd1f2602a862b0c5206cc0da885f00161cfa04bc0850c5618a4316897f00aa187c49783a3087a025c3af809f01322cd44f38b05141e1a8418986910d6e1b0c1c885571d0e06d442f80070e7d0e46315862909e61394296837b07222542350c0850c5618a427784eb05ae0f8435040998c5a02620cfc4f309ca0b4415f819e812f025c3bf80108f23021431586290c5a25fc27784eb059a0b1c103840711be15dc4ad477f89e60b4416980630c5618a40198031124625123aec0650d43101c4ad419f8722067c35046cb833e234a350c62b0c52254402a88d30a6618ac31489510c5e234c2a5804913d1197e36185c18d6e1912069c1b5074e016a042c08509f2034c2b8862b0c5218b44bf862f0c3e0b4c27582c70b821d7406f87d10efe1d7c11d84410b8e1b2c36686410d4203e402a862b0c520b44163873f001e06d41d3814d0cbd1dfe78a80848ebb021431586290eba3c543af475d8042021427c85710c5618a4316897f00aa187c07d823b0882171c36586cd0c821d74783873e8ebb18b404285c10c5e1a8600585148cbf017c01181791149036e314862b0ebe0b4c27784eb058e006406d87d100d2256c1ff84231e56023a2e0c62d010a02663178512810b0b1c06984eb05a6021479880de810b18a431587d101f218b44bf8055010a08ec22085c109f613f4497885f0016026439f8021036a0e9c7844657822607f22e0c62b0c5218b44bf8085088208ec3ae87d082df0d4c1b28944810b021431586290fa203e406985710c5a25fc02a861f09e613bc3af85c10656002400680990e7e217c01081b5074e13f411c805f02de191421186b712d61b4479045c181a618a431580850c5a25fc02a892f09f615840b7c62b0c5213bc27583ff02de256a042c6290c561f4407c80d30ae218b44bf80550c3e0b5c2b086a1125e0e8c27d843d141e2c9432b8313055a0acc117823904761a24348868d11ea217c3af86e30d6e1b34003865f0da2190439f8089010a170402f896b106e031c20780ec8d4318a431587d10c5618a4316897f0d421d5e11c823b10be00343af46a18636158406985710c5618a4316897f00aa187c3ab875f08821dfc27e885f00161cfc0da83a70f22170c3e4894505c6256c0348a0d0d42281a3e4c0f9004a3c223c8c055074e06d431586290c5a25fc22080f90d961b4436686b70c82193c02f809d004a01a44a282e312b51dfe31586290c5a25fc3ab875f08821d7607c85710c3e171c36886b70c9e026a3abc31b0ac218ac314862d12fe0154006885f09fa2c9458286a10aba2cda350c62b0c5213bc2728593082210b44b54657874613ec21e8f0e82df283c57583d91649034e2b086570e6a158c0b780d309de139416682bf0aba3c7a32bc62b0c5205bc32b8ebb01a62294316897f00aa13cc277832b125e13ec330465782de034c76880650c5618a402a861f09de13ac27282d70ac20fec4ad82eb0abe15741948657085a25dc4b583bd13122c942a983e28caf0cf423f416f8cae3b4427984eb02de0fec1b2416f8cae18b431582d1058e16440fd816e8caf00e47684633808e20da069ced1013200843158629003600dc06988a50cae3aec319866182c629da32bced10c5e18b427984eb0a260c641af46338c5618a4316897f1da2015427984eb09f624bc18d835e81a7015431486611da201942b880550c5a18a427984eb01f2126413e80d30cae147c319835f11461a8416b83fb1d9e224a39ec423011d1a7e02a862b0c52147c01187d08d171b7432dc6b70cb518c631887c90f6a02b43bf46318c62204c05489148cfb0c6c17446639372290c0638a0e8c930b8c1b2433b8676097c12c8ad68c7318e4331433b94aa))) (q (q (ReplayFast.packedGroup 6 0x6141e28335066e103c208840b072a0d241b3837d0d2a1b8c344817b02420c3c28388bd8a9e1522454c89f114b0004610489f82c6055434ec12102190f9619a83c5066e0f941ca840f08220df475e869c87cb0cd41e283c3069a0d2420583e4912704cc333c1630219138e0ea866707890e4e2318336871b15446ea41a18726138c1c6419b83360aec0d0485590aa2aaa35dc6bb10fb1b8c336487380062752432c00313c1218e00189f490bf119419b485d800627a242cc0550c5e18ac42c485b8bda2cd242cc9030bae252242acad104222d0a429cb0716222c1458a884f0c020152349c1e702151a463488692909f154458346a18b6e168a348c6910b361a82423c59b03a91c263848b42908b2c544228b4e8ebf18b43af4843909e210c583475f8ebe215427d8846907718bc31588bb0a3e22fa31dc1850c751a463168691107521460b18156909f0de41bd8af69093000c582484588222cc2384cb0708222c9a348c62d0e123ab4348484386e62c7241ec1e5022120ee384892709fa211241cc8391e0a28ea41cc46708c628e2419c62d0c5201544ba84fd10b11f6e5a785b716951f46317862b00aa25bc2eb890e8f9b17b42ee466b8c5618a43358663121a175448547c994862c6c3c8c469066d19ae31586290cd6241a3bfc46707891d7e317862d125225b428088528ebb1afc2d94757929e22f429889468e7305840ab47098c5e1c22398c17b02b11c961b3817b0a951c264278ead12491a4e316862900aa212434984ff12591b2e29881588d7f08240ea46a18c5e18b435088ed11ca13f447346a18c5e18b441d883d09f620e234fc5d5066d1a4e31686291092217206fc62d0c52037c34985970b2a22a2349c6290c5a037c4398599118d1a4627d88508d1f2d242b08b2e8cd7257c2eb89608ccf166c2ef46638bb61764004465584be0562327c3491459192e05488748c8f219429788628c8718a4321888c8c8b06140aa464389e60cb427583630c5e21f444488630a620eda319c51f11fd155e1a1833289af0c2416e44d582ce26ea1dbc34f13750e7e43a85d7112d0e6629a853300a90e46392873100a21c22188c13f15550b4e0008a9e84f7011c02487e2847311a419a419f927224d428f887e831f3cac317862b117620744a480450e7200cc01889310a46222204ec0f900d208dc04e416f8382018a06fc8ab1d1a2312060c3b1093a13da04cc6270aad025e1db8062810b18ac123858b0b9901e607b839500a201b626e8f0b01dd015e312843909b900ee07c82710156033a005c62f0c5a0c64289400980ae026419080990012015c042862b0c5218b44bf805509de13ac16682c70016081c03688df09fa217c18d800d02de101c3af806b12b5002e04c862b0c5218b44bf8055012e13f442f8057063618a4315800b0e7e01943e4803b0c5a01e44bf409780ca026431586291e2e18ac314862d12fe110402b831b007618ac314862d12fe08ec0048a7713160c1402b80550c3e02743e4831b0c9e2bac35b86690d86155c2968097023a04dc16e852102190266004805705de18ac314862d12fe015449783a309f610f4188868f0d82193404c898b00da0194060875f04760272060c6290c56002402a862d12fe24bc27d8099013e01b60428b3514ee18ac31482cd058e1f32029c9ed13ce16dc4f8400980a60194083862b0c5218b44bf805500da1f24060800b0012217c3af84fd0472036c07d84410cce0272060c06d00ae0c6c01d87c900a6019431586290c5a25fc02a873f018213f442f8079801a1d7c11d84410daa0084315862909e613ac03c83650fa200944a240c18c5218ac39f80fd00da015c18d803b0f92014c03281070c5a25fc02a861f018214b42ab86bf0d8a1b04343864d0cd6036c42f800d0ebe08ec79740db847204e2060c05700da0c840298097027e027c00740979666279c315862905a20afc0608aa680db015c177862b0c5218b44bf80550c3e0b4415f892f074613ec21e83110d221adc361806d13ce025c39f8013036a04fc2ab8aa70a5a03060c786ca812f01b43158629125e0b4c27982d100c6036c04b80c081b7015c06d83008183015431586290c5a25fc27d808509de13ac57583fd0182256a06dc42300ad0306315862905b200cc4a2406d8c5e18b47884053820e015c042862b0c5218b44bf80550c5e0b4c27982d100a61cfc031806d125e13ec78980971e22067a04bc03305d101b6042862b0c5218b44bf805506360c84005819f10be13f459a405380ae021431586290c5a25fc02a82d309de13ac163809701be1f44029831b0642101c0cf895b166a284c4de806d09fa008c46f885f02262292029c62b0c520b1c27582d3012e037c3e8805500a618b44bf892f002613ec0a680c10cc5025e02a83a7036a03f402b82ef0c5618a4316897f0042017c32386870d26025c49784fb087a0c4204bc057010a18ac314862d12fe015427784eb06360c84203895b012e067c59a84fd10be003406d419f8c5618a4316897f010a13bc275840712b6025c16682c707b61a842bb8ae91e7e237a04bca13140619541eb85671419015e31586290c5a25fc02a805709f613f4497885f0f920034005875f0e7e03ec11d8441074e3c24314862b00aa18b44bf805709f624bc27e885f00161cfc006875f09e613bc27c832b05a6) (ReplayFast.packedGroup 6 0x4ba4c5c36705fd22f60aa852902f622f24c4c3cd05cd25fe1ec83c092ef079c0e84971843e04ba4b5c56d1ad1259e1a4833292c304340aa88f58262229e0bd812a8cdb00645c8405784b224a2027c04f00ae19b445388f50d7215b467a495f87ae0f0247ac41111ea254667c88ff88ca23fa453c66d12a21ae41e083c508b2114c453495b8aaa057c29448a7879a288450e85d30abe340c2db83d107ae168c2ce8cf7041e0bac30683050dd6229c35a49518822102c20788f519f22a6c2328259066a0cdc0598159069a24ae14a807891eb10242af830106060c141b38337066611941de81211a0519b633688f507820f3400c8ba51256059c1998155186e0124015494f813e01f24a1c6b50dd524e618282fe8cdb23d43368943119a24e419983731289252e10485a2928b15b461549438032157c4a1833306ce0bfc182892f0b6e15b46de4943869e1b362b68b988cdb23d4366893912520ccc1e28451049619b42db85a30b3a07342ff857d0ceb17ac2f4466d8cea0dcc336493987820f341e2832f06920d0c48682f9060a000c1738c2c8d9b0f1422983c1079a00642af892b06660d9c17f8305125e16dc5d381671206055c139824b04a21b32497c59d0a0617fc496c54f0a891b362e98aaf174e30e4556816702aa1b340bd820b072924ae1a1834f06920bb45cd491b86ce0c0a47ac411123623d4466491b923624a60e98157124f0774492c15b0235246e125841111ea157c6ec85b7121a0cd422883bd0af615fc2f581cd0bd217fc2cf490d869e00645ce490b86920b82481c167069e14aa47fc33507860d0c1a483cd05da370247ac4090abe0c0c1808367060a0cdc19983bd069e00645d381218b6e15ec28e850280af04841dd85d30ada015a476c30311cf0d9c19948dd85f20a3e199830504530d0c174404f851e1ae467f8229009e0552147c409082237541818367051e217c67f422982ce08a2027cc35009e0a3a36cc34f06651b360aa817f1dca1b5c2fc852a851f0ccc1a7822980322e8a09ac34905b9048609085d302c61b640aa81571d7e0a3c36686b911ba237c088828f045204d2472c5ff0b39237e2b68a8a826b09b41308ec7115204d408648dd8ada36e2366c4110816103c46684090d991b660b1812102aa055c0bd824b0db20e542b68dba91af231c2a684511d6d1b6620886d9119b15b46d946d9881e102c204816302aa055c1448ebf0d9b04442e9826d0ada2a2c1818367066e0ccc2328453068a098433c84dc8d7311941e241218242058c0ab81cd022104860b1812102a91ade07c8ec4813b10ec04e46b381f2250a343c62d1d99171e31285c68b8b18942e240d181f20342067c0f9019d182e310860a8c1b188430646098c42182202cc0fd00b1170e31285c280bf03f402f405b81fa016a04dc0fb013517e631185f88cf31a1c33c466f8d0e19ba32ec6870cb91a6635b86988d1b1b3434646a98db21aa233bc6d90ced137635c84dc8d631acc26e46af8d621372356c6af09b91a0e35684dc856b1a0c15a46818d020ad2076c0f701d903a607b80e880bb03f402e40ef81ee03ba0b7c10502dd025e082809681a703f4069403b891e00ea05fc0ff017d1b8e1228ec880c7041403140d98202036206bc10101ad037608080dc8ab318bc2ac467f8c4e3a1a2fec62b0bf9174631685d08c3b18a430e45cf8c5a173a2e6c62d0b99172e31685ca8b9318b42e440f381fe03ca30dc6290c35186631486188c2f18a430b45fb8c5617ea33dc54905fa153c18285028ccb04dc15a867f03bf1b34332412183aa093412881d103be079c0f281210abe37da090c24b02f6058c1ca840f081604842288453118e17fc2cf86250cda05fc33d852906661b862a783670a9119ee1a18345069219ec342c2b509ba3b74342467b95222ab442589fc8ceb157c6ec466d8abe30e21f2c3491859048619b804f07c9015e6ab8d551a9a015c0ac815504b2059c0908cde80af356452b8a590cea083c10588d702be059415a867b0d0a1b8c34386e10cda1ae40c888cd07820f1424484590c1a167402b836d068a0cca46bc20b041e295c52c8157049a30540bf82b50cf61a1437186870dc21ae436f88cd07820f1424484590c1a16742db80570bf20d1429548cd94ae2964204840f0822102c2cc8d5106060c041b38305066e229c22984dc8ceb05ec0ea824b04b2054466f8395081210446a8830306ce0ccc1a7812180322e12084c1210212385c4498d648213084433a81090d3b000460e46758d3a061460e43958b4a0f142ff8451118d048609083951c3e224c6b34395919a0e54248c16302a90e566b48a5d14be05540ac815f02ca0e54109820d056a19ec34286e30d0e19d435c826108ca0f141e18335081e102c248834509b90e561ca8154919b1a7446648d3823e043234ec1630d3923360c28c16915319ec15a4109824a055408481d08d830ad434386848243227c45481210d2f000460f4689830a307a090c211113e04841cac00500021a241ca85a30b6e1a562af8c248d130f141e18335066e103c2058345069a0d24290837d0d2e1a5436086e30d661a2418785031396015a090ce9b0496084444f8155030a308c0aa818502f6048422888c70bfe16942088394918f17a42f58527118b153c2a3439588120ef460d8301060a0c6c16f8c188243)) (q (ReplayFast.packedGroup 6 0xbfc182855f177a059c57485b716012f2e1a7834917952f7e204830306ce0cdc199846517bb0d3c1a48d21179700645df4bbd92b63afc0aa81570a5214ac0bd82890aa609cc09581310a1216dc2de85bf167a1a12522ca4516062e56199836706360bfa581c34312f60bb2522c40908160c04181830506ce0ccc1a78a1d027a3afc0aa815702f60a2409581310a12141c2df8555148a157c580c01917c5291619b8465148a3adc2b6824d1a2104f60ad813d14f304c408b40798276128403c8d6902f629062cc815493f7168c6dc8209026204b209ec3430a420ba4182850680f31044205840f027a27ec2af892700f20cd423283bd05c2346203cc34d06922b6c68c8465066e01e4512c56d1bf501e612c81d5016605641078078924f10442b689ff0b6e287419a8333077a0d9c2bf8927117928761a182ed05d20f34182812093ff34bc02b8e1093f704f4208855f12ae27ec19a8333077a0d9c45e815b02ce00645e785b7172a15fa4fdc34f069200645db49578822255c19a8333077a0d9c00c88bd02b6059c08d8bcf03ba26de2db857e92af0d0c1a782ed05d20f3418281211439172e08180ff011d04f6204855f06020c0c1828367066e0ccc23283bd069e0d24090813d0636348a09ec31b00322f0209dc13d02763994208855f1d020f041eb8e4911ba0dcc63f413b894204f42e586b91a7a255c00c813b17ba04ac4d0c1671341172e204830306ce0cdc1998465069e172c69e4957942e0674150885f827e04b22e5c01917b904f6250813d10be172c4db86b912ae34aa4dbc4110ada38324dac3491d4d25ee1e683c090bf128409e85cb10be104435c89578006302a42fc0571a55172e250813d06da28942ccc15b07ab04fc08b436d8822102c2078b0316023ab400c83351796114c1998c6102ce0db40aa85290d6205fc78d809887a338bc69583778692119419a413d827a0ddc7468367060610246de4377827a0ddc4ff816712ad0dde20483031b4e239a09ec55f027a1ae42cc8a3d1a7e2904512815f02ca0ddc1e083c5041e082c1e883d508b21a14605836d1d6d166609e855f0b32057c0b3816506ee083c1058bdf07820f141e683d107aa11642e58333003226dc4da8b6106da1a122e5c34305da27ea2ccca25027b157c6d1840906020c0c2ad8367070e29e41998bbd0b26148442f82090b32166c097812d0a8604f42e5897a977b0d9c19989ad10bf0d9c42f8d3f177a325c75ec1e903a12f7e00c8bde9d5b0d3c2d0c01917950dde35c816502be157c6d18ead147a34fc52089bd192e3b1417f855b0a8a17fc0ea8c0b04a23b241b683770b4216e42dd8ebc9d930ccc29085230bc22522762c367070e2ef41994ead82ca059c0af855f1b463ab417f855b003215144db89b517be17fc0ea8b6104a216842dc85bb1d6e0db41bb8ebd8d0a114c1a683349d6f0ccc19b834d068a11643424ead86ce3ab41994dbd8d7236f2756c3430cfa27ea746c3371d0f11946dec56d1a1d369e1a789fe977b28fc521832d06860d2468f8bbd05d91b2636486d70bf1368e0c9813b02552ef617483f91dbd2e5609f8b9383ba0452545c13f022929e6204830306ce0c0400c8333069e0d2418d8bbc94bf05ec50bc13f025512862508a17141e297c6c284110d7233b453c8a7b82ce00645c94a79941e297c6c2815502f61044097820914f1297e5078a5f02ce2e4c54586b914f52a2e204830306ce0cdc2328a7b803233b252fca0f02ae05540bd8289025e04ac104813114be29e62d185b70abe369a52fca7914f61024205840f06020c0c1828367043e142428383371ad616fc2aa855308a609343424a5d805601241994a17941e368a250ca17141e128435c8b9502be05946b4817b02b2297c104812d026236e42db8a5d151536e62ce85050bfe153c29088e70a89297e2d285a3051a16dc1e2845914bd35a6097812b041216942ff854d0a8e35361d6897c972b12845124ae98b46082409681310a1214141828521155f239c17f4a5d82ce297253fc0191711297e2e985a50b46188430685bf0abe1bb453f86c094bb006452f85b70b4608242b6812d170e04c40e685050a3e15f24bec1c71dcd255e0ab8155049605ec52e44a1941e1044250897d02ce2e2c4ab817b02b2006467282590ada358a4abca0f082212844ab4aad86920f64170497d82aa05ec4abc12f0256082409888c50b6e248e2af8d8689431024507830106060c141b38381070e0cdc1998465077a0d3c556815b0a42148c28185070b6e165409889230256150c2a0895712fa112c2508583150213da556c15702aa092c0bd812f11ae08242ff859f0b6e297c545c55f19dd297e2af80191729297646b812f145b17fc79148c58b3e14142ff88c4943b00645e74a17941e285c67584650d720cdc204841106ce0c0c6c14a17941e285c6c18411143a28960ab8155049605ec1ca8a21841204ba50bca0f142e28760b3866c942f283c0ab8155049605ec46b812f0bfe08242d2840911da0d3c3364a1386920b841de8334821708240e681290262042a507c16312c12836098810c940f1ae448dc3370812246a501c4651d6e0bfa4ffc0190ada2eca4fec30505b91b860aa83330a5205ec37049fb869e0d2400c8bbc939707940e849bd87b60f024d6c209135304bc4d0c17b02a92666104815902f6) (ReplayFast.packedGroup 6 0x3b2e2cd8a59145a06aa52cc59b160519b63368cea92d705540ab817b049604bc10485a50bfe14d42988a59066d166e204830306ce0ccc0d5840906020c1418183671d02267c76585210a7614dc0a8859b0b2a0754281896a9d971024180830502aa05ec0c6812b184204c450c4e819d9606ac74084a09e270ca47894ecb8356267c2508ecb02ce295c2088b8b003236f467248af915e0cca789c3cd05d53b2e76581ab1e2628b278bc149025528b619a815502ae14ac228817b049617ac0978a2d0bd13c4e0d588af09413b2e0d584a1133e102420886771b0a15b46b181570dc209641a78a7b99ca00645c54a5988a217a42f58526943315442834145832605140954a1386520baa4cfca0f0355237e309838a91a711941e14607879a0f0a0e6cd0b12ee34ba0d5ca130356181c46985d3039a237c0c38a590d720cd4199815502b211440af816702ca092c77786270a5e16941088213041a098476388a9143200644cf4a59881223b478b4a138c0e07340d588d311be3b141a48a6314ca1024208840b081e35bc24b8f051ae9237e6bb8349066a119467688df14f6055246fc1851845234e303816302aa055c12588df066a14ac22885eb0bd217fc469860711be0ccc0b1836702aa061c0d581cd0812104450983031c61237e0b1860702aa061c0c281ab039a0d2462a46078356073446f8d591a9e0d2430348df835607340b188df02aa3bb41a48a591b820dc445e4a5986920d3c5cd8a590d722aa600c8cf694b33b44204840b1d960c0a46fc163009e2aa46e484f9069221440aa82890222043416e852904da08c40d383a31d81229620488ec835707340d588df14b222947898ec51e2f0ccc1b88f149e2722942088f131e2b0ccc1bc8c1a8ceb154429c833502b214942ff8451049619d2789c41114d6299c207840b05ae0d0c24b87bb1b053c3611d86849deb0c5417f48a5914a061c0ac824b1d8a0ccc19a836706f21144777855118420c6417f4eef8a4a14e4764c5eb0bfe17a2762c18702aa1484777853a9d6f166c29c48a58812061c33b8eb70aa2229275bc4090a760d9c18d82fc94b3237c0008c2291bf0eec52c8e8111bd29660b18a5902aa061c0c2841118c529661dd88df14af0c6417f836706d20cca46fc16302aa061c1968ec4861f06340aa41ab839a06ac6ac830f1aa20a3e2088371051e3c1a187c1cd0356356475b82ef05ae0c3c46f8d56861f07346ac8ed114b2295c2a8818b1d92060424b815f02ca0ccc19a836b08a60c3a768c45906ea0cda764c5bd0a0610dc1e04eb785de296452b82d70812102c20786771aae181c24bc5510302062c0af8165092d181e19983791829125e1a68eb68317062c3038538830315440ab81550a4e14a41448181092e09cc75bc345061f1a1435885bf1dea0c3c28146bb82aa10447648dd686d30d0c33e41ab9d6e058c768815702aa0a2478684f903562c0c77641ab9bae0f1478983330a52000c1b481ab01321aec0c84f1384520cbc18282f89e1b058c0aa804f1dda058c0aa804f031a0d0c1e083cd05ce0c146178f0786e20be2768ceb71da2237e18c88de9da3058c0aa804f1da23bb619985330a513b461a1831b1da13ade2088eb71bae058c0aa8ec9831a30ba0e6cec9039a3bb478380011e1a3c460028c1a9e1b3c34787c32105fd3c361b3896718313bb676481cd1dda3c1c0028f0a9ddb3c1c18c800b0cee0bfc2628381000227347764f0b8002306a784c213041a1a12783c16302ae05541258f0702f6235c2ff88d391a61692783c16302aa0614204841114263bf46268f0586420c0277ec1630dc222be1a187ba8cef0c6418041cd9d9222bc0e686771aa23b7e0018c149d030ca4724467782c619dc77e88bd92ce37040018c2c8cef19dc0b18edf06ce22f41a1832f1d020b9233bc163060a0ca433b8efd86ce22f4777c32f078919de17c89671b8107364578ec9039a19dc17f836712ce353c33b88df85fe0d9c76f4677860a0c6409a8d4e839b058c35c815702aa3afc125817b11ae17fc2d2859d045e0a242e98111021a09b40e681a704c2237c33b4eed85d60ba4221849f09ed3b7e1998edd86863b464bd82e48cef19dc77246bd8cfe17e436b86bc915f3b24208840b081e3b446a881630ada157c6d988af1bb13b46204830106060c64765c3671d96058c19b83331426055c0aa8ebf022204342298345152209b414481a704621a12767c09f00293b362328cf69d97259c6a74ec98a5a013c296832d07763b162e9856d02113ade2048ead86360c02734c0051a552ef60b1864492b7058c088494b814a174c2af8e690b6e256c5de894a9cd339a426b8e4c977b05942d1859d04121884149860d025e04b437286ed02f604c433b81590a0a098428f820b039a1b042be8b3c929705542948bbd02f613ec4a5812e9ccb0d24718800318a929762088a131c610dbe250813b00f229146de8a5d1a5a104446e836f1d1a399419a4e8d86860cbc1768e81879a0efa52ec4a1027601e45228a5d16060cd422c8e6588a6157c2cc8529177a13ec27f8509060a39264bd82ea94bb104452e4dbd88ca2f3619a83c306862c061e682ec94bb00645e68c6302ce0d3c52e8154948b29145ef86b9160234846d3c34918ff0ccc5f1c36717970bfc1828134960329145ef8bcb066a0ccc22c845306ce)))) (q (q (ReplayFast.packedGroup 6 0x8a60bd8109082a1a9447282290212295c0bd88ed030a369c62848ed8d4a37141a489670dc20d9c0ad854905fe143c08b48e5821205ec20a86a511ca295c4768185127127ee1d682fe9273295c5ef893906660d9c17f8305026a315249cc6b917b923b66d38dc891cb04240bd86a514ae19ec0c281090d4a295c33d86951b4e15b444983030a9a10242ff85a5042230fa449c367066e29fc2328c028cf704242b6855f0d2a19ec1a4833508ca24e400c89fa8d4b0504095467b973636c402b8aa8882b291420a88c51b4e3902219ced70c1910560bd81090abe105408e8185086623b463a8c7912ce16dc1b3867b0a9a1024472443394e631d450e8c78882b157c20a88930692259c1b382ff060615242a683050812153c2ff82db0b3a35a429285731bdd1056084855f05de174c5398343069a0d142b682e9155e15242a383670bfe0cdc53d812f1ad20824254859f0c4a10cc20a86a50d461aa4341846b00ae2b2253dcdef143a37aa449cdc51c7e224c7214a45954229ec0848a4502752a8603c8a7b809e06140bd8a7b154223146d38d2117be1ae2550c55f15422ba41a4896706ce0bfc19a830508ca0b6c1eb8c0e95d3300c503c465140d2a86084855f14e636f45504aaf8ab6071c0e181169543302c50e8c0e94f7061453d8da718aa1a5453fc01916b129ee0bd8a7b172a06141a7801916c529ee084836914e70ccc370836702b60bfc2a48117038e156a537c1850d2a1b845ab81511d3524361a48dc11b7a243467c4a6b821236f467c8019029a1eec1948013022e05be1d9816e94cf0f844854a6582ce00aa516c14d0642145a49ccba712722e6a4fdccf71a0624e61eb82db115f0f04452c30508120c0234bc3330a4214ea33bc34905de154450c8505060a10f417f849706ce181429b453586ce14d418184090b4904262b58108835716f449c8502821327ec08481ab0cee36041b889671ae622bc6cc85510a76063460f467793f606ac516810913f606ac1778a6f14e60b5c33b8a571b32154433a853b06ce0dd417f8497060a16f4281467785ae04244fd81ab0d2e35541778a6f14e605ec095812f0262082433b84090b46169429a86050666295c4528d988cef19dc1808d9914b30c1450c4a2d9b4e35ca34bc9fb03561a5a4fdc56b0212058c0aa818d030e06ac4b08c32933f0f3448549899b0a248e0018c22821315ac08448c787023bd2121c2430b99042608481ab141e366c4638d7312ce0d9c5e589231b0124be1848134918f06ac2af8d9d118e366452b8d81115e248e1b98c1e918f16dc206817b02aa307c4fd8409118e235e0018d80918f0c0c1808367060a0ccc2908502918b19f418d8343155d224e2db840d825604bc098820911890be610481d082130be400282f9081a042478546bd84b23a5a34ac167069e1b82206cda705f20424206468987de0baa206c56b081919be18d859b88460c02209c3671de510360d58d730356366c206833306ce0bfc1818305063210246cc892f0b6e157c6ce440d8686103418c82e8881b06ac1a18d990abe36742db840d0a42148c281857b060a2622206c68902a90be608481ab0ad63552084c5d302c604241a483350a5614a416e82e10222043424482770af21af2090c0671e0504260d58109024215ac17c8dc507c7001471642f982c6055477e82299bda069e0c28c76824315ac08481ab024238fc4498dc48243058c0d581550d2a0f8c6e9816302ae05541448ebf0dc20d0c1a6834505d22a8418281a705f2104c20681210cde13720d3c37318650486001810d034e0642084c121021208a452b889f1b9108a60b1815702aa092c0bd88d70bfe16742da832105fe14f428941098b3608a417f856b03560cb42e9856d02120c6c6e2422985f60d9c211816302aa06ac47682290665166e180832106020c0c090859b0ad61a522cdc367066e11440b1815502f6055c12588c70bfe16742b581ab0b3616dc63a81851bd504862048f05024123b66e2818518a1048620488ed08120c0c1808367066e058c75f8923060a15ac0b18ef1068a05540d5812107c706144498c74824337ac55083e30241248e0b181550356166a34ac1ab1bda224c73b459b8b3606142af831b18ad166e2af856b1bdd12862af85fc835729640d584a1133e31fc1e083d71246000c34a41ab8b36267c0d584a114b21ae46718019145a2e22531c0031831296625086b90b360d244cf8ce3133e166c1a4834f14fd234e177834912d63b4457488a58b7a125a250c4a10822166c4cf88a51ade0b846b783d71245229645284a1881e102c20884090b36267c1a48a6514c635bc18084a1092e0c846ba44a18356267c2cd8411069235bc2048301064212822cdc8d31d02166c47ac3710665166e4698a590d7206ac4cf859b11ea29ec516c16714592966469899f1d02166c47a84111e29234e581834f0686267c2cd88f508222e2c00c82ed19ca0f3446948f5863219dc336c2ff06ce0ccc2048edc8b37267c16b8e810b3623d452c86b9035628b40b3866d066619d429a817b1442169252cc34f133e0b5c740859b11ea06ac4b585210d7219b41a183c1078a0f34197853b02f604ac0988a19060a0b9a47ac4110816103c6c18a6714d6125c78a459b9d96059c2cd8a590d7206ac740899f06660d9c17f83050cda154433a88f50a0d) (q (ReplayFast.packedGroup 6 0x19ec1a246bb830e10521a2c34514d614b40aa817b030e3bb4352834305d20c1418c8c330d7636f47838cf8868b29ac00c867b02aa05ec0c38eed0d4a0d3c5aa424d84e6264a0fac24d009e29ac084834502b6059c08d81170262266c4e18dbd18ea31142a8850503ea16dc63c49c39802302c0fa85510a0a16dc607499b803215b45ab4345849a013c1a281551dda29ac4cd856d1889266e1a182e9060a0bb41e68a6b1b7a0f041e18c0b065e23921a2c04f02aa061c00c8344932717e436b8ee491cb154428185950a6d0936027824d02aa061c472424d849a0424535816714e62d82472c04f049a042402b82d71d7e05547768343069e0bb41e6834516fa2dfc4cd8ed1078210440c0c40b03010d1602781551dda0d3c75f8a6b05ae0d145af8b6116aa264c1778a6e868b0d3c4728b5e849b042402b8a6b0ba6006460489c3138e302c768855114e6055c2948527049a0d0c1a68345143a0bb42fc83cd0dba0f0420586b494e7056c09e811b0cea07740a881d294df013c7688181081625aa535c37914bb063452bc69702a929160018c0c94831afc09649ff82ce055a486c6bf025d1a6668080191749013e2b5804e88b3000462b436d8002314a1adc4cb01e5084e0028dfa841b000c6e0413b8826259a03cc27f036e0b52027c079009e04ec6f6800118ed04ee084813b148101e609d890d06b6013c09d807902aa057c0b2845902620494000800504260844106836d0692259c19a82dd06ce12ac182839705fe0df457c8afd0d320ad24a5c0051cbd0db62b68dfc80f31164098835b009e04ec03c8005024a08444a581090ada2e5409e8e1e86b704ec084889306b6013c09d810908b204c40aa813f06d9135e6d38e3e86db37ac6e2834912ce0d9c1b684d71ba50db62af83031bde10241b6445982760784084435b821204ec449804f027601e40b3815908b20d6c084815b022e157c09f815b022e04c46f58def14f616dc1998db905e214221adc35b1a5209644a544598212056c08b855f027e29ec5ca407982760552027c13b00f227fc027810902aa05940af815b022e046c0008131024a08445228c550692259c17082dd066a0f5c1e783d3072e116459e8b3f1e1129160fa81fb1c022ab466149ff8212013c6de815502b6059c08b8131082a15b45da80191a21013e0848893009e05540ad83d5021105162db850880f30514002813b121a01e20a2c13b028a2436084889382aa19ee0ad829f829a045a0a2c29f028a04ec08485d30abe224c0aa81590d2a056c0af8165121a0cd42328117026204940008213042208341308ec711be19ea4abc3d70b0124360ad83490a4614847178e330b6e14142be81311725224e09d8145053e174c0aa81590d2a057c0b28001121a04c40928213042208344498333066a0d9c23282ff04c20c142b68ec705ba2af455c88a891270d24290889305fe0c142b685071bfd24360ad81170211237610881d08cf728bc51988a8882b0844092429f828a04ec462829f066a1194084855f0ada07840988155024a08447068e111a16255c1b6c5b71b710a7e084815506860bb41e68dbd078204f41b6841483c30a7c08b4145821201e448688dd0cf605140a08f29032a04b42af856d03c124e60b3815491bb2434084859311ba295c0a281411e5206540968119022e09fc11e8ee905aa040c07f84f1085a023a486c1090d4a237433dc67b121a0cd434a84650307060c5ce48dd94ae29aa370c3d7197508a61a783491735078608c8117047a09fc10082d502fb040c276810109e20ff403e407980f2013a09dc17d0452078409d436f838615620f0c17b03c2001408486a5000630ca0f0c10902f61a941b7417d821205ec09d86a5045205f40f08003000a1a9461b41e19bae0614631417d821205ec09d86a5045205f40f0800508221ae408488dd19ee0d2455686e1191a056c75d83c107ae340a46ec0030d2a1a9e00c8b54881f000c1cac96718590786114813b02fa0784493869511bd078634a810902f61a940c2890d173a0cd42328183803233e20bec10902f605f420888dd06ce3a342a486e102b6045c2878e4882fb04246de855f0ada1a540bd86a514d6060c0c2817d11be28cc5178d0b13fe08440ea81d10496054412681e1072a1b8415a840b081e0d341a286b488d7027c040440d8d4e11aa1b7cdd3030a317a09dc22902760dbc1148e5d000631da1b7c36f021208a409d817b1272000c2068005186525f62468684881b157c2b6897d081a16dc69b80571c4125f669a80571c3d24e60bd8e5b1a5224e46e98ea3129715b47054939881a157c2db8e5e86df08a409d836f1cba00645ec8c77069e0dcc199436f8d2a0d6c0bd836f127200144764939881a157c2db801917b523b600c8ba086df00645eb435b80322f2209dc35b06de04ec47684110d7234f44978d2091db34b41bb8e3082770dbc1ad89390276013c0c288ec827704ec732833508b2114c4a5493986de0d6c52e436f86b60dbc027818506de013c476c00518c50d6e1ad8079009e06144768005124f30141bb8c4c91db1a5403c804f030a001446f435b80f20d6c02748e586860bb41e683c10822237e00c8b5a882b04242af8411124e34aa1adc1090ada05ec196841505d20d0c1998a6f0dc20d9c1ad815b0a9225f408b4415955e15242a383ab11bd) (ReplayFast.packedGroup 6 0x15842bd8b4111cb18bc3148333066a0d9c33187310a95228e2a8852b06860d241748aed10672394392c62f0c52055439283368c0f044c0b843a389f6174c18284f90c5a18ac27984eb058e0afc1d1853515c20d7c180860712820b644ac883312e6198c48e857b163e1f3e2b182668c0f174c316862b0a3e17b428e8883163e07bc2ea893710663c642c843a3930e13ec1d185d3060a18b4314861f09e613ac27289ed0a3e17c42f985ed0a3a181c58f88a303de15841758363162e11fc1e68021007e25d43e7846708b603441e08ec308621ab24f6c4fb0ba60c14316862b09d6139417583cd0af62c7c2b0847f12e6198c17483430a56056c4f6811b0ac607740e98ac693db058c53646078baa17b458f8561162e181c175485784b60562420c1ed021d20ce27584e5078e11fa31fc8410c7e198c41948418c5e18b431588570cc6175448c891d09fa210242bc62b0fa2276427e88570bae20fa4ecc62d0c5625cc2eb8910938f18b431489750cc6247a47dc2d1057e04b40cc48f98cc618ac31488fb0baa23e24e1c2d1057e065a2cec5b70b39266e3178629070a15124bec9ed00062c2a4b5c3d7077d25861a5833292af05641cc8336871b13cc168838c924f1b5c356490d9e361962452c3cd05bd1d5e45285088a7314e4317862d0c521d5a465c52f11952396331815691bf16dc2cf48d3956e2d3c1088ad691a32b4c12c8a4c919b10ac18148bd88560c0245cc3210a25224e5978601166121a659d8601166d1aee12d8e9a8d4b25c45554697885616ca33bc37906e2277233ac18d030e2742207c62f0c52103a323c16112c11696228824b0bd116662db8b108a730e64317862d0c52232429788d08a6b2c6c57b830915c1135e58a8af506122cea24bc52f1171103e205864710d1102e1cc862f0c522224298888c87cb05840864311800a0c421e8c25b03a90e560dd838d8032018a159c0fd0d621abc31a8f4d00ba0acc781437580c6071400a40d981b20374140808086d70a0c0ba4251837a1562105c19b033a06e409641f5854e03ca0f0c5510a5106ae4eb89d909ed062e2ff8536830315ac09241518b6e1412092c109024a05440afc1410d4a05ec0f0415182120494027815f02a2259c1b383710302061c44941819796374a0afc04f14d604240a8834912ce2ab419a837108a211940af815502b2056c1258eef0a3e369c08d81dd12ae06046498ebb1a5d06060aa816711bd057e0a8804f12ce0dc4535818717c630ba0a8c109024a224c0278a6b03ea061c616412583ea013c092815f03020d244b3837102a219d40c5415192ce0dc4535815118bd062e26b8e5a8303057c02781f5024a042471f8ae715c6154452f853b0cea0d9c1b88375092e06ac716415f809e07d40928a6b03020d240af867518e906065358c5082bf061c61941518a6a04a60bd8a20824b07d4092818b009e29ac084815102be0604094833306e2249a094c34904161a5c0bd812884170d247688371065e0f4456c8adb14dd04a619b84651a12087c09f8128830305440af804f14d6060434b83670606102435c820b0cea302a105c3491a3e289c51588d2830305ec095812f0262082429a83330a420d2419b853708ca188468f8a270ced057e0278ed102aa3afc776834902be082c1b8832f07a22b640c083c484170cdc232856d1a11057e02781551dda0d244b5840906060c041b38305066e23942328d1e82a3013c0af820b02a2056434b825906e20f4468c83490ce9082e1f2815f809e3b441c6815f02ca05440ac86970496094412c836706d60c0c20483c1078a1224228832f1dde19d4313852f1a3e28f42d283cf04161a121c6c04f02aa055c4b5817b1dda0964204812b06920c040988a591a3d062e09281f5071a013c535818b07ca0e5434b8371081619d4630440b869228921caca5f0211062e0c58167072a013a1c6c12503ea04241c6859907cb013c535815512d63bb4208834918990e36092804f14d607d4084818b02b6059c0a881170d2e04c41b382ff060a286400c8b608317013c535815512d605ec776840902560d241808131060a2864629415182f605444864125809e07d4084818b07ca0e340c3815502b6042408b8131024a102c19a86751d0d102e0c381550a423adc762438d87ca0e341b8840b19fe33dc207855106922494294440b9da2119435c833508160d245488a93092e371a207ccf519ee07cc5568c8c87cb04541c6837114e6056c08b811b00ae04c40ee8cff03a2074c2a8850502a2165c29c438d92ce3b3419b418b831607d41c6804f030e05540b3839594d6266a1c6c04f071a22f41b888cc871b013c53582ef072a29cc0b3899a8317013c0fa810907ca062c08ac18711ba055420a81dd02b604c408a418b809e3b4435d8131081e0dc41b58dd51b822a5c54d838d14e6286428283490a4a062c0af8165061a16fc4be8334881f3b442078a1c8d7729ac4e143e5809e07d44e381310d760bbc0278ed114d6042450e8a7302b6059c08d81dd03a605441f280190cea2d82539ced102aa3afc7768349065e2a446e38a6f878a102c24b4a1d92ce0ccc5488a931b8e154450c8505087a125a4e3c04f0212271c0c388dd02aa07740ad8114938f013c53581f51387042408b815b02aa0f94776467b9d2a045a1a2c305060107d60fa804f0212))) (q (q (ReplayFast.packedGroup 6 0x1662188c5010b4618b431582d1058e1694290851d111625340b884fd062221322d2c62f0c5a18ac4a389490b6e17b45a18565168d1406317862b0a010e8e1d18b0706660de44ee45a386e627a2248c49112f914062a883711292148c2058ee2892303f408f8501092114e620883c08a6b14843e845018c5e18ac31484ef09ca0b1c15f855d0abe15842b1842d04ce14042a2854706ce05ec199833702b214842918663108a2592280c4eb09ca11fc27c84f30712214c280855106e23c1c42c88448a031394277842d0a011246317862909e613bc27584e5058e0afc2ae855f0ac2158c216847f04ce05540bd854707121244280c7090cd62d1a16dc34905b512460aa840b85a20b1c0bd840b02e2285c33a4395963a2c8c30085ed0a022c8208fc86515ed03f6317862909e6139403a80fd0716151207ec07505a20afc00384f309ca0e2407e819d0a7103f603a885d160d01d61828075023e03f20d5c301081210ac2d18b4e823f0c1408f862f0c52151c18084091d260d9c0bd856b0356022458b411f823e0e5418282ff06ce259c4628aec823f001c182811e887b058c44d411f8aa2262c08f8ee30a0a05ec098812b030e15945594395860a001c58e898b0aa23b8c282817b030e04c40958a9e823f15444c583011dc61414204817b0262168c095811f03022a7a185c63b13d106ae315862902b2169419b40898c5618a40ac85a50789001e003830b060a13cc272808905fd03f659182ff06ce0ccc05dc3430cfa180a044c38f0c5e18a475a4007860a0c2c17f862f0c5213cc27280070a8e0e3a003c007060a13ec18583010a6a06ac228807509e6004407e83950c71001e182830b060214d403a8089025a04bc003817b017603f62b4856d0ac61f6a05dc2c705a205c40d5845109f610f403a84f309d618e40528491017600641b180fd0caf058c0b389a281fb0154256862f0c56187c44e87210f1a220424680fd074a09f40128ed889230b1c168862b0c520b3415f85e909222a1a31cc2c705a205c4317862b0c520b3415f82650bd22a1c19d816310ed0226182830b01120c0229ac279027e0224096430b8a6a15941854599831a22ea29ac07509af218c58a430b89f6015403a830509f20c2c26b8b4f05d616dc2ca83cd169615841e08b30861706ac22884fb00aa18bc31586290bd2092c2af856d079214d4590830b1d5e15141a188e68a6b16dc2cb81d515a50f262cc8b0a8747000c199837113d10c2e27984e5071213ec02a81ab095a10f403a862f0c56187c4c78b2116222d0c74f830b1292123429d86b5052e1bac3054279827e00520d5c4fb00ea0c1427984ef09d613941d1852506860ba4301827906920cdc1b382ff035509e627c830506860ba4317862b12de14d457082d912aa0c0420483c704f22c5a1d1c075060a13e41e483430a460ba430186390746193e1a48155066e1c941cc8aec8c7314d41a48add066e1c941b88aec8c072c8c1a48af487930cd403a8b23060a13cc27583c906be0bac1e68603163e15841e18b168c0716dc2b28b20879301d4591830509f20ba429a83a395c20c0420482790ad62c5a13cc96b0abe2c7a03ac3050c5e13cc27584e50ba60e8c02a82790baa17b403a83c90c060d7c31c89348c070bac3278603079a158432b8409077e0cd458b465780aa18bc4ae85950aba0f0c347464f8ba613ac272863988fe1584301c335163d0f26317862d09e613ac272896d1276121400c836280eb09e42f683a300aa175c2e983050c5e18b41a18075122e0ba416382bf04ce158c3e7407584f20e8c02a85d50ba613ac27282c7057e01d4052848504d61f4205ec601168101d618283a3068609e4174805500ea12dc05e83c88a03157458f43c980aa1a7c57040bd860a0d0c17480bd06920d4c05bc019136501d6182834304f20ba405e83c9087a0e742f8861f0d5a01d476180b6879326141a48986817b193c51c40b789d6174c27283050746015413c85d50be217cc05b847f0bda02f41a48561163d02f627584e508fe158457740b7868618bc3e182e901a20d4c1a78ae080eb09e42f8843d0c3e0e743418f350d6a140429183430bda0e8c02a85d50ba60c1431784eb09ca01d405e847f0fa20ba405b893f104e180c07640bd84f20e8c02a85d50c5e0f2405b80bd104e0a6407643c9868609e41d180550baa175c182862f0fa20ba449f85950792242203ac6d10ba613ac27285930b8608ec117823500ea159c23f40758c5e0b34163875f0fa222543ac88eb11b201d40eb865684f30e8c02a85d30c5e18b4315861f09d613944bc843d106611fc4b78663095a20e448c80a50a4a149c1ce848b04f21f2c05b8639106109e607c827900523b6231cc0f7053218e2451cf3501d91d6e317862b09d6174c272847f12de122c41c80a500aa12b431689790c3e24fc30185970b2a23bc4b2808901161d6c41880fb0c7303b431c84dc906718ac316862f074625e418285670ac214941a182e9127e16dc3e7cb1f06922bba0d5cadd1d6206aa1d1c3a3114613ec2a8851f0bda24dc2ea88330ba60b1c15f87cf0ba613ac27289d90ac211fa49bc5d309d6139416382bf1066158c2b0826708fe271a419c8331681228e1d184fb0ba60c14316862b09e613ac27288a30aa214844a0835f05d624dc23f897308c623945934937879a) (ReplayFast.packedGroup 6 0x18a433185d7113104d612d81d2823f266c003407580ea135a05dc3590f7501d603a81ef167501d600382d1059a0b1c15f899b168e154403a8ad70176159c2ae8b4b026a07740f3811f150e14140988118826b2b5c0e882090d2d047e5a5862f0c5613bc27582d1059a0b1c15f85750aee079c293852512aa2a1c09e83fc817701d456b800713362d1c2a88055169e02ec08f85950b2e1584598862d0c560f0430181d0823f01d4003899b168e154416882bf0a060c140d5820911a603ae0ce812e81772d3c16382bf00ea099c003899b168e1544317862d169616dc48b80b7803a0cea03ac00713362d1c2a885630ad22d2c5a785b70a060c144c58ee3031a27d2003c0b7026a03ac08f84f309d6001c1af8363068600641c68332800f047c09a80eb017604d40758075000e0d441d14075826a01d41a880eb026a0c141d1c2dd15e90e3652a83671b7a3bcc5984007826a03ac317862d060a001c2898b3a831f18bc31687ca826b02dc09a8e93082615941b3856b00321b6405b8125137d04d608f84d50c5618a427984eb09ca0b4416382bf071e0674779818f0bce120409a85e904ca1a940cf85310a5e22dc28e8638831f0b4415f819d016e0b1c00c838d02ea0e8c1a78867076e06344cb4135823e13cc272838f1de60b4415f819d09aa18ac31484eb058e179c240801f0bd2099409a8171006a1a9400f82bf09ca03cc168819d09e60e3c0cf840f031e102a09ac4eb023e13cc272838f1de61204181842b09aa02dc09a83bf08ca125a26ac4f309d613541b1450787b60f0a280c4bb05323baa03ac0eb023e18bc3168513124201d459d44d58032104a248c7b91032029c47e43a385a20b1c0ba84f309ca0afc1c7819d0746265c4f481670ebd0e8e27984eb06c602dc1d18490892f02dc0928b2e88731d8c3ec80ab0fad104e315862909d6139416382bf0ada15ac13284810bd1102e05b840b13a23ca44f3440f816e18bc1cc83790a5e103c4e487e50f3a0cbc0538956881f18bc1cc8496877f0b4415f819d09e613941c780b7139229241bc818d1076103a1cac0d101a618d432c43118aa22c9a0f7c62f0c5a22e20cfc63303dd04d6317862b026a21fc44b851d112904d60ad862f0c563a2c0cf40eb8c5a18bc07585130642047a07ec1dd03ce046453e40eb826a0c4407e85d3023e03ac1df8395063623e21dfc4f309d60d8c1a8c67d023d03ae18880b70c5e18ac27984eb05a20b1c1af835101d605d40f785d5110a24f4199852f11ca13521a8c4f309d60d7c09a83110cc603f42e9862b02ae0d4409885070a020e5616382bf1df10d4609a831108a2174c16382bf1df218fa188c0b70ba6047c27584e50622104c23f4311816e0cd41888351016d0da619b836711e60c0a1a8c30b0c9e092c29a431186a20da408f430b82ae148c2ee4135823e0c2c1b38303081204d4188839506860bb41e68439077e2c9221ccef3023d0e5609a8351866a02da188c135016e3a445754135816e11a43318a4313fe04d2185c0b706661f241a78135803226e208fc11f023a02dc317862909e6139416882bf0716065c2a58135023a0b4415f81970c5e18ac169830a826b02dc33b884313d1047e188811f026a2a9c21c8351016e18bc31582d1058e0e540b8888b0e12222221cc11f160a02dc1b989e6872b0b4415f8a171d2606721a8c11f02b60f5433041358e6a02dc317862d0a260c14194813515290c2e45f83330a3a22ea169c675061502de16980b7023e2c6c317862d1e5229b4093c5150262199a05bc4f309ca02dc0938ae106361c82093c1270b222c7a093c2d7016e2c740938b1b0aa2015407e82df05ba0d4421c855f072910e6315862d0c5e25e427984eb06be24f421c85610aba157c3ad8b228b230b5c05b8b1d024e2c6c2a880fd0ae20b7c28185730cd5049e0058ae105a63ca4536862f0c5a144c1828515026218ac086810f05ba0b7c0ee85210a460f342c889790aee2c7a05bc62f0c52151c093817b10722c84422856d158e05640aa825902ce02dc51c4845963618b431582c7057e2c8c4228b170ac215bc58f8ac704ce16dc2f6825b123921165918b1b05a613ac27283bb08fe05640aa824b02c618fc09f8a6c907305ec2b48565158e215c591412785a618bc31685151e52049c536883382c626a23edc42b044d1a5e31686290d2d1f4648980a70f8d0b4e16989e08f9f1cc42a347cb8e4a24ea0cfc62f0c56067a075c2d1059a0b1c15f834f01d51e3610f808c8ebf13cc27282d1057e0e3c0ce840e8eb304c408747258c5a18ac4a0851f11051c861c782fe8e13147419946cb9db61aba347c3d705bd104e20983368cd72c6c58f8ae10c5e18b431584ef09d625e42db8b210ace2c5c1fe83d712a9190e27f810c8c77058c5424639801218bc31588cb117d18ce02a851d0011180e0ee83cd0b21169602a80090aa2216a2d1c18d13c91666052862909d6139416382bf0ba6119c12f848304d6245436587d08aaf06340ac45018a4218ca205c62f0c5613cc27282d1057e0e3c0ce8551129222ec2ab89310a46102a248c2d1058e05d4321883b02ce06344dd43a385a20b1c0ba837909aa1c6c0248860871317dc342431189e613941c5411f823e13cc272838b1d25047e27984e50712124408f862f05a20afc1d18311109e2c1c4ee819d06f2)) (q (ReplayFast.packedGroup 6 0x1c27b403f800e0b52005c25b04be323a004c2050582080a003c62d0c5e00242af800b007e2a0c0b1800701be2cd201fc0090abe002c317862d000e3c9c59a40078012001c01f862b0c520b1c15f80550bd201d600e826480ab01d401f8007001215942af808900162d042a8805515a62d24228847d078a2344423400b811200242af803f000e15ac317862d0c5613bc27582d1059a0b1c005817103fe02dc05e85b701d629f42a8889b11b625e432b85230af2063c4a9835907f903ae07580b7017a16dc166803f0012157c163800b03fe0b440b8862d02c6079c43740eb816e02f42db82c705a2002c0b88089007e18bc3168ad114c2154421e40bd801600fc317862d017a29840938ace81bf283428a40bd8016001c004862f0c5a18ac31480bd0a2a04c402980df03aa092c12c85e908fa286a06fc62d0c5e14540988053016e002c108873514b502f60058009007e15940448a77017a198474c80530412085409888fb021502de166803f0012157c163800b03fe0b440b88565011218bc3168b4315aa18ec542869303ce04c443685150aa22cda005c007001200fc2b2862b0c520b3415f800b0412089c79480bd016e2b540ea824b04b217a423e8a50817b001c004803f0c5618a456781d50496096444385e8816f00fc005820900ea022435085b70812104405b8551109e2b44180830503a2142409880fc816f002c01f80090aca0b3415f822701120b440a88131033a04aa005c00b01be03ac2db80b70112002401f85650c5e18b44e188c9017a22aa075c0070012159405b8ab3003a179a06fc17b025e022416940bd8aa22152005c089016e0b4c05b80090aca18bc316800b1e4e2cda05bc08905a20afc075400b801215ac01f856500ea18ac27784e51386037c204842d00162b3c5538215078223742bc88ac801701d4317862d0a2a002c098895f007e2afc20a8a94811300fc05b808913a902de01f8007133602240018ac28113001c004862b0c5218bc2a3817b00ea15940ac824b0bd211f44cd8259011229442088a3480eb0024003856b007e18bc3158629159a01d42a3817b02b2092c12c85e908fa28ea03ac0090ad602dc57f84e509de00fc2b2842d0abe2cb45978075164a16dc317862d059a0afc59383110a0a140c4b18131060a0bc43488ee3114e089a05bc0090ad6157c5968565165e01d459285b7023e2c9c1888503060a262c2d18ee280eb18b43178515026200242b5855f165a00fc5668053029a29d2029c1630d2500fe2b680098c5e18a401f854713861cd405b807504b6001c01f899b001221cc5614009800e00fc4cd856312fa001c01f899b0ad2158c03a80b70cc6092c31786290a8e05ec749862d0c5617b400480bd00a60f244bc89d902aa148419c815b0e49014e003803f133615bc03a85ed09ca13bc2b4842d0ac618b4315800300a627c44f2841112d102f6003803f133621244f340b78c5e18a43e7803f80ea18b4314861f05a20b1c15f8153016e015400480bd0aba158c133803f131a2d0c568819f0a3e17cc2f8825b1d36247c43d8aab02e205d401e8f290e5e2ccc0da83a703aa0d442de85bf041e116c342403f817a02dc004805500ea001c31482d1058e0e640cf85510a3e0e8c01f839502e2223419c813c872b158c77f80751e52061c12d8a8e807f01d40a980bd0ac602dc0048055074617c42f9851f033e0b1c15f82670c520b4443d85df02ea00f401f8467031a008439783950f690e661cc83a3816e002402a851f02a902f603a80b700120efc02a862f0c5a02f428f85a50a2a04c40aa818715623ca40868a82817b02dc00485ed00e902de0a980bd0ad2157403a80b70bda2b4c2ea85d70c5a18a41e284090eb902de05e80070ad202dc1d182c7057e02f42b482670c5e18ac16889190a62067445943a3858e0afc05e856904ce15740a980750c5a18ac5a08ad10bda096c48e862d0c52075410485b303a610242bb83c0817b054c03a800707462d0c05e8ea508ce007452440bd817a0e8c316862b058e0afc2058b410ac6099c1db891c881702f403a80070c5a18ac16382bf0bda247400e826a817b01d41d18b4302a6092c33185d704b62b442b180bd1d4a102c0ed81dd0af9102e316862b05a20afc10f819905a6233a1dbc3a302a601d42ea85ed06a2158c5a043a380ea18040a983bb0b32294400e800682a701d40a983a30ac2159c1db80bd817a2d221dbc1530746159c03a856f076e096c16382bf04ce18bc316862b0bda247448c840b081e2d0c2db8b32881f154443443b7876e2b42205c2c7057e0e8c2b782670ace054c317862b05a20b3448c840b1e52066411388b311c614c442a440b858e0afc1d1856f04ce054c2b380750c560b440b8887902c618ec3008a7c8747054c03a862f0c560b4416382bf164e0e8c2ae8569165a099c56685ed04b62464298831111662c9439a819882a7002402a80750c520b4416382bf0816103c28f85ed165a158c1338acd04b621ec0b88f29154a054a207c2c7057e15bc13385610c5e18b428a800900aa01d431482d10a3e17b477d887b029a05c2205c07508162ccc59285610b49102e02a80750622158400480550aa20efe2f68b40876f180456a43a391262c9a1c6c7d110550d465a184e315a10cee0b4811083df02a43d941ab916622d42ea88b0827b) (ReplayFast.packedGroup 6 0x136c27c8ee70f8606d42a8843289b703fc08087770976188c08286ff01ea136c3e181b5074e1b0434286d30bea171a26dc0ff02021ddc25d8623020a1bfc07a84f5059e1564296860d0dce1bac3768edb0d82171c0d485f50f361ad42a0839b0f79135e3118101020a1bfc02c80ff01ea13d42c984d709f2171436386d31daa1b040d781a9036a1e2c3cd87c306de14fc29686090c61135e2c980590c46040408286ff01ea13d41678ee716721f0c0da84fd0a3e1b043c2878b0da6170c06a85710f4615a437144cd84e6188c2f580ff02021ddc14581050dfe0e3402c84f1059603d427a82cf035617a431884611dce173c2e88b390f86164c2b88551036a182437286ed0dae1b042fc823309261e8c2c687be88c3041408184570a22003a22bc10502060042158c4d50a16005a0d5c4f109ce0b2c15e81ab042f18642af85cc835703fc081821680b3139c07f82bd0206174c02c86190356085e2d585a9012506ae02c84ed058a174c2fd80ff020206ac10b80ad015617643be42178ba6139c15e86190b26186c0828101096a085c22b82b101521be41d3839b0f5e14f43d34457849e110411d84ed058a174c2fd81ef0c46118422b810501ea040427a82cf05661ad427c86d11dce170c2f78685085e02a437c81b50f5d10be08280ff0e0e06d4406421789da0b142e985fb03de093c27382bd0c3618642c9842f042d12d607f8101101e02a43d841ef81fe04040f7442f820a040415880a9052a1be43ca83a70a7e1eba158c10501fe1c1c1d3839b101a14f4402424f81fe0404081874301521d2210bc2ad0562118422b80f508821ad436882168357174c27382bd00b218642c984ed058a17ec08280ff01ea13d4167810303563b9c266824f10161cac48987551222243c311827d047611040da842f0ce2194436080e304af034c0638f02849f041407f80f5049e095c1c680a7105220ac38684b5104d133608280f50202040c3d687c70f8a1bfc3a287c3049e095c25ac623047611040da86c1085f1b4c10bc5ed0b8506ae2e984e7057a016430c85930c3613b416285fb01fe040427c81ab04ba093c12b842f042e1f140538828842f0e342c9810501ea0404312823b0882171436386cf0da619cc78d86c1099a0acc26b80a7097212d437f87bd0f82085c0d485430b621e4a26bc52d020a03fc38683510352209c29f87e2899b14b408280ff08fa029c38683510736209c29e881a88fb14b408281010dfe0d441cd87c30a7a1ef2217c4ed058a174c2fd80ff02020e7c2f887c6873f029c24c882a871b03fc08081030e9a029c3a242b38c4a08ec22086cb0b8906ae296810501fe03d4080810310161cac48987ad0eaa24443118499047611042e286cf0da23c6c1a8890f0a7a240425c839b0d69016627682c50ba617ec08280ff01ea040427a82cf020618c4310838d08fa202c39589130f5a1d5425d8499099a10bc0d781b5036206a41cf890f107e06ac1b78ee70a1a143c2a0891111ee240422083a5008e1ac41598635018e0162217c1010f5a13b416285d30bf6244c24c827d01fe202c25d829902061d54082872b0c4203d427a82cf085e1b0437686d30c1e164c26b890f1dce13e426d89110a1623dc1d2843f0d09136e27682c50ba617ec48981030eaa11042f685c689af03d436086c502061d54082872b09e20b2c1d383510d0a13e422085cf122110be07f880b09760a640818755020a1cac31084f1059603d411b822d047608cc41f88e11222235426a890f074e135c2e782470b2616b4482860f120e10bc4a144d789f2144404c88f70d8610fc35a44d589ea0b3c2868ee6899b13b416285d30bf603fc0808631071a11f427a82cf0a5a1564487853103560b3c15e819c897f017431a8680892f10ac1128092871b03fc08085db0bae0e3223ec0ff020217540f7c1ef102105c616282cf02e111e651b834f1339116e20889bc8897112c65583d91af1112e1eb83db194510f60c6853a87ef157c30c4247848e16342e843f387e60fdc02a441b86020eac181441587e20bb2209c3cd0105103e1ec83c287d30fa420d83ca88170b2c07f82bd020602343ed808e87ff102404743c995f611e451843bf83ca074a1dbc0ff02061cf21d1c5ed0a5503b60768f350ca50e667818f4d1e950e5613e85f886b3091411e812c82ef07cc08c417382e60b0c0bb4351836a0e9c04c43398476110404d863700b90c46222842c81df011414a80ee85ab119c1e142d38896110c18042d18ab627ec77342cd888e1722163c223025d090609f83d5142e368c08c8195000e090413cc00f012e09e2155c2ab099a03ca120c24102590b060dd8062857f0bc41e242a589be0d9213fc4a10bd106f62a2854d037a3b9a044c2ff060612fc0444249899207d211ac9270bf1085623183c2841f13240794203827e080a102c49f00a9080e08b827f023106862158090833f0c2416f4089888a02220c7c379066d054e1ab831700a9022e26581a1071e0eac045830082a30f8416f4127820a040c093413d81fe040c3c64127827e003a08fc3fd1d760ffa085c5470a9a353409540fd8b5a090a075c4d309b2136c2eb828d1325037e124868681ab08d42ba85c28183131c15285b10c3102fe222844f012102f625085fa816f035403d4079899202fa003c00700f1022600380c080ab))))) (q (q (q (ReplayFast.packedGroup 6 0xe22036c07301fe040c03680e3013a12d2071c105020202a437c8795074e189c257824f01ea110406f86831e6a03ba036c08500e602a427382bd00da18742c981ab096a037c039824f088208ec082810101521be41d381b50c4e021425780f5058a13b416782b30d0a1ad427e86d10f06170c2b885fd03de09bc13b86070f3d02761fb8191012501b6082810101521be41d38627095e093c07a85430f4e011c06f809d096a06443d5843500d90276220809c81bf040416284ed091a12243d987a90193160c2fe409d820a040437c83a7036a189c07a84dd0ce20172042c105020201cc05486f9049e03fc157829901c60a5414886310f2a1e9423e83f70f5e12d41d3833880e703fc080807310160324487808505320a54318847d1161021608080730f5a03fc40584f5059e0324487855901961f4413e84990a5a040c3aa80851222110411d809d020a1cac02c80f501be18c425d860d0dd61bb435a86c1073606a448085411161037e27a82cf0ab2041439580ff101603d423e853d116224040d484b907361a12066c6c90b8d032e16284ed0179032608180730eaa021448884410476027408087ad020a1cac07f880b01ea06d41d380df0196032406686d481bf040c3aa81050e5603fc40580e30671032e06f83a7036a1a1415a80cb1e6e3c0a06fc1b501ce039415a85c11e6e095a042c09d00e6040c3aa81010f5a041439580ff1016016427882cb01ea0b142768217010a08dc1168233107e238446a84d507ee243c31883a7097604842fe85cd01be1f442c988f7093210fc280412182061d5408087ad01fe202c07a85710b1a162c48287d1092a10ec11a409d80e603fc405805902020b142768623132212843e8408580e609d410b808502061d5408087ad020a1cac07f880b00b213c416580f5058a13b416782b51dca3d2c2e08f37035a1b5c0ef88f7035e20fc04e8905024217f42e887d109f2142c09c890f020e0e9c28f805f10ea00840bc41af80e609d410b808500b206ba13ac0ff1016040414c82910c620fdc4704217820201cc3d680ff10160b14276827504fa235425b87d0835f040c3aa81010f5a041439580ff101613c407a82b51dca3cdc36b81ad11ee037c0908905087612420d6cf370b8210fc1be41218ae216243e884990bf10216082872b036206d441f84d5121d01ce02c810501fe03d4080838d00e6029c138870d010a133c26c84d3087610d421f84411046209440a88290242064431881ad035e1b040d881b50faa0e6441341af89e203fc11b82330faa1fcc2c680de835b13c416580ff0dda1b7c30585930b9a15c42c48492832313c427382cb057a16a410b412181fe0404143828d0ffa0fdc318408581fe01cc05381050e1a09c41c68059059603d408082c5010a1f540d88237024218c40d788270c4e0e9c0c882870ffa0fdc41484fd035a1b5402f806500ce19043f98edb03be171c06d8571020e081a0d6c237036203fc08082c5059e008401180c708723c0c0bc864d020e06b406d4191846e06c415a81910b820d7a0d7c10501fe1c3407a84f5059e156429e847d10361f8c1cd827b0512260425f4121871a08dc08280ff014e1c340d8827101ea13d41678621051a064436082b5018e1bb42e0805f09a20e9c30688270a5a1562042c0ff00e6029c082870d071a016407a8101058a13b40d78121055a08b411d82330ffa20a43f984d5104e0e9c1fb8631010a164c2d688250966182c37586b5073e12de2c585fc810b03fc08080a707ee18c4082870d074e09c427882cb01ea02142e78243073e20ac2f484f90ae22d342fc86db0dba3c6c35a860506a10fde27884e7057a16ac1fb82428243094c090447d89ea0b3c29f8558824301cc05381af020a03fc386805901ea040416284f509da0b3c09081a9036a1f8c4138559073214b42a0853f102a206c318827f074a12dc2fd860d073e250a090c073014e06bc08280ff0e1a09c41c6805909e203d43608f4b056a1b7c7a685c106fa205409087f308fa20a406f85710b160e7c249c5f9105511f603980a701fe04843f9838d020a1c3407a81af04e23d2c7a682b50b820df440a8399104e1b0436f82c509da11f42fe858f0922208a090c0f500e6029c0d782711e963d34090838c892301a4781447d80e609c4053805901fe040416282cf073e20ac2fc85750a3e1fcc3038438873313d4167850f1dcd0df61d2836f9e060d7e063805e835f03fc3138625104e1354414419183620e62039c4ed058a040403980bd0f8d034e27382bd0aba0fda039c0ff02021ddc14581050dfe0e3427a85eb04e613343e2823b0882135c2f4807309f2034c0d781a9036a1e2c3cd87c30a7e0dba069c5eb0bd2110411d86230202041437f80ff0eee139c07a82bd0d8222a4369869b0d8a21f42e285930c3a14b423e8ec10f8614f429f87bd0f3612e4023837d000a0642039c5eb0476110426b85e90c46040408286ff09ce03d427a82cf057a3b9c3e181b5074e1b0415a86d30b823cdc03985c51d82164c296861c80e7040416784f51dce1f0c27d87b70dbe041437f83a7088208ec31180ff0eee016407a851d09220d7c2fc84dd0ae615d407280d300e63c0a1afc10109ea13b424987bf05c60d7c00d836489af188c08081050dfe03fc3bb805909ce03d427a82cf057a135c30c86310976) (q (ReplayFast.packedGroup 6 0x3d3431a86af00be122c24480210ede19243b940bd93b600144e7408580da0404039805b015a041407f80ab0de601a43bc83a7036a189c081874100b213c416582c509da02142fe877d091a09cc05e8631051a030421a84410eea1dec2d385cc818303fc08181010e8213c407a86830d0a3b54116823b0c161da43bd8593048502f627382bd0c3a159430d409d820203fc0818741086a11043ba81910ef50216036810100e6016c056810501fe02ac37980690ef20e9c0da862702061d0402c80f50ae202143be848d04e617e436e86b5087610d422087730eea1dec2c681910ece18c411980ea810b0b14276855f0bf501b6039805b015a040407f80ab09ce0af425484ad0eea18c4066810100e6016c05580ad01fe0b14276806d04e609b43be87670b0a17f2036c05b00e602b405580ff020212b431884ab0ee2150c3b282890a5a040c3a084a90eea06443bd823b020a1bcc0348779074e06d402c80f51d8213ec3b682fb02420304589812f000a2ad2034c07300b602ac05680ff020213d4167855900d212b425586310a7a1dc2034c07300b602b4055806d00d203fc08084f5059e3b9c065877d04e6123431184f9020a040c02c80f50d6a137435786dd0cd2194434685f9010a1db418982d7013a1dec26a8016813b15c407f810302021d0427884ed047615cc78188f10ee502162b8806d01fe040427a82cf1dce032c3be84f9020a1bcc081874105960b1404283990ef61d8411d85750362036c3b38f03020e0194103406d81fe040c0808741087e11043b680850ef501a602d80ff00e602b4055810109ea0b3c2ac80cb0efa09cc311852d020a1bcc081874100b203d4268839b074a1dc43b680df0a82021431887650ef60a340d4823b0865016e0398059020a03fc07a8101058a13d427682cf049e01b43b5870701de01a425a823b00b613441d3839b101a20142ac80df0a8202f429686310fbe07bc14b81a904fa10ca02dc073049e01a425a8441047603bc07f810100da1dac24781050e0e016407a84f5059e016c31884ad0d6a1374375809d0ab214b430682af01cd0276039824f00d212d422080f501fe0404036876b091e03bc02d8631095a04e202dc0ef00e6093c03484b5088203fc080806d0ed6123c07a809d09ba194433886b50da208ec082870709ea0b3c0bc880503323b9c23e84f901961f7c2e381ef035201242b9837d00b6201c0728800833303fc03680ef00e6093c03484b5088204043b5848f01ea027409cc4dd0476041409c870682f303bc039824f00d212d422080ff020201b43b5848f01ea027426e823b020a1c1c06f8139885e039e328867106dd02760398069096a03fc03684e7057a12a422f84ab1012201406f880d013a039c09c81210b5e1862090c611024104e607f82fb070a200427d8b18824313c4273856b0859039e27382bd0199027603680ff00e612ac40280df0952202427382bd013a03362d7861c813b13e4036842f01fe2034039824f00d212d4220823b02021dac24781050e0e016429680cb06a207bc361827d0b8203342b985750a3a147c40387eb1006027421c40df89ea0b3c29e855880d303bc07f806d00e6040406f80e700d212a42568809032218c2077c0ff00da040416284ed0c42188c318881101a617f2073c0ff00da04043b58073049e13c4165843b086a10fc4038809100206443188085085e039407385cf0ba2091c2d685890fd61fec0f7827700ce08cc14986b681cf021421780ff101a037c0828707059e0af427c85110fa608dc02f86410b82077c361813701320474296853103321f7a072c0ff020a1c1c080876b09ea13b401080250c92200a042c4f5059e021206fc0ff020a1c1c27a82cf074e0e944068801010b142c773406980e603fc080806d0ed6123c0828707049e03d427a82cf0d6a1ab426e86dd0cd23b0c338865100d2203477384d50a161f4c40081b1046e0df2034c07301fe0404036876b091e0414383824f00b213c416582c509ea13b42a781b5010a15c42fe85d103de13e428e851f100610e40348807013a1fac11981a506fa00843248800813b03fc0828707013a008402f409d858a13d427682cf02f20d9408982e30a2d01a607f81010ed60b1416780690af21acc3f5802102f2041c08987d3046e04e2042c0ff02021dac16284ed072a20442fe85890b16201c3f58233092101b616284ed00da021413f85fa810b037c082810100e602a437c809d0f5e0e9c0da80ff00da18c43108085095e093c02c80f503de17a42468b450aa22ce423084b50476110434286b50bee1b442e340df820a040403980a90df202743d783a7036a03fc03686310c420214257824f00b213c416580f5058a13b4296860d0dd21bac78d809909f2038c2fd81ef091a1ad422084b501be1742071c2c509da09fa06fc5710dca1b5c37580f5020212342fc86b504ee10ec3cf858d0f51027607f810100da18c43108085020a01cc05484af049e016427a82cf02061564773852d09f2032c30681ef0dce1bac376848d1db6027415884b4813b041408086f901ea08ec22085c70d6a17dc1cd86c10f4e06a42a0879480db0214082810100e602a437c84af00b213c416580f509ea0b3c03687af0ab211f429e80cb0f2a1e9c06f81ef035201141cd89f30c4618442af89ef0b9a27ac25a85b90b76) (ReplayFast.packedGroup 6 0x3fc08080c300b2041401c801b146e0d3403586ff0e5601cc138828b010a034439b86530972228a035c2c500b203fc08080c30082139c08284ed057a01ac2e985fb01320302035c05901fe040406180650072006c51b832f069a0084020803b020a294c04286fd00d61ca2042c05901fe04040618065003628dc27384f500db02141c7406b851612bc03540398082040408280390e4e1ccc03686fa813b17ec5298073013a030606085d90baa1cba060c72d0bb61cfa04ec05901fe04040618a5309da0b142fd804109ce0af404cc619020a15a42ae8a231496096c2f6872c80e7016407f81010186294c27682c50bf60104082872b0e76096c2f68a230ac6292a01cc07300720192042c52d00bf017c071406d80760a2c257806500420164036407380ca00840208059020200ec08287190e3e1bd414584af00db123c035c27100cf03b406840658082016407f81010186041416284f509da0b3c4ce817502ce01941b184790e35019607f81010186016402082cf058a05d44ce8167020a1c6438f806b0ba61bd4138848f007612bc14581030de20b2c196846d0d5619e432e8261019e072c03280670e2e157c100406b820a0b1427685fb14a61764391404181fe04040618059007601044e2406988c60cd201dc06b00da178401d405f8c22013c527403b80da01ac27382bd007601ca02dc379066500ee02f805b04e201b42ff806b00d203fc08080c300b2260c27882cb01ea040c2968611149e15b42b5855f0b9a292c01d8a3f0b6e15542a988290ea2123c2cf859d050e08b425484350d0900ee52582710a9e041407f810309f214542898085007620a43a887f70e22123c0338351121a033a042ca2305960b140ee81ff0282237450f403b820a03fc081808510561c4c3a987f906a2019c361865b0075021627880ff09da14742ba85730fda2a243f8405b80da01ac034854f01fe0404061805909e20b2c0428611149e0264408851f0ada157c3eb85cd1496203c2ba85b700b61faa04cc09d00d50216036806b09ce0af4039406d81c601ae07f810101860164529808501fe0404061805914a613b416285fb00d2017c4c1882b1022123c2ed8271106e01ac12a80ff020a1c4c0da80f5056a196c0688023004a14aa035c10301fe1d4c116823b0ffe0fdc41a406980b203fc08080c3020a0b1427a84ed059e01a42fd8a5300da156404c882b10221c4c2ed883708fa032403587e8813303fc03480590202030c529808589ce0af42f68a4b0132202c2ea80851025026627380ff057a17642eb882d010b157430c406d901a209c2ec883080d303fc08080c300b201a4071806d08fa20742a1809880db038c03480ff00da1f8406f87e480db038c034805f00b203fc08080c3058a13b408180c1010a03243a7883100da17f2064c0ff0a7a032c41040858c2203fc08080c3130613c4165810501ea0b14081849904fa15b42af85cd1496032429e88050e961c2c40f8289035208ec2ba82b5010a1fba064c27d09320b2c08280ff01ea0b14081874f101a1c3c4178289035208ec2ba82b50fea021632d80848183038c034805901fe040406180998316291a034c05f00b203fc08080c300d2038c08280ff013211f44e2809d0e2601243f4409d858a13b4250409989da0b1407f88310bfa040c3a7810100db16142c187f500fe019c4fb406989ce0af42f585e900e617ac2f4805901fe040406184f1059618442b6855f0b9a271407f810101860164525805f1306041403680690e0e2034024847d0fbd01b608280ff0e1a209c23e827a80d309f424c82cb01fe03d41628103095601a4036839b013a11f43a387e7088215d435680990fb9027613e8499059603fc07a82c502061d3c41784410aea1ab43fa80999d8602161008065019d01b608280ff0e0611f4387406984fa0b2c08280ff01ea0b14081828900921c44377823b0aea1c1410080650076196c0bf82b480bf016407f81010186041427a82cf0ed61ddc379805f0ef21564065877d0bb2294c2f4847d0a7a01b202fc0ff02021ddc3b580c300b2139c15e805f00d21df42ec8a530bd201ce2b2861c80d30b1427685fb0bfa034c13f405f820203fc02c80c300be01a43be406d8eca1dc4035c049138901a627682c50bfa040407f81030e8216142c187670ee601fc03589f680bf153c07f81010eee1dac061805909e20b2c2f585d90a3e294c3b185e90c22293c2b6855f0b9a292c3bd85750b6e1d9c02dca3f0dc6145202cc4f10596041407f80f502020b14276810300b201cc02d80ad01561d0437980690ef2189c0da83a700da0214296805f0c62038c14685fb0c1a1df437286e91daa123413986d71e361a0c2fc8099088215c427c85d10ef5017e042852d00da0404039805b015a041407f80ab0de601a43bc83a70c4e03d416284ed013a017c1a886c30d6a1234244877d01921dca02fc07300b602b4055809d010a01b4080810501fe1bcc0348779074e06d431381030e82016427882cb01ea0b1427682cf09f2017c2c986110bf61df424682730a3e1ab435786b508721b5c76d85f90ae217443bd823b09fa035415a87610ece0a1c08986e30ed208840a7405f89f20274080810501fe1bcc1d381b50c4e040c3a084f10596173c3bd823b09f61db4080810501fe1bcc081874101ea13d4276809b0c9a))) (q (q (ReplayFast.packedGroup 6 0x13b400e836305d903362af80cc85f30404081807d02fb05f4028414180a20404081814100fa05f61e680ff02063cb4047414180a2072c27884ed080205f450283dd13ee0be450881cb058a0b2c1008105020627e40f3814107ae01dc500449786320baa1eeca1103960b14165820101fe040c046820907ba25dc4fc43dd803a05c408d417d839605f40f281e915022c2417cc127081505f607f810305f202320a0c0ff02021e843f880a703a5014607f810315f60144104808c80a30404081849702fa0144505807d0b0e0502028c05103a207941ee417d965205f475e8a0a892f040c082807688db033400e846c88ff04c442040cd89ce0332028c1cb0815011e1a781670745009e0008994804b041407f847f004a009c014870100a21c52013c10501fe040437b80510de5009607f8101004e011c012876288ff125c012847e892f0414080871d00521bf2132c0ff0206125a0b8c171024e0992268c003139d133e0028ac084cb099405e84cd8002000c54c448180022a6223fc0ff02021e64022877084d7120454e426588fe09ac2b68264897f2bc41898ae4890300044ef426588fe0992135c4e7058a13b415e826a88ff0b14167801902e911b627382c509da0af4133847f0071099615e84e7058a13b41328039076e1202135c26b090a00e21fcc56d08fd0cae007814906550fd616282bd00720064132424f820a040c12741c187ea0fe402a41b9893e10020a5c1b9025e0a9c01f40178296070400b41b9825a06e4097420784be096c67041fd85720adc103856303f90a8e1518090877311942318d3286d71ab4354846c816b02d407940d7896e035a0e4c3b9039106fe0df836a8383070408b44bb813e01ea0cac195058d12e61e68080896f01ec04084a301b912d66048c6b08d231f2219c433096a11942338e3c896b391c2348e368867349c68e84631a3507d60fa8cf319d2118c67341f59da611a42338d8c8117022c26581f5025d0eb61d68df119fa11a46ef43ad875a119c2318cfa875b10cc6834251875a150412844b399e2180467644af895e1b8465b44af87c20f646f741c98392018a102c2eb05d2110c10244ad830a06346f64177829a05da250c1fb0231124e25c892a805f110c017449186421462247c2091d1d12360a681188907000461442d986e20f0478382d9066511f6208895e88f3000c6144461800231a20d7c41d035d117e1a58b90888f0d2c19a44178d46105a21fc46312362bca21dc00117e910d60008bfa84d3118c75540cd857a13b41628269019910ce2328de8885f029404941ab84b606aa203cdbb0002311a202c0011885100e0b18ea887ef000464341b7824e06da150c4670a0d080e0008c0683bf000463541b78406285c09f83d5025a04640db82a103bd001e1ac800687bb049c53843af80023112049c09300ce233426581f48757097474d439f80022fc21cdc00118090e660008c40872b0004632438d800231721c4c0011b690df60c686548437086c0b2436f87ae039a1afc25903aa048c0ac427b84b209ea049c225085622f4096800d01250d360008c6e868b00045fe433986060d9c4b3430d861a0f7416f43318136324a197c34b05c10c7e1c3830286270eec09242bf8462199215ac00117f10ace1ec88af048105a61a9816903c1026e0b189ad1395017e02f8f3901350ac617982dc855f000c60e42ad800a354a14ec003183d08ce0b0835304650a6e11289a8853309644ff429786a60b8214ac3d9052724cc1e04291838a0212146c46704ba1f32144c00f012e0052143c1c31dcd09fe1ec83d716e104de33f813711d21b120cfc3d7033d09ee09f8a4084f307940874277800600146164275800a353a139c163074109c669382591c0d09be12c815684c30894419425782662102127c9fd002108ce11982dc848f0894096424382c620f2120c3d905bd08ee0f6895a846f0f8417042338c8614a2116c3051149088604f8f010492023210bc4231e0907be0ff828100f900be224844500fa00bc00841df86b200fa0d8c4650d720bdc19b418b9e223052056c25902c61afc4d440ab84b22142054c29b0315016605480590ece02ac3f94059815a0162054c79f11aa02a43f541af863e0c020d6c259035726640ea41a584b23a620ccc34911e9064600c80f283170a74097417989be13842034165828e04b20a9c14902590506081810100f504e60f3807980f2043a090c31d05fd044e0028bf081fb001463440fb84be3a2207ac385060503be0f388dc81cf3cb407340ed913e30e2075c3671199039e1a282de81cb0c8445e40e3880a13a420140df88c60d2419882bf05b9036e2318e9081ab096c42840d3870a2332068c1e712b503362418038808303ec02040cb827e09e2064c1270481030e18a815280db0ea4036405f8882017a060c499072902761fd82ea8133111c07e4085875e018a03cc13105f204b2039c16716a501b61d582e880d7027c78080790119019e112812e80cb06dc0cb405f8476171202cc0a70f4501062208f0c8077096c0ab403981fe04040618105058a13b402c8041013a13d4080806501fe030c02c801b146e139c02f806d020200e4032810500b20594010804100761cdc39486fd095e0a2c247806680bf03fc08080c300b201944e2801b146e0de402f8a468073019401080410076) (ReplayFast.packedGroup 6 0xc7401340658f121e1c3b1878f0f0208ac07b4007800e0192152c38500360bfc07a844507620c6c17182a5004e127e253894e85c70bfc171849e89bb371426dc00118a1127e17f83b1093e0d9226ccbdb171e2ec40d28b7c88e311c407a41c3935e05d40e1854883730bac0dc82e88657373c2318dc4841f083c046424580022d7a107c20f012107de76782ff0522100205ac32b0a91005604f8401002a07140a782b9048a02d403d41bb83ee11aa04bc015001e06ec04b44d787ae0a4a26ac6230c4a15ea269c3cd08d505be1a58c7e807b00f40b740ff81fe04aa268c00519c9133e12f87cc899b33a41898ce689931324266888f0af22282266c5770aea2242264c87110de15cc43544c7800236fa25fc4051b6912e663c80011bdd12c62588e2308d23852258c46508ce3872256c35d05cd11262248076893310ac756448f82c60c3a0f0c16703c112160008bee88af121422b8c2c890b06140c68dc888df11bc01343a58b6e1d5c350427d88562334080809f0996075a126c225012901d61f882ea80db3ab418d806d00e903de07b824c82e309f40b84043874a010a240c21f01210046008801b06e90c260028c4080e7058c03941038612040a23dc35314c911c626284c70a8911b60b08ea888af061c62a405f8422017a221c1671d51105e0b18b8e85e312c41784171818212640b842f188620bc41cb84170d0510b60028d18884b00146944413864e0bac226801087db11c41f683ca83c30d3c0f0440b831a215a158c34b05620cca09bc4ff026d100604f801087ff00b417080c508250fe66ce81e91acd0fd60f3857c835332a466981e7197d010e0d4804300b90fce1aa802687d70dfc77a43dd883e0fac01343c98602003409643119e02027c2b4824f06220baa1e3c4091e0107661c381d8876f0ba41c8c3b306e90e2e1b983928703123c096436188120b621acc37314b90b060a482c0819b3c14509867d1e1e110c24f84c5019a009a036c06d1de90d46213838305f90b0609583290f76004c1d9803305810cae15b82c3032d08f61a981670a5507fe11e8227056e07fa191c2e3013e01dc00b83b30066018a163c081047a07ba153c4730bc6009c1da854484470b1c11182a7011901f604f808100fa0d6419141ef83de0202191c28103fd0a2e12d830a81b3036403e424d8c460a2c126419d856e0b0c0ce42f989820e3a154c2a90c310b3e1f582ec85970aec30c4075884e01d2081c3510cbe040a0e0c1630381040e1d38102858b058c0b38b8a857b12b461942a383a60f0c2bc85dc8507077425c426b82ce240c133c5d902ad0996264842c849f132404642058002319a100c05505d507661c0802683af0a8c07941c182ce2dd20b8c68b019d052e6d8813d800230fa093cc9903ca344a082c10503ca07b4712410599ae079c6604103836a017206bc2c30592080201ac09f00f600d414180d68203027c04740ff8286051c01240cd87520c8c1744031853e053401880c38642004a044c4430859008669d825b1a19001e010800680eb0084102405580420702028c0210295011601083f2807f008404440398042030a013c02100a90096010803e80470584137402180a20094010802307ea26aa011c075027a09ac01180ff0032040c0478409027a009c50f89cf00062a641db86b91545009e01180ff0032040c0478409027a009c1db80050089009e00089c50d72278a011c13d0042009c4d34021804200e402882cb020a0b3c081807708ae003c194814f027a0332010c0750042277c08089d68043040c07f8075011e049c16782bd027a065c27684f500420d840b884e700460e2c17d845682830f6414b412780ea01445628abb02030d2c127403980ea05c408d8025007203fc081808d03ae049c0288a8d0816133a03ac025007201d407f810303b2023205ec1630a5501d60128075007100960a0813d004a0edc02280050282009409e83b709a2011624089da804b03fc08183ff017a006c16782c502ea050416782bd027a065c05e8025139e269c19f833d004500962288001078a278a011c10501fe04040128391008a21840118796808b01140248816817b050427384ed07f2050409e83b7017a0edc09e84cc828301440a08acb08a203fc08188f3011d05f60b083a0828301441db80cd9582000c4e9405181fe040c02883b702820234104817d019a11ec7478a30819b050402883b7039603340938a6900720fd41258739136105f60a08051076e040c07f808d04120eec0e582c5057a099c01c817d1d1e0f220bec10301fe014404781cb058a0af41338039078e05041db80cd024e29a4273810109da121400c807d136228140b0883c8283040c07f8051011e072c15e8105076e0504165808d084a089c00884f1020a13d4081832a80eb0b1415e8074828301440a0810301fe0234082800f0262023c0e582cb057a109411381270006270413c89cc8283040408183f100f9033602881cb059603fc15e81030b960234212822680a3014417780cc80a30144066c1cb09e2139c07f810308da023c2b2842c80a305040e580ff0206102c0468265041205f4066846d00a20be425f8ade85f300747478a2880a3072c205805105f203fc081808d04ca023c204820912fe072c2368a1507ba049450443dd803a3a3c4fb40cd8396033400c80cd09ea)) (q (ReplayFast.packedGroup 6 0x4ec06140158186024402f8d07002a01c40368cf907260dcc5ff40158122030c02f801500e233dc683855d04d2340a038c09100e233f2048c09101be030c07581cd00be03340a1813319d634fc6a18d0f03ce118c0e885070412325c1e383c4826704cc0028d0b00a634ba0e6c55d002907160008c008287037467240ef830e03961b88a56819b033424c801481bf037c06680150186159407782cb05f5037e06680150ace0c72066c0eb01be00540668ce31a3e34240998279192209f421640cd802a050c02f80df018607140e680e5019907360618da705f507161dd80c303ea3a42075c5690029037e02f81430776005406180df19c610cc69385691a12157469181e70a0e07446488209078e2bca072c0eb0725037e0a1805f002a030c2ae80e5038a09a406f8d2e838b26d46a44143802a050c2b38d1c8287030c02f801500e233a469d834902c615741d18d3681af33940a18966819b39a4497890b155a324c1e682a51d4102460388001181101c62b3801480bf159400ac0c3002a01c467e805f1a0e0eb46828369062e33e2038c0151a0a01c467f8cdf0186024468385611a0616dc2b780d719e902460848d0480e300546828091019a284c67c83cd00e214e467e4071802a024450983cd0652337c03a8689191a340c0f6857f0b6a11fc28c405f802a0b8c68240158122030c1a080151a9633c40e68d1500be35040998279193601c469c846307862bcc1e68409013e00dc1638f0080e333c46a081331a2a09e464d822b05d9017e6a58d150186071427c83151a8e079c1948a1300ea0f3464d857f1d7a08bc038844100bd07360618341002a352c048856f1a72073417641c581de34e200ac0c301220d040e28014839b0c6c18c41c580da03d417d40ef9e26085200ac3450682024416883a9038a03bc3378015039a08441c28133192e3af469f41cd9a1e344c12b8c8e802b005400281cc802b08241088d0f1a2604cc0a282a71dee0c14210801484571054211822b1de507161a2809106820b441d4856f1a6a34dc0998145060a210464a81c508490ea60488561000a01b469440ef9a6e03bc6864385800a09e464942d181860e143dd834305a20cd21c2c0cd05f50d161a080c319e60d1421f84d086ff0dc41c94345868233cc0488ce9068a33ac2b78ce104220d9467785b70d423af446f8409191617fc259841500ea08ac182892d0a050d962b08ce8868b33a4048856f19c208441a28cef1d7a322c1f8849709a10d1618a8ce886830b8c1244323879a26da18ec0cd08490c561f78a128123024418a8cf680d7077403543158002300a168c16304cf099c295409181220924682409185ca0c5406180911a0e0c5c21f8cf881230b9418a820301860bec231840f062e324c1688d0b0786024446e42d1862e158c168431986021024579431788222bca18ac2e5062a227c1a2431599be341c67e856f01aa33d217ec2df079a0a1a17dc0051a650b9606182e505f6042469242fb81860b8c2af89b51a8d0bb60028d3085cb0b8c2b58d3885c7042406142d1936a34ba124c0011821080e6d380c281230f34152408d811a092404840c3818606dc1014191813e3c04111808d08520642061cce7141e080a04ec1fb013a00340614281874617b41a18b010b0100de04f83fb05da253c0408281006d0b3605181b885970c6445e42c98cfa0c8c04340858636021c33e81b9083a104c22682fd0066005c04242ab80661002061c3fb010100c60a68031145a07240614203840633ea0e2c4011d9e0aac0e2823f029d0aae7808ef7084e0052154c21f10bd0a9e0e180750202126c2618060845b08b40f742a583ba11aa0cbc22502a5050e1b98bfc8243104435040dd80062ff2013c02703b20482030c327032d00de253803701b9003e0308143001d0a1e21183ca850b0cac6e1427f8002341a0ebc46308d23432047c1d7011d09c61eb857e838306340c38c3081ef03dc1f3831705c903de1f581c1070603da115c1c307e212742608ee0844f31dc63e860118f5071e0e3825904be384a0e3cd0b04b634ca0e1c3f1079505e61e5856102f106f60de841f083205cc1bf82fb07ba0b920decef5083e10640b981bc83830fac0dec059068106a60b3841683470c5417383a91de9065e192802682e70d5c1f940f7859e009a07ac46307860f34176834300d1035e2f683f481a7097c06b406b80d6076a032c31b0139001e1c2800705fe034c181842700ca0ed478782d1059606f206bc4670bbd02d663e80011be1029e0008d5480cb001c1c285490a8a11c4154405988ea11ba01fc16707410026138825f04b63422003c55f070a3c3c1c282ff00120d041d88007037a184c01c4009870a0bfc07a844508ee0a9a003c38505fe006c1d8800702e60a1c0e181b70169001e1c282ff076206f42f2801d0556185400d8365094a129c243803f000e15ac07b80e301ea1594166856d0812174c08d828501ae152407f82d103460b240e38227001201640328167099101960b38065014e32644bf8d22814f10e4053864a80b312e426481c100b206a40f683f881af006c003811b0ad603d400e856d081203dc4d0800989b200245e08b79175606945c4400984fe0f02003c56d070a0bfc07b800901ae156c2a485450c2a001c1ea819681ef0e1415282ff068211cc23b80f5088a) (ReplayFast.packedGroup 6 0x5f45aa42cd987a00742b38c13054b3a8c644427f88160a1c0bc856b003a095c13f428782f215ac14382a51ada305c165cd6b003a0b1e1038556854b0a9400d864717690a9600e801b054a0aae3238b56854b09e40048556850f15ac14382a5054f06ac61442a5850e05e42b5801b03560a463238b68850f05e4143829104f235da148c28702f215ac00e840b0513095c679428782f20a1c00e801b04f234840118bbe850f05e42b58261803a006c0d5826084f3166c7798305067e0bf2130c2570c8e2e0a12bc2590aad079610483d08383079465a417982f2014c130817900a612fc12b817900a607046188c6d08da2d720e0c05302f215ac0e042618366307212bc17900a612fc0bc856b00a6095c6188c730032159c00583ab18e1095e02981c184a2014c0008de30382215a128c0011bd108d60008c4e845f04e4637417980a605e42b5822f1b22359460e840b1b2d08be029822b08460c04181841b060a0be41e583cd05be313c71c840b1c7908ae3238bae82f300642118303083605e20dfcc31113e30720d9c0011aa504ee23484ce81ff096c74440538ade159c2b580ff00a619bc0d9813b18b61aec61f41b381fe04ec62c4077863619f403b83b300660dd2041c083032704640df811a81ff000402940f3804a064c07f40538ade014a045c08b09960654079412b825e04ac10481310749014e2b58052835f042461340538ace06bc0d980530ac2166c779830506ce04ec3378e051c0e380c2db8145066e04c4228812d050e08241e688df0d3e15ea029c1b700a506ce0d7813b036e06ca0f1c6010a6d06ce0d585610cde35f409c8e5082f30e3c17c808b02f106be2b38217036615846d381e3035e16dc77983670b360c1419b833308a2140c14383cd0a3a15ea0f1c06d1b9906ce337813b1b8d06be3378dca8083189402040a389c2028a09bc31b002104160d98136813b027425040f186ae0b3a066c21f0621014e2b7832d0456108c117830306ce033400583810f22014c7828da480a704c42b0821700a63a0a066c42306060d9c33780cd042e35d4199801908bd033621183030cde0d9c10b80cd1c96258400c8be0819b108c2b08303065a03c418f81af004e0fb408280cc81e3108c20d82f9071e03c40bcc1e302f108be196822f0016085c6fa8ef306ce1e42117c22b042e355c6fa825b00321ce45d1422b865a08ac0058ef306ce085c3c88e268457108c779836700323c143378bb312c237fa110c1091b11080e0028e0883df00645dc41ed914a02020f3cf0f064210041488ece829f053c14441e3884604020e7c7bb06520aaa0e4c3d907ae333a0cbc2971715064660d80071845043e00d810e8293059c322410f800a227c78580070002043c611412980022d5a093c0130392146a051c41d0146023a087c0731d51042e1088c6681d70b1475440df8002317a049c001189901f60f3833a80bf0f641974037801a0b3200ac31b0cda3ab2005c037002a030c033856702f6159402f807d10ae15a4033817b048e04c4112800b07ca06445c1407d8ad2159404981cf0ad2343202fc09319e633a40cb8ce48017026c00581e2806f03ac0618127006e34546a5825b00be118c0f6405f81d600dc68a8cf1002a34e42b0807c806f052400a80eb0186049c01b805f01be073c085810f0252078a085c1cf0216118c12d81ed861601a2085c10b1a65073e68b8d0b0716300206fc3bb19c233cc677820703ea0a8a02fc037024e03ac0a4801500be07b40e781e301be04a408740df81be344a0e7c1ed039e01c469d81291a6d073e0388d0c81bf078c06f812983ce096c42b8129039d037e06f8d0a83db33846798cef19d2081c1608ceb02b205ec095812f026208240a28ebd060a01d46454037824e03ac0a480150186017c0f681ef006e078c57984110662342a0f7c1ed024e03ac02f80370ac2343401083bf192907b60a4812701863394679831706c9078e64e809b1a2d03ae093814901d600540f180d7843e04b4098812f02f6035a0f1c0c319ca33cc0cbc38b17f903ae0a4856f01d50526036805e824f0054061856d021233c468a855f00f9043e09380788217086c04f8539079a07ba03ec1391a8d01c61f8807c80bf017c671807104c2005202fc10b021e017c03880150ad20a541128067011a05ec04f8c9d0017002c0ac410b821e01c402f80150186065c0a4861102160a540f182250441078e4978c9682930734522410f80be030c087814903d9043e087805f00e2005406185690126342c1a48163145e28cc2e989a90412242c16e8967066a25dc0e883cf07a612ac1cb81e3046a14aa0a4c015012601c2087c071002a024c672407180be0eec0a4810f00e2349420882e508660f12038c0c3002a01c41018d4b0186118c19b82f715e5080e2088203062e345c29c807912fe0f340ee846b1939080e208895f15e6158c6a440718186042403841cd86e20b6414983bd066d052602f80c3029234640e681ed87723a420e6c2e31a61052602f80c304063494084843f1a4d050e1bc83928267052478b83211e1e094428b410f80be0eec0618ce319e23a4426681f481d734a40018c0881bf000c600405f80be283c00a40d782b2092c08781dd03b5033612d80cd0412073a066c759025902460a4849080e3000c608405f8186338c67480d719c6)))) (q (q (ReplayFast.packedGroup 6 0x34e30080d301b904ce1ec82d5025300746724123800a3b7a080c3d7065d03fe0b0817881ef124c059403980322d7a006c32d0396003200fc03900f212fc07b801f00f2030c01c8a1702f6006449c8bae81ef03dc01c8079080903de01c80791aca36d403c801f0186006401c822b00f3008c01c807901ee00541d740f780f200e409e80f7003205bc09440f780f200e400f81c480f301b403c8039003e03fc0808019036e03da080c1b719e903fe6848db10032285c4d08baa80f3007c0058019007201e46d880f782de2e6203cc0191b4e35843238baa807301b4006801f018600e400c807901ee03fc0008bf302822d7207fc01f001a030c01c80f700320404091809f03ee0684182820901fd040600c8211013e07dc18280ff83a20a0c16f40f7801a08d401c4079801a00e401181de8073014c00f800d0186006407b8039036e370c1598cb480730034029801f018600e400c8079060a03dc04f8dc301fe07ec0f64039801a007c06180530032027c01c40f78046377c5ea89a1142d014e036805280f300640fb4053801a01e434e805280f3227c029c01f001a030c03c8dc31aa600645cf816101ee014c08840f780322e7c0f380f680f304cc006807902020dbc6c981ab0abe365a0d1c52b02e305c40164079801a007c0618019026601e432381a280f304cc006801f018601e432381ee83472ee41598b6e826700340118e371bbe0034011801f018636340998e710032008c1198bd482f326b44bb400d80da0032041c1fb010500360068c7f0692003203fc01900150036006807f017204fe0008c5a80ff003409f807f00620db209fc00d00fe15940008c59042223740ee81190262157c1d28c5680ff159444f8023023a01fc1898d7a818b0d3c034400d9b4e003205fc34b00d1003600680bf0aca008c19583691b8902fe0068dcd0046371400f8cf706260cac00c8e9d173500366d3800c80f301e4045c1dd09a6039a006c00d018a007c0db800b0116008c05f408b8032022a062cda7003e06dc00580231ae6008c00c86471775022e323808a817f35ec0d581251af9022e5e1831303562f12006c8bd048e089400681a0810b0b240424033835a354a00fc08b017e0c6c052830105fe102400f897b098a0c6c0d182e7071e0d74019844903b1022e04580c5027e36d4062808b080905d61eb8296827f03140458a0f036e3592095c209078d048e0008c70818b0d7c062808b035a015c6a941019b8606dc6b840c5913e0404062808b035a30c2062c08b017e096408381ad02b2074c073804b00a60f3405780c5129d040604581ad1b8503fe1b78de481ef08cc6f040bf8046022c05f8ddf1c2a008c12c8eb918d502fe0458023035a3852045c06d011502e642b812307a102d60c286548117281c04580231b4e37f2045ca071b4e03dc13d808b017e02d401184b11d2102d605f808b035a281c05c8023016a097407f8c331d3631ea07fc25d009b11a402640b5804602d2026c337009a02ca05fc0bf140e03de01184dc817f022c50380231bfa008c0d58e468117281c0458023085e01fc05cc42b0671022e503808a801f088c00780248117369c045409782de2f6a045c0230212391203fcdc5113e35ca029c1c11aa500e650b813f012d008e2b78053000e00e400e856b0ace01fc10b8023181630446098bff18023034300821111be1584607402380a6001c01c856700fe15ac0118c83186e311c1d58c84804700e403f856b004630ac07d8c4a8047014c01c856700fe15ac011801b003a022c12e81d504123acc0e981dd1de60d6c15b82bb02ea046a045c2a5187900e60298039017201fc2b58053003a022c029801d000e0004683840b1a0102e605c827900a502e603f856b00a6001c0008dcf06fa3722045c00119e9014e2b78053011602e42b38c708173022c0298c4300fe30c42b586bb18e5022e01180310002022c029807f0ace379a045c56f00a615ac03f8de11b6a37a402985611bca008c12d815702b6108c180830514f2051203fc1b7004719bc0114039837a03dc1808303070600e2011c56f00a6008c003807f18860e240298023000e01fc6b2808b0c8e00645d7408b80a6008c003807f0ace386c005856b0ac2387470c825f011604cc70b408b8e6204aa03fc023000e014c05c8c4f011602fc21183010ac201fc1828c6f02a22fca05fc0530046001c05c8c1d0ac208ba045c0530046001c05c81bf0046001c005805301723bcc2b5808b18e63acc12e86be8173008c003805301fe35c421183010ac20c146c980b9017e01fc0a88ca6817f014c003856b0356365a05cc053000e06cc00380530ad6365c005825d1de6022c35f8eb280ff108c2b3856106023bcc1f681d9017e0b4c22783e9020207fc05c807e81ff008c2b0805301fe15ac128800704b605e2128c00704a103fe0d58053004615ac09c80fe82f3000474c8de481ff001c2b08e7480470a1c011840700460a1c0bc80ff182e30ac00d846d16ad03fe011828702f215ac00084c7003a0df467a4023850e05e42b582ef004603fc0c880011ab103fe07f8c15003a159c5fe8ea3184d03fe07f800102fb00741be8cde81ff00046af4023850e05e42b580ff004630dc64285670d76320a011c0010046007468040238036008c5d240ff850e05e42b5827f059a007400d80ff17fe) (q (ReplayFast.packedGroup 6 0x15b4614852d032209a460e404d801e01c4028804d000636246bd80071b2a15b46d7856304d236aa026c003077601ac0288071001e01340468195043e086c04480f30812158c13181db03e2112c1e0408d80e20eec035804d03ea23cc038800f0113087c2408f010792158c046406b800601340288007006e01c40078d8b1ade087c0a985631b06361c2db813304e201ac652403780e2003c04d8c1f006e30740548c2908c601b42b18c250112141c5f540a980e206ba04dc07100da235c0368071001e00dc2b680890ac6000c046cd8b1afe32946c3808b88c6141a01bc01d00da003c10f8089025a04bc2b18037011901fe2b7800e80e3035c00740538ad2003a028c00f12e2087c0b2819d00a202a2026c56d001f003c50781b3141e01341538a0f009a014c60e8565035d014e0268a0f01a50136001800f801e01fc0268d630356362a026c01f00fe003c0268d6d182e001c165404d809a007c029800707a208240978165033a01460288ef680a7007c003800f00fe30a46d4801d05110136007807f00e2007c00381ab1b51003e0458053001e026c620807f003238247098d0b038e0132045c00f00a6022a04dc01d00fe014c00781c700361ce45d6408b8c8e2eb2007c1ab00fe014c04d8ccd0c8e2f4c04f800f016e04e4737405380a6022c03f80ad1896310c011843f188902b600d82aa8117022c04ac01b003d022e00f8053000e191c2478bb480a706ac029807f035a304c00c829080a7014c03f8261012a06ac01180071cfa0acc66d801d1a8a096404581d2812b06ac0038e4f00362f9407f82431d0a019466d407f80fe283c6b18c17003e006c5c3800703b235aa048c32d003d01fe03f8091012a35fc2b2822080ff025405680ab00fd02b604a80910c8e2f1c0b1810905362f4204ac091012a006c5c5801d0532339204ac091003602b400e80948123014c04880cd01a7007406e40cd8122006c2af81390c8e2d92048c06d00a6008c0038091019a048c6cd40cd8122001c011801b019a191c5ec40cd8046048c048c0910abe007406681ad06de338a066c1ad19dd02462af80910272006c0038e4d0566336404f821b045a07da048c139031a02440ac801b04b200745c08d2302d234fa05bc1f9016d003e04f821b001d02ce0388d84812b191c5bd40738efe097c23380b3081203840f2809480e301cc296856f00e1026621f8d5e80ef01dc22681b880e714b404c8073183e0334053407381ca033403980d30002061c32a8bfc81cb0334039848301a7357c66f837d182901ce06680d300e60394241800101b63062039c01500e5034e06680d3003a1a72069c01d1aa5033603880a9843e25c410580a903fa076a039c073013315b40384073806632946c080731ade0f646c5809905aa339204cc0331b0201cc6b78ca507b200640cb4073806636046c5807301ea35fa039c0331b16306c0c6801d0caa3392038c0730ad601c2039c073003e043c06980991a9e3554066801b052e2e1204cc01f0132307c091c01b03520c3a04cc01f013232846b083d900360a5c5c340998132006c1598beb03b22daa04cc1ad003a338a048c0911e0a157c04c815281a701b4039c03300e635fc5358c1a80e700cc6b18c1b04ae04a2038c03300e601c2058c0011aa101ce011807280e302c46b6807119c20df460b40b181a6007c0918141028e006c0a180b10816307a0a1cbeb193e05245b540b188ce09740588142828f06b4091414386fa2d4a0a0c12304ae30a2091c07119e60b1c5fe40d380e200cc6c58ce506fa306a038c03300e20cb403c8d8b1b02118c0c78c1a819b327c1ec8d4e80e300cc00e807080e7358c6c5840b183501c600f8d7e80cf00645c74033924601c4019819914c500ce15780330ade048c019801d00ce15ac23c4067840e155c06e8c168067248c14e80710066019c0cc827480cf03340398067048e051c1128033033a01441b0824c819b01c4531407380e200cc1b881cd1af60e4c0848d7c806701c401980731ae20ab410f81531b1e067c2b18d9280e700cc2b48033003a034a019c0cd00e635940058005006501ce03981b281bb06b45fe40738006006c5fe807304dd0336001801d183901c649180cd0ade01c40d940cd81ba01c40a0829c8113087c2b4809f019a3c041278088828306cc2b6800306fe30a2077cef704ca3c02072cc150286357a06ec141055d01c60a080e501ba048c1b881cb00e20064160800316a6078461040718ac2002c2b3879101de01c46578109195903be2b080ef0d7a04246d540ef8d7a36b206ec14101ba0ab2072c0e5037a000c07741bd81ca050415640ef81de3052072c1bd028203741ac810901ca05ec0338c2681bb0b046c7855101ba30720dec141058206f46c68d9906e20d640f08337007207d20dec1bd0582078c12d89ff03a9078e6cb8da506e2078419b8b97003207d20dec2c10aba06f46c68da11b32367c1b8855103c506f60de8d97051e36ba0eac1d506fe364c146807e83ab0dfc5c641bd86fe0aba0a0c141024606f46b5801d035a33b20dec123058206f400d81d518422e440ecc167061d07562a880dd00e609bc0e2c01d17f907060b3803a837b05040d9c003182d06862f6852682f3119c26741418ade15a400e8923053a034e069856d08f1034e0698cf106fa309a06ec37b0879) (ReplayFast.packedGroup 6 0x3d423040618ac600142b7800901be0c6c03b808680bf0d3c0544055991226dc640404d804a029a022c3510089009602a8025003e126400e8007009a00041088e8f011901361248259000227fc5b34025804a00140304025803a00940028009073d0096000804d0ac20014632856703d20092026c04d000a000462e81250aca319a02ac055003e0074003800100ae2d44221805e80ab0014049800500a9017e00e8c0c80ab01540008b5a80ab01342b5800112520964058800900020264065805f17e1013600280b908c100d61f080e68043337405f8cce801300242b780210012008c053402582160742010c009000a159c0008009004601ec63486bb18cd0026004807f0041002600483af001201ec00080b918f9002600481fb1d76008400e8034801300e4012813d004a008403d8039003a00240ac818518b601cc60140258042009403d801d009a0f5c0008c4b05aa3002026ce29189202d46894025804201ec01c801b013e0074012895f0812023c26f84e107fa0362012c001190e01cc6074021804a158c02a807b004a3aec0ad8039004238546fe8e230692099c748402180aa01ec0128ebb009a056c02b81570032008202ac07b004a3aec026815b0072000402a8c4302ae0064004834906ee01a468b405580f63aec0ad803b00ae025400c82fa809b01340008c45004a3aec0ad803b00a9013602680251d76056c02a846300e200ec00f844700f300145d6407180aa009475d815b007200ec00f821280ab0094026807b00e2007c02a8ebb02b607ec03c4071800a02da026c0251d76056c02680010076310a026c07b000231ca012c04d00e207cc08d815b0232055c125802480e3030c04e8071009a006404440c380e2096c494409d813a01c406d834d00e20134061840480e301c403d80d3800231f2038c04d013a01c403d89b507ed01c603d809500e1030e146802e813b030c02680d30072000462880390002118c034809d03e6046c0ad83a10032300a04ec09d0516380a04ec09d187d034e01c807b027d03360028e34804b076c0b5816d047e087401240c3807208d2054c26b0669027612d82a280f30d2c1ff404d80f2030c002804d003e3842026c0050186013404e80a90202007c5d640c3809a01ec00280cd018602e473f40c380f6034c061834b00d201ec00f8e6e81a7007c72a40cd809a0014066807b0172007c73140cd80f60f5c0658101042a007c5e940cb8002007c62e40c381722f9a026c039000a013400f8dfa809b001401c804d003e38ca026c039009a007c716404d816e096c0268039003e38aa05bc03900f6007c71a407b8ad601ea04ec01f1c1501ee2b6809d00f602ce000801f012a001c5ab8443188d02b600e801e813b15b403d80a6810338dc0038e4080f70274056801d007209f4051807b03ba2374000835f182101ee04f8035010201ec251811e813b157c002809d0aca030c0598e611d4634a400e81251ca502ce059821100023a8c74d824b016e31941eb85b71d56237c2bd84511d9102de7338d2b02ea1682059ce6d016e0f5c755895f0166006c72b40b3961e2c341a482db01660cca061c039012502de7368bd102ea398204ec09d029a1282059c45305e1027604e8565000a00046338ea301630074602409d8072027400283950002317c4da8c4c813b00141c64039807215ac44f809d006d02b60e5801e813b01b404e40a9803e382204ec09d007215b4053c005073102760368005013a000400e8057180902760028039013a000462f8c5d0626319a04ec565007101d6002800100ae00646024059830e069a01cc039013601642b78023003200141cc806180ae0e6a02cc03907e20bac20a83b100b20fc403a405980721054030842100b1026e44f803680eb127c1b1405987e2026c03a81c3064e016204dc32506aa0b9a04cc00501bd01560028bd28073227c01c402f8032030a013c31b118e0bfc7568387005e015425680268073000401b809d007201b403f80990136029c02b801d1811029e00d825b014e27fc5b240a7851a070400e8b50813701fc18440999896007402b8c12811b304408a8c0c8073026404680388133023404c809b003203d46378c43051a030a04dc0f5188607045ae4099859203f2046c1f3023600d400c80788113388470a8d0d04be075c3e64039988a31f463c825b13fe1f3401c84b480ff006c03cc1f3032612ea030c35706aa01841004071800a3962035c119022e07740ad828080cf0fac09b40538196003a019c033016501460078d54806f003c01b8051183e008c0c54051801e00dc0c58037001e3054087801f00a200dc0078c15021e06fc2b481ae80a300dc03680511852003c60a85630172305a028c03718520bbc0078c1500a230740c880fb0389014601b8c2908c600dc60c8eab1849013623182a2806f003c01b80a7009a000c00780011aa201446a980071ab2076400d8b8480a335441968079021215a46ae404d8002003c6af80031aa201346a9800702fa3562026c003001e000404c8d50806f003c01180030161003e007807f00a600da007c071001e0134028856f183d0146026800f00e2000c03f8d8100a225c42b6817b1b42019c32a8ce880cf001c6c68d7302de019a026c00f0ad201c4026800f1832309c2b18c2507ae14e4038804d183201440078563184a))) (q (q (ReplayFast.packedGroup 6 0x3cd435880e905ea12f2002c041000a00fc2b5808a8167034401840b1814e02a60028054814f057c007405180460eec02880391add028e01180171b8102860118062808b008c0228c40813b00645cd409b9746006467f409980362e82035c13100d5023e1a98b9c811b23b467e408b811a0216045806d1b9e023c04c809b010a0ac4010409b810a007c6ee408f813637c40478d06813302645d4408f810a00840d8808e81370214010801917520ac4047408580aa00966ee80231be200946e7801b1752007404d809d1abd009601180250109026604c808a813b37740478dbf02c202b41378d06811f025c6ee80231be20f5c047409b9a0e026c018856300ae36fa04dc3d70776135c0474099804637c40738095004637c41eb80978ac600c2049c0010041014e029814e811f37740738df0810b02146af808f003a341a047c03d004637c45038021000e123c6fc408d8046022e02a8ddc811304040184087801e3542040c0810062158c0558db08103058c0d28db1074215b46e7407b827637642b088ff1ba501e67558dc080a301440118d5080930034010402b80560554024803c80ef0cb400f8023196e158c4da803080eb000402a4073800206dc6d940118ac2008c6d98003002101a600b802080b333f402c823880c7005c6d94031806237dc02a8dd90046001c6f7802100c601a400a8dca80d3008c257890a80c700c46fb80551bb2001c01080631b4e372a031c0551bb200c46fb831b004f009c0fb403180aa37640318def006201a450380208063340c0188d5b00322e9c0b0806e806300c4010806980d200f2018c03d031a0de402a8dd900623b8c6f9407194d600f2034c30f02ce006c5d34063804601546ec4061803a33f2010c063004201a46e1402180c2008407383d71bca0f341ec81bb196901be187803c80c7018c6ef4069807a000c0368dd080c7008c030c0551ba101661a48dde80ab000c01e4041836e003a01ec03d185a0164618834906660b741b3830505e60bfc617403d807a30cc02c8c31008230f423180548083157c008c05900820044617803d18660054618405980b230f400e801b17fe00fc5aa4059803a2ffc00d8b5502ce09bc4a240119862004461e806100b22ffa030c03d1b7a30ca02cc03d18660314353401185de01645f685650021016601e8c331862116c0458c3b0aca30f202ac03d179a30ca008c03d186630ec617841100aa30d4090820900b2004461886b917fe027c2008019076d016601e832701dd004604f840100220ecc1744055987600f46198055185a0164617832103ce006400d8bff140630c202cc03d08fa30ca02ac7bb0652073c200809f072101360ad8a8a808b005c01e800f10be005c10f803c8083010400780ed006d010600081b7187100f62b78c2b007a15ac61e81c100362d5201ec03d17fe00645aa8561187230c42b58047187900f62b0856b187a30c409d8c38806b0ae410c80a1041d00860108c30805f00141024021803e000c6e840178002026a004c10f0003002400d8021000202cc00b402587d6021c18d80448043000401240138652053414f87bb007a004a004c001003e002403a8001003e0004053401780020132004c001004a007c1018001003e002400281670d2a3aa4707400980f200062b6800100360082000c5630042002401a8007003a005c21a800900022fdc07d8be8802f00242b78021006a005c071801d0062001c0178059023a066c0008c5b190a321c5b48c1307b23aac0c380c708ba11542b480a300aa056475482e105be01bc2e481eb04a605741ce804111810166010802f006a0074004856f002e001c00082b318aa03ec6014035801200d40008112806b00bc0108035000a118201ac0050002007463282a1180900be2b1856f01a615bc010802f003a001c004803519a203ec64a40358ade00840178007003a00d4004806105ae038c000805880c339ec07d8d3680b3001c08e83e102a20c142b48351044e066c02c8617118500d6010801b00420cb42b78009005e007400b8d1d010203ec723401787d60c6c04381b90826113400b8062805f15bc04c40218ac601840108069006a00240e483c3000231cc233802e80c300d4010806900c238ec004856f198e141c00c8432806b0084034800900e600d415a8035001209a421a403587b200d410a83f6806b0f6475582150002119400c8c12804300841a68069006a0dbc03840358042018411a402180e201a40048073006a01dc0108b7080ef0f5c197821516e500d606d803507b20cbc5f3407380d201840398009090901ce039845880e301a4030800900e201dc0008bf280ef01a40308071071a01dc14a806880ef0184034823500e301c400289b501b639ba039c08b027d01c60048071000a3312038c071000a38ca038c3db042a0332034c0710ade00240348cd500e6006464a4073816a2fd2034c06100d201c40398077006215bc00c8a671cfe2cac73c8d3704721e4432a846904be0c341a380f680ef15bc7218e470032347421984ce80e301a42b7806100e239cc2b780971c8501c603880738ade077a038c061001215bc038843b07c215bc170834b048901c62b784da80d315bc03081df0ade0024038856f1296299c0344071800a3322034c56f07c501862b180050ade0184042838c80c30184002856f010a) (ReplayFast.packedGroup 6 0x158c6588057002b00746464013800a000406d801300be23b2009c00501b60cb400080588023039c1498008801f000c004400b8022002c00980b5001e004400580130ac615b4018808b008e0272007c0110016004c007814b003a0122008c015004200440228091001100560228009000e058c00a8243007a0c3c01f8cb900ca00c200ac011008a002400380388023008c0088021008a00540044023800a011400485630062058c7788cb702aa0c6c0138005057900462b18031008a002411d8011013e019a008c0450012001c0b180231971002e005803b02c6199c00580110056025c1d0813107ae17b40d0868f0af6153c27f83050b6a146c04d400b801602b4007400b805a02ac015810716ee006c005402d801e00ac04a8b9880230014015802d1b6e0014008402d800a00ac2b6808b11da09cc67e402b82ce00ac1a9811105ba14a40868231020900ae0b18023861e00b2009c08119ed0046055808c801f0114004c011001e008c0098017010e05840178dc100120d2c0158332805f001400b8011001e00bc0458dd30012118c0118e9d002500be0088017001e00cc0188011002e021c0078023002601f401740338ba6004400b8087001e008c00981610ae200cc659884b0ac60d0c6d980ab02e202f2019c0330022005c121808680670044007802f8ada018a011c017000a004400780091ba6021c1968019001602ac017856900c5004e008800f173a227c5c540118022008c000801305522e72009c0110552001401a8033002600040108dd30086018a01ac005000200d401980631b82374c009802101ea00ee2b6808a806b0aa40084033839600460028023002200240198e0b175a37ec5568175052e32f40128e10806700240088033000a008c57e8af9179238b40b3834f052e3a444b3815705ba017c24484ab04b20e5c21b840c80670024008802300662edc556834916da3a9c5e7899f010500ce0088035000200cc0ba81b7006100d6004834f02ce00442b88033155a0ddc02f81a2806700040db8dc0804b0f340414011801200440128001036e00f453586951bad009600280230aca04945e84011800a008c009801100e6004c01281c11cb100960b3807300460d3c01280c9007631a402d8e6a804b001400080331ba5008e0db80050002374c009802100322542009c32d0013004c004838d0027004c01180410041008e02080050046354400e8cf900ae018c2b180311ba615b40bc80248047007467c8023015636ca011c5630062041c00e801b006a2e740b0823b1966027c08880530586008a009c013014e005c01080a71b8200f427c804f006e2a6c54b801b173a0f940b081550e720cec0c4817f04da0afa027c005014e013c0318dd30ac605dc0a6848d006212bc65981dd0afe09042da83050036049a027c0a700a235440a6867b04b2013a028c01b173a00740b0826f19f1004e00282c10026005c6e940138582004c0348063002e284c1e682c10ada009416a804f803a33e2009c013006e1eec16080510176013a028c03706860b1400b8b9d0156090c05e80d500fa05c2027c021177a3172017c04f005e376a027c0171b66158c01881810116118c07a80788087158c044403381ea022a011c1dd096d00465e38bc901ea2f4a002c0170ac2008c02080510ade36cc0598041006e000401e8003000a010401b8001004632cc0088dc10ac200c41f0803312160082019c0370082008c00280011966158401880111b820f84170801b011d00462b78037002600dc0008041007a000c0208037000215840188011000a008c65985671baa07a40218dda800b00dc0008041000a0fc420a82eb0066008400e801b01e2036419e844f038610840b94033808200dc00080050ad6022c2b7803d00460044001807b0382060a002c001008200cc01180050042013c00c80510d2a2e72028c04100a9013e0008041007a008c1068001008200cc2b38005004200f429680230692000c67c8ddb0472013c0454005803a0012026c25b04be33d2002c01b000201fc002805700990016020802316ee33dc0028cf8809b01046d88041173200140504045800600b201cc16300de101a019c033016200e405380328073008c03580390002100c01b4039809a006c01c800900462e740b3806e807300e40118021173a059c1a78eed02a900e6000802301d500ce2b7802300ba01140198e0f0072047405440399bae000401c89890486332a019c02300ba010405080330002015c67c801d009b01c4010403380ba158402080a10066034444f80308067011416b805d0046014401940458082013400b805d0046028c6ea8dd70aa202dc01180171bae0114535801b00d102de5ce808f02ce14a2026c56b009902d600e80208153017401180411bad013602e8023009a39ac0d5806b802e375a026c05d00d6096c09a840b03ba3a2406a8157007a013401b406b804631a41878a6b02ce396400d8bd280bb010405440438646000417583050ad60514035808a807f02ac03e8698805b283c01e400582ce0d4c01f8005052e0b7429583df07c217dc532802d019e196431a8042807f0d4c0b3802d052e001411e8353007e0b7406086db0c6a11ec021c043127100fe0b3835314ca14a44ff85d70bb209541a982dd060e0e9c0da8623092a03e449c800300ba040c31e86350a66)) (q (ReplayFast.packedGroup 4 0x24c0078003000e015c000801b003a0a5c5bb400780020f341ec83d70062015c00d800101060052001c093001e00040018007079a0f641eb80310ac633d465880190105001e0008093000e158c00d82971731001e0498001006213541e183c109521a3c753801b08620e74245802506d5000e0528001003600f40018009000e008c01081d9080d008e000800f0ac600c475380010036008a012c3531349008e002808506a61b32010c0011732015c5bb400d801a002200fc0370022003c00f8aad000201dc010401f806e00440078001003e00641a48ea705c20094018401f806e00440078001136a00c475d815b000205540bd83770692259c2948eed06ce153c2a48d00801f00140008085001e00842b6801e804301d4004400f800a000404c8001007a003c0028001007a001c0ec8dec8027001c0044011806e004400280010026024c0108cb7004636dc2b18031004e33f412f823702ae056400d8ba1005200f402580ae804f004c00e80928047001400080130126015c03040218042007400280011b6e015c67e4021800a00040f9801d19fa24941d04011806e004c04980010022008416a801d00fe33d41e0812b07a1008601b80130126004400e800107ae00c475d815b0ac601340ab40118022001401b8013012600041ec84af0002) (ReplayFast.packedGroup 2 0x2e01040058003001201b40004003808201d401b4001806e06dc0018037000a024c000801b1736059c0aa845704ee004a002c003006e0004003814b001a00146e2801919ee11940d8836900110036002800104520cb419a856d0509001e00182770019000e01b8011003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27809 : (runProg 6 (evenMask 217) (s27809,get4 s27809 0) p27809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h71 h73 h75 h85 h115 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s27809 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5258,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1356,Z6194,Z1356,Z1356⟩,⟨Z2185,(R Z7071 u71 71),Z2185,Z2185⟩,⟨Z3222,Z7693,Z3222,Z3222⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5477,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1557 96),Z6390,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2343,(R Z7162 u71 71),Z2343,Z2343⟩,⟨Z3617,Z7837,Z3617,Z3617⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5727,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6577,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2648,Z7419,Z2648,Z2648⟩,Z4769⟩,⟨⟨(R u21 Z1152 21),(R Z5883 u71 71),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2009,Z6943,Z2009,Z2009⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7532,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5073⟩⟩,⟨⟨⟨Z247,Z5290,Z247,Z247⟩,⟨Z1401,Z6299,Z1401,Z1401⟩,⟨(R u75 Z2228 75),(R Z7089 u71 71),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7715,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z5506,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u96 Z1603 96),Z6421,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),Z7204,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3710⟩,⟨⟨(R u3 Z942 3),Z5758,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u68 Z1854 68),Z6624,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u54 Z2750 54),Z7449,(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z4809⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z6046,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u48 Z2045 48),Z6964,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3022 u57 57) u187 187),Z7551,(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩,Z5120⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5371,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u96 Z1445 96),Z6327,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),(R Z7119 u71 71),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3394,Z7750,Z3394,Z3394⟩⟩,⟨⟨(R u69 Z659 69),Z5569,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R u96 Z1648 96),Z6498,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),Z7242,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3830⟩,⟨⟨Z1019,Z5814,Z1019,Z1019⟩,⟨(R (R Z1918 u97 97) u117 117),Z6692,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2823,Z7477,Z2823,Z2823⟩,Z4904⟩,⟨⟨(R u96 Z1241 96),(R Z6102 u71 71),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6998,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3073,Z7588,Z3073,Z3073⟩,Z5178⟩⟩,⟨⟨⟨(R u68 Z391 68),Z5422,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1489,Z6360,Z1489,Z1489⟩,⟨Z2311,(R Z7139 u71 71),Z2311,Z2311⟩,⟨Z3462,Z7780,Z3462,Z3462⟩⟩,⟨⟨Z724,Z5658,Z724,Z724⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6540,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2473 112),Z7400,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3880⟩,⟨⟨(R u21 Z1101 21),Z5856,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1972,(R Z6895 u71 71),Z1972,Z1972⟩,⟨(R u121 (R u113 Z2927 113) 121),Z7512,(R u121 (R u113 Z2927 113) 121),(R u121 (R u113 Z2927 113) 121)⟩,Z5057⟩,⟨⟨Z1311,(R Z6140 u71 71),Z1311,Z1311⟩,⟨Z2156,Z7026,Z2156,Z2156⟩,⟨(R u121 Z3132 121),Z7606,(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z5227⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5262,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1360,Z6202,Z1360,Z1360⟩,⟨Z2189,(R Z7075 u71 71),Z2189,Z2189⟩,⟨Z3233,Z7697,Z3233,Z3233⟩⟩,⟨⟨(R u75 Z548 75),Z5484,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1574 32),Z6400,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),(R Z7172 u71 71),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3652⟩,⟨⟨Z894,Z5739,Z894,Z894⟩,⟨Z1821,Z6590,Z1821,Z1821⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7434,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4775⟩,⟨⟨(R u21 Z1162 21),Z5926,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2024,Z6949,Z2024,Z2024⟩,⟨Z2984,Z7537,Z2984,Z2984⟩,Z5091⟩⟩,⟨⟨⟨Z267,Z5304,Z267,Z267⟩,⟨(R u32 Z1414 32),Z6310,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2234 75),(R Z7094 u71 71),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7731,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z622,Z5526,Z622,Z622⟩,⟨(R u96 Z1607 96),Z6433,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),Z7208,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3735⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5779,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u68 Z1860 68),Z6642,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z7454,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z4851⟩,⟨⟨(R u32 Z1209 32),Z6052,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),Z6970,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3031,Z7563,Z3031,Z3031⟩,Z5141⟩⟩,⟨⟨⟨Z310,Z5381,Z310,Z310⟩,⟨(R u96 Z1457 96),Z6336,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),(R Z7125 u71 71),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3433,Z7755,Z3433,Z3433⟩⟩,⟨⟨Z677,Z5581,Z677,Z677⟩,⟨(R u96 Z1652 96),Z6505,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),Z7258,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3859⟩,⟨⟨(R u68 Z1025 68),Z5833,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u54 Z1930 54),Z6704,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R Z2836 u115 115) u117 117),Z7487,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z4926⟩,⟨⟨(R u96 Z1247 96),(R Z6112 u71 71),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u121 Z2121 121),Z7002,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3099,Z7593,Z3099,Z3099⟩,Z5186⟩⟩,⟨⟨⟨Z472,Z5430,Z472,Z472⟩,⟨Z1515,Z6366,Z1515,Z1515⟩,⟨Z2315,(R Z7144 u71 71),Z2315,Z2315⟩,⟨Z3514,Z7791,Z3514,Z3514⟩⟩,⟨⟨(R Z745 u11 11),Z5679,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6544,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2477 112),Z7404,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3884⟩,⟨⟨(R u54 Z1114 54),Z5860,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1978,(R Z6900 u71 71),Z1978,Z1978⟩,⟨(R u121 (R u113 Z2934 113) 121),Z7516,(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩,Z5061⟩,⟨⟨Z1317,(R Z6156 u71 71),Z1317,Z1317⟩,⟨Z2166,(R Z7038 u71 71),Z2166,Z2166⟩,⟨(R Z3155 u117 117),Z7611,(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5233⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z5266,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1375,Z6222,Z1375,Z1375⟩,⟨Z2203,(R Z7080 u71 71),Z2203,Z2203⟩,⟨Z3248,Z7702,Z3248,Z3248⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5492,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1578 32),Z6409,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),Z7192,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3658⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5744,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1843 u4 4),Z6596,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2674,Z7440,Z2674,Z2674⟩,Z4781⟩,⟨⟨Z1173,Z5951,Z1173,Z1173⟩,⟨(R Z2028 u71 71),Z6953,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R Z2998 u114 114),Z7542,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z5101⟩⟩,⟨⟨⟨(R u69 Z276 69),Z5308,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u32 Z1424 32),Z6314,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2247 48),(R Z7099 u71 71),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3331,Z7737,Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5537,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1631 32),Z6440,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2406 48),Z7216,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3760⟩,⟨⟨Z989,Z5792,Z989,Z989⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6652,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2796,Z7459,Z2796,Z2796⟩,Z4868⟩,⟨⟨(R u32 Z1218 32),Z6066,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2067 112),Z6985,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3044,Z7578,Z3044,Z3044⟩,Z5145⟩⟩,⟨⟨⟨Z320,Z5405,Z320,Z320⟩,⟨(R u21 Z1477 21),Z6344,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2295,(R Z7130 u71 71),Z2295,Z2295⟩,⟨Z3439,Z7767,Z3439,Z3439⟩⟩,⟨⟨Z695,Z5585,Z695,Z695⟩,⟨(R u96 Z1656 96),Z6520,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2458 48),Z7274,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3863⟩,⟨⟨(R u21 Z1044 21),Z5837,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u54 Z1936 54),(R Z6886 u71 71),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u54 Z2841 54),Z7492,(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z4934⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z6120 u71 71),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2139,Z7007,Z2139,Z2139⟩,⟨Z3104,Z7597,Z3104,Z3104⟩,Z5192⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5441,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1522 32),Z6374,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2328,(R Z7150 u71 71),Z2328,Z2328⟩,⟨Z3564,Z7797,Z3564,Z3564⟩⟩,⟨⟨(R u75 Z763 75),Z5704,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1770,Z6562,Z1770,Z1770⟩,⟨(R u112 Z2483 112),Z7409,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4736⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5865,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1989,Z6914,Z1989,Z1989⟩,⟨Z2946,Z7523,Z2946,Z2946⟩,Z5065⟩,⟨⟨Z1339,(R Z6164 u71 71),Z1339,Z1339⟩,⟨Z2171,(R Z7044 u71 71),Z2171,Z2171⟩,⟨(R u54 Z3166 54),Z7617,(R u54 Z3166 54),(R u54 Z3166 54)⟩,Z5240⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z5280,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u75 Z1389 75),Z6293,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2217,(R Z7085 u71 71),Z2217,Z2217⟩,⟨Z3260,Z7709,Z3260,Z3260⟩⟩,⟨⟨(R Z588 u11 11),Z5502,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1582 32),Z6414,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),Z7199,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3686⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5748,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1847,Z6606,Z1847,Z1847⟩,⟨(R (R Z2678 u114 114) u115 115),Z7444,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z4802⟩,⟨⟨(R Z1196 u85 85),Z6036,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2038 48),Z6960,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3009,Z7546,Z3009,Z3009⟩,Z5107⟩⟩,⟨⟨⟨(R u69 Z283 69),Z5353,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨(R u32 Z1431 32),Z6320,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),(R Z7104 u71 71),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3339,Z7744,Z3339,Z3339⟩⟩,⟨⟨Z648,Z5555,Z648,Z648⟩,⟨(R u96 Z1644 96),Z6493,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),Z7223,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3764⟩,⟨⟨(R Z1015 u4 4),Z5809,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1899,Z6670,Z1899,Z1899⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7472,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4879⟩,⟨⟨(R u96 Z1232 96),Z6080,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),Z6993,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3055,Z7582,Z3055,Z3055⟩,Z5160⟩⟩,⟨⟨⟨(R Z375 u4 4),Z5411,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u21 Z1483 21),Z6351,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2306,(R Z7135 u71 71),Z2306,Z2306⟩,⟨Z3455,Z7775,Z3455,Z3455⟩⟩,⟨⟨Z719,Z5643,Z719,Z719⟩,⟨Z1723,Z6533,Z1723,Z1723⟩,⟨(R u48 Z2466 48),Z7287,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3875⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5850,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1957,(R Z6891 u71 71),Z1957,Z1957⟩,⟨(R Z2890 u118 118),Z7497,(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z5047⟩,⟨⟨(R u121 Z1293 121),(R Z6132 u71 71),(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨Z2145,Z7018,Z2145,Z2145⟩,⟨Z3115,Z7602,Z3115,Z3115⟩,Z5217⟩⟩,⟨⟨⟨Z504,Z5462,Z504,Z504⟩,⟨(R u32 Z1533 32),Z6385,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2339,(R Z7155 u71 71),Z2339,Z2339⟩,⟨Z3596,Z7820,Z3596,Z3596⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5715,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6573,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨Z2628,Z7414,Z2628,Z2628⟩,Z4757⟩,⟨⟨(R Z1147 u118 118),Z5869,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1993,Z6936,Z1993,Z1993⟩,⟨Z2965,Z7528,Z2965,Z2965⟩,Z5069⟩,⟨⟨Z1352,Z6178,Z1352,Z1352⟩,⟨Z2180,(R Z7050 u71 71),Z2180,Z2180⟩,⟨Z3181,Z7629,Z3181,Z3181⟩,Z5245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5259,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1357,Z6196,Z1357,Z1357⟩,⟨Z2186,(R Z7072 u71 71),Z2186,Z2186⟩,⟨Z3224,Z7694,Z3224,Z3224⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5478,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1559 96),Z6392,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2344,(R Z7168 u71 71),Z2344,Z2344⟩,⟨Z3618,Z7841,Z3618,Z3618⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5728,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6579,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7420,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4770⟩,⟨⟨(R u21 Z1159 21),Z5895,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2014,Z6945,Z2014,Z2014⟩,⟨(R u121 Z2978 121),Z7533,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z5077⟩⟩,⟨⟨⟨Z261,Z5293,Z261,Z261⟩,⟨(R u75 Z1403 75),Z6306,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2230 75),(R Z7091 u71 71),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7717,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z5507,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u96 Z1604 96),Z6422,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),Z7205,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3716⟩,⟨⟨(R u3 Z953 3),Z5760,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1856,Z6628,Z1856,Z1856⟩,⟨(R u54 Z2754 54),Z7450,(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z4811⟩,⟨⟨Z1201,Z6048,Z1201,Z1201⟩,⟨(R u48 Z2047 48),Z6965,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7553,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5122⟩⟩,⟨⟨⟨(R u3 Z306 3),Z5372,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u96 Z1446 96),Z6328,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),(R Z7120 u71 71),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3395,Z7751,Z3395,Z3395⟩⟩,⟨⟨(R Z667 u73 73),Z5571,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1649 96),Z6500,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),Z7244,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3831⟩,⟨⟨(R u68 Z1021 68),Z5815,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1924,Z6696,Z1924,Z1924⟩,⟨Z2833,Z7478,Z2833,Z2833⟩,Z4910⟩,⟨⟨(R u96 Z1242 96),(R Z6109 u71 71),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6999,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3075,Z7589,Z3075,Z3075⟩,Z5183⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5423,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1498,Z6361,Z1498,Z1498⟩,⟨Z2312,(R Z7141 u71 71),Z2312,Z2312⟩,⟨Z3467,Z7781,Z3467,Z3467⟩⟩,⟨⟨Z738,Z5661,Z738,Z738⟩,⟨Z1749,Z6541,Z1749,Z1749⟩,⟨(R u112 Z2474 112),Z7401,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3881⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z5857,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R Z1974 u118 118),(R Z6897 u71 71),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 (R u113 Z2928 113) 121),Z7513,(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩,Z5058⟩,⟨⟨Z1312,(R Z6142 u71 71),Z1312,Z1312⟩,⟨Z2158,Z7031,Z2158,Z2158⟩,⟨(R u121 Z3143 121),Z7608,(R u121 Z3143 121),(R u121 Z3143 121)⟩,Z5230⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5263,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1364,Z6206,Z1364,Z1364⟩,⟨Z2192,(R Z7076 u71 71),Z2192,Z2192⟩,⟨Z3234,Z7698,Z3234,Z3234⟩⟩,⟨⟨(R u75 Z557 75),Z5486,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1575 32),Z6405,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),Z7188,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3653⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5741,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1824,Z6592,Z1824,Z1824⟩,⟨Z2671,Z7435,Z2671,Z2671⟩,Z4776⟩,⟨⟨(R u21 Z1163 21),Z5930,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2025 u71 71),Z6950,(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨Z2985,Z7538,Z2985,Z2985⟩,Z5097⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5305,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1418 32),Z6311,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2235 75),(R Z7096 u71 71),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7733,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z628,Z5529,Z628,Z628⟩,⟨(R u96 Z1608 96),Z6436,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),Z7212,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3741⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5785,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1865,Z6643,Z1865,Z1865⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7455,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z4854⟩,⟨⟨(R u32 Z1210 32),Z6058,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),Z6982,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3032,Z7564,Z3032,Z3032⟩,Z5142⟩⟩,⟨⟨⟨(R u3 Z317 3),Z5389,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨Z1466,Z6338,Z1466,Z1466⟩,⟨(R u112 Z2279 112),(R Z7127 u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3434,Z7758,Z3434,Z3434⟩⟩,⟨⟨Z678,Z5582,Z678,Z678⟩,⟨(R u96 Z1653 96),Z6506,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),Z7261,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3860⟩,⟨⟨(R u68 Z1027 68),Z5834,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1931,Z6708,Z1931,Z1931⟩,⟨(R Z2838 u115 115),Z7488,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4929⟩,⟨⟨Z1254,(R Z6113 u71 71),Z1254,Z1254⟩,⟨(R (R Z2131 u73 73) u97 97),Z7003,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3100,Z7594,Z3100,Z3100⟩,Z5188⟩⟩,⟨⟨⟨Z475,Z5436,Z475,Z475⟩,⟨(R Z1516 u85 85),Z6367,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2318,(R Z7145 u71 71),Z2318,Z2318⟩,⟨Z3515,Z7793,Z3515,Z3515⟩⟩,⟨⟨(R Z746 u11 11),Z5698,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6548,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2479 112),Z7405,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3885⟩,⟨⟨Z1133,Z5862,Z1133,Z1133⟩,⟨Z1980,Z6903,Z1980,Z1980⟩,⟨(R u121 (R u113 Z2936 113) 121),Z7518,(R u121 (R u113 Z2936 113) 121),(R u121 (R u113 Z2936 113) 121)⟩,Z5062⟩,⟨⟨Z1326,(R Z6158 u71 71),Z1326,Z1326⟩,⟨Z2167,(R Z7039 u71 71),Z2167,Z2167⟩,⟨Z3158,Z7612,Z3158,Z3158⟩,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z5267,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1378,Z6224,Z1378,Z1378⟩,⟨Z2206,(R Z7081 u71 71),Z2206,Z2206⟩,⟨Z3251,Z7704,Z3251,Z3251⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5493,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1579 32),Z6411,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),Z7193,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3660⟩,⟨⟨Z920,Z5745,Z920,Z920⟩,⟨(R Z1844 u4 4),Z6598,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R Z2675 u114 114) u115 115),Z7441,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z4782⟩,⟨⟨Z1181,(R Z6029 u71 71),Z1181,Z1181⟩,⟨(R Z2029 u71 71),Z6955,(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨Z2999,Z7543,Z2999,Z2999⟩,Z5103⟩⟩,⟨⟨⟨(R u69 Z277 69),Z5309,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R u32 Z1425 32),Z6315,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2248 48),(R Z7100 u71 71),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3333,Z7738,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5540,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1636 32),Z6444,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2407 48),Z7218,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3761⟩,⟨⟨Z993,Z5801,Z993,Z993⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6660,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2797,Z7460,Z2797,Z2797⟩,Z4871⟩,⟨⟨(R u32 Z1219 32),Z6072,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),Z6986,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3050 u115 115),Z7579,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5146⟩⟩,⟨⟨⟨Z353,Z5408,Z353,Z353⟩,⟨(R u21 Z1480 21),Z6346,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2300,(R Z7131 u71 71),Z2300,Z2300⟩,⟨Z3451,Z7769,Z3451,Z3451⟩⟩,⟨⟨Z697,Z5586,Z697,Z697⟩,⟨(R u96 Z1657 96),Z6524,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2461 48),Z7275,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3864⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5847,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1943 54),(R Z6887 u71 71),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u54 Z2852 54),Z7493,(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z4935⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6126 u71 71),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2141,Z7008,Z2141,Z2141⟩,⟨Z3105,Z7598,Z3105,Z3105⟩,Z5197⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5453,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1523 32),Z6375,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2329,(R Z7151 u71 71),Z2329,Z2329⟩,⟨Z3572,Z7800,Z3572,Z3572⟩⟩,⟨⟨(R Z774 u71 71),Z5705,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u3 Z1772 3),Z6564,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2484 112),Z7410,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4751⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5866,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1990,Z6916,Z1990,Z1990⟩,⟨Z2958,Z7524,Z2958,Z2958⟩,Z5066⟩,⟨⟨Z1341,(R Z6166 u71 71),Z1341,Z1341⟩,⟨Z2176,(R Z7045 u71 71),Z2176,Z2176⟩,⟨(R u54 Z3167 54),Z7620,(R u54 Z3167 54),(R u54 Z3167 54)⟩,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z5287,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨(R u75 Z1394 75),Z6296,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u75 Z2219 75),(R Z7086 u71 71),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3261,Z7710,Z3261,Z3261⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5503,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1599 96),Z6415,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),Z7200,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3688⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5749,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u68 Z1848 68),Z6608,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2679 u115 115),Z7445,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z4804⟩,⟨⟨(R (R Z1197 u71 71) u85 85),Z6041,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u48 Z2039 48),Z6961,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3018,Z7548,Z3018,Z3018⟩,Z5110⟩⟩,⟨⟨⟨Z288,Z5359,Z288,Z288⟩,⟨(R u32 Z1432 32),Z6324,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),(R Z7105 u71 71),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3341,Z7745,Z3341,Z3341⟩⟩,⟨⟨(R u69 Z652 69),Z5562,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R u96 Z1645 96),Z6494,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),Z7224,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3826⟩,⟨⟨Z1016,Z5811,Z1016,Z1016⟩,⟨(R u69 Z1901 69),Z6672,(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7473,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4896⟩,⟨⟨(R u96 Z1235 96),Z6088,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2083,Z6994,Z2083,Z2083⟩,⟨Z3056,Z7584,Z3056,Z3056⟩,Z5164⟩⟩,⟨⟨⟨Z377,Z5414,Z377,Z377⟩,⟨(R u21 Z1484 21),Z6352,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2307,(R Z7136 u71 71),Z2307,Z2307⟩,⟨Z3456,Z7776,Z3456,Z3456⟩⟩,⟨⟨Z720,Z5647,Z720,Z720⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6535,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2467 48),Z7289,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3877⟩,⟨⟨Z1095,Z5852,Z1095,Z1095⟩,⟨Z1963,(R Z6892 u71 71),Z1963,Z1963⟩,⟨(R Z2892 u118 118),Z7498,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z5052⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z6134 u71 71),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2146,Z7019,Z2146,Z2146⟩,⟨Z3121,Z7603,Z3121,Z3121⟩,Z5221⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z5463,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1534 32),Z6387,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2340,(R Z7156 u71 71),Z2340,Z2340⟩,⟨Z3614,Z7827,Z3614,Z3614⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5716,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z6574,Z1796,Z1796⟩,⟨Z2645,Z7415,Z2645,Z2645⟩,Z4759⟩,⟨⟨Z1148,Z5870,Z1148,Z1148⟩,⟨Z1996,Z6937,Z1996,Z1996⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7529,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5070⟩,⟨⟨Z1353,Z6180,Z1353,Z1353⟩,⟨Z2182,(R Z7052 u71 71),Z2182,Z2182⟩,⟨(R Z3208 u118 118),Z7688,(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z5247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5260,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1358,Z6198,Z1358,Z1358⟩,⟨Z2187,(R Z7073 u71 71),Z2187,Z2187⟩,⟨Z3228,Z7695,Z3228,Z3228⟩⟩,⟨⟨(R u75 Z544 75),Z5479,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1570,Z6396,Z1570,Z1570⟩,⟨Z2345,(R Z7169 u71 71),Z2345,Z2345⟩,⟨Z3619,Z7850,Z3619,Z3619⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5733,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z6580,Z1818,Z1818⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7421,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4771⟩,⟨⟨(R u21 Z1160 21),Z5914,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2015,Z6946,Z2015,Z2015⟩,⟨(R u121 Z2979 121),Z7535,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z5083⟩⟩,⟨⟨⟨Z262,Z5298,Z262,Z262⟩,⟨(R u75 Z1406 75),Z6308,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2231 75),(R Z7092 u71 71),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7720,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z618,Z5508,Z618,Z618⟩,⟨(R u96 Z1605 96),Z6424,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),Z7206,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3718⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5775,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u68 Z1857 68),Z6632,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z7451,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z4817⟩,⟨⟨(R u32 Z1203 32),Z6049,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2048 48),Z6967,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7556,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5127⟩⟩,⟨⟨⟨Z308,Z5376,Z308,Z308⟩,⟨(R u96 Z1450 96),Z6333,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),(R Z7121 u71 71),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3397,Z7752,Z3397,Z3397⟩⟩,⟨⟨Z671,Z5574,Z671,Z671⟩,⟨(R u96 Z1650 96),Z6502,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),Z7248,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3832⟩,⟨⟨Z1022,Z5816,Z1022,Z1022⟩,⟨(R u54 Z1927 54),Z6698,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R Z2834 u115 115) u117 117),Z7485,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z4916⟩,⟨⟨(R u96 Z1244 96),(R Z6110 u71 71),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7000,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3077,Z7590,Z3077,Z3077⟩,Z5184⟩⟩,⟨⟨⟨Z459,Z5427,Z459,Z459⟩,⟨(R Z1513 u85 85),Z6363,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2313,(R Z7142 u71 71),Z2313,Z2313⟩,⟨Z3510,Z7783,Z3510,Z3510⟩⟩,⟨⟨Z739,Z5668,Z739,Z739⟩,⟨(R (R Z1759 u97 97) u114 114),Z6542,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2475 112),Z7402,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3882⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5858,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R Z1976 u118 118),(R Z6898 u71 71),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 (R u113 Z2930 113) 121),Z7514,(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩,Z5059⟩,⟨⟨Z1315,(R Z6144 u71 71),Z1315,Z1315⟩,⟨Z2162,Z7033,Z2162,Z2162⟩,⟨(R u121 Z3144 121),Z7609,(R u121 Z3144 121),(R u121 Z3144 121)⟩,Z5231⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5264,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1369,Z6208,Z1369,Z1369⟩,⟨Z2197,(R Z7078 u71 71),Z2197,Z2197⟩,⟨Z3235,Z7699,Z3235,Z3235⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5487,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1576 32),Z6406,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),Z7189,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3654⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5742,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1832,Z6593,Z1832,Z1832⟩,⟨Z2672,Z7437,Z2672,Z2672⟩,Z4779⟩,⟨⟨(R u21 Z1164 21),Z5938,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2026 u71 71),Z6951,(R Z2026 u71 71),(R Z2026 u71 71)⟩,⟨Z2988,Z7539,Z2988,Z2988⟩,Z5098⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5306,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1419 32),Z6312,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2236,(R Z7097 u71 71),Z2236,Z2236⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7734,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z634,Z5530,Z634,Z634⟩,⟨(R u32 Z1628 32),Z6437,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),Z7213,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3758⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5787,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1871,Z6644,Z1871,Z1871⟩,⟨Z2787,Z7457,Z2787,Z2787⟩,Z4857⟩,⟨⟨(R u32 Z1212 32),Z6062,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2064 112),Z6983,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3035,Z7565,Z3035,Z3035⟩,Z5143⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5395,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u21 Z1471 21),Z6340,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u112 Z2281 112),(R Z7128 u71 71),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3436,Z7763,Z3436,Z3436⟩⟩,⟨⟨Z679,Z5583,Z679,Z679⟩,⟨(R u96 Z1654 96),Z6508,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),Z7264,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3861⟩,⟨⟨(R u68 Z1031 68),Z5835,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u54 Z1932 54),Z6710,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R (R Z2839 u115 115) u117 117),Z7490,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z4932⟩,⟨⟨Z1255,(R Z6114 u71 71),Z1255,Z1255⟩,⟨Z2136,Z7005,Z2136,Z2136⟩,⟨Z3101,Z7595,Z3101,Z3101⟩,Z5189⟩⟩,⟨⟨⟨Z478,Z5439,Z478,Z478⟩,⟨(R u32 Z1520 32),Z6372,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2319,(R Z7148 u71 71),Z2319,Z2319⟩,⟨Z3536,Z7794,Z3536,Z3536⟩⟩,⟨⟨(R Z747 u11 11),Z5702,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6556,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2480 112),Z7407,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3886⟩,⟨⟨Z1138,Z5863,Z1138,Z1138⟩,⟨Z1981,Z6908,Z1981,Z1981⟩,⟨(R u121 (R u113 Z2937 113) 121),Z7521,(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩,Z5063⟩,⟨⟨Z1327,(R Z6160 u71 71),Z1327,Z1327⟩,⟨Z2169,(R Z7040 u71 71),Z2169,Z2169⟩,⟨(R u54 Z3163 54),Z7614,(R u54 Z3163 54),(R u54 Z3163 54)⟩,Z5238⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z5272,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R Z1381 u11 11),Z6226,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R Z2211 u11 11),(R Z7082 u71 71),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3252,Z7705,Z3252,Z3252⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5499,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1580 32),Z6412,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),Z7195,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3680⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5746,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1845,Z6600,Z1845,Z1845⟩,⟨(R (R Z2676 u114 114) u115 115),Z7442,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z4799⟩,⟨⟨Z1192,(R Z6030 u71 71),Z1192,Z1192⟩,⟨(R u48 Z2032 48),Z6956,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3005,Z7544,Z3005,Z3005⟩,Z5104⟩⟩,⟨⟨⟨(R u69 Z281 69),Z5310,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨(R u32 Z1426 32),Z6316,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),(R Z7101 u71 71),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3335,Z7740,Z3335,Z3335⟩⟩,⟨⟨(R u69 Z646 69),Z5541,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R u32 Z1642 32),Z6446,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),Z7219,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3762⟩,⟨⟨Z1002,Z5807,Z1002,Z1002⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6664,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2807,Z7468,Z2807,Z2807⟩,Z4875⟩,⟨⟨(R u32 Z1221 32),Z6077,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),Z6988,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3052,Z7580,Z3052,Z3052⟩,Z5147⟩⟩,⟨⟨⟨Z356,Z5409,Z356,Z356⟩,⟨(R u21 Z1481 21),Z6348,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2302,(R Z7133 u71 71),Z2302,Z2302⟩,⟨Z3452,Z7773,Z3452,Z3452⟩⟩,⟨⟨Z714,Z5603,Z714,Z714⟩,⟨(R u96 Z1658 96),Z6528,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),Z7277,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3873⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5848,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1951,(R Z6888 u71 71),Z1951,Z1951⟩,⟨(R u54 Z2853 54),Z7494,(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z5007⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6128 u71 71),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2142,Z7009,Z2142,Z2142⟩,⟨Z3108,Z7599,Z3108,Z3108⟩,Z5203⟩⟩,⟨⟨⟨Z497,Z5459,Z497,Z497⟩,⟨(R u32 Z1531 32),Z6376,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2332,(R Z7152 u71 71),Z2332,Z2332⟩,⟨Z3589,Z7816,Z3589,Z3589⟩⟩,⟨⟨Z777,Z5707,Z777,Z777⟩,⟨(R u3 Z1774 3),Z6568,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2485 112),Z7412,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4753⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5867,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1991,Z6932,Z1991,Z1991⟩,⟨Z2959,Z7525,Z2959,Z2959⟩,Z5067⟩,⟨⟨Z1342,(R Z6168 u71 71),Z1342,Z1342⟩,⟨Z2177,(R Z7046 u71 71),Z2177,Z2177⟩,⟨(R u54 Z3175 54),Z7622,(R u54 Z3175 54),(R u54 Z3175 54)⟩,Z5243⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z5288,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u75 Z1398 75),Z6297,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u75 Z2224 75),(R Z7087 u71 71),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3262,Z7711,Z3262,Z3262⟩⟩,⟨⟨(R Z591 u4 4),Z5504,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1600 96),Z6418,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),Z7201,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3707⟩,⟨⟨Z936,Z5750,Z936,Z936⟩,⟨(R u68 Z1851 68),Z6616,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u54 Z2748 54),Z7446,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z4805⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z6042,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u48 Z2041 48),Z6962,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7549,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5111⟩⟩,⟨⟨⟨Z289,Z5360,Z289,Z289⟩,⟨(R u96 Z1440 96),Z6325,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),(R Z7106 u71 71),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3392,Z7747,Z3392,Z3392⟩⟩,⟨⟨Z654,Z5563,Z654,Z654⟩,⟨(R u96 Z1646 96),Z6495,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2427 u175 175),Z7239,(R Z2427 u175 175),(R Z2427 u175 175)⟩,Z3827⟩,⟨⟨Z1017,Z5812,Z1017,Z1017⟩,⟨(R u69 Z1906 69),Z6689,(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨Z2821,Z7475,Z2821,Z2821⟩,Z4900⟩,⟨⟨(R u96 Z1236 96),Z6092,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2084,Z6995,Z2084,Z2084⟩,⟨Z3060,Z7585,Z3060,Z3060⟩,Z5167⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5416,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1485,Z6357,Z1485,Z1485⟩,⟨Z2308,(R Z7137 u71 71),Z2308,Z2308⟩,⟨Z3458,Z7778,Z3458,Z3458⟩⟩,⟨⟨Z721,Z5649,Z721,Z721⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6536,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2471 48),Z7291,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3878⟩,⟨⟨(R u21 Z1098 21),Z5853,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1968,(R Z6893 u71 71),Z1968,Z1968⟩,⟨(R u121 (R u113 Z2921 113) 121),Z7499,(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩,Z5053⟩,⟨⟨Z1307,(R Z6136 u71 71),Z1307,Z1307⟩,⟨Z2151,Z7023,Z2151,Z2151⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7604,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,Z5222⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z5473,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1535 32),Z6388,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2341,(R Z7157 u71 71),Z2341,Z2341⟩,⟨Z3615,Z7829,Z3615,Z3615⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5720,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6575,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2646,Z7416,Z2646,Z2646⟩,Z4760⟩,⟨⟨(R u21 Z1149 21),Z5871,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2002,Z6939,Z2002,Z2002⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7530,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z5071⟩,⟨⟨Z1354,Z6181,Z1354,Z1354⟩,⟨Z2183,(R Z7068 u71 71),Z2183,Z2183⟩,⟨(R Z3210 u118 118),Z7690,(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z5253⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 Z184 68),Z5261,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1359,Z6200,Z1359,Z1359⟩,⟨Z2188,(R Z7074 u71 71),Z2188,Z2188⟩,⟨Z3229,Z7696,Z3229,Z3229⟩⟩,⟨⟨(R u75 Z545 75),Z5480,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1573 32),Z6398,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2348,(R Z7171 u71 71),Z2348,Z2348⟩,Z3620⟩,⟨⟨Z883,Z5738,Z883,Z883⟩,⟨Z1820,Z6588,Z1820,Z1820⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7422,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4773⟩,⟨⟨(R u21 Z1161 21),Z5922,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2020,Z6948,Z2020,Z2020⟩,⟨(R u121 Z2982 121),Z7536,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z5090⟩⟩,⟨⟨⟨Z263,Z5303,Z263,Z263⟩,⟨Z1408,Z6309,Z1408,Z1408⟩,⟨(R u75 Z2233 75),(R Z7093 u71 71),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7722,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z621,Z5521,Z621,Z621⟩,⟨(R u96 Z1606 96),Z6428,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),Z7207,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3733⟩,⟨⟨Z967,Z5776,Z967,Z967⟩,⟨(R u68 Z1859 68),Z6640,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z7452,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z4850⟩,⟨⟨(R u32 Z1206 32),Z6050,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),Z6968,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z3028 121),Z7561,(R u121 Z3028 121),(R u121 Z3028 121)⟩,Z5140⟩⟩,⟨⟨⟨Z309,Z5377,Z309,Z309⟩,⟨(R u96 Z1452 96),Z6334,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),(R Z7124 u71 71),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3399,Z7753,Z3399,Z3399⟩⟩,⟨⟨Z676,Z5576,Z676,Z676⟩,⟨(R u96 Z1651 96),Z6504,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),Z7249,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3858⟩,⟨⟨(R u68 Z1023 68),Z5832,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1929,Z6700,Z1929,Z1929⟩,⟨(R (R Z2835 u115 115) u117 117),Z7486,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z4923⟩,⟨⟨(R u96 Z1245 96),(R Z6111 u71 71),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2110,Z7001,Z2110,Z2110⟩,⟨Z3078,Z7591,Z3078,Z3078⟩,Z5185⟩⟩,⟨⟨⟨Z471,Z5429,Z471,Z471⟩,⟨(R Z1514 u85 85),Z6365,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2314,(R Z7143 u71 71),Z2314,Z2314⟩,⟨Z3512,Z7784,Z3512,Z3512⟩⟩,⟨⟨Z740,Z5669,Z740,Z740⟩,⟨(R (R Z1760 u66 66) u97 97),Z6543,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2476 112),Z7403,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3883⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5859,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1977,(R Z6899 u71 71),Z1977,Z1977⟩,⟨(R u121 (R u113 Z2933 113) 121),Z7515,(R u121 (R u113 Z2933 113) 121),(R u121 (R u113 Z2933 113) 121)⟩,Z5060⟩,⟨⟨Z1316,(R Z6148 u71 71),Z1316,Z1316⟩,⟨Z2164,Z7035,Z2164,Z2164⟩,⟨(R u121 Z3150 121),Z7610,(R u121 Z3150 121),(R u121 Z3150 121)⟩,Z5232⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z5265,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1373,Z6212,Z1373,Z1373⟩,⟨Z2201,(R Z7079 u71 71),Z2201,Z2201⟩,⟨Z3236,Z7701,Z3236,Z3236⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5491,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1577 32),Z6408,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),Z7191,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3656⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5743,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1840 u4 4),Z6595,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2673,Z7438,Z2673,Z2673⟩,Z4780⟩,⟨⟨Z1167,Z5946,Z1167,Z1167⟩,⟨(R Z2027 u71 71),Z6952,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2991,Z7540,Z2991,Z2991⟩,Z5100⟩⟩,⟨⟨⟨(R u69 Z275 69),Z5307,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨(R u32 Z1420 32),Z6313,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),(R Z7098 u71 71),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7735,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5531,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1629 32),Z6439,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),Z7214,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3759⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5788,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1873,Z6648,Z1873,Z1873⟩,⟨Z2795,Z7458,Z2795,Z2795⟩,Z4858⟩,⟨⟨(R u32 Z1215 32),Z6064,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),Z6984,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z3037 121),Z7566,(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z5144⟩⟩,⟨⟨⟨(R u3 Z319 3),Z5404,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨Z1476,Z6342,Z1476,Z1476⟩,⟨(R u112 Z2286 112),(R Z7129 u71 71),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3437,Z7765,Z3437,Z3437⟩⟩,⟨⟨Z694,Z5584,Z694,Z694⟩,⟨(R u96 Z1655 96),Z6512,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),Z7269,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3862⟩,⟨⟨Z1037,Z5836,Z1037,Z1037⟩,⟨(R u54 Z1934 54),Z6712,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2840,Z7491,Z2840,Z2840⟩,Z4933⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R Z6118 u71 71),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2138,Z7006,Z2138,Z2138⟩,⟨Z3103,Z7596,Z3103,Z3103⟩,Z5191⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5440,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1521 32),Z6373,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2326,(R Z7149 u71 71),Z2326,Z2326⟩,⟨Z3543,Z7795,Z3543,Z3543⟩⟩,⟨⟨(R Z749 u11 11),Z5703,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1765,Z6560,Z1765,Z1765⟩,⟨(R u112 Z2482 112),Z7408,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4734⟩,⟨⟨(R Z1142 u85 85),Z5864,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1988,Z6909,Z1988,Z1988⟩,⟨(R u121 (R u113 Z2939 113) 121),Z7522,(R u121 (R u113 Z2939 113) 121),(R u121 (R u113 Z2939 113) 121)⟩,Z5064⟩,⟨⟨Z1333,(R Z6162 u71 71),Z1333,Z1333⟩,⟨Z2170,(R Z7043 u71 71),Z2170,Z2170⟩,⟨Z3165,Z7615,Z3165,Z3165⟩,Z5239⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5277,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R Z1383 u11 11),Z6228,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R Z2214 u11 11),(R Z7084 u71 71),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3258,Z7706,Z3258,Z3258⟩⟩,⟨⟨Z565,Z5501,Z565,Z565⟩,⟨(R u32 Z1581 32),Z6413,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),Z7196,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3684⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5747,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1846,Z6604,Z1846,Z1846⟩,⟨(R (R Z2677 u114 114) u115 115),Z7443,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z4800⟩,⟨⟨(R (R Z1195 u71 71) u85 85),(R Z6032 u71 71),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u48 Z2035 48),Z6958,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3006,Z7545,Z3006,Z3006⟩,Z5106⟩⟩,⟨⟨⟨(R u69 Z282 69),Z5312,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨(R u32 Z1430 32),Z6318,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2253 48),(R Z7103 u71 71),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3337,Z7741,Z3337,Z3337⟩⟩,⟨⟨Z647,Z5551,Z647,Z647⟩,⟨(R u96 Z1643 96),Z6448,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2409 48),Z7220,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3763⟩,⟨⟨(R Z1014 u4 4),Z5808,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6668,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7471,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4878⟩,⟨⟨(R u96 Z1229 96),Z6079,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),Z6992,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3054,Z7581,Z3054,Z3054⟩,Z5152⟩⟩,⟨⟨⟨Z357,Z5410,Z357,Z357⟩,⟨Z1482,Z6349,Z1482,Z1482⟩,⟨Z2305,(R Z7134 u71 71),Z2305,Z2305⟩,⟨Z3454,Z7774,Z3454,Z3454⟩⟩,⟨⟨Z718,Z5624,Z718,Z718⟩,⟨Z1712,Z6532,Z1712,Z1712⟩,⟨(R u48 Z2465 48),Z7280,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3874⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5849,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1955,(R Z6890 u71 71),Z1955,Z1955⟩,⟨Z2865,Z7495,Z2865,Z2865⟩,Z5028⟩,⟨⟨Z1281,(R Z6130 u71 71),Z1281,Z1281⟩,⟨Z2144,Z7016,Z2144,Z2144⟩,⟨Z3109,Z7601,Z3109,Z3109⟩,Z5211⟩⟩,⟨⟨⟨Z501,Z5460,Z501,Z501⟩,⟨(R u32 Z1532 32),Z6380,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,(R Z7154 u71 71),Z2335,Z2335⟩,⟨Z3591,Z7819,Z3591,Z3591⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5712,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u3 Z1783 3),Z6572,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2487 112),Z7413,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4754⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5868,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1992,Z6933,Z1992,Z1992⟩,⟨Z2962,Z7527,Z2962,Z2962⟩,Z5068⟩,⟨⟨Z1343,Z6174,Z1343,Z1343⟩,⟨Z2179,(R Z7049 u71 71),Z2179,Z2179⟩,⟨(R u54 Z3176 54),Z7627,(R u54 Z3176 54),(R u54 Z3176 54)⟩,Z5244⟩⟩⟩,⟨⟨⟨⟨(R (R (R u69 Z244 69) u71 71) u85 85),Z5289,(R (R (R u69 Z244 69) u71 71) u85 85),(R (R (R u69 Z244 69) u71 71) u85 85)⟩,⟨(R u75 Z1400 75),Z6298,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2226,(R Z7088 u71 71),Z2226,Z2226⟩,⟨Z3264,Z7712,Z3264,Z3264⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z5505,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u96 Z1601 96),Z6420,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),Z7202,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3708⟩,⟨⟨Z941,Z5751,Z941,Z941⟩,⟨(R u68 Z1853 68),Z6620,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u54 Z2749 54),Z7447,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z4808⟩,⟨⟨(R Z1199 u71 71),Z6045,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u48 Z2044 48),Z6963,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7550,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5116⟩⟩,⟨⟨⟨Z293,Z5368,Z293,Z293⟩,⟨(R u96 Z1444 96),Z6326,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),(R Z7118 u71 71),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3393,Z7748,Z3393,Z3393⟩⟩,⟨⟨(R u69 Z658 69),Z5564,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R u96 Z1647 96),Z6496,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),Z7241,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3829⟩,⟨⟨(R u68 Z1018 68),Z5813,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u69 Z1912 69),Z6691,(R u69 Z1912 69),(R u69 Z1912 69)⟩,⟨Z2822,Z7476,Z2822,Z2822⟩,Z4903⟩,⟨⟨(R u96 Z1238 96),Z6096,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6997,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3061,Z7587,Z3061,Z3061⟩,Z5173⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5417,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u21 Z1486 21),Z6359,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2310,(R Z7138 u71 71),Z2310,Z2310⟩,⟨Z3460,Z7779,Z3460,Z3460⟩⟩,⟨⟨Z723,Z5652,Z723,Z723⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6538,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2472 112),Z7398,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3879⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5855,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R Z1971 u118 118),(R Z6894 u71 71),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 (R u113 Z2924 113) 121),Z7500,(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩,Z5056⟩,⟨⟨Z1309,(R Z6138 u71 71),Z1309,Z1309⟩,⟨Z2153,Z7024,Z2153,Z2153⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7605,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,Z5224⟩⟩,⟨⟨⟨(R Z508 u73 73),Z5476,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1556 96),Z6389,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2342,(R Z7159 u71 71),Z2342,Z2342⟩,⟨Z3616,Z7831,Z3616,Z3616⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5723,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6576,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2647,Z7417,Z2647,Z2647⟩,Z4763⟩,⟨⟨(R u21 Z1151 21),Z5872,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2004,Z6940,Z2004,Z2004⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7531,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5072⟩,⟨⟨Z1355,Z6192,Z1355,Z1355⟩,⟨Z2184,(R Z7069 u71 71),Z2184,Z2184⟩,⟨Z3211,Z7691,Z3211,Z3211⟩,Z5256⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27809 ok27809)
