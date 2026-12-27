import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s39460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326259) (lf 1125982378402201622) (lf 57349)) (node (lf 1491118) (lf 8043708243428550230044) (lf 9224317901636362715206) (lf 1491118)) (node (lf 59928551710789) (lf 9372081013107238862932) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642313) (lf 1157562559563251828) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5033271307) (lf 3252619) (lf 7382269978) (lf 5033271307)) (node (lf 3825639461) (lf 8855247895680004816936) (lf 3825639461) (lf 3825639461)) (node (lf 16174948553) (lf 88520082128908) (lf 16174948553) (lf 16174948553)) (node (lf 66528305913909) (lf 891787499989942280) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9346855575561) (lf 9371783738148436525072) (lf 909834881834975268) (lf 9346855575561)) (node (lf 16980091067) (lf 9150395804158429397038) (lf 16980091067) (lf 16980091067)) (node (lf 5973401685) (lf 134151224066074) (lf 5973401685) (lf 5973401685)) (node (lf 140204578791643) (lf 76973196214284) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 972878685320454294) (lf 8855355973274968883224) (lf 115455700910130) (lf 972878685320454294)) (node (lf 117111478853765) (lf 9371927874227233570870) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376087631) (lf 1157540566243360838) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 882783596853886990) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3342661) (lf 1062931982679687190) (lf 106501)) (node (lf 1417261) (lf 8043555122140730982430) (lf 9002956974950468698186) (lf 1417261)) (node (lf 130306155323589) (lf 88520082333708) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 675614712641273864) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 24740957888517) (lf 3506557) (lf 107759119400986) (lf 24740957888517)) (node (lf 12819292311) (lf 9371927866530652176424) (lf 12819292311) (lf 12819292311)) (node (lf 8929206034056162730178) (lf 88520215904270) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040563618382004) (lf 74774173515784) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7674638256168252850312) (lf 9372062961325334003728) (lf 111057654333476) (lf 7674638256168252850312)) (node (lf 8523341855) (lf 9298086850338686091310) (lf 8523341855) (lf 8523341855)) (node (lf 16711885001) (lf 129753177489444) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672121417788) (lf 882782499758440460) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946378253) (lf 7895918118056491204636) (lf 135247849963570) (lf 1946378253)) (node (lf 5839052807) (lf 9371873833230728282170) (lf 5839052807) (lf 5839052807)) (node (lf 14966972575) (lf 141300801011786) (lf 14966972575) (lf 14966972575)) (node (lf 3440913) (lf 1098956382189010958) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9666409158693288476679) (lf 3539277) (lf 891795196973989910) (lf 9666409158693288476679)) (node (lf 7449468943) (lf 7822257243650597011486) (lf 1098993765584797778) (lf 7449468943)) (node (lf 61028197523471) (lf 1157532865501102088) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298226494919463764140) (lf 1062924286098096136) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7527046280383705464964) (lf 1144052856904466556) (lf 1098989367538040858) (lf 7527046280383705464964)) (node (lf 12416622761) (lf 9297969755648862617644) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206611) (lf 1125988427059118094) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775308983) (lf 7748272099076415275020) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47830836387863) (lf 8043492068447412797464) (lf 129749754937380) (lf 47830836387863)) (node (lf 1564861) (lf 9372080992216517935150) (lf 1564861) (lf 1564861)) (node (lf 122610245066955) (lf 10805379122) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711704186634747966) (lf 9076707888363561631756) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52228882915343) (lf 8855211860285916020764) (lf 909834884250943556) (lf 52228882915343)) (node (lf 110514274869385) (lf 8855365006862502707272) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810649) (lf 115459526344786) (lf 1810649) (lf 1810649)) (node (lf 3244315) (lf 7748542316153569624078) (lf 3244315) (lf 3244315)))) (node (node (node (lf 92919001325701) (lf 3539297) (lf 1062931982814380054) (lf 92919001325701)) (node (lf 11879686313) (lf 9371873817837565493278) (lf 137447141654632) (lf 11879686313)) (node (lf 5436465229) (lf 725157614727577612) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279995991730552880) (lf 891787497708077064) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 81605370723245044522893318) (lf 6862900443329807499280) (lf 134148204118042) (lf 81605370723245044522893318)) (node (lf 137451705696443) (lf 8855364991469339918380) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441748167) (lf 17247272986) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554745) (lf 76968230076428) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 100615985488019) (lf 7822230218754297856024) (lf 1126007667169984562) (lf 100615985488019)) (node (lf 1614019) (lf 9371927873127721943092) (lf 1614019) (lf 1614019)) (node (lf 6241820701) (lf 1157540566109143108) (lf 6241820701) (lf 6241820701)) (node (lf 2105593) (lf 9224479999337111142412) (lf 2105593) (lf 2105593))) (node (node (lf 270365) (lf 8043600157037493141532) (lf 1107993268392411204) (lf 270365)) (node (lf 120410416455883) (lf 9150666036628746534988) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443613413) (lf 141304022384744) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 1098956382189502478) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 909809593067274262) (lf 1138821)) (node (lf 10920940896786848227336) (lf 8043744272225569259548) (lf 1107994367903989830) (lf 10920940896786848227336)) (node (lf 59928551661581) (lf 9372026971011221946454) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 630578716367486984) (lf 16846266603) (lf 16846266603))) (node (node (lf 221195) (lf 3473785) (lf 107756703334426) (lf 221195)) (node (lf 134153036562613) (lf 8855274917277769089064) (lf 134153036562613) (lf 134153036562613)) (node (lf 1522266157846528083) (lf 141296640311308) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664576213) (lf 9224263824355973709832) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44533509398537) (lf 9150485859658302554128) (lf 1098986069003108388) (lf 44533509398537)) (node (lf 16980091053) (lf 8043618181331607306286) (lf 16980091053) (lf 16980091053)) (node (lf 8120901717) (lf 137449758998554) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034555501134010) (lf 891789696731332620) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 32437673631771) (lf 9150666008041444212760) (lf 1108000964973576242) (lf 32437673631771)) (node (lf 125907840311429) (lf 9372062982216054931510) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376054815) (lf 1157554859894734918) (lf 6376054815) (lf 6376054815)) (node (lf 3211529) (lf 1062927584633061390) (lf 3211529) (lf 3211529)))) (node (node (node (lf 565253) (lf 3342663) (lf 1125982378402398230) (lf 565253)) (node (lf 7315234829) (lf 8043564129339985739806) (lf 1098989367538286666) (lf 7315234829)) (node (lf 130306960629901) (lf 141303619682337) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091621) (lf 675614717875765256) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81000834017453136196747268) (lf 3408255) (lf 1126007667169984538) (lf 81000834017453136196747268)) (node (lf 3825655861) (lf 9298275998224501112872) (lf 3825655861) (lf 3825655861)) (node (lf 8929206034056095482002) (lf 909815644944941070) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 1062924286232985608) (lf 2023543) (lf 2023543))) (node (node (lf 1946361861) (lf 6641530511643681980440) (lf 1126010965704917028) (lf 1946361861)) (node (lf 17114325179) (lf 9298113871936450363438) (lf 17114325179) (lf 17114325179)) (node (lf 51133398212635) (lf 134151224066084) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067180253) (lf 9076680866765797359628) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663781805736280076) (lf 9297870667660967264284) (lf 1126035154961088562) (lf 85837127663781805736280076)) (node (lf 117661167575234) (lf 9371909862027747311674) (lf 117661167575234) (lf 117661167575234)) (node (lf 778321) (lf 141300801060938) (lf 778321) (lf 778321)) (node (lf 3178773) (lf 7748515294555805351950) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666164743) (lf 3227987) (lf 909809595080851478) (lf 22541666164743)) (node (lf 3288719377) (lf 9150422816960100646942) (lf 9076861049233799479378) (lf 3288719377)) (node (lf 114912858300559) (lf 945844441561317384) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 74770146426888) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 7526956208386795044880) (lf 115456103563290) (lf 1171471)) (node (lf 16711622809) (lf 8043618180232095678508) (lf 16711622809) (lf 16711622809)) (node (lf 9003002018649834406084) (lf 88520752660502) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050661371822294) (lf 9002650696090946486284) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 47832447049751) (lf 7379454317788934766616) (lf 135247849963556) (lf 47832447049751)) (node (lf 2105535) (lf 7822257255745224917044) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029675210) (lf 10805428274) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578889951) (lf 9224317869750525509644) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 52231030431767) (lf 7379481341585722294300) (lf 945863680867319876) (lf 52231030431767)) (node (lf 119310502109321) (lf 9372026963314640552008) (lf 119310502109321) (lf 119310502109321)) (node (lf 1777873) (lf 1108000967859552338) (lf 1777873) (lf 1777873)) (node (lf 3375389) (lf 9002920913168100835342) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110511187435657) (lf 3342701) (lf 1107967979624972310) (lf 110511187435657)) (node (lf 16174686377) (lf 8855419026968287068190) (lf 1108015258624966764) (lf 16174686377)) (node (lf 7583965261) (lf 88520081489932) (lf 7583965261) (lf 7583965261)) (node (lf 140753663295664) (lf 1062924286098292744) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 113810124972175) (lf 9371657637358869921808) (lf 1126035154961088538) (lf 113810124972175)) (node (lf 4094124077) (lf 8855419034664868462636) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068499) (lf 141300398063642) (lf 135804653068499) (lf 135804653068499)) (node (lf 2056315) (lf 909804095509053452) (lf 2056315) (lf 2056315))) (node (node (lf 819742003801809042) (lf 7379517368183718068248) (lf 1062958370958917682) (lf 819742003801809042)) (node (lf 1613893) (lf 8043618185729653817398) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 1157554859760517188) (lf 14832853205) (lf 14832853205)) (node (lf 3227907) (lf 7231799294908138962958) (lf 3227907) (lf 3227907))) (node (node (lf 1319069) (lf 7822257242551085383708) (lf 7748542346939895201862) (lf 1319069)) (node (lf 120410282221707) (lf 9372062994310682837068) (lf 120410282221707) (lf 120410282221707)) (node (lf 909417) (lf 1157560360003092588) (lf 909417) (lf 909417)) (node (lf 3522857) (lf 9224470993237368012814) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1597579) (lf 3473729) (lf 82470754353174) (lf 1597579)) (node (lf 101166882300040) (lf 9371927859933582409756) (lf 1098987168515080262) (lf 101166882300040)) (node (lf 130306155323595) (lf 9372026973210245202010) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 7305541231908302716936) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3219847) (lf 6979731482) (lf 13624254603)) (node (lf 1499191) (lf 7600959370658021179432) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 1157560353560641548) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205973) (lf 909801898902110216) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 82209907429036952849055752) (lf 9371864802941729341456) (lf 945864778902454308) (lf 82209907429036952849055752)) (node (lf 4228341807) (lf 7600959373956556062766) (lf 4228341807) (lf 4228341807)) (node (lf 8120901657) (lf 8657453092) (lf 8120901657) (lf 8120901657)) (node (lf 9372076526007534436538) (lf 1062926485121548300) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 32437673615371) (lf 6346391615862070296604) (lf 134148204068914) (lf 32437673615371)) (node (lf 8412634141899923931268) (lf 9150485882748046737466) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070935) (lf 1157559257941311558) (lf 14967070935) (lf 14967070935)) (node (lf 3244301) (lf 1125977980355772430) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 882787997316579350) (lf 13221601413)) (node (lf 130304812884109) (lf 7822230222052832739358) (lf 1098989367538335818) (lf 130304812884109)) (node (lf 8707854109071898083468) (lf 725156514947497992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 9076473698983914684424) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552835723) (lf 878288799225069596) (lf 1062958370958917658) (lf 112711552835723)) (node (lf 8120639541) (lf 7527055302971760164908) (lf 8120639541) (lf 8120639541)) (node (lf 7852433491) (lf 141296774479886) (lf 7852433491) (lf 7852433491)) (node (lf 8121147479) (lf 1107960283043577864) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704687641) (lf 8043483061248158040088) (lf 1098993765584617508) (lf 5704687641)) (node (lf 12819226783) (lf 9150566940944269787182) (lf 12819226783) (lf 12819226783)) (node (lf 52232909840411) (lf 137449758998564) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445872513900345131196) (lf 891789699013197836) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 120958896832669) (lf 7379454319987958022172) (lf 8707755023276515573828) (lf 120958896832669)) (node (lf 40136939708425) (lf 9371927876426256826426) (lf 40136939708425) (lf 40136939708425)) (node (lf 729121) (lf 1107996567665557578) (lf 729121) (lf 729121)) (node (lf 3211543) (lf 9076680867865308987406) (lf 3211543) (lf 3211543)))) (node (node (node (lf 40133852274697) (lf 3293535) (lf 945838392099880982) (lf 40133852274697)) (node (lf 7583703085) (lf 9371846796239801221150) (lf 1126015363751723090) (lf 7583703085)) (node (lf 122609439694991) (lf 1157554855733985288) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523735119) (lf 945830694041714696) (lf 8523735119) (lf 8523735119))) (node (node (lf 43432789811215) (lf 6641530507245635469328) (lf 129749620686874) (lf 43432789811215)) (node (lf 4228341787) (lf 8855337969871575646252) (lf 4228341787) (lf 4228341787)) (node (lf 1098999269653364932) (lf 88520753217558) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144050111280234678) (lf 675616913275142156) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10256777044238889312262) (lf 7527046284777389129752) (lf 891820483057057842) (lf 10256777044238889312262)) (node (lf 2105533) (lf 7822320306140008218676) (lf 2105533) (lf 2105533)) (node (lf 1126020867820241098) (lf 141303753916466) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1153061708849987774) (lf 1107962482066784268) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 86441664369572614550798350) (lf 9371729701549977747484) (lf 1062957271447568452) (lf 86441664369572614550798350)) (node (lf 972891882211803272) (lf 9298086866831360507980) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1712289) (lf 141303082745960) (lf 1712289) (lf 1712289)) (node (lf 3490077) (lf 9002956941965119864846) (lf 3490077) (lf 3490077)))) (node (node (node (lf 900803498022609028) (lf 3457393) (lf 9224480004834669281302) (lf 900803498022609028)) (node (lf 168229171789875) (lf 9150666011339979096094) (lf 1126034055449444462) (lf 168229171789875)) (node (lf 7583965201) (lf 88520081686540) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 1125974681821003784) (lf 16443662547) (lf 16443662547))) (node (node (lf 113811198697611) (lf 8855211853688846254096) (lf 115454224252964) (lf 113811198697611)) (node (lf 4094074909) (lf 9298239971626505338924) (lf 4094074909) (lf 4094074909)) (node (lf 135804653068487) (lf 115459526115354) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243499579) (lf 1098955282677186572) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 963870386419851410) (lf 7822257240352062128152) (lf 1126008766681628722) (lf 963870386419851410)) (node (lf 11953868503918762827780) (lf 9371846809433940754486) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14832804045) (lf 1098986072023400516) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 78067741704206) (lf 3293443) (lf 3293443))) (node (node (lf 10773132750418941878276) (lf 9297996768450533867548) (lf 9002920943954426413126) (lf 10773132750418941878276)) (node (lf 8634058124478226456770) (lf 9150666037728258162766) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 909383) (lf 141303619682414) (lf 909383) (lf 909383)) (node (lf 3260715) (lf 882787994900316182) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 872488965) (lf 3178821) (lf 891795194289471510) (lf 872488965)) (node (lf 163831125229612) (lf 6862945487022662680606) (lf 9224471024023693590598) (lf 163831125229612)) (node (lf 112713566560397) (lf 9298276037806919712880) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 9076428662987640897544) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42333143932939) (lf 3342715) (lf 137447141163034) (lf 42333143932939)) (node (lf 11437512784544570728498) (lf 8855364989270316662824) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 133605361377491) (lf 1157507577135939598) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664330421) (lf 945830695518486536) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697043081) (lf 9371927853336512643088) (lf 1098987168514752548) (lf 114908697043081)) (node (lf 4228309023) (lf 8855355985369596788782) (lf 4228309023) (lf 4228309023)) (node (lf 14564384921) (lf 111061479538724) (lf 14564384921) (lf 14564384921)) (node (lf 68727329366077) (lf 1125976880844259340) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10404368998033204142090) (lf 7379409283991684235292) (lf 1099008059235991602) (lf 10404368998033204142090)) (node (lf 43435608825863) (lf 9371864826031473524794) (lf 43435608825863) (lf 43435608825863)) (node (lf 14967038159) (lf 1157562556476244038) (lf 14967038159) (lf 14967038159)) (node (lf 3244303) (lf 945833992576712718) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 7453376400973216923670) (lf 4764803079)) (node (lf 1062952877965025420) (lf 9371765731446508404766) (lf 9224471026222716846154) (lf 1062952877965025420)) (node (lf 61028197556295) (lf 88519813054472) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167116) (lf 891787497707880456) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552835717) (lf 981891931754414110) (lf 1126008766681628698) (lf 112711552835717)) (node (lf 12416639157) (lf 7527082324569524437036) (lf 12416639157) (lf 12416639157)) (node (lf 7852433477) (lf 141296774529038) (lf 7852433477) (lf 7852433477)) (node (lf 140204444672243) (lf 639588115316588556) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1243039680132513796) (lf 6862900447727854010392) (lf 7382827044) (lf 1243039680132513796)) (node (lf 516145) (lf 9298239972726016966702) (lf 516145) (lf 516145)) (node (lf 67626072629275) (lf 108862456250418) (lf 67626072629275) (lf 67626072629275)) (node (lf 2089087) (lf 9224263826554996965388) (lf 2089087) (lf 2089087))) (node (node (lf 17044242358287) (lf 6862963500321660567580) (lf 9224263857341322543172) (lf 17044242358287)) (node (lf 99135754527527676485877768) (lf 9298276008120105762874) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1827033) (lf 115459526295634) (lf 1827033) (lf 1827033)) (node (lf 3424537) (lf 891790798927478798) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79791760533807327459983364) (lf 3440993) (lf 82470754910230) (lf 79791760533807327459983364)) (node (lf 11879702701) (lf 8855355976573503766558) (lf 1108015258624950376) (lf 11879702701)) (node (lf 936862535504150670) (lf 1157559253780561928) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856946281) (lf 1098953083654012936) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43433863667727) (lf 7822122127965194256400) (lf 137447141605402) (lf 43433863667727)) (node (lf 8254873627) (lf 8043699245025388494892) (lf 8254873627) (lf 8254873627)) (node (lf 65426781003847) (lf 141297311399958) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950812216) (lf 675616917301673996) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118207768879251) (lf 7600842268271616311320) (lf 1062957271447273522) (lf 118207768879251)) (node (lf 1450145) (lf 8855392017465150701620) (lf 1450145) (lf 1450145)) (node (lf 8389369947) (lf 891820487016497220) (lf 8389369947) (lf 8389369947)) (node (lf 1056889) (lf 9224434963340837355532) (lf 1056889) (lf 1056889))) (node (node (lf 999903581619609742) (lf 8043591149838238384156) (lf 1126007667170279492) (lf 999903581619609742)) (node (lf 12175256455500821782538) (lf 9298113888429124780108) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1876163) (lf 141303619682408) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 1107963581578412046) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1138699) (lf 3178869) (lf 111055640756250) (lf 1138699)) (node (lf 33538661834789) (lf 7822194198753371848744) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448465) (lf 909815644810723340) (lf 14027448465) (lf 14027448465)) (node (lf 1126035163149394130) (lf 882780301137838088) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 927837190414786698) (lf 7379508356586416799760) (lf 134148203626532) (lf 927837190414786698)) (node (lf 8389107741) (lf 9372080991117006307372) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061571222) (lf 129753177489434) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204713140459) (lf 882782497342259212) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 48929945346057) (lf 7822320290746845429784) (lf 111058056986674) (lf 48929945346057)) (node (lf 117111747322053) (lf 9371873831031705026614) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832738461) (lf 1126007669787672644) (lf 14832738461) (lf 14832738461)) (node (lf 3416479) (lf 78072707760142) (lf 3416479) (lf 3416479))) (node (node (lf 1315079681447600132) (lf 8043699236229295472668) (lf 8707809067571555745862) (lf 1315079681447600132)) (node (lf 8634058124478159274122) (lf 9372081009808703979598) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584161833) (lf 141304022384750) (lf 7584161833) (lf 7584161833)) (node (lf 3195187) (lf 1062931982679490582) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 82466727821334) (lf 90117)) (node (lf 1384489) (lf 9371873816738053865500) (lf 1062958370959196230) (lf 1384489)) (node (lf 42336231399437) (lf 9298140915524447191126) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642281) (lf 1157562559697469558) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1812062219) (lf 3408249) (lf 134148203511834) (lf 1812062219)) (node (lf 7852171301) (lf 9371765736944066543656) (lf 7852171301) (lf 7852171301)) (node (lf 14027399313) (lf 141296640262156) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 8707754990291166740488) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 26939175854093) (lf 7822320286348798918672) (lf 945863679390810148) (lf 26939175854093)) (node (lf 12685058221) (lf 9297969756748374245422) (lf 12685058221) (lf 12685058221)) (node (lf 8120901719) (lf 141303619682330) (lf 8120901719) (lf 8120901719)) (node (lf 140204578791611) (lf 1098955282677268492) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 7969822190145161576584) (lf 8043735262827291246616) (lf 1062964968028782642) (lf 7969822190145161576584)) (node (lf 125907571875973) (lf 9150666024534118629430) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523604059) (lf 108862456528966) (lf 8523604059) (lf 8523604059)) (node (lf 3358983) (lf 891790796242845710) (lf 3358983) (lf 3358983)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 82470754467862) (lf 2483134469)) (node (lf 3288703013) (lf 9371720695450234617886) (lf 9076743951245441122378) (lf 3288703013)) (node (lf 130306155323533) (lf 10805583898) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873069) (lf 675614713312362504) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 42334217805837) (lf 3539325) (lf 1062957271447273498) (lf 42334217805837)) (node (lf 16577454263) (lf 9150666016837537234984) (lf 16577454263) (lf 16577454263)) (node (lf 8043744303020015894674) (lf 882794047180668942) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9150688575524852891828) (lf 1098953083654569992) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7674638256168252833928) (lf 9372080975723843518480) (lf 111058056986660) (lf 7674638256168252833928)) (node (lf 12819325111) (lf 9371873826633658515502) (lf 12819325111) (lf 12819325111)) (node (lf 14564270233) (lf 141303082745892) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792886373586534460) (lf 8707745985290935238668) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4093878299) (lf 8043492070646436053020) (lf 137447141654578) (lf 4093878299)) (node (lf 12027664488512367419398) (lf 8043735281518988918842) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 17114587295) (lf 1062960573539254346) (lf 17114587295) (lf 17114587295)) (node (lf 3457297) (lf 1107963581577969678) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3359055) (lf 9002902903167637831702) (lf 1122313)) (node (lf 11879702671) (lf 7896044219945569435678) (lf 1108000964973756498) (lf 11879702671)) (node (lf 61029271330831) (lf 891801246032773128) (lf 61029271330831) (lf 61029271330831)) (node (lf 9298240007367613317292) (lf 74774172876808) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7527046286980976582794) (lf 5756068777307456864272) (lf 1107996566926999578) (lf 7527046286980976582794)) (node (lf 16711622837) (lf 9371756731943835041836) (lf 16711622837) (lf 16711622837)) (node (lf 134704470319301) (lf 1157562552718147598) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310421719) (lf 639588119879991308) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 30238247673863) (lf 8855148807692109463576) (lf 1108015258624950308) (lf 30238247673863)) (node (lf 1564857) (lf 7822239241346715402292) (lf 1564857) (lf 1564857)) (node (lf 138003676356819) (lf 17247830066) (lf 138003676356819) (lf 138003676356819)) (node (lf 115457138711704186634616894) (lf 9224281840953506480140) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52231030431771) (lf 9297933718055750565916) (lf 9002920942854914785348) (lf 52231030431771)) (node (lf 114912455614601) (lf 9150512912042392404040) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810641) (lf 141301337931858) (lf 1810641) (lf 1810641)) (node (lf 3277083) (lf 909805197034340366) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110511187370117) (lf 3178861) (lf 9003074039953478221846) (lf 110511187370117)) (node (lf 11879686289) (lf 8043735266125826129950) (lf 1108019656671527016) (lf 11879686289)) (node (lf 7583965263) (lf 1157503178955145228) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279994892218925104) (lf 909801896485994504) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 96216999387275) (lf 7379409277394614468624) (lf 135247849963546) (lf 96216999387275)) (node (lf 16778756283) (lf 9371873825534146887724) (lf 16778756283) (lf 16778756283)) (node (lf 135804250415315) (lf 10804936730) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812229816) (lf 76969169600524) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 118208171532435) (lf 8043591147639215128600) (lf 909835981346619442) (lf 118208171532435)) (node (lf 1630403) (lf 9298239976024551850036) (lf 1630403) (lf 1630403)) (node (lf 8389369933) (lf 107762944901188) (lf 8389369933) (lf 8389369933)) (node (lf 2105585) (lf 675618011176157198) (lf 2105585) (lf 2105585))) (node (node (lf 270361) (lf 9371765730346996776988) (lf 1126007667170328644) (lf 270361)) (node (lf 129206509478091) (lf 9298239989218691383372) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676933) (lf 141303082762348) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 1107963581578461198) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 945838390623109142) (lf 1204357)) (node (lf 89464347826477860678565896) (lf 8855419025868775440412) (lf 1126008766681907270) (lf 89464347826477860678565896)) (node (lf 100344827939109294114947084) (lf 9372081014206750490710) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 630578717038575624) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033385995) (lf 3506553) (lf 108856349179930) (lf 5033385995)) (node (lf 16376070325) (lf 9150422822457658785832) (lf 16376070325) (lf 16376070325)) (node (lf 185823237144659) (lf 1098966829160628236) (lf 185823237144659) (lf 185823237144659)) (node (lf 134706483601589) (lf 7748542312855034740744) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 82208726765350394861289480) (lf 9298059812248247402512) (lf 1107993268392067108) (lf 82208726765350394861289480)) (node (lf 16980091037) (lf 8855274920576303972398) (lf 16980091037) (lf 16980091037)) (node (lf 5973385241) (lf 141304022384666) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034555501002938) (lf 909804095509250060) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 50029859676187) (lf 9372026936926361485336) (lf 1126015363751493682) (lf 50029859676187)) (node (lf 125908377182341) (lf 9372080996614564446262) (lf 125908377182341) (lf 125908377182341)) (node (lf 6375989279) (lf 108862456578118) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 78072707842062) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3457353) (lf 7305793441184017317910) (lf 4630814725)) (node (lf 26941055082509) (lf 6862999530218191224862) (lf 1107996566927245386) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 141303753916449) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091597) (lf 8707538817509052563464) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95117487743115) (lf 3473791) (lf 909835981346619418) (lf 95117487743115)) (node (lf 3825655833) (lf 9372062974519473537064) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 945844441963970574) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 9003074032256896827400) (lf 8523817079) (lf 8523817079))) (node (node (lf 3557007385) (lf 6862891440528599253016) (lf 115455700910116) (lf 3557007385)) (node (lf 12819292335) (lf 9371900848231422787630) (lf 12819292335) (lf 12819292335)) (node (lf 67626206978075) (lf 141303619682340) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067049149) (lf 9224254819355742208012) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730829) (lf 9371657643955939688476) (lf 7453376426261984362564) (lf 121508719730829)) (node (lf 117661570228418) (lf 8855419042361449857082) (lf 117661570228418) (lf 117661570228418)) (node (lf 761945) (lf 1098989370558283850) (lf 761945) (lf 761945)) (node (lf 3277077) (lf 882783599270068238) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133852209159) (lf 3277139) (lf 8707773012386257649686) (lf 40133852209159)) (node (lf 7583703087) (lf 9297996769550045495326) (lf 9224435001823744327762) (lf 7583703087)) (node (lf 114912858267791) (lf 88519813693448) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574799) (lf 882780298319003656) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 17043571204107) (lf 9371630615761105649680) (lf 1098993765584617498) (lf 17043571204107)) (node (lf 1531963) (lf 8855274919476792344620) (lf 1531963) (lf 1531963)) (node (lf 990910679573217476) (lf 88520752775190) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1144050661371822262) (lf 9076437672385918910476) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 47832446984199) (lf 8855193843688383250456) (lf 137447141654564) (lf 47832446984199)) (node (lf 1548473) (lf 7896044232040197341236) (lf 1548473) (lf 1548473)) (node (lf 999920078253867210) (lf 17247879218) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1153061709118619870) (lf 1062926485121990668) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 86440483642843358226989070) (lf 7527055294175667142684) (lf 945863681269973060) (lf 86440483642843358226989070)) (node (lf 972891882211819716) (lf 9372062992111659581512) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2105561) (lf 1157560358258262098) (lf 2105561) (lf 2105561)) (node (lf 3391773) (lf 9076707889463073259534) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110512261177481) (lf 3285391) (lf 1125982378402889750) (lf 110512261177481)) (node (lf 16174686353) (lf 9150566932148176764958) (lf 1126029657402884204) (lf 16174686353)) (node (lf 5436448785) (lf 141296639623180) (lf 5436448785) (lf 5436448785)) (node (lf 1153054011597390000) (lf 74774173073416) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 113811198713999) (lf 6420241635954756255760) (lf 107756703334436) (lf 113811198713999)) (node (lf 4094124061) (lf 9298140892434703007788) (lf 4094124061) (lf 4094124061)) (node (lf 135804116164807) (lf 108862456250394) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979483) (lf 76972793479180) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 963857191877664914) (lf 9371765728147973521432) (lf 108859033698354) (lf 963857191877664914)) (node (lf 46734412161093) (lf 8855274924974350483510) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853197) (lf 107759522054177) (lf 14832853197) (lf 14832853197)) (node (lf 3252619) (lf 675618016410648590) (lf 3252619) (lf 3252619))) (node (node (lf 1319065) (lf 8043618171436002656284) (lf 909835983359918150) (lf 1319065)) (node (lf 129206375243915) (lf 9372081008709192351820) (lf 129206375243915) (lf 129206375243915)) (node (lf 974953) (lf 1126029660020228204) (lf 974953) (lf 974953)) (node (lf 3162411) (lf 9224480000436622770190) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597587) (lf 3506497) (lf 1098960780235407382) (lf 1597587)) (node (lf 3959808045) (lf 9372026939125384740892) (lf 1107994367904038982) (lf 3959808045)) (node (lf 114912724082829) (lf 9298276025712291807322) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930637) (lf 7453115184498247565320) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624270987) (lf 3244411) (lf 129749620244506) (lf 13624270987)) (node (lf 34638307680279) (lf 9371846801737359360040) (lf 34638307680279) (lf 34638307680279)) (node (lf 133605092925651) (lf 1125988426924900364) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641074869) (lf 9002920909869565952008) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 79724190736521) (lf 8855364976076177129488) (lf 108858631045156) (lf 79724190736521)) (node (lf 4228341791) (lf 8855337970971087274030) (lf 4228341791) (lf 4228341791)) (node (lf 14564384981) (lf 107762944606244) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 76973196328972) (lf 2072701) (lf 2072701))) (node (node (lf 50029859659787) (lf 6420178592157042720796) (lf 135247849914418) (lf 50029859659787)) (node (lf 8412670170696942895236) (lf 8043699252721969889338) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967070927) (lf 1107994370789785670) (lf 14967070927) (lf 14967070927)) (node (lf 3293453) (lf 882783596854001678) (lf 3293453) (lf 3293453)))) (node (node (node (lf 107761535877253) (lf 3195211) (lf 882787997719232534) (lf 107761535877253)) (node (lf 103365905588364) (lf 8043591150937750011934) (lf 1107996566927294538) (lf 103365905588364)) (node (lf 1695823) (lf 1157502079175065608) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 9224047651573859532808) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112709673787525) (lf 878304192388087836) (lf 108859033698330) (lf 112709673787525)) (node (lf 3825541145) (lf 7600842279266732589100) (lf 3825541145) (lf 3825541145)) (node (lf 7852466261) (lf 1062938032275816462) (lf 7852466261) (lf 7852466261)) (node (lf 66528440148023) (lf 9076897037348888281096) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5704687645) (lf 9371648634557661675544) (lf 1108000964973576228) (lf 5704687645)) (node (lf 17114325167) (lf 9298140893534214635566) (lf 17114325167) (lf 17114325167)) (node (lf 67626072694859) (lf 141304022384676) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345000124) (lf 8707754992490189996044) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282853224588) (lf 8043537106642709839900) (lf 891820485741428804) (lf 990895282853224588)) (node (lf 57729259986953) (lf 9150666026733141884986) (lf 57729259986953) (lf 57729259986953)) (node (lf 1056849) (lf 1157560357721391178) (lf 1056849) (lf 1056849)) (node (lf 3277079) (lf 9224254820455253835790) (lf 3277079) (lf 3277079)))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 945838392502534166) (lf 40134926016521)) (node (lf 3288670225) (lf 7600977379558972555294) (lf 9224480037820018114642) (lf 3288670225)) (node (lf 122609439662223) (lf 88519813742600) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735087) (lf 74773770305544) (lf 8523735087) (lf 8523735087))) (node (node (lf 43433863553039) (lf 6862891436130552741904) (lf 7382827034) (lf 43433863553039)) (node (lf 3959840795) (lf 9150485875051465343020) (lf 3959840795) (lf 3959840795)) (node (lf 1098999269854716100) (lf 141297311350806) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2039929) (lf 7231799293808627335180) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044239291965446) (lf 7822194189957278826520) (lf 909834881834975282) (lf 10256777044239291965446)) (node (lf 1515697) (lf 7822338320538517733428) (lf 1515697) (lf 1515697)) (node (lf 1126021967331868874) (lf 137449758998578) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105473) (lf 1125976880844701708) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614550765582) (lf 6862999529118679597084) (lf 107759522349124) (lf 86441664369572614550765582)) (node (lf 1663051) (lf 7896161338824648720460) (lf 1663051) (lf 1663051)) (node (lf 9445732885817342951584) (lf 10805428328) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359007) (lf 1062927584633618446) (lf 3359007) (lf 3359007)))) (node (node (node (lf 900812294115631236) (lf 3482023) (lf 3355738138) (lf 900812294115631236)) (node (lf 168229171806259) (lf 9372026940224896368670) (lf 1126035154961088622) (lf 168229171806259)) (node (lf 14027448525) (lf 882794047046451212) (lf 14027448525) (lf 14027448525)) (node (lf 16846348531) (lf 7305793433487435923464) (lf 16846348531) (lf 16846348531))) (node (node (lf 113811198828687) (lf 9371720687753653223440) (lf 6979731492) (lf 113811198828687)) (node (lf 8389107765) (lf 9372026947921477763116) (lf 8389107765) (lf 8389107765)) (node (lf 135804116066455) (lf 141301337702426) (lf 135804116066455) (lf 135804116066455)) (node (lf 1702428837122097210) (lf 1107962482066145292) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1253401) (lf 7896044216647034552344) (lf 945866977925742642) (lf 1253401)) (node (lf 1459208065542299652) (lf 7822338321638029361206) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 16980353237) (lf 1157559257807093828) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 78068681228302) (lf 3318163) (lf 3318163))) (node (node (lf 1315079681447624741) (lf 9371783744745506291740) (lf 9076707920249398837318) (lf 1315079681447624741)) (node (lf 8043708269824413548682) (lf 9298239990318203011150) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974919) (lf 135250735710318) (lf 974919) (lf 974919)) (node (lf 3309867) (lf 909809593067192342) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 73733) (lf 3227973) (lf 909809593067388950) (lf 73733)) (node (lf 163830319906826) (lf 8043537107742221467678) (lf 945866979402203210) (lf 163830319906826)) (node (lf 130306960629963) (lf 9372063014101892137072) (lf 130306960629963) (lf 130306960629963)) (node (lf 1639378441600868396) (lf 639585916293333000) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 24740957921293) (lf 3375485) (lf 891820483057057818) (lf 24740957921293)) (node (lf 93696104730989123407855638) (lf 9150512894450206359592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410953375891) (lf 88520215707662) (lf 120410953375891) (lf 120410953375891)) (node (lf 134705544077493) (lf 945830695921139720) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 6493974569610265067656) (lf 9150666003643397701648) (lf 1107994367903711268) (lf 6493974569610265067656)) (node (lf 8523341879) (lf 8043708253324154880046) (lf 8523341879) (lf 8523341879)) (node (lf 14564368585) (lf 141300800765988) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658419804) (lf 7305793435686459179020) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10404369013426366930954) (lf 7526983236581629083676) (lf 1108015258624950322) (lf 10404369013426366930954)) (node (lf 5839069255) (lf 8043708259921224646714) (lf 5839069255) (lf 5839069255)) (node (lf 17114587351) (lf 945866983227408458) (lf 17114587351) (lf 17114587351)) (node (lf 3293455) (lf 78072305303566) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1543626759) (lf 3342667) (lf 7748524306153106620438) (lf 1543626759)) (node (lf 129754989961356) (lf 7379535385880762466334) (lf 9224480033421971603530) (lf 129754989961356)) (node (lf 43435743043599) (lf 88519813136392) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007368016167084) (lf 909801896485797896) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112711552966797) (lf 1144021519950659638) (lf 945866977925742618) (lf 112711552966797)) (node (lf 12416639145) (lf 7822230229749414133804) (lf 12416639145) (lf 12416639145)) (node (lf 119311307530437) (lf 1098966829294845966) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775538359) (lf 639588116256112652) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1237015) (lf 7379409281792660979736) (lf 134148204068900) (lf 1237015)) (node (lf 499761) (lf 9372026949020989390894) (lf 499761) (lf 499761)) (node (lf 121510733439179) (lf 141300800766002) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243729007) (lf 909804097522712588) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 34636696870935) (lf 7527046286976412385308) (lf 7748542345840383574084) (lf 34636696870935)) (node (lf 99135754527527676485861384) (lf 9372062984415078187066) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1827025) (lf 141301337882706) (lf 1827025) (lf 1827025)) (node (lf 3473689) (lf 9002902898769591320590) (lf 3473689) (lf 3473689)))) (node (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 1098960780235964438) (lf 79791760605864921497911300)) (node (lf 11879702697) (lf 9298077834343338311710) (lf 1126029657402867816) (lf 11879702697)) (node (lf 999913480378728590) (lf 1157560353292206088) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 62129722695729) (lf 1107960283042971656) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 81604190059559036492267526) (lf 8043483056850111528976) (lf 129749754937370) (lf 81604190059559036492267526)) (node (lf 12752224443) (lf 8855355984270085161004) (lf 12752224443) (lf 12752224443)) (node (lf 47834326425623) (lf 1157560354231730198) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445145505848) (lf 9002686724887965515788) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 100615985504407) (lf 6862999526919656341528) (lf 107759522054194) (lf 100615985504407)) (node (lf 2105521) (lf 9150539922645040398388) (lf 2105521) (lf 2105521)) (node (lf 6241869853) (lf 909834887673495620) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 1098955282677874700) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627843072142) (lf 8855247889082935050268) (lf 1062957271581818948) (lf 8191210140627843072142)) (node (lf 1486230763086635018) (lf 8855419052257054507084) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1990891) (lf 135250735710312) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 1125977980356329486) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006739467) (lf 3277173) (lf 115454224138266) (lf 1006739467)) (node (lf 3557187621) (lf 9150359772062875484200) (lf 3557187621) (lf 3557187621)) (node (lf 14027432137) (lf 1157536164304470028) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 9076680864566774104072) (lf 2007157) (lf 2007157))) (node (node (lf 927837191354318991) (lf 7822230214356251344912) (lf 135247849472036) (lf 927837191354318991)) (node (lf 12685107381) (lf 7379508373079091216430) (lf 12685107381) (lf 12685107381)) (node (lf 9076770979996205891734) (lf 141303082745882) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204713140443) (lf 891789696731217932) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 84628054252200188107210760) (lf 7896107267041817853976) (lf 1098989367538040882) (lf 84628054252200188107210760)) (node (lf 125907840344261) (lf 9371900852629469298742) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353181) (lf 1157562556342026308) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 1098956382188814350) (lf 3449251) (lf 3449251))) (node (node (lf 12282355881) (lf 8855355975473992138780) (lf 945864780781600838) (lf 12282355881)) (node (lf 1679437) (lf 9371927890719907987540) (lf 1679437) (lf 1679437)) (node (lf 8121032777) (lf 1108019659557224564) (lf 8121032777) (lf 8121032777)) (node (lf 3227955) (lf 82470754271254) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90119) (lf 3506487) (lf 882787994900398102) (lf 90119)) (node (lf 57727112224777) (lf 8043735265026314502172) (lf 108859033976902) (lf 57727112224777)) (node (lf 59929625469003) (lf 9150666042126304673878) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129453998121) (lf 5239505895649074839560) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 122891) (lf 3424633) (lf 135247849357338) (lf 122891)) (node (lf 12617973941) (lf 7379535391378320605224) (lf 12617973941) (lf 12617973941)) (node (lf 1728595) (lf 1157554856002420748) (lf 1728595) (lf 1728595)) (node (lf 1675405039931916340) (lf 891787500392595464) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 44531361898509) (lf 7896107262643771342864) (lf 107759119400996) (lf 44531361898509)) (node (lf 16980091061) (lf 9371756733043346669614) (lf 16980091061) (lf 16980091061)) (node (lf 5973401625) (lf 135250735710234) (lf 5973401625) (lf 5973401625)) (node (lf 138004481663163) (lf 1107962482066227212) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 972878685320454280) (lf 8855392002071987912728) (lf 115456103563314) (lf 972878685320454280)) (node (lf 125908377247941) (lf 9372026953419035902006) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376087583) (lf 141300532576326) (lf 6376087583) (lf 6376087583)) (node (lf 3383707) (lf 909805195020763150) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 1098960780235522070) (lf 4630618117)) (node (lf 3020201997) (lf 6862972508620426952734) (lf 1062960569982451786) (lf 3020201997)) (node (lf 121509793800333) (lf 17247830049) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 675614714251886600) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 107759522054170) (lf 80999653353768227677749252)) (node (lf 16577388695) (lf 9298239969427482083368) (lf 16577388695) (lf 16577388695)) (node (lf 8929188018558074372242) (lf 1157532865903755278) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298262528114529304756) (lf 1107960283043528712) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14161207443) (lf 5829873772398985314328) (lf 1098989367538040868) (lf 14161207443)) (node (lf 12819325103) (lf 8855392014166615818286) (lf 12819325103) (lf 12819325103)) (node (lf 16711884953) (lf 10805428260) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245805) (lf 882782500161093644) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6241361947) (lf 8855148809891132719132) (lf 1108019656671526962) (lf 6241361947)) (node (lf 118211393167559) (lf 8043744288718243676218) (lf 118211393167559) (lf 118211393167559)) (node (lf 778333) (lf 1157554860163170378) (lf 778333) (lf 778333)) (node (lf 3490065) (lf 1125977980355887118) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13745036271623) (lf 3457359) (lf 9076689879462610255894) (lf 13745036271623)) (node (lf 12819226767) (lf 8043618172535514284062) (lf 1126015363751673938) (lf 12819226767)) (node (lf 100948774286038799349235726) (lf 909815644542287880) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523751535) (lf 1098953083653931016) (lf 8523751535) (lf 8523751535))) (node (node (lf 7527046286980775231620) (lf 6346364587667236257808) (lf 115455700910106) (lf 7527046286980775231620)) (node (lf 12416524441) (lf 9371765739143089799212) (lf 12416524441) (lf 12416524441)) (node (lf 134704738771141) (lf 88520752578582) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805995245751) (lf 8707502790911056789516) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30238650327047) (lf 9371657641756916432920) (lf 1126029657402867748) (lf 30238650327047)) (node (lf 1564849) (lf 9371765743541136310324) (lf 1564849) (lf 1564849)) (node (lf 138003676356811) (lf 129753177489458) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186097745982) (lf 945832894541742092) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 34636696838159) (lf 9371720694350722990108) (lf 9076707919149887209540) (lf 34636696838159)) (node (lf 119310502125705) (lf 9371873840927309676616) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105565) (lf 1098993768604794962) (lf 2105565) (lf 2105565)) (node (lf 3293467) (lf 8707773007988211138574) (lf 3293467) (lf 3293467)))) (node (node (node (lf 110512261111941) (lf 3244397) (lf 9076861016248450646038) (lf 110512261111941)) (node (lf 16174686381) (lf 9371900839435329765406) (lf 1126034055449444456) (lf 16174686381)) (node (lf 5436465169) (lf 725162012774154252) (lf 5436465169) (lf 5436465169)) (node (lf 140753663525072) (lf 945830694041829384) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 113809185431691) (lf 7526983229984559317008) (lf 137447141654554) (lf 113809185431691)) (node (lf 16778772667) (lf 9371900847131911159852) (lf 16778772667) (lf 16778772667)) (node (lf 135804250415303) (lf 17247387674) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315055288) (lf 882782497342177292) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 118209782145171) (lf 8855247886883911794712) (lf 945864778902454322) (lf 118209782145171)) (node (lf 1663171) (lf 9372026952319524274228) (lf 1663171) (lf 1663171)) (node (lf 6241755165) (lf 141300398358596) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 675618011847245838) (lf 3162371) (lf 3162371))) (node (node (lf 270353) (lf 7379535384781250838556) (lf 9076897070334237114436) (lf 270353)) (node (lf 113813212455051) (lf 9372026965513663807564) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443547845) (lf 1099008062255956076) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 1125977980356378638) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 82470351699990) (lf 1597573)) (node (lf 11879653513) (lf 9150566931048665137180) (lf 1062958371093446726) (lf 11879653513)) (node (lf 100344827939109294114897932) (lf 9150666044325327929434) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250187) (lf 630578717978099720) (lf 16846250187) (lf 16846250187))) (node (node (lf 614411) (lf 3539321) (lf 111055640870938) (lf 614411)) (node (lf 16376103093) (lf 9297996775047603634216) (lf 16376103093) (lf 16376103093)) (node (lf 185823505580115) (lf 1157559254048997388) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028053) (lf 909801898499457032) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907429036952849072140) (lf 9371846788543219826704) (lf 1126007667169984548) (lf 82209907429036952849072140)) (node (lf 9298010295745849426076) (lf 9297996778346138517550) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8120901705) (lf 3355738145) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034554964132026) (lf 945832893065084940) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 32437539397643) (lf 9298275989428408090648) (lf 129749620686898) (lf 32437539397643)) (node (lf 8412670172896167502018) (lf 7822320309438543102010) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523603999) (lf 141300532625478) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 1098956382188896270) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3490121) (lf 7453367393773962166294) (lf 9463472261)) (node (lf 59926403915789) (lf 7379508364282998194206) (lf 1126010965705162826) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 141304022384673) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091565) (lf 675614718278418440) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112709673787531) (lf 3506559) (lf 945864778902454298) (lf 112709673787531)) (node (lf 8120639543) (lf 9372080988917983051816) (lf 8120639543) (lf 8120639543)) (node (lf 64327135158341) (lf 1157540562485264398) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511255) (lf 9076861008551869251592) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5704491033) (lf 7379400274593406222360) (lf 1062964968028782628) (lf 5704491033)) (node (lf 12819292319) (lf 9298122879135705120814) (lf 12819292319) (lf 12819292319)) (node (lf 52232909905947) (lf 135250735710244) (lf 52232909905947) (lf 52232909905947)) (node (lf 139104664527037) (lf 7453376395475658784780) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103364831715468) (lf 6641584557038233780252) (lf 7748524331441874059332) (lf 103364831715468)) (node (lf 1646665) (lf 9150566947541339553850) (lf 1646665) (lf 1646665)) (node (lf 761937) (lf 1157559258209747018) (lf 761937) (lf 761937)) (node (lf 3293461) (lf 8707745986390446866446) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13745036271621) (lf 3293523) (lf 909809595483504662) (lf 13745036271621)) (node (lf 3288703017) (lf 9371783745845017919518) (lf 1098993765584846930) (lf 3288703017)) (node (lf 122609439695047) (lf 141296371826696) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826572574767) (lf 891787497707962376) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 17043571204103) (lf 5829873768000938803216) (lf 1108000964973576218) (lf 17043571204103)) (node (lf 4094124059) (lf 9297996777246626889772) (lf 4094124059) (lf 4094124059)) (node (lf 1098999269854716114) (lf 882794047717539862) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1117028513516011702) (lf 9224011624975863758860) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10256632915856673923078) (lf 6641602569237720039448) (lf 1108019656671526948) (lf 10256632915856673923078)) (node (lf 1548465) (lf 8043618184630142189620) (lf 1548465) (lf 1548465)) (node (lf 1126021967399051474) (lf 134151224066098) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445881521099733975230) (lf 76973196771340) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 86441664234464075638292494) (lf 7600842270470639566876) (lf 9076743947946906239044) (lf 86441664234464075638292494)) (node (lf 7969930299079227113608) (lf 9372081006510169096264) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1777825) (lf 1157562557281550418) (lf 1777825) (lf 1777825)) (node (lf 3440925) (lf 945833994053369870) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110512261243017) (lf 3375473) (lf 9076897045045469675542) (lf 110512261243017)) (node (lf 1378133375436881971) (lf 9298140884738121613342) (lf 9076897092324469669996) (lf 1378133375436881971)) (node (lf 7583965257) (lf 88520081571852) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 1098953083654127624) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938911371) (lf 6862963493724590800912) (lf 108856349179940) (lf 96217938911371)) (node (lf 8389107771) (lf 9371927868729675431980) (lf 8389107771) (lf 8389107771)) (node (lf 118211661586583) (lf 111061479538714) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827377979451) (lf 1062926485121351692) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 963870386017198226) (lf 7379535382582227583000) (lf 1098987168514752562) (lf 963870386017198226)) (node (lf 46734412128261) (lf 9297996782744185028662) (lf 46734412128261) (lf 46734412128261)) (node (lf 16980353243) (lf 107762944950340) (lf 16980353243) (lf 16980353243)) (node (lf 3260675) (lf 675618016813301774) (lf 3260675) (lf 3260675))) (node (node (lf 1319057) (lf 8855274910680699322396) (lf 8707773038774536716358) (lf 1319057)) (node (lf 129207314800843) (lf 9298140911126400680014) (lf 129207314800843) (lf 129207314800843)) (node (lf 860231) (lf 1157562559026380908) (lf 860231) (lf 860231)) (node (lf 3195179) (lf 82465788215318) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 106662426919044) (lf 3522881) (lf 1107967979624366102) (lf 106662426919044)) (node (lf 3959791627) (lf 9372080982320913285148) (lf 1126008766681956422) (lf 3959791627)) (node (lf 121509793849541) (lf 9372063002007264231514) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930605) (lf 7748263089678137262088) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 111060205011083) (lf 3277179) (lf 7382384666) (lf 111060205011083)) (node (lf 65424633258007) (lf 9298077839840896450600) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211795902611) (lf 1157562552583929868) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664461525) (lf 9076707886164538376200) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 97316511015053) (lf 9150566924451595370512) (lf 1062958370958917668) (lf 97316511015053)) (node (lf 8523341883) (lf 9371846805035894243374) (lf 8523341883) (lf 8523341883)) (node (lf 14564384969) (lf 141300398063652) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084845) (lf 1098955282677383180) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 50031738740763) (lf 6641539521041959993372) (lf 137447141605426) (lf 50031738740763)) (node (lf 8412670172895966150788) (lf 8855355991966666555450) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587355) (lf 1126008769299300422) (lf 17114587355) (lf 17114587355)) (node (lf 3326221) (lf 891790796242960398) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006706695) (lf 3244363) (lf 9076680872263355498518) (lf 1006706695)) (node (lf 129754989985965) (lf 6863008537417445982238) (lf 1126010965705211978) (lf 129754989985965)) (node (lf 61028331806795) (lf 725157614459142152) (lf 61028331806795) (lf 61028331806795)) (node (lf 130307497500845) (lf 74769206820872) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112710479126669) (lf 981891931620196380) (lf 1098987168514752538) (lf 112710479126669)) (node (lf 8120639529) (lf 8855220876281263800364) (lf 8120639529) (lf 8120639529)) (node (lf 64327672045637) (lf 1157554856136638478) (lf 64327672045637) (lf 64327672045637)) (node (lf 8523800663) (lf 9224479997138087886856) (lf 8523800663) (lf 8523800663))) (node (node (lf 1243022086335823876) (lf 6420178589958019465240) (lf 1126015363751493668) (lf 1243022086335823876)) (node (lf 17114325151) (lf 9371927869829187059758) (lf 17114325151) (lf 17114325151)) (node (lf 50033349713947) (lf 107762944606258) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513899808129212) (lf 891789699415851020) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282853224588) (lf 8855193845887406506012) (lf 9002902928456405270596) (lf 990895282853224588)) (node (lf 57729259970569) (lf 9298239979323086733370) (lf 57729259970569) (lf 57729259970569)) (node (lf 106390194915959185433296928) (lf 1126010968322555978) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293463) (lf 891790798524825614) (lf 3293463) (lf 3293463)))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 9224317875248083648534) (lf 40134926082057)) (node (lf 7583703081) (lf 7822338308443889827870) (lf 129749754937448) (lf 7583703081)) (node (lf 999913480378728646) (lf 141296371875848) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 7449731119) (lf 1062924286098178056) (lf 7449731119) (lf 7449731119))) (node (node (lf 43432789794823) (lf 7379400270195359711248) (lf 134148204068890) (lf 43432789794823)) (node (lf 8254873651) (lf 9371846803936382615596) (lf 8254873651) (lf 8254873651)) (node (lf 1761367) (lf 1062938032812687382) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 675616916899020812) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 87421443301523) (lf 9371720692151699734552) (lf 945863679390810162) (lf 87421443301523)) (node (lf 1515681) (lf 8855355988668131672116) (lf 1515681) (lf 1515681)) (node (lf 6241869909) (lf 141304022384690) (lf 6241869909) (lf 6241869909)) (node (lf 1056895) (lf 1062926485256241164) (lf 1056895) (lf 1056895))) (node (node (lf 999887088878010510) (lf 7379508363183486566428) (lf 1098986069003403332) (lf 999887088878010510)) (node (lf 50033081294923) (lf 8043735291414593568844) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925349) (lf 17247879272) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 78072708399118) (lf 3408159) (lf 3408159)))) (node (node (node (lf 900812294652502148) (lf 3506545) (lf 107756703219738) (lf 900812294652502148)) (node (lf 1482805) (lf 9372080983420424912926) (lf 9224480056511715786868) (lf 1482805)) (node (lf 14027448521) (lf 1157532865769537548) (lf 14027448521) (lf 14027448521)) (node (lf 16577880275) (lf 7453367386077380771848) (lf 16577880275) (lf 16577880275))) (node (node (lf 783713206245908618) (lf 7527055287578597376016) (lf 129749620244516) (lf 783713206245908618)) (node (lf 4094009373) (lf 9298276000423524368428) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061571270) (lf 10805379098) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1702429936633724986) (lf 1125976880844062732) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1677910025) (lf 8043618169236979400728) (lf 111057654333490) (lf 1677910025)) (node (lf 1459212463588810756) (lf 7896125297933001785398) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14832803997) (lf 1107993271278157892) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 78072305106958) (lf 3326211) (lf 3326211))) (node (node (lf 1315075283132653572) (lf 8043681221830785957916) (lf 9224281872839343685702) (lf 1315075283132653572)) (node (lf 8634004080183119200394) (lf 9372026966613175435342) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121098345) (lf 141303753916526) (lf 8121098345) (lf 8121098345)) (node (lf 3326251) (lf 945838390623027222) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 2483101701) (lf 3260741) (lf 945838390623223830) (lf 2483101701)) (node (lf 163831125213194) (lf 6862963501421172195358) (lf 8707809069770579001418) (lf 163831125213194)) (node (lf 121509793849485) (lf 9372081028500401651824) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639371844329504812) (lf 639585917232857096) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 42333143965709) (lf 3391869) (lf 909834881834975258) (lf 42333143965709)) (node (lf 11437512784544570728470) (lf 8855392010868080934952) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 133605092909203) (lf 141296773840910) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040563618513108) (lf 9002956938666584981512) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7674566190327676371080) (lf 9372026932528314974224) (lf 1126008766681628708) (lf 7674566190327676371080)) (node (lf 4228243487) (lf 8855364992568851546158) (lf 4228243487) (lf 4228243487)) (node (lf 16711885013) (lf 10805379108) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658419772) (lf 7453367388276404027404) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10404369013426501148682) (lf 7600770212876601507868) (lf 1126029657402867762) (lf 10404369013426501148682)) (node (lf 4899528711) (lf 8855364999165921312826) (lf 4899528711) (lf 4899528711)) (node (lf 14967038111) (lf 1157540566511796298) (lf 14967038111) (lf 14967038111)) (node (lf 3375377) (lf 1062927584633176078) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764852231) (lf 3391821) (lf 891795196571336726) (lf 4764852231)) (node (lf 1062952877965025420) (lf 7527109338470707314718) (lf 1062964968028962898) (lf 1062952877965025420)) (node (lf 61028197556239) (lf 88519813251080) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855504637150434525356) (lf 945830694041632776) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6346382602072256233604) (lf 981891933633462330) (lf 111057654333466) (lf 6346382602072256233604)) (node (lf 12416639129) (lf 7896017206044386557996) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771155) (lf 1157559254183215118) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672215) (lf 7231763265011608305676) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 17044108140551) (lf 7600770210677578252312) (lf 135247849914404) (lf 17044108140551)) (node (lf 466993) (lf 9298276001523035996206) (lf 466993) (lf 466993)) (node (lf 138003542139091) (lf 115459526115378) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243663455) (lf 8707773006888699510796) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 52228882915351) (lf 7822194192156302082076) (lf 909834883848290372) (lf 52228882915351)) (node (lf 114912455614661) (lf 9372080998813587701818) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105567) (lf 1062964971585765458) (lf 2105567) (lf 2105567)) (node (lf 3490073) (lf 9076689875064563744782) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760605869319544422404) (lf 3490145) (lf 1107967979624923158) (lf 79791760605869319544422404)) (node (lf 11879702673) (lf 8043708244528061857822) (lf 134148204118120) (lf 11879702673)) (node (lf 999913480378695822) (lf 1125988426656464904) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 62129722499121) (lf 1125974681820889096) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 81605370651179753903570950) (lf 9371648630159615164432) (lf 1099008059235991578) (lf 81605370651179753903570950)) (node (lf 137451705696443) (lf 9150503889449974857772) (lf 137451705696443) (lf 137451705696443)) (node (lf 65426781003799) (lf 1125988427595989014) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955257345633878072) (lf 9076473701182937939980) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118208171548823) (lf 7379508360984463310872) (lf 1098986069003108402) (lf 118208171548823)) (node (lf 2105505) (lf 9150566944242804670516) (lf 2105505) (lf 2105505)) (node (lf 6241820749) (lf 1157536168062566468) (lf 6241820749) (lf 6241820749)) (node (lf 2105599) (lf 1107962482066833420) (lf 2105599) (lf 2105599))) (node (node (lf 1318945) (lf 6863008536317934354460) (lf 9224434994127162933316) (lf 1318945)) (node (lf 1486237360156401674) (lf 9298140910026889052236) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1925315) (lf 141303753916520) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 1062927584767868942) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1812045835) (lf 3309941) (lf 6979616794) (lf 1812045835)) (node (lf 64324987412517) (lf 7379508369780556333096) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 945844441829752844) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867093) (lf 9224254817156718952456) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927837191354310794) (lf 9371765723749927010320) (lf 137447141163044) (lf 927837191354310794)) (node (lf 12685107373) (lf 7822230230848925761582) (lf 12685107373) (lf 12685107373)) (node (lf 9076798002144061472918) (lf 10805428250) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067229403) (lf 909804095509135372) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 828750302635278472) (lf 8043681219631762702360) (lf 1107996566926999602) (lf 828750302635278472)) (node (lf 112713432342661) (lf 9371909859828724056118) (lf 112713432342661) (lf 112713432342661)) (node (lf 9298154428528259072156) (lf 909835987185123398) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3482023) (lf 1125977980355690510) (lf 3482023) (lf 3482023))) (node (node (lf 1425576) (lf 9298077833243826683932) (lf 9002956972751445442630) (lf 1425576)) (node (lf 44535388921925) (lf 9298239993616737894484) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121032745) (lf 1157560360539963508) (lf 8121032745) (lf 8121032745)) (node (lf 3277107) (lf 1098960780235325462) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 141837671120900) (lf 3522871) (lf 891795194289356822) (lf 141837671120900)) (node (lf 57727649128457) (lf 9371900838335818137628) (lf 1098987168515031110) (lf 57727649128457)) (node (lf 59928551710733) (lf 9298239994716249522262) (lf 59928551710733) (lf 59928551710733)) (node (lf 66527500509225) (lf 5534653800828964536328) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5033287691) (lf 3449251) (lf 137447141048346) (lf 5033287691)) (node (lf 134153036562613) (lf 8043618178033072422952) (lf 134153036562613) (lf 134153036562613)) (node (lf 50033618231379) (lf 88520082178060) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407238955171892) (lf 9002902895471056437256) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 26939175854089) (lf 8043681215233716191248) (lf 107759522054180) (lf 26939175854089)) (node (lf 12684992669) (lf 7600896323561772761134) (lf 12684992669) (lf 12684992669)) (node (lf 5973385289) (lf 141303753916442) (lf 5973385289) (lf 5973385289)) (node (lf 9372081034555501134042) (lf 882782497342373900) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 17044376608779) (lf 9371927857734559154200) (lf 1098993765584617522) (lf 17044376608779)) (node (lf 117111747289221) (lf 9298276005921082507318) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523604055) (lf 1062958374515998790) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 78072305188878) (lf 3178761) (lf 3178761)))) (node (node (node (lf 303109) (lf 3260743) (lf 1107967979624480790) (lf 303109)) (node (lf 7315234853) (lf 7600842271570151194654) (lf 111058057232458) (lf 7315234853)) (node (lf 130305886822541) (lf 141303082745889) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 7231799291609604079624) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 1107993268392067098) (lf 81000834017446539126980612)) (node (lf 1107989974287310998) (lf 9372026945722454507560) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8929206032956583854226) (lf 891801246435426318) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040562678857908) (lf 1125974681821446152) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14094090387) (lf 6346382606463792283672) (lf 1107996566926999588) (lf 14094090387)) (node (lf 12819325087) (lf 9150539919346505515054) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 17247879204) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 9002893890470824935436) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51129237069837) (lf 9150296715071022415900) (lf 1126034055449444402) (lf 51129237069837)) (node (lf 113263121064130) (lf 9298122885732774887482) (lf 113263121064130) (lf 113263121064130)) (node (lf 778329) (lf 111061479833674) (lf 778329) (lf 778329)) (node (lf 3522833) (lf 7453367389375915655182) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541129293831) (lf 3162451) (lf 7748542320551616135190) (lf 22541129293831)) (node (lf 104465417232526) (lf 8855274911780210950174) (lf 1062964968163213394) (lf 104465417232526)) (node (lf 114912858300615) (lf 1157536164036034568) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 1125974681820807176) (lf 7584211023) (lf 7584211023))) (node (node (lf 7527046286980976582788) (lf 7379382255796850196496) (lf 1062964968028782618) (lf 7527046286980976582788)) (node (lf 16711622825) (lf 7527109346167288709164) (lf 16711622825) (lf 16711622825)) (node (lf 134705007206597) (lf 141297310711830) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310192311) (lf 639588120282644492) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47830836371463) (lf 6641584554839210524696) (lf 134148204118052) (lf 47830836371463)) (node (lf 1564833) (lf 7379535397975390371892) (lf 1564833) (lf 1564833)) (node (lf 138003407855819) (lf 141303082745906) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711701987074490430) (lf 945832894944395276) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 52228882882575) (lf 6862972507520915324956) (lf 9224281871739832057924) (lf 52228882882575)) (node (lf 114912455598217) (lf 9298239987019668127816) (lf 114912455598217) (lf 114912455598217)) (node (lf 1810593) (lf 1157559258746617938) (lf 1810593) (lf 1810593)) (node (lf 3326235) (lf 909805197436993550) (lf 3326235) (lf 3326235)))) (node (node (node (lf 92919001391241) (lf 3309933) (lf 9224434968838395494422) (lf 92919001391241)) (node (lf 11879653521) (lf 8043744273325080887326) (lf 1126035154961088616) (lf 11879653521)) (node (lf 5436448841) (lf 1157507577001721868) (lf 5436448841) (lf 5436448841)) (node (lf 140753663525040) (lf 74773770420232) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 96217938927759) (lf 8043492064049366286352) (lf 1126034055449444378) (lf 96217938927759)) (node (lf 4094124085) (lf 9371909854331165917228) (lf 4094124085) (lf 4094124085)) (node (lf 122609976631495) (lf 107762944606234) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410180837560) (lf 891789696731136012) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 118209782210711) (lf 9297969744653746339864) (lf 108858631045170) (lf 118209782210711)) (node (lf 1728707) (lf 9372080995515052818484) (lf 1728707) (lf 1728707)) (node (lf 8389369885) (lf 1062957275004371012) (lf 8389369885) (lf 8389369885)) (node (lf 3195139) (lf 675618012786769934) (lf 3195139) (lf 3195139))) (node (node (lf 1319071) (lf 7527109337371195686940) (lf 9224480030123436720196) (lf 1319071)) (node (lf 129207314784459) (lf 9298276018015710412876) (lf 129207314784459) (lf 129207314784459)) (node (lf 134156258156740) (lf 1157559260491448428) (lf 134156258156740) (lf 134156258156740)) (node (lf 3424553) (lf 9076897040647423164430) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 1062931982679572502) (lf 1204363)) (node (lf 12416524425) (lf 9298140883638609985564) (lf 9224434995226674561094) (lf 12416524425)) (node (lf 114912724082885) (lf 9298239996915272777818) (lf 114912724082885) (lf 114912724082885)) (node (lf 137454793089226) (lf 7231754255613330292744) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 9597722763) (lf 3187075) (lf 115454224252954) (lf 9597722763)) (node (lf 134153036562613) (lf 9371783751342576058408) (lf 134153036562613) (lf 134153036562613)) (node (lf 185823505596499) (lf 1107974028415385612) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028021) (lf 8707773004689676255240) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82209907429036952849072136) (lf 7600977371862391160848) (lf 909835981346619428) (lf 82209907429036952849072136)) (node (lf 4228341815) (lf 9371783754641110941742) (lf 4228341815) (lf 4228341815)) (node (lf 5973286937) (lf 10804936740) (lf 5973286937) (lf 5973286937)) (node (lf 9298289549712696230074) (lf 76972793675788) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 50031738724379) (lf 9372080980121890029592) (lf 7382827058) (lf 50031738724379)) (node (lf 7822338331541218279556) (lf 8855337977568157040698) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 105785658223678075989245982) (lf 1098987171535028294) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178765) (lf 1107963581577854990) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3539273) (lf 7748515298953851863062) (lf 13221568645)) (node (lf 130304007577741) (lf 7600869293167915466782) (lf 1062960570116702282) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 137449759055994) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057627309) (lf 9002686722688942260232) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112710479093899) (lf 3539327) (lf 108858631045146) (lf 112710479093899)) (node (lf 3825639449) (lf 6862972516317008347180) (lf 3825639449) (lf 3825639449)) (node (lf 5704933445) (lf 88520216346638) (lf 5704933445) (lf 5704933445)) (node (lf 69827109511223) (lf 1098953083654619144) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3556974597) (lf 7526974227183351070744) (lf 115456103563300) (lf 3556974597)) (node (lf 17114325175) (lf 8855419035764380090414) (lf 17114325175) (lf 17114325175)) (node (lf 67626341195851) (lf 141303753916452) (lf 67626341195851) (lf 67626341195851)) (node (lf 9445872513900345131228) (lf 7748524300655548481548) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 120957017759884) (lf 6862945485923151052828) (lf 891820485338775620) (lf 120957017759884)) (node (lf 57729259987013) (lf 9298140900131284402234) (lf 57729259987013) (lf 57729259987013)) (node (lf 1056857) (lf 1107996566926999585) (lf 1056857) (lf 1056857)) (node (lf 3326229) (lf 882783599672721422) (lf 3326229) (lf 3326229)))) (node (node (node (lf 22541666230281) (lf 3342675) (lf 9076707893861119770646) (lf 22541666230281)) (node (lf 3288702993) (lf 8043681222930297585694) (lf 1108000964973805650) (lf 3288702993)) (node (lf 113813078204559) (lf 1062938031873163272) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856700463) (lf 909801896485879816) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 25840603766799) (lf 6420169578360718196752) (lf 1126015363751493658) (lf 25840603766799)) (node (lf 67624059232283) (lf 9371783753541599313964) (lf 67624059232283) (lf 67624059232283)) (node (lf 1098997070630109380) (lf 1157532866440626198) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1144050661371592886) (lf 675616911664529420) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10256777031044749778950) (lf 6862963498122637312024) (lf 1126035154961088548) (lf 10256777031044749778950)) (node (lf 1548449) (lf 9297996781644673400884) (lf 1548449) (lf 1548449)) (node (lf 1126021967399051466) (lf 141303619682354) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1153061709118423230) (lf 1098955282677825548) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 86441664369572614550798358) (lf 8043564128240474112028) (lf 9224317900536851087428) (lf 86441664369572614550798358)) (node (lf 972891882211819656) (lf 8855365009061525962828) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2105553) (lf 129753177489512) (lf 2105553) (lf 2105553)) (node (lf 3473693) (lf 945833994456023054) (lf 3473693) (lf 3473693)))) (node (node (node (lf 756688309946753156) (lf 3408241) (lf 9224470997635414523926) (lf 756688309946753156)) (node (lf 168228903354419) (lf 9371927861033094037534) (lf 1108019656671527022) (lf 168228903354419)) (node (lf 5436416017) (lf 141296639705100) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 1107960283043086344) (lf 16846332147) (lf 16846332147))) (node (node (lf 113810124955787) (lf 7600833256674315042832) (lf 111055640870948) (lf 113810124955787)) (node (lf 4094074925) (lf 9150666019036560490540) (lf 4094074925) (lf 4094074925)) (node (lf 135804116164759) (lf 141300800765978) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727731871803) (lf 76973196132364) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 963870386419859607) (lf 7527109335172172431384) (lf 1107994367903711282) (lf 963870386419859607)) (node (lf 1459212463857270853) (lf 9371783759039157452854) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853149) (lf 141300398407748) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 9076473702282449567758) (lf 3285391) (lf 3285391))) (node (node (lf 29140078370853) (lf 9150422815860589019164) (lf 909835983762571334) (lf 29140078370853)) (node (lf 120410416439435) (lf 9371927887421373104206) (lf 120410416439435) (lf 120410416439435)) (node (lf 974959) (lf 134151224066158) (lf 974959) (lf 974959)) (node (lf 3244331) (lf 82466727739414) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 882787994900512790) (lf 1089541)) (node (lf 1342104577880981514) (lf 6641584558137745408030) (lf 9076897071433748742214) (lf 1342104577880981514)) (node (lf 130305886871749) (lf 9372081016405773746266) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 630578722004631560) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1155085) (lf 3309947) (lf 135247849472026) (lf 1155085)) (node (lf 11437260579666835947542) (lf 9371864816135868874792) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 120410819158163) (lf 725162012908371982) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664461493) (lf 9224281838754483224584) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 97316510998665) (lf 9298140877041540218896) (lf 108859033698340) (lf 97316510998665)) (node (lf 4228309039) (lf 7600977388355065577518) (lf 4228309039) (lf 4228309039)) (node (lf 16711885015) (lf 108862456250404) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366109) (lf 1107962482066341900) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10404224882845128286218) (lf 6862900449926877265948) (lf 129749754937394) (lf 10404224882845128286218)) (node (lf 1630279) (lf 9298077849736501100602) (lf 1630279) (lf 1630279)) (node (lf 14967070879) (lf 1126008767151816774) (lf 14967070879) (lf 14967070879)) (node (lf 3211535) (lf 909805195020877838) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543577607) (lf 3260747) (lf 9224254824853300346902) (lf 1543577607)) (node (lf 129754184654988) (lf 8043600158137004769310) (lf 9076897073632771997770) (lf 129754184654988)) (node (lf 61028331806735) (lf 725162012505718792) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127393965) (lf 74770146344968) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552868493) (lf 878304192522305566) (lf 1107994367903711258) (lf 112711552868493)) (node (lf 8120639513) (lf 9371729710346070769708) (lf 8120639513) (lf 8120639513)) (node (lf 6241820741) (lf 88520216395790) (lf 6241820741) (lf 6241820741)) (node (lf 69826975031351) (lf 639588114645499916) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1243039680132481028) (lf 6641539518842936737816) (lf 129749620686884) (lf 1243039680132481028)) (node (lf 516153) (lf 9150666020136072118318) (lf 516153) (lf 516153)) (node (lf 67626072694811) (lf 141300398063666) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872510601273245884) (lf 9002902897670079692812) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1302559) (lf 6641602571436743295004) (lf 9076689904751377694788) (lf 1302559)) (node (lf 99135754527527676485877828) (lf 9372026955618059157562) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1827037) (lf 1157562556744679498) (lf 1827037) (lf 1827037)) (node (lf 3408153) (lf 8707754993589701623822) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79790579942186610048679940) (lf 3408225) (lf 1062931982680129558) (lf 79790579942186610048679940)) (node (lf 7583703057) (lf 8043699237328807100446) (lf 1099008059235991656) (lf 7583703057)) (node (lf 8191291231262545068174) (lf 1098966828892192776) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438094895) (lf 74774172958728) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43433863536647) (lf 7600761199080276983824) (lf 135247849914394) (lf 43433863536647)) (node (lf 67623924949019) (lf 7600977387255553949740) (lf 67623924949019) (lf 67623924949019)) (node (lf 48934106587159) (lf 88520753266710) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528305946681) (lf 8707538819708075819020) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 100615582834835) (lf 7379481339386699038744) (lf 107759119401010) (lf 100615582834835)) (node (lf 2105529) (lf 9371864822732938641460) (lf 2105529) (lf 2105529)) (node (lf 6241869901) (lf 891820489163980868) (lf 6241869901) (lf 6241869901)) (node (lf 1056893) (lf 9003074034455920082956) (lf 1056893) (lf 1056893))) (node (node (lf 999903581619609750) (lf 7822230220953321111580) (lf 1107993268392362052) (lf 999903581619609750)) (node (lf 1486237360290627659) (lf 9150539935839179931724) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1990885) (lf 134151224066152) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 1098956382189453326) (lf 3490079) (lf 3490079)))) (node (node (node (lf 900812294652559497) (lf 3539313) (lf 108856349065242) (lf 900812294652559497)) (node (lf 31339638579237) (lf 7379472340983537303592) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948559) (lf 891801246301208588) (lf 16174948559) (lf 16174948559)) (node (lf 16846315731) (lf 7748515291257270468616) (lf 16846315731) (lf 16846315731))) (node (node (lf 927828394321764490) (lf 9371729694952907980816) (lf 7382384676) (lf 927828394321764490)) (node (lf 8389107757) (lf 9372062976718496792620) (lf 8389107757) (lf 8389107757)) (node (lf 8191327264458147414166) (lf 17247830042) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204713140467) (lf 76969169682444) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 31337759301641) (lf 9371783742546483036184) (lf 1062960569982206002) (lf 31337759301641)) (node (lf 1459212463857246212) (lf 9371864823832450269238) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16980353229) (lf 1157560357318737988) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 1062927584632979470) (lf 3350935) (lf 3350935))) (node (node (lf 1315079681179164676) (lf 9371846795140289593372) (lf 945864780378947654) (lf 1315079681179164676)) (node (lf 8634058123378647646346) (lf 9372062995410194464846) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584161865) (lf 137449758998638) (lf 7584161865) (lf 7584161865)) (node (lf 3162419) (lf 82470351618070) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 4630585349) (lf 3293509) (lf 82470351814678) (lf 4630585349)) (node (lf 163831125229578) (lf 7527046288075924013086) (lf 945866979804856394) (lf 163831125229578)) (node (lf 130305886871693) (lf 9372081032898448162936) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639378441399271468) (lf 639585920856735752) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 42334217707533) (lf 3416479) (lf 945863679390810138) (lf 42334217707533)) (node (lf 16577405111) (lf 9298140890235679752232) (lf 16577405111) (lf 16577405111)) (node (lf 133605361344659) (lf 88520215789582) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040563618513076) (lf 1062924286098735112) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7674638256168252850316) (lf 9298275985030361579536) (lf 945866977925742628) (lf 7674638256168252850316)) (node (lf 8523341871) (lf 9150512897748741242926) (lf 8523341871) (lf 8523341871)) (node (lf 14564368537) (lf 17247830052) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658288700) (lf 7748515293456293724172) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 7822131141761518780444) (lf 134148204118066) (lf 1286173)) (node (lf 5839118407) (lf 9298086856935755857978) (lf 5839118407) (lf 5839118407)) (node (lf 17114587343) (lf 111061479784522) (lf 17114587343) (lf 17114587343)) (node (lf 3408145) (lf 78072707956750) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764917767) (lf 3457357) (lf 8707754997987748134934) (lf 4764917767)) (node (lf 1433647) (lf 7600896314765679738910) (lf 115456103743570) (lf 1433647)) (node (lf 52232104501263) (lf 882794046778015752) (lf 52232104501263) (lf 52232104501263)) (node (lf 9298240007368015970476) (lf 74773770223624) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7526974222789667537028) (lf 1144046259834699888) (lf 111058056986650) (lf 7526974222789667537028)) (node (lf 16711622839) (lf 8855247897879028072492) (lf 16711622839) (lf 16711622839)) (node (lf 121510330785989) (lf 1157560353694859278) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672183) (lf 7453124193896525578252) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 30238650343447) (lf 7822131139562495524888) (lf 137447141605412) (lf 30238650343447)) (node (lf 96718788214909369626001440) (lf 9372062977818008420398) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139083) (lf 141301337702450) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243663423) (lf 909804097925365772) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 34636696870927) (lf 8043555121041219354652) (lf 8707773037675025088580) (lf 34636696870927)) (node (lf 119310502125765) (lf 9371864833728054919240) (lf 119310502125765) (lf 119310502125765)) (node (lf 1826977) (lf 1157554860700041298) (lf 1826977) (lf 1826977)) (node (lf 3522841) (lf 9224263827654508593166) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110510650499205) (lf 3514795) (lf 1125982378402840598) (lf 110510650499205)) (node (lf 16174686383) (lf 8855364983772758523934) (lf 135247849963624) (lf 16174686383)) (node (lf 999912930287337614) (lf 1157562552315494408) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279995991998988336) (lf 882780298319118344) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 81605370723237347941498886) (lf 6346391609265000529936) (lf 1126029657402867738) (lf 81605370723237347941498886)) (node (lf 137451705696443) (lf 9371864818334892130348) (lf 137451705696443) (lf 137451705696443)) (node (lf 65426780905495) (lf 10804822042) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554777) (lf 9224047653772882788364) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 118209782161559) (lf 7527082313574408159256) (lf 1107993268392067122) (lf 118209782161559)) (node (lf 9445588753034933305504) (lf 9298140896832749518900) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369941) (lf 945863684692525124) (lf 8389369941) (lf 8389369941)) (node (lf 2105597) (lf 1125976880844750860) (lf 2105597) (lf 2105597))) (node (node (lf 270367) (lf 7379517370382741323804) (lf 1098986069003452484) (lf 270367)) (node (lf 1486237360290619402) (lf 9371927886321861476428) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 133056612303042) (lf 137449758998632) (lf 133056612303042) (lf 133056612303042)) (node (lf 3227941) (lf 9224434964440348983310) (lf 3227941) (lf 3227941)))) (node (node (node (lf 106507) (lf 3342709) (lf 129749620129818) (lf 106507)) (node (lf 7852171315) (lf 7822230227550390878248) (lf 7852171315) (lf 7852171315)) (node (lf 14027432081) (lf 1157540562351046668) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 7748524298456525225992) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187857) (lf 8043618164838932889616) (lf 891820483057057828) (lf 1187857)) (node (lf 12685107357) (lf 8855247898978539700270) (lf 12685107357) (lf 12685107357)) (node (lf 9076798001593970114710) (lf 17247879194) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067163867) (lf 76972793561100) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 972865490711134344) (lf 7822338305145354944536) (lf 1126010965704917042) (lf 972865490711134344)) (node (lf 125908377215173) (lf 9298140897932261146678) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376087639) (lf 945864784204152902) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 78068681310222) (lf 3514795) (lf 3514795))) (node (node (lf 1491112) (lf 9371864809538799108124) (lf 9076743949046417866822) (lf 1491112)) (node (lf 59928820162635) (lf 9372026969911710318676) (lf 59928820162635) (lf 59928820162635)) (node (lf 7047028777) (lf 1126034058066739316) (lf 7047028777) (lf 7047028777)) (node (lf 3309875) (lf 1107967979624284182) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p39460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e5421584310122025c05b80bb11fa278c0f282570ace0be45b7879f0ef21f2c0d48d2b0996140c2888b7d12d612549799396a7431d743b08b890b960d741ab82b727364e329cfcc4d0eba1d845c48b7b0a121d7c5c5867d0ea61b74442877b0f421d8c5c2939d0c262ddc30a8ac5067a0d6c1a89399047a2dbe04b80b711fa07945b7539d867a37429cdc2b5056e2a0c036896aa733095412b8a8300d623f29cbc5cb06ba0d5c0c25395867a1d743b18b850ebe2e2c1bc938396ee184c6e84d2b867a1d743b08b890ec62e143af8b8b0ea6173c2e585c506ba0d4426981b10cf6278c36e93930342221430a86130ef62b145bb87a1086202dc47e825716df11c4088433d8eba1d845c4875f1716172c2e29383067a178c2f08dd90cfa134c5bd433d9a561d743b08b890ec61d7c2e585c50c722dbc19e85090a1a2dec5b8837909954cde12b84710cc521be1798722867b2dbc3b1875f1a5618e431d875d0b8a0d741a89395067a4cdc4f1433da70618443ae876117121d8c5c2875f17161d4c2e5835d06ae159c17c87232726227419e82b5056e1de4541896b10de0614331806d08da2dc29cac75d0ec22e243af8b8b0b96171433d867d099a2dea9c9c2f90ace1b7439193919106227e44f889ca71f1d7c3ae876117122e2c1ab83510cf619fc1448b44a71b06144b5538b8b9e0d741ad80b702454e261b7802b270f208496d81f88fcb347c6b280270fca07c2972c7e3103f214c40f47e58fca4b941bb4b6f8ec61d7c695863b0eba1d845c48b8b11760d5c1a88349270e177c33b931b168a19fc9bd8b6ea70f19c42ef53858192091a9c1c75d0ec22e243b185f5170934ae3b0875f06ae0d442ea85db256a34aa9c0c06500292e066d08de10eba17142de85491b7614cc5c0537f8bde37525b7c2dd16dd4df60c78b798dde342a2c5cb790b1628e29bdce0105aa353a695c75d0ec22e243af8b8b06ae0d441478b450cfe34ac13d8d4ea6f332141128d22a6ef06cc4f153759a0632343ae85c506a20d740d981a113c54dce04383da9b33366421c8df8a6e30b54961536f891e212e003884b10d61db29b6d28310914dae2e785cb006200b41e85369800e01743b28787911e1e1a9b3c4ed07554a1e1419286a6cb17fc1ba53638eba167c2e94327864e07624e1d36305da0ba44e1536393720bdc4f853618eb2140c2bf85b4a6bf0cfc36d9339101d4d4e23d9352a6bb0d242de81d8a6b70bfc9acc1e903614d5e9a5854a926b034c0688934a6ab19bc2ef535386f20f329a0c36108ea164c4ac93410ba60f8428d839498eb31cc63a835ea6a319cc153534f86f215c4216466b8ec619aa4acc5690ad60e5249ec93d019e25629a6c80d067d4d0623a93410ba54d2e25184a5269319dc2a7534787c210ba9a2c36107254cce999833ea68719b436541d583ce07529a0c3bf08ad4cfe33986c8a67b0b54139533b8f02218299cc77b11094cde05d81b290bb1dfc42e85b4a66b0aa435b833f0e8e4cce40588a5914e22923d8c8910f614cc689a853522514cbe246932d833a4cae42487c191021f0268acd151a260d7a994c485024d4c9e3048640906720cc3d853258c1218f2636cc6f18da0d7a991c261060608ca990cd311a660d7a98fc6730bbd4c760588014a6370c0c143417d83d605f298cc37907a14c5e30485dea62b1dfc40953138b2e152a988c32305b54c3e1b18014a61b21ac3f8530ba24e17bc891530987b64a8e951821ca60f178c2ef418383d6060a419c89110654c1600b8014a60720d4424530190a6225a97fc8810f314bf61fd83dc8e8f1d543a352fb913e1f2a97cc33f10e221cc408476f800606743e1876f106e0f7a449c849109b220444943ab86c60eaa3b9c48d109a1a1c3b9887ca5ef1fac431c88f10c54bd695192a88f6721ac3d952f38b9e171400a802f005a10c2545c35b06a200c411e4a898b9e0d741ad80b7023d2a163b1876115162a143008a88a55b4ab41ef52f181124b8c94247698ed2001a977c08d25db0f7c975d2a3043d4ba695587c0a57b023c95e52e7836e06723bbc7770fe94b963bb8820a5c71fcc3b8c0070ee61dc2970c3df25464a123cbc8910f2d4b7e2768170a5bb19bc34e4835910220d240cc819111e1fda3f7c02b0ed71fbc0fa876b0fbd4b6e3bb87e4a58b1d8c3af92c4a5b30d94018841907294b5e3ed87eaa5ab4a6c42352d380fa068401080a8a523001c94881f88f53223c3d452d180fa06840cd52cf8cfe19f4966c27125974b0424652c990a62132963c86b10954b1620b8638a587123c13992c1909a214c3ff52bf9bfa12b46bb52bd8062005295dc1a1004204e295cc7f70fb7223c3ed52b78ec21d7c1ab8351256b0a1434f52b384fa09c23c7c88f0f1d4ac643587fca55f0f74956c007106a4aae4408768a55302341ee52a7805607d2952d29d06e54a8e3f992a190a620e294fc40107b94a76418929b911e206294cc7610eba13ac3645297811e044c07c4b2f8ec61d745978b350c960f7a94ac1f72527001c948c7db111e1d92947c027011608b4203928d834202a22eec02d0bba4a22945c2271a4d4a260478014a50f009c0fc52858112087a412c89110494a0e44087eea50333fc6d485351b8549fe2ee85db24fb13b4254527b8c2e1864607527988da09543028660a4ef173c2e583a50795) (ReplayFast.packedGroup 6 0x1d8c1a88349272f062416d8bb69007229c40153958eba1d8c3af8c1d0ec2306c9c7c35706a219ec33f828916c94e362e5835d06ae00b40c2538586ba0d5c2e58180a7071d8c3ae85cf0b8a0d741ad8351085a0fa404983e51822047c0d9935d17ea24745098a7301a2062c64e5377812600525dfcd851b4210e46ea486f8cfe21ba549c7630eba2a4c3008bbe95271d8c3ae8a9317914dd61ad835704214bce2da810d0efa216a95acd2b10a91e8e2da87b9110e21623bec77d0f4534ae45387d298531b742f586d8984f35bc2f48d6497d31d843af875d0cda1b24365869f09aa0a4413a848b258209ba56fc7610eba13cc36449118ec61d7c3ae891115be30725f2c53326e12f7e2ed869c977f181c55349ff955a18044ff4b999bd22e2e6bb84011b652a4e3018a92971313dc3644adf8c2e2be2562c2330c7d24463b1875d12212a5e15b939293ff015462649118c261864579488586ae0d44142464386ee0bde97281f685e71e043d3425184a20bcc45d425185e61d743b08be90ebe2fac3b18be50b8a0d741ad835706a22b7c30a8dd10c02180c5df8a970422010c0358065122222144ff81b30ec61d745f2891108e20bcc3af8beb15be185461382f704a21d4c04b80c1158a0444048879f0c861de444e871c970b0a441374b818ec21d7c2e585c50d3e1a8433884ca96f7173c1ae835b018e0314047812096ef0d742e2835103612dc62e7835d06b601ac09142f385e62d5e3af87630c7e2d161ad835104652a0e1b98a39a5ca07d2179c75f0ec618443ae876117d22fac5f287530b8a0d741a880971506010c5628a3916ae0bcc5b78dd9185218043018bbf152e01ac488825708e204443cf8779113a1c8c2b38b4496df1d8c3b0875f0bc21a7c2ed86389473025c3af8763158a18443ae85c506ba0d4428485e10c7218243058a39168b06c44ff4ac58ec21d745f4875f158a2faa541c7610eba2fa43af8beb15062b1633f896b16ad2a0e3af87630ec21d745f48be506b60d5c1088a970c0637642f086390c12182c3218de094731d743af8beb0ea617142de8351069207842b382f90e4622843bf87d103520b842a78b99031e2f7a4f1c77d10e125ae1ab835111fb19ec14746438dd21d743af8beb0b8a16f41a8834905c2153c5cc86ef17bd18fe32185d50c7d22ee1ad8351046922160cf82210c2a026c0638c8490571d843ae86ca8fcb1b741dd88890d4f21cc41546a18d4e175c350458b8276162a3bdc02d0029162e2de835d0692075a19ec02f0421039e3ae8763170a1d845c4875f1716039c56286150b160cf46f3867f168a14261ab8351051d039e3ae8763170a1d845c480e716e2180419e875f17164e0c3ae8761171214244b582b703c6039c5b8850d0ec62e1423687e5273a02ec05b89e311fa095c5b787a10f461dec3be87b91022216c695817a907b1e043f447e58eba14244b580e716e2010c028938b11f914263ae8763170a1d7c5c5858b067a4e3c6f3861316ee1f9428488bb0b9617141ae835709a613340c08a8b024a005405893748fcb1d743b18b850ec22e240738b710c020cf43af883d1715162e33d850909561d743b18b850ec22e240738b710c02143419e875f1716173c2e28dd10c2a184c5628b770b1610c404b80b7017623f44f18885056a0ac43f2458b8eba1d8c5c2875f17160cf43b08b8901ce2dc43008dd10c262ddc284835706a2130c2f2858b08322e0433792b48b171d743b18b850ec22e240738b710c0217141ae8351190606d44f181a119ed14263ae8763170a1d845c480e716e2180419e875f171622ec5bd867d0a12162c545883d958a18546e8458b872617946ec45098eba2dec2e285cf067a1d743af8b8b0ec62e140738b710b162ddc21880970ec22e24300835706a2374430a8ac5016e02ec47e89e30a120ac41428b448b17184c1b58d68881b1d843af835706a2179414286a681cf4e341b4833d0eba1d8c5c2875f17164bcc5bb8613184e11a42b18a8300861d4c1ad834904024ddc04b840d147220f43bc879f10ae16d407388fd04ae4e1408640e78eba173c1ae835b024203ac073858aa6ef1d749798b771506010c2e7835d06b6048c9bb88fca71b2a0c02185cb0b9e0f42979ca8300861d742e785cb0b8a0d741ab835107a20de45bd818512d604b49794b7d8122005251cca8300861d743b08b890b960d741ab8511271922163af875d17160be42b38763170a11c412b81e50ec22e243a9835d110914263af875d17160be42b38763170a11c412b81e50ec22e243a9835d0cfa1424442c6dd110622143bc877b0f961e8442c81a9021a16d40e080c926ba28e2541c75d0ec22e243b18b8506b60d5c5be860315064e5410853778eba1d8c5c2875f1716184c19e85c506ba0d44642809d26ed4e563ae8763170a1d845c48b7d0c062a0c03588fd00da25ac9cd93990b8a0d741a89395272e4e74562809b26ed4e7619e835b06a208f29cbc75f0eba2e2c19e8763170a0d6c1a88c850c2a08f456253958eba1d8c5c284710ec22e2428881e30b8a0d741a8809702221e843d1877b0efa1ee4408885b02f634ac979c1b113c534ae09d875f0eba2e2c3a985bd06ba0d242b382f90b6a0cfc0e481d714712df619e875d0ec22e243b18b850ebe2e2c45d85cf0b9617149ce86150c262b145bb93a1273e)) (q (ReplayFast.packedGroup 6 0x321465a8de3048223dc4e8809b156d05563b1875f04a218fc4888154923b33ec0d08c848cc74be433148bf82061d843ae8bbb0c062a3a44ec18f031229ba441c2d7258520362e785c5085a0d6c1a88b5704791ace3ae86b313a11f2e16c821c8ef31bbc6fc46b38ebe1d745a08b3526fa2c3a0aac75d06b60d44642823902aa237405188f282ab027404f89c482071d8c3ae85c506ba0d440aa81030366284a281c3c100e10c9e304870c839b18fc4888c8482070734081813b0ebe1d743b18c1d05f2159c0aa88bf0ec2306c3a985cf0b9617142de832717fe1acc4c58511056e203433d850304a24d3c217842d0c22130c391889d0ef2220c36c86a909f2302426e84df07523602281c1e10ebe1d743b18c1d0ace0be41938bff0a061f2c0d4815506b60d440518af3047205541fd8b56901b1d743b186b3131604ac2848b648f971d743b186b3131604ac5b2835706a223f43e5877911061d743b186b313161d8460d8511056e1d4c61447d599de101c6354503820604ec3b1875d0b9616f41ae83570692075c539818b0a063042193c75d0ec61f5218bc2ad062e0cfa0e6c10302761d8c3af875d0b7a0d741ab834903ae29cc0e68c1103161acc4c5813f01ce0c9c685860d26a21c1a193c75f0eba1d8c60e835106921ba4377939a839b040c09d875d0ec6172c1ae8357064e1d743b181cd025a2ffa3eac6b3025a262a359c10302764e12281c1cd064f06044c541cd8eba1d8c1a485bd020604ec1ae81d714e61d7c60e876118361d4c2e585c50a220adc0a08c09092213e42a686a90dd24e3c0e5c2f90ace1c7c9c886d882b71244265415986a20d6c11987630ebe094431f891126f1055e1a883490c1a0b82081c75f0eba1d8c60e82f90ace1d8460d875306ae0d440818779113a055c308886f0e4623f45b2415782aa1d8c3ae835b06ae0d441a4823d15e6055c0ac822718d905660ab875d0ec605541a8835b047a08a457941578eba1d8c0818779113a1d7c60e82f90ace1d8460d875310de1c8c4b58b64820b244412841038eba1d8c0f081550ec2306c2e7835d06b61edc081898b0a220adc0bd8043024624740279375154d040e2e5835d06ae060444181550eba1d843b18c1b0ea6173c1ae835b039630242818103123a048c0e68067154e0ad464186db03420412081c75d0ec21d8c60d81cb1812040c5b2815902ae0ad43598aa682af1d743b1810316ca072c604880d03c21d7c3ae8763183a0be43a988830ec2306c2818159067e215c2e5835d06ae0d440c286b302ae4e5c147867b0db9055e1ae83570b96061407f875d0ec21d8c60d8503117e1d4c1a8807302b600540ab82890cf61b620adc75d0ec21d8c60d85030ebe30742b381e102aa1d4c2e785bd02b629cc2c4831d0b6a2cec235846504a22fd49c180f107ca0f0422b415b8ec61d742de835d02b6039c1878317176e2cec07683268d670d741ab85cb030a010c3ae87610ec6306c28188570f3e1d7c60e856703c21d4c0368bc908de16d4087858901924d7453941cb8eba1d8c406875f183a0be40f0876118361d4c0ae815f14e6039c1568319067e1d743b1810316ca1f540f081550ec2306c2e785cb06ba0d6c1ab818502b2247408f81cd0192320c0d081ca82b305543b1875d04a6093c553932315e5040e40687d50ebe1d743b18c1d05f207840aa876118361d4c2e7835d06b60ac4095898b02b2169c281850d18122f249c2815d02be29cc0738319067e074c064811f123a1acc3b1875d0b960d5c19c825302062a9c0e9806d14e605740c146b38eba1d8c3b08c1b02b214345e485031812169c095898b056220343ea875f183a0be40f081550ea6319c0ae815f14e6039c18c833f03a6094c0838aa700da30ca0acc75d0ec61d8460d812b13160ac43af8c1d0cfe220c3cf81e1117e1d4c2e5835d06ae1b6436e8133030a06045ff8043272e055c00a8159039a24749cc86b302214e660aa87630eba11ac237825117920de49c146b382aa1d8c3ae835b06a2093c1198af2839b019c0348a9282b30d741ab875d0ec61d8460d812b1316172c0c082b10ebe307433f875311061b6440687d505f207840aa85cf06b606840828c0902ba057c53980e70632072c19f80c902060562082c8570faa1d7c3ae8763183a159c0f081550ec2306c3a985cf06ba0d6c35980e702b629cc2c485b5039a03240828159823e24720abc75d0ec21d8c60d815902ae302435980e6a72f018c0308a9296f3062c5bc539589d60a9a9a1c7610eba4d0a407c7610ebe130c338869c8f730cfc0bd880f110e1ee2403c5cf06ba0d6c07581208fa7203c19f477f86ba023c9ae41558eba1d8c0aa898b0b8a0d741a8888516ca06c40958a12839f1ee444387a082ab4e140e7813b0ec61d743af8c1d0ec2306c3a9815516ee05640ab812514e6284c60480e70d9e140c35982ad0632341c6e58d510316062496786d9111a0a743c08806839f4e349c2813b012e1d8c3ae88bf06ba0d441a48015011e02445bb935d142629cc9ca939901ce057c6048589272e1d7c3ae8763183a0be42b381e10ea60d441a481a90f921f443c2877f0fa622840e7871f06261ba49cdc2e1176d4e663af875d0ec6307417c856703c21d4c2e285bd06324e640d487c90fa21e143bf87d31142073c38f85850dd2153c60853998eba) (q (ReplayFast.packedGroup 6 0xad4105846d851e0a0c5b3443f8f7622246128d850ebe1d743b08c1f0ea6172c2de82b70a221b6c0bd86a909be04ec34d425582061d7c3ae825504ae2ab4035892280cf010c034875f0eba1d8460f81030ea62f34236850d087e263c6ec8cb11b0a12d41dd882d10be21d43de866124f2095c556806712451ef63af875d0b9e16f422087bc896b01a43af875d0b9617141b484b9113910fe3af875d0ec2307c3a982b7179a143402188bb0276078c0bd810308da1efc40b882f077221842e785bd196212d42da843f0f7b11745fc44b582061d7c3ae8bcd08da010c3b08c1f0a1a04ec0f182b702f61efc40b882f07760da43a987bd10be222c36e80690b96171425a889c91771d7c3ae85bd06920d740ed8a751962334c0dc8cf6913b134c600488590ea1e9642f87a48fcb095c238810c8d3713f460541ef87021032034c35d0b8a0d440d88068839b361466984db1b7501a63ae875f00d222145b34159825a3002034c75f0eba28540ac867b0ec2307c081875306ba172c1ab827505622e0435083690256263c0c28043039a2f341bc8b6f00d1073623686010a1a1f92034c15917020d741ab85cb030a00bc3af87610d421d7450a837900d22fac491809d1176031c0e641598ebe1d742f0815911762be20acc75d0ebe25ac34d8b670bca0d742e2835103de06c40ac41ef8ebe1d743b08c1f0b9e172c1ad835704220f445568a9313e505660ac89d1044217842f285cf0b8a22742158091017a1d7c3ae8a1512d61a6c5b38761183e040c4ff8bcd0c02347c0f7812b155a019c4c749ff8ebe1d743b08c1f020601ac4b58aad0d36180c5b389f383de347a44ec2210ebe1d743b08c1f02062fac5bd80c70c2e37443008603179a01ac55641598bca1d7c3ae835d0b8a0d440ac889d036a2be45f581cd014628524e8c75f0eba1d8460f810306b60d5c9b5938d005a2f344c7821113fd25ae1a883570ebe1d8414286a0924304b40d88a14922319c495b490d89da05aa0e6c7630ebe0734128490186c600bc1e08390913b173c2e2842d0862182c47b480f8bca203a421c66d17d212ac34e47d190be1f42406c66d0bbd1e161e0807481c7038c3bcc35106920b6a18bc5e50bbd06ce0d98a1113e606544d541b3913a29340c58bb082b30d6c1a885e1047905561b185de81c717142de831701c6153c0e8815881c70c5c2e2835106ba06cc07183630ec21d7c3ae85cf0b7a0d6c33787090baa1834304869d0a9610bc11c8491092e05541d4801500be048a0acc35106b608cc081875f0eba2ef4567861502b24de41f388f6862f0c5c3af875d0cde1c2a18bc5c506a20d740d9875d0b9e0d6c1a4831703a22ec43bc811f26ba2404526818b193a033c12386b28ef31d740e88bb10b8a0d441ae81b3062e038c2e585bd06ae0d243bc8d0b0f0a33bc2998cf307d606040eb8cc712ee293409f814101ce4e545d4478586c61d843af85cf0b8a113c1f983f90baa176c30583a70d3a0de4218477981921d743af8bbd05f2159c5d8867b072e040c3a985bd06ba0d240c58a4d03ae0fac3bc8dcd0e3e14d4296889b1b6e1e1422788431742118c22247798a6e068463f43eb86c60494338927c83a3243416c81d0862f1d7c3ae8a15142227cc377890d03a30b4c6aa40e38cf61d742e2835d06b60d441a481b307d6024c071823905b61f6419381d10ef21acc0768317142227cc4d5819512190c5e1a8835b04720d2416d87d9064e17844888317101e20323bcc35106920b6c2e2835d0366040c3ae877912422e843278c89034233fa490c5c506a20d740d9834905b61de43ae8103121a063c5f7864f034232223bcc75d02061d7c50a8a03142227cc327877883a30d441a482db01261f6419380c90ebe1d7407780f10d66074450a89ab142227cc377891d832a342a193c75f0eba0c9a3ecc75f0eba17142de854f0a96182433b870883a30d441a482db0c221d7c3ae81d1064e24420e8c1e10ebe1d743a98bbd176229342b382f90e46161418e818b114607443c0c7810fb124463ae889d121b342c16a8ce4862f1d745d88a4d031633bc67985331a15038e1f58093019217141a8835d0366002433d83630ec61d843af875d0b9e16f41a480e30baa176c34e89110c2218fc304842d269e153c170880f074e0ea407280ef01e21acc48e896b062e31ec6358c7f042614d45d8431782061d843af875d0ea6172c1ae8357062e061404d89211246243446586010a1a2a5a4b5c75f0eba2be45118aed16f22b3a18bc1e10206092c3b0875f0eba1d4c2e5835d06ae010c038818102be039c4b584710136043c57c8af70f4a0be498a831692d7040c3b0875f0eba1d4c4908923121a0ab4300850d272524763ae89c5042627ca488c09306c6173c2e2835d06b610bc12881551222048c0728da5190a0e9c20183c11ad1038e04985c506a20d740d9875d0b9e23dc217825102aa244448e80e501c62744081875d1bc6193c50148f78ec61d7c50943eb8b8a0d441ae81b30ec61d7c2e7835b0692047c5a2809502aa0fa41f283eb048e25ac47b8a138bc218ea4b5c5c506a20d740d981030ebe1d744b58a150c2a27124b5c35d26ba173c1ad811f02061d7c3ae896b0c2a248c5a08bf90136034c631496b82061d745718ab714462bb4327818b19fd23de1ad8349048e173c1ae811f0eba) (ReplayFast.packedGroup 6 0x2e86160931a824707b4091411d83da047208dc1ed023504860f6812087230d841c8411f83da047a0d7c1e9035d06b60f481ac87eb0d941fa41db83ce076a0ebc1e703ad19a63b186688ccf1d8c33346658ec619921c7c361071d0e561b08394894b0d9c25244a386ce128a250c36709412e6e3ad9278871b0d841c643a986c60ea21d3c363074d129e1b384a689530d9c25443f186ca0fc21fcc36507f106160f5818482ff07ac0bf418183d606021f9c36507e50fde1b283f69723182c96247378ebe1cda373c7610dcd1d463ae87508dcb1d8437246e38ec21b8a443c12524fd07660f381d88e9f1d743a7474d8eba1d323a5c75d0e951cd63af87348e671d7c39947318ebe1cc2397c75f0e5d1e9e0f587a68fcf221c3f34b8984e61ff410e4815867e16d499d88149017202c19f4817867e205c40a4b7b84e6087c3fed30d0ff92de604781130181117e08980f688b3117c2dd8458887f020c21f4b6f852209ca5b3c5f31be92d5e5ab8d8d0bd236125b2c6cb054a2e225abc5f10bda37525a0c125054d2cee01783ce90731bd49808838964717ac6ea476d8eda001a52fcdd50bd637d2034c75f0eba01a2513ca2714c2297a58dc1030ec61d7c58d4b1f8e2a376252fc75f0eba297a58dcb9d0dda2fca3cdc8530f352a3e3b18a8f1636181c3018bc096371d8c3b08bf10c0a2f0a556c4d505221b3a44ac86b11292a3e3b18761151d2a163b08aad15092c463b1875f163a18545904aa18ec21d740818c150c062a8257cc5c50b7a153a579c53717612bb63b1875f0206303c3768baa95af1d8c3af81030dd62fca54ec67d15391e663b1875d0f312b363098250820b36cc6d2873b020927fe2e285bd0a9e1d8c3af8de31b52248c4ff87be956b022c559c53907bd2ab63018b9095572fdc58f864d17e12a9e265869c952702349704a738ec61d843af8a7294eb1d843ae8103152629d43028bca91271bd4449848e9537180458a4a9992d61d8c3ae8b9d0c9a2e823fac7f50dea202444c4a9796161bb459c4a918dda1bac9764a8f95322a6c3008a9094eb1d843ae8a93155529ce60c8aa50c0e2f1a530c6f10dde019a52fca2717de1bb45f64a278ebe1d745cd8ba10dd62e7a50ac40119d1284e0469308923b2ad43258ab292272b1c4dc809d11d90d761ad80c90692091c1e985c50b7a0d44170854f12260d745838b9b0482248a1aec3d30b8a16f42a7835d01924d7421e8923148a0364584491387a617142de854f06ba03249ae875f0eba243c120843d12262c8c5908b1b0dda2472501c6eb159927fe64484071bc527ce56386f115b1274656486ed15d5263e64a84071bd925ae32b864f0205248e67f85391bf1243e67f82d91bf123d647a890f01b22392489c7630eba298452f864d144d1efe5ee8bdb0c2a2b623bfc2510ec61d7c5e7864b15ae18545e840ab8efe1d8c3af8b1d14be2fcc0678913015a02ac5e7861915c11e665888bc50c9a2f0221fc1b90076038400392ab0f310ee61dc843f0f7d1a2634486950bbd2486131811e918316543a848bb8b3613d244ec47b0ad6174a330c75b0cc121c6241811e8497092c32f482f8ebe0b0c34786e2836b07a40da47bd85f21c823d3c15f057a06c226fc5e3072111b62f1839488d316dc2dd842e88c714542cc84750ba5115e2da92b503a50e4e00392e9032d095604883f2836314640c040678ebe1d745bb8067142901a6339870880cf019c034875f0eba172c2e2835706a2134c600813308c5019e3af875d0ec2307c081835d0b9e172c2e283510362019c60082550c02180c5e68aad079e01b4490898e84ab1d743af806718021d8460f806909be3762033c46d072606c403380c900d21d7c3ae8761183e230408185cf0b9617143008603179a2ab41e78379070201ac021825517d60054491846903ca043c3d3881710c2133424a84971816305c2ab9360872706c4033875f0eba1d8460f81030b9e172c047846d0c02180c5e68aad08ae0f3a193c38f0726178c21741b18f7a0f040d8420b8fb20c9a0d8c0690ebe1d741ae85cb0b8a0d5c1a8818503620a24105898e8d37056434d482d94720dd23f4c233085a18fa033c7bd00ce01a43af875d0ec2307c08185cb0b8a0d6c1ab8351051e11b45b38603155a08441e0806d09a6263c0988c008f7b1d7c3ae8761183e040c5e6860108db01a46ec8d1f0ebe1d741ab835108d91a6e65e8cb10daa32fa26fc35706a21a0423141598cea4a62033c5cf00ce172c1e781590eba1d7c2e7835b06ba019c09089230ec2307c0818bcd0c0232c46268101190512d620c8091017d0566033875d0ebe173c1ad835d0242248c5bb8a1502b2172c0818761183e025c1ab8185131e0da41dd83cf17990eee288847104ae0794300805102220eec3d3843f902e20ba0acc75d0ebe0d741ab85cb030a263c03485c509a60562033c75f0eba1d8460f810306ba17141a880670c02180c5e68aad00da263c0d880690ebe1d741ab8351087d118e1478b6688af01b44c780690ebe1d741ae85c506ae0d440da843f851e082e50a812b16cd019e033825502061d7c3ae875306ba173c2e585bd06b632c41e58d850f7a082c330847108c611a44918bf917d6047c20c84568417019c0348dd904aa010c3af875d0ec2307c1ab835110e221dc43988170fd210fc4c7806d155a)))) (q (q (ReplayFast.packedGroup 6 0x2e462f18b90a863182c1fa542f857e1b92a16c009023e04741338074a85717042dc851f0a324d5a52dc5690a9d27f652d818913f950a6123825b03fd509e19881d8a84b01b41628184994b328c65285d2a84703f407b825d84ba048aa10c23f24f1507e1d683a899a3334c668835ea83b1c7ca0dc89f2699506600d8e28a82f4a0c9f1541588020ddc1ee84ab0a4e129aa09c29103fd5046971821ca81f08fc1488b7aa81b2f0c22d540b824a408a955c0372555502625584a0a80f00ec9ec540589720dda0ccc76d0f860662a01c1d701f931fe63f8c7d06bd33ce6798cf106bd5006971821aa7ff12b434353f389ea05aa9d2d3f3103620d41ed8433274a0eaa9fec51f03014fee132866aa7f311dc1d353f78b3a058c27c5333a6661d029fac83507b94fce1b783ad07524e9626a93a4a7e308a405353ef89164fb61d693eb89aa0ea29f4c47308b54d869b0883a96df2dbc10053e785a62dea43dc5ef10f64f962f59138a7c7007c01b8768a7bf10041bb53d98ed24e8441a93ba90332064138520584e630a6958876c97974e7c14a82d32731031e00d80291c95030e063800901852f2633b84a7094a13849da487b90f617cc561c5eb24092af616990a490f7089c614808d0bd621ec8e9840100562f2243dc5eb27b2374c6ea8677011a1aa49ef84ab098649740138283250e2f2c5fb87df0fc24a0c42c821d04361a1434382cb047e1ac4355871303fa0aec9f085d510f608441a2834d04c20a3c5618abd0b361d429f0c70f0e120cbc46053d9824a41649ec918ea7bf19dc04684a5094e138429393b5077a0e9c219847307be0e3c00b8bcaa7bb1c4438383010e6d4f6e0168074a7b30a5460b53d785a609ca9eac29504e530a661493d38bd648fa43dc90107820fec43d53d18bd647da9e7c7df279b4a0c10e53cb843a4f263fe8270a78f0f041d44259817e09641838234a78b065407053c3a6460dda9e0c5e509860e529dfc7f3103e4a849dec37327772fe41ed53b9806200bc70b53b7a752129a9dac53d0a86174a9d9c03107214ec6387873706821d429d7c5e507214eb626193ab894a4ea60058394a74f19dc25453a589162124423883525360f6c5fc836ea7470eb41d34c7b98f6123a9d0d32306e54e7e01b801b0ed94e761ef939ba60612329ccd2b104e54e5e01a884a985317bc61453958962122a9c9c27b256209c265ac53519691e6e3cd87f2a7230a5499a538f843621e643c87f2a71b0e54255848ca7071e54410537d87560ea421983ad254a0f6a9b0c77704354d7601783c126891c361de83a68e171c342ed870aa6a7090410d5351803a307a9a7c7d7067d4d2e21981b701f94cee96b821aa66f4a741ed533584fa09ba991d29b000d4c6e29383dca62b089c0fc530d85224c2610181fea6031b5434252f98fe6086a976c175003600dc974c1510f661db2970c0350ee14b163b887ff04dd4af600d8774a57309fc13752b78dee177a95ac42507294aae00d8770a533089c93e527f9c46007c802487b90f60e9a93ec205003a07d293cc291040130a604685f30bd6481489c822721a6331c614802b003a474c1e08ea0985314d40468c291796217c6d2c3df1b031354674c4330755331e29a83a7075210cc26a8cb587be4c0c42f4bc997a210cc1d383ad06e6206c410928325b62f2264ec53510be31ee98192a898c70dec1d34c299092211c94187db179130963f18c1f806e1dc260ed2c90fc5306e3c987f2982f09ec0138bea98170a445fbc20103fe08fc1018bf6981308fc10d4c01811a14d442f82d310924b0c9418291043e2ffe11f820097f30eb421983a697ef1dac10d4bf58cde1c9c3874bf189560e3a439c4af10e52fbe3f187f317912fb613e8beb84de2f7695c81f897a3089c046840100562f3e5e583da90cb02344324bcd85a62e225e5c83110761f6c3bb8bc983ea24f610d89358406229e11f81fc91230d843378316911f09ec01a929091032174456487b88660f6a43cd2c9091521ce014886f89164b541bb486b880e0f6a432c53505a60f7c139880110752186302861c90bf14d4247485b93c6214218dc31b26690c9e1b0832683971d5c0e5485386ce4d2a404c9351279092e3ad824a8f0b00bc3c247bd8eae1ef23a2c75910dd1b763ac86dc8db71d6436d41a983c206a23a1c7550e851d063aa874483cb1d543a0410b83ca042a36cc7590db11c763ab871c82230794088410d83ca04320bdc1e302f51c7e3ab871e8e471d5c391471b8eae1c6a390c7570e41197e3ad865e8faf217c3eb477590121dd2400c80910011f1e40487c68f5f20243d7479590121e523c6c8090f19163e429858e8f8b214c3e247b590a61ed23d6c8530f591e4e42987928f17214c3c5484590e6211241fc873107d0106453804090b321ac43d47c390d61f0a3d5c86b0f55215e44088648f2322043c8478991221e2242ac88f10f116d643085b490a3216c2da481390b216d2408c8570b691e0e42a85b48b1f21442c7433f90260cfa3b2c811067d01063c18040800f1d9400347758eea001a3b3c767000d2f0e1b092bc821f079408741d383be074a460c75d118124860f6892090e307b443844b5806212d20d8c1eb0361137e1b084de84ab0d9412a446d86c211b23f2c1e50fc92ef63ad933692b30d844ac4bb78a364d4a5d4c47b269d) (q (ReplayFast.packedGroup 6 0x2cbc5ab87ef1722297c613802b0ec61d7c1ad835706a20d2411082250c7e0fec20f8377192212b40ac8c7e94bf1aa42f78a5e922f1fbc5ab8241196207f42278b13122d2cc63f7860b02c205545ab4b2f9a4e17a468f4b2781061dc254dc5e91b75248e9f684889057056435947ef8eba1d7c3f7860902c21c241a8931104011fbe3f7882b0bd23782487c08d0ec61d7c941883507be4aa44b58b268fdf20ac54d81610ebe1d746d48df91ade182438487070596149c693808d162a243c11087ef0439243e01587630ec21d7c31f88f707f637c41ee8dd510621f6c94d81f706ee0dcc34086830bee3062415c82b1b521ba43b1876106a20d24487892305c21f645d58bad165317d46ea4a91811a2a42593cb0f04352a5e3b1875f152d2c3e110943896174dac3f44b03913e2042442cbbd110a1f92415c6e906a20d2416e816116ae1d8c3b0875f0eba17142de85ef161e2c2c0ac882b0d92152414884d5160634ec6ce93710dd6121c3228b3896172c3c6a882d5090e1d8c3228b0a961f1d745938d5105aa121c5874b278dd22d5c2e285bd02b215245818b271b412a6e54d8b5706c605842f185df0c122ca4596c5e91bf12ca654d86b315362d5c1b181610bc6177c30485c50b7a05642a48b27a8762c0e0b08b5710561d743b086c909aa0a440ac87630ebe02345558dc31a7e0b545bd8b8904e625ac11087ff0c7e4a84580c3fb04952aae046853326e2352c2478849106a0f7c4b58b2e95372d5c1b181610bc6177c30487610eba36846a18de126fe37740ac882b0d9236ec14884d517c92a2659b87630ec21d7455546b38bd617a46fa46538d66297a324c64b1671124e362943e849702341ed416184960584243c6530c92040a1c3d3cd109105962f48dd882c31d8c3af85d70bb618ec31c8b570ec21d740fe8161084e05940818067167e038c5bf8dd915122a6a0b2c4870bae1d7c3b185db0c7205842138b57082e07f4100824b0c7608841ab83490926224433682a702ca0f049ba4165901e19e41b183a9160213540b284ab070e005403c938e8927175c3af87630bb618e40b0842716ae105c0fe85cb0b8a2a241d48b0109261332580c5cf0b8a0d6c1ab833d064d2a262eb875f0ec6176c31c8161082e36b42138c8d01022d5c0fe82010c7608841fd83c116e2316400c821b0fe61e4c95080a707b604042198cbd19860eaa243c16116ae07f410087630ebe175c2ed863b0c721d8433d8b010d8a2e841d48379090e2cf458186811651121e2438a89164d2c0612586b38bde17a46ee44878cfa2c020b0cb57040207f40b0824b0ec61d7c2eb85db0c7618e43b085cb0b8a1acc5c08d73090e35dc39d8c031af62cf433b84c917422c9c580c6831601121e6b9875f0b9617140ac86730d8a35842648d7b1a6e0eac59a83e116621bac59684871651300e5c08d730daa35925c0c66f0cda35ec39d8d768d672d5c0fe81610ec61d7c2eb85db0c7618e43b0875d0b8a16f41a8834900ce2cfc5bf8d730cde19c4071841f01760b742a486b296ff19ec33f8ba116092cd66b085c50b7a35742a4853316612cce6dd84ad1bb12c1e16d870a95fb12e42578dc692332c1c3b1875d12322c3a48bc093089e03e45b883a682c3175c3af87630bb618e448b8160951319fc57e46799b961cec6e6416196ae0da42eb875f0ec6176c31c85cf0b8a10b431d80b7017202c42de867902c2116c1d586c5040124663258b0a82c30d8c00a81610b7a0d24599491586d200ac06341618ec21d742e785bd09e61b3c1d58161123119e65ab83690bae1d7c3b185db0c72173c2e2842d0c7602dc05c80b1151224541a883490cf20b6c1054b3383ae03d2544c363002a173c2de8349093a0494544491586d2175c48a4a8983ae0eac48cc0f508b5245e20f8b450c7524561ab8351050a2e02455cde10e763772436c07f1711092e5ab85d70ebe1d8c2ed8639049636a45c88d6f083e322401292791a960fec5918df502b219cc3368dc31bf237c425683d786ee208440e8801258e09cc530848c849749e41e98b570c221d8c3b085c50b7a297c35481590ce619b46e18df90a92352c6f8853316620f5c48a831f04961bb4a2092c3181a161c23888ab0e8d092e18f86a90ec61d7c5bf8c0f0d8a11c4601824b0b0e21b44528746922b1d843ae8067182a19fc33e92cb04dd0f5e5ab8a5f02b2370c3398df90a6617141e985bd0a921d8c3af85d70bb618ec31c875d0b9e0f5c48c8b3301cd0f5e5ab85d70ebe1d8c2ed86390c760f4c52f81591b8619cc6fc8533122e352c3368df10b8a16f42a483fb0ec21bb4a208273122a1ffc54492a1287a10cc1eb49178b8a05642de86730a921d7c2e7891716fe2cce9c580b70d8a4f1c2164b318ec21d7c3ae8b3516622ccca20c6ed259d50fe1ab8349054d50f65ab87630ebe175c2ed863b0c720e9c1d5820103fa330c035938a998716f41a480fb02ce075a63dc53318f50d761ae8cc2956f1d8c3ae8ab6a87717a46d4543987f618fa455c24b13c622aaa1bc5ed1b192cde4b587630ec21d7459b864b167d1fa63b1875f0b9e17141ad83510fd12c5610181fc956f2b8448e8ab695c325ac3b1875d15c219345714b138c16024420f83f48f331d8c3ae879912d62c4c3258b14a86b01fc10d4d858bd23612a19c07f05aa2e226c2c5f11b09) (ReplayFast.packedGroup 6 0x1ddc0e8821e90f3082c03483ad167e0fec0b08b570bc6058c219823f0ec61d7c2ed863b0fd30884546420b96ae01a41d683a9041613cc329420b82c22d5c03483ad075213540b185cf02ca16f422d80f106c60d6c1ab820b002a1fa4016821103fe0a44249890f10f22d5c0b1843300d2058411f875f0eba023453a8c5f0c122a4638387090a4e0b2c9774a75876a4bb4667490f989a334c04692ec90f32d5c0b1843300d20eb40b0823f14ea2a441d687610ebe29cc30286011551082e1ab835b0416084443c81fe91ef2cb46f0487996ae50fc0ac81268417002c5ab816100d20eb40b185cf02ca16f422d80eb0b960d5c0c0807082c74e8c03440ed850607da034ca9f0bc601a40b287610ebe3684076880f1b76058c2ed86090d3a37546f084ab0a66243c424848c82c705940348da1011a2a7c076880f1b76178c0b0823f0ec61d7c47b8639112208841fd8de1043614cc97a40ed80d2376443c806902ca36840b1807900122a7c0b0823f0b8a0d6c1a883491baa091c04780f101da33dc0da8c8307560e9c26a83c1189a00645628aed193a36ec9b38cd3006e1dd43b4883b2506087c59a82cb04163782576c06919ee05946d08a9f0bc61d8c3af875d06a20d241fd83d5072a18e43048de105c2300c0d9864b15d92b160348163011e2bf243cc06910f1058e034816310f336146ea416380d205946d08a9f0bc60d843b187610ebe1d740b18433161e1f7c56280151666109c31c88790bb62d763648652966701a457ecc8302ca368404687630ebe0d6c1a88d1f046608940118b710c7d2b1600b80311a3e320c112828303f1058e0b08a9f0ec61d7c1ad835106920eac1d382470782058c9b5837d1589058e54f83610b9e16f41ad8349002a21e4213812302c521e626a816500d236840468a9f0bc6058411f87630ebe18fc1ca82210956125410d88791b752a7e03481610b9e172c1ad834915fa2ccc21983a7048e2a7c1e88b61011e2d725b0c1651b4202346b28161047e1d8c3af85cf0b8a320c2168403004a18fc9df822128692d761b18015075616f41a4811302c703dc0b181d696672d740b280691b422c3c40d8afd1aca194c0ac8b3306ea00ac68f4b5d82ca01a46d08b0f10362bf41b18d650ec21d7c2f08b5d0bb61a74255802906e92d762f087630ebe23dc2ef8639044219bc1fd81d114252c3e0468161047e1d8c3af9283106a086c587824a95fb05942e785bd08aa01a457e85cb0b9e0f2c3b1875d178a2f043228dd495fb05945df4a8380562a0a547d2d509152a1657e8d730fb312e42588d608d072d5c0ac85c50b7a152a034c6b302ca173c2e585c50b7a2a3c5e78be90ef201a43ec8db71b5a0b5410c88bf150a15241b381590cea4c1c1e5421982ca05843b0875d0432367433a8c14843301a40b28db705aa058411f87630ec21d7c3ae8b5d0d961b3c2eb84d50c76088410c87f30fe24b24958848b04e21a0c3408bb896bb07ec0b047d98d662f3c5f48161047e1f645c78b5d052231625aec77900d22a3c3b187610ebe1d7436586cf0bae19d426a863b0c720fec59688bf17422d7463d8dc696bb2d742f48dc296bb1d843af853316ba2eb433f8bae96bb1d843af875d16ba2d7ca208b60971f1acc5e7877900d207423ecc77902ca1f62542c763150a2e3a62cc08d16f5309e0b087610eba0d441a482dd0ce630560fd86ca97d317a46a54bcf8d6605940b087610eba0d441a485db0c121b2c0fd82dd165a1f6445f4a8f82ca05843b0875f0eba173c2e585bd06a20d242f0866d26861b2434e84ab179e18240fd82dd180622fc6db8d5517d237340ac880f079611546cc8a8e980717142de84910a912f3e3b085e10ebe19b434e84ab268605940b0823f0ec617142de8bcf0c720fec0fd8c150a4e152403482cb18062fa469d808d25d64aa2601c1651806367260ac7610ebe19b434e84ab0eba0d441a4870705ba22fc6e68be91aa9303622d83a6951b02345464c038c12058411f87630ebe1d742f0866f11ee18e4383822107f6149c954808d26c12f3e1b38b0b8bc2177a546d36107b522fe54688be9543023c1234a9f82ca2c2a45fc8bf14c22a82546c7630ec21d7c54f8a610dd62ed45dc860315192a7e3af8aed179e180c54f86ed150d2f3e3b0875f18261bb45d64b9186a20d241704b818c7e0fec1b98b7fa53a092a5b8c3fb179d2cfe3b1875f06b60d4431f84df006208ca59bd29b06e92cd60b0823f0ec61d7c046821b043e088453092fd0c7d2cc61a8834905b601a20b2c16516ad2c56971821e82cb2e440b28c268fdf4e1c1b9416582c20d6c1a48165075a245c1d3416582ca182c3b187610ebe1d7458a863f0c760fec20f85d70ca61b2c14887ee96572c942f48dc32586352a592cdbb2586350a3f7c6530d522c942f48c830fde089468f4b259912349c6a58025044a2fb258ac16106b60d441a482470466113c5894a5f84064a9a3f7c67b1bba347c0ac8d43166609f49c441658fde05923fac7f5043d245e22782468fdf182c3af87630bc218e420f8b4511ed058659881610bc205960b28df082c31fbc5c8816116ae1d843ae8b2f14be309c48b8df5162a05643648dc309aa12b424588470fb64a6c59a92a6922f17a45ab87ef14be2e44613867b0ec61d742e585c51bba245c0ac84c916662cac3228b24966b))) (q (ReplayFast.packedGroup 6 0x25ac58c461b8b9e0f5c2e28069070a1794215840104a219643258d1f00562dfc9ef450d906a092a284c7610ebe2f9c30a8adc876f01a42e785bd075e0ed46c48c51074e2de422d438584160d5c1eb85d700d21d843af875d0b8a16f41a886530d521b2c0fd8287165e0e146f18dd51be219246a58b351bf209f40ac8b610e2a14cc2a48b5e870b1d8c3ae85e9090e37646a1827d160a191457f42b5804e03b2105c6b10416019c32282b487070f5c03485cf0b8a0dec21542b584160e0c591839715ae0f5c2eb80690ec61d843af875d0b9e171460c8bf3154a0ad428486a90d920e945e38a730a1a368436d88890d4e0edc5f1842b0bca0e121dbc46708020eda284c5cf07ae16f43af876304160e0c5f9845b16462b5c35880690b8a14242f2842b17c62a745c5450987ae01a43b1875f06b60d441c28be31782142404b8407047a346c1168af08a131d7c3b18aa50ec23064033861b06fe0f041d28bfd180e14243568d2f040a316a30dc0670bae17543af875d14e60ea464188ab17861a04383438587ae01a43b1875f0b9e1714215837b070a29cc2848bfc8417173c1eb85c500d2082c2158ad70d62186c309864504a1186e1eb85d70baa1d7c3ae861b1542082c5918ad70d62194c08185cf07ae1714034842b0ec616f40ac85490bd235946f084010dd62f6a550c3d715821ac254ec5ef0d61082e1eb86b1158217941c18ad70d6217a4105468381160f7a105cdd90e2a37842ea85d7090e082a30dc7070d06194a1c1cb2315ae1ac42198b2b07062ce46318acc87072cac2f286b1153a25ac2198b2315ae1d8c3af835b0692019c30d864b154a0eac1d3837b07060dfc1e08be317fa101c1ea8c0f0a121a049878aa116c731bc1028c328d030f5c2e285bd0936152a284c75f0ec21d8c60c8dd90d0214245b14b6580560dca595c5cf07ae1714034842b15ae1ac45b28acd1655204e99c8812953b1ac454e8b658ca2019a54ec3d71a3610cc5918ad70d621d8c3b08b650bca36846d68659074e0dfc1e08c47040a2a745514b6595ae1ac41eb80690b9e17142158b39159b192c5664b398d622cae3288102964736143584af7875a0dd256bcc030d612b46958826e958317a46d04a95811a22fe95192a88d6b1d8c3b0875f17c62a543018be68d632c8c6fa86491bf21d843ae85d70d960a4436484d51baa0f5c6d48b570d062d840ac88bf0a660b2c59546498ec21d742eb86cb05221b2426a8dd50baa1d7c38387090a4e0b2c59a815916550f5e1eb848986a20d6c034823487af194c35a806907ae378c3b187610ebe122457a8aef0c262b746ea864906f617dc569464980d20f5c6f184890c921ac435a87610ec62bbc3af8af50c2621cc6b7448987ae37543248ad707ae1ac435a8763091217946938df11582122c42387db24fa17d42fd8c5507822b42560c75f06ae0d4433e8681050e2b02244c64907ae35bc25783d71ade1ad4693802b15ee17ec2ea83d71ade19242eb875d0ec21b2435886b500d2378c3b18ad106ea49dc40d881d10ae4b1c30e848907f6149c1f84af780561804301882c8d6b01a41eb928b1bc51ac603483d71bc64a2c1eb84d50bae1d743b086c91bea1ac426a83d70bae1d743b086c91bea1ad457b4ad787ae363455785d715ae0f5c5b34ad78ec21d742e585bd16c92a6e6f482271a5d19261eb8aaf1b850f5e2f483d68c37019c3b1875f0c922c821ebc3d71806089c68f43d7982a300c55785d70ec21d7c3ae86530d960a4430d8103189a19646dd8b1f0bca359468f8d4300560f5c6138bea910714dc441461b955e186c54d461f847e03f230dc653182a300c55787630ebe0d6c1a4861b0c3e1bac24386450ca22b5c59c891716ad280e42b861c8c3f175c3ae87610d921354247884910ae316430f461b982a175c3ae87610ca61b2426a8c03155e17541fd8a030a4e123c424885718b2191430d4c598ec21d742eb86cb05221b2426a86ed1655280e37480690ebe0d6c1a8834907ee0244170823913a229845014c4d8206184c0334c2784ea12ac3504b1f8206019c32c8b1e982b194c47b85d51661300e03485e91ba12fa639d8892979f17bc6f44aaf965a2d5a3cdc79b01c129363758a4c9533020c9d0491995322462476ca1d156e2abc47680cf19712f16048841907e92e5e30b8615172d2f0603485e6977f08d405e4b8f8b9e0d6c1a482470b7a116c5c78b11890e2c425c7c3fb16e309045464b619bea05646e14b3f98ce4bb46194b358bd250da570c06906b60d4411a8ae0905717a441594369667022c663482b905617a46e1943b075a02346638cfe965b05643294b0f86ae0d2450a815909da0a9a57ec5e91bc52bb61fd8901121d2b16034835b06ae0d441a48ded044e4c82554c6a90e852a7e33984f895234de4113822918dd29d62e28351011e06d250ac75f0eba17142de83510a964c44385490f9b6e10046bd433d80d2173c2e29345071a00c421742198e7637c20b2ca1519dd058e26a848e82c30d6c1ab833c80d305940b18da100d205843b187610eba17ac2fd85f70bfe08646d98c15154508662ed816502c6368403487630ec217ec2fb85ff0d662a8c3368c271a7608646d6487980560dda105c75f0eba2a420b1c20b0bc605845ab836310f2177c3048069075a2cfc1fd8163086608fc046824b1076) (q (ReplayFast.packedGroup 6 0x23a63b1875f13fa185452c818913f5237656389bb0312287a249cb5702b2124a465c0690b9e1714217884316ae19240718407020a324448086af167d1efe1eb8c9500d219244c785c50b7a153c68585cf085e210c1ad8351069208e417086b304521a6c0ca8ac68d372644510818f1439197633b871886bb023c324884316ae0d743df869b0cb91efe1ae85bd0ebe1d742e283510692121438cc54b160d0d762e785bd08b60f5c1ae86488d372d5c2e7808f0b7a116c1d5834901c61d843af875d06a21a6c337869d160e17142de86d78922152a34dc08f06b60d2412385cf0b7a116c05688430c921a6c11086510dae02ac32687be8daf17a4658469b86b60d2412385cf0b7a116c5ab8649156e1b5c21e869b19591b5e1ad8349048e173c2de845b1622210a33ec64910862d5c32ec87b16c1124e3558d068777044c03841c980d2173c2e2842f178610aa073d30f16ad02de33f8b52815f1d8c1ab83510cf619fc14780af157e18645aa40af8c26185455c40ad827616f41a4938503ae01a42e785c51086094421780970206019c30a83d70eba1d4c4c380af015a2514499895503be0be42b381a9016e1f3c3e892fb11961df4450825708e21f9438f81c5038e0cfc36b8810815b02bc4c380690b9e17144218251085e025c215810300ce18541eb875d0ea6078c15b8511015a039c0e281c703920eec17c856703521f4497d833f0cba20421ddc9c5016e23720e4c1c700761924043851103c6173c2e28069108609442158369085e025c626806702061d743a9825708e20eec06883db10760724428877d257a04420e4c5670abe27dc1bc8a0681cf0da404b8a23135602dc17c856711d206a41dd87d114a222841bc871f0cfa2992056c0af130e01a42e785c51086094421780970206019c30a875d015a288c4d580b705f2159c47481a90fca1df43e740ad8a220adc0f185cf0b8a01a44218251085e025c081806702761d4c09f814101ce02b405b849304ae11c43f287a10efa4ce40e486dd0bd61b620e4c7190e2e1d940e488508927144415b85cf0b8a01a44218251085e025c08180670eba237417c8567035250fc3e686a9267217d436d40ad8b9e1714034884304a210ac2178031012e040c033861507ae2d5c1b1875d0b96271457382f90ace06a43e787d10efa22843f2871f11e619ec33e80ad15ca005424a84cc815f173c2e28069108609442158369085e025c08180670c2a04ec5ab80e30ec21d7c3ae80af017602d4511895511e604fc0a083bb01ce2b9c56a8493074a0de434e8ae301ee2b94068867d1979261e2e2835126b22abc03385c50b7a152c50889870cfa28e4324808b0b9e1714034884304a210ac5ab875d198e14d41bc8bfa94231924045813b16ae172c2de86a909f20eac2198a3909ba32d24c3c5c50b7a152c03383d70c921d744c385351471261e5088987056e14440e54a399086040c6dd89ff8cb2370a4f9c23f16dd210e03489f284a3313412846b38ec61d7c1058ad915d6184c574420b84421d8c3af927b04151436219850c87af2d5c59686490dd217142de854907ae36ec299865300d237443af835706a2350c4218dd905121c5413f8b5e87af01a42f48de30bd2171437485bd0a9227fc6e186b307ae1c546f888431a950f5e3b187610ebe0f5a421c0e30ec21d7c42149ff8c9214cc6e149f395fa3742206c4ab081a12c4646496b80d236fc2008d6082c70f7c2198163075524764269283043a1864379491985b2087a487c17512e923b616c8cf6911300745fb47bf8ec61d7c5908a8d0c262c723ccc06915351dfe40f83748d632ebc0c48a0e8d4f0b545bd46a189da12a2340c53905b22a4a1ebcc130bea303a1c2c069121e37b21c1c50917c1082e3b1875f0f7d04161ad835706a20d24082840718ea1004082c0691ad2100c64240e396ae0f5c2eb85d50ebe1d742e285bd01c61c1c596854a81c70d441ad8069046a0e141058357042201ac1eb85d70ec21d742e285bd06920b842a780e30d921b2c0ac8adf09aa0e9414881fb03ae074466188ed12322b146d48aab1b85038e2e283d706a2082c1c2806906ae0d6c10883c10bce08d40358383075a080c07193590185038e2e285bd0a9e0d241a882e106b601a411a83571522038c4ff81050d0235ec4c78a8326411a06034873b173227ca082c069020a36da1c2c3d7070a19265608da88c3700b45bc43b784a21d8c3228ada870b0f5c10580690ec6173c2e2835b06ae0e142f2842b0422122430d8de31a4635a4046802b076e2a446428bf7080607ec1288ab10c9a2b6a1dbc0691ba2378c2e785bd06b60d240168b79076e116c12387988c370e142f286491a4e186c6b746498d0219643244681870a179468f8d650c3700ac30d464984160d6c1ab83850b9e0f5c2e280690bca10ac24482110ec616f41a883490206192420084071a2a31d4113802d16f2116c1238ae11239186e1c285cf07ae171403485e5085610043b0875f0c361a8413a868104a2082c10181f70fbe215c322864904421872340c20b04061d8c3b08dd51a4e00ac0fb87e3103e2d942fb85fb17c1186e10582030956186c693802b044e28e49ef461b870a179424484ab0802173c1eb85c500d210ac30d864984160d6c1ab821107ae01a43b185cf0b7a0d2456d8a91005a2de422d82470efe) (ReplayFast.packedGroup 6 0x1d8c10580e6820b02b45ab86490ce62b7c1c28cd881d702ac074884304a219243b180eb04163222075c069152103a64218b570c92038c03487630ebe0d6c1ab83510692101c0828c7f12022a2c0b0840d19062d8c41580e90c32185c55240e994ee0e0453c40ab81d602ac074884316ae0d8c32480e300d217142de835b06ae0d441a480150306023c11c81b5080e1f5408289010392152c63f85350d6507265ab85cb06ae13b49b380ef030a05aa0dac0e316ae0d8c0748015030607242ef835b06a201a4047823914ea210c0758251015619243b181b526ce221c077870511d231ac67f8229041506d60558b5701d20d8c00a818303922b7c1ad835100d2023c11c884301d6094432487630b8a16f42a586b32502082c11481b484170e1456d41c98ebe1d742e285bd06a20d2432e41b58c92210c43d8c9083072d5c05585cf0b7a116c9b383490ebe1d742e283510e3103ae05580e903922d5c2e78649108616f422d80eb075613cc43d8cbe81d72d5c2e78649108616f422d83b7075613cc073c87b1be902ae07480ad108619240738cd9015603ac0e483b7193102ae0568cd9108619241ad8349080e10046338ccf011e142464c824719a610f432c80aa81d702b407480e719b219242e785bd06b60d24075808f1932116c123843d04822c5a075c84304a216f41a480e901ce075c03487630ec217141ad8351047206d4249838281d303a405686491086162c357887b19b503a63af875d0b8a16f41a88349024a1c62056c84300d21d8c3b0875f06b60d44056820b01d2306430b823515e903a61eb80e90c92210c105840107f602b409d8b5706c6038c03487630ec20d6c1a886130c32301457785490472177c07589011ade13242c585dc81d704ec1eb8761015a03a43b1820b1086184c602835b06a201a430c8aef0472192420085cb06ae060c075817518823154264858b17850f5e10580ad0276210c1eb8b5701c6172c1ab8aed0306317c0ba80eb8ec61d843af89890c262632074c8430416313407486b70d5202b409d87610ebe0d5c1a480eb0c260a9c5c340eb9086082c62680e90d6e1aa4056813b0ec61d841ab8349054e2e0a074c4d504160fec056813b10860f5c5ab80e30ec61d842e5835701d2141426b80eb02b22e2c70189010cfa37740c18659131103ae6e686af1b9503a61eb84d50d6a2d5c1d58843041631342c38649080a101c1ff80ad0ec21d7c3a985cf0b7a217442888ad0efa1d0c19c8321063e116c064810d01d2184c59e80eb123d03a63b1876114e203a448d46b5985a30ac357c7610eba4cfa33ec4850cf9162e3af875d0b8a16f41a883490e32126c3bc45498b9616f433b8a9e899302b42e785bd06b60d2422d824715110ede21e8b8e870b192c3268a8c867b0f5c47b420b815a0f5c5ab80690ec2173c2e2835b06ae0d441db842b046a082c6f08ac510562b4c1e08211070a29ea105c13b015a082c2e785c500d20edc2158b5701c61d843ae85cb0b7a13241d483a7067a142424a84f90ce61b2c5878b568a13173c2de940c89930d5c5ab85cf0b8a01a41db842b06b60f041088351015a082c11a84c916ae2c3c0ff44c980622d5c2e785bd075650345ab83ab001e07f44038b7701790ede1a8835b00d2210c05687630ec22f8411a8508870b378462f82051a65082e42180690ec61d842e785c506b60d44217823d070507be6fa806906b60d4411a8799076d02be43d8b8a815b082c056813b07ae01a42e785cb0b8a16f41ab8349155e02bc0f7842b099219b433784f9054e380c1c286ae8993038c3b0875f0b96171455341ef96ae038c3b0875f0b9616f41ab835103de0a141d4869f0cda13e2057c58b04162abc05787610eba19cc50a86ca815f0f5c32480690b9e172c2e285bd1c0237342a480af085613246bd8385095a2f5429a8d0a815f210c1eb864900d2173c2e28a8b006205846f0842f131e02bc35a458b841604ec1ab8349054e162c0b081fe8b170d241ab813b054e2abc2c580ad108601a42e785c508561efc3558b8a8f7f17142e584c9027616f427c86af1b964afc52a8bd302922dca357c6ad0d5e2dd21aec00b16ae172c2e283a9094a0e04269420b8b1602b409d8b570c92173c2de835706922ddc1ae87bf0416039c4798159054e1de424d83ab0866116c100823f01d602fc05e83fb0fd123ce09d80ad0b162ddc1ae87bf11e6082e1eb86490ec21d740468af91a1624cc6e6894504162ab41eb8dcd15f219245ab820b09aa0eac21988651aa9082e3248535011a210c1eb8b5701c6173c1ad848f196a3274424843307f62bb494180bf0416048430f821a928b0f5c6e6864916ae172c2de84f91c060eac3568433196924ce5c883d716ae056470186af16ae056432483d7011a210c3b1875f06ae0d240e882a71aaa2db45b586151711232e4fc8a5703122e4a3dfcb770b161efc5bb835d01ce162c46588f386a217143af875d0b7a0d2438c48cb8cee1de41ad835100d208e42e785c5085e210c32480e30ec21d7c1ab8349092e0b6c34e8395051204144748ce11522339413d8ab88ef31d7c3ae835106922c1a1aec13b015a162c5bb835d0f7e124e1ad835100d208e42e785c5085e01e44218b570c921d7c3ae85bd0ef21c2c2a58159092623a42038c910d5a232a474c7630ebe23744748b971729))))) (q (q (q (ReplayFast.packedGroup 6 0xb0415c81fe80971eb440f8771026e012c1ba46d78ad2164436b482b8a6e123a407c24505b508ee03780750906248211bc237069a08ea403c07500de145424180ea8cc3095c238866089ff0d8c1b2847708a9073e15b851102f6073c08744fb89fe16e427d47e986c20d8c2e885cd07951f6615b86d88faf14dc24647d58a36144c1d447bf8aa2153c2c984e707551e662db85c308b51e56245878da5aa0dd23bcc08f048a03d419682008ec7024c22783f48ec318649fc86688ebf0e9c1d5851507a11d7612f84630c320e9a3a9c60d263d0a8615082008e7f136c245473d89720dd409b87198f5e2082382c4770cc91b5615e81fe8d9f1cc439b85b70ada1d4438846c587a20ea235dc3350b46076235ac56d0e691ace1d783728d5f1c2c388866f0e6d19f61d383ab02af16440ab467988060dca32ec5332739194e581871e8c931e5443446478f8e20ea30cc4810cd1185e2b880ea8bbb13cc0b645d38b3e1d3a2e7c2ff0179172e3c688208b8b0ec41b945bd8b3e1d422d8c17500b9162e29984d68a93136465a45258a8e4e9a0abc51502ad142621e83de89af0f7c981848e857f0afca1786e70d762c2a22cc81b106a4dca0edc415077e03aa0b3c32d0b42116422d81db08ea059c1d444c989720dd2244c48906ed124e042877489134b54246448787f602fa231c47704be19a2206c4810cc90ffe2ce81d487c7144c1ebc59901d50ede2a383f6870b10041254383805620b21afc08f022600b430d80bf06bb0c1c9ac435b812618341fb4357857e1b9a1a8c5170dc90d26289849109f10cf62d585af0b621bb418a941c85ef0494277867509490b9616386e685c7159c44f92fb0e420b640d442b1856219fc36c42ad8b3a059c19681d6851b105ca18428b8a4a0b240c242638a4a0602128c4f30755086611493f1183650d2105c5250dcd07be4a38a7f025a26b20e8c5470cee0fdc00784a6839b109c9d941b58ad615c42534183818a02fc131812081c300ec3cb87b101c236040a9406780ce2f220acc0672769055e033889c820b019c231410380ce4d02075c0670ba503a6033835e81cf0b8c1a082e481570a341a5828a80cf02ac033860d1662194a05bd32306e901a6113888880cf02dc033866d0ca5019e1a8834905ba23dc073806701d603a49bd88f701ce019c07580e900d21c5416a8d4681d701a41058de281d3039c47b806901d22c7c6f340e981ce019c075848511ee1c540ac40e791ee01a43b1875f06a20d2416e810301ce351c16a80e900d2039c47b80b70ca6351c16a80eb0cda379c081835106920b743b187610dd64b3c3228bb281cf02dc329810306a20d2416e866d11ee02ac1ad8157020a1c542f884870ca2364407389171635055e3228102820b074447b81030e7e1cf41a88349016e194c16e80eb090a02ac3b1875f06b62ed4326864b0cb22c345cf82470192113c0798a4b020a1b1415281cd174d04163af876117721aa43ae85cb0b7a1b3c5b684f7055a04ec14e81d30fae2012081c351069202dc32982dd0cda23dc03487630ec21d7c6f18df11a961c5416a815681d702dc47b8069020603ac3388675030604146f1873b1bd1060e10c8dfc820b040c05b80eb0cea23dc0c182d506a20d2416e87630ec21d7c38a8bb9176a04146fa86d51ba9060e0da8d4a81d7040c47b8069016e0d441a48dbf1b86060c3368dc705ba34fc16a80ea820702dc47b806900ce040c33686751b8e1c546df4103816e23dc03481031ba237546dd8671163d040e1a8834905ba040c05b88f700d21d843ae81ef0ce209446a38de71bd20b5436a8bba84a3019c081865904171c546f841ef80d227fc6df41c9881221ca0dac73b1aa1060e33c8dc282cb1ac45364161831627c20acc06919f623dc3ae85c50b7a36fc2a68af2816f01a405b8de31a8e121c03480b719f601a405b88f705aa1d843ae808916f60a443658bce81c7307424640b781560d9407185df11ee02dc1a8834905ba4a2c034876306b6352c16a8159046a2b2a0acc0b7015623dc0ac8d4b05aa0d441a482dd25161d743098489159e2b1c37583e71591056605b88f71a960b541a8834905ba1d8c3b0875f02af2ed45948bb8816f02ac1b280e30bbe23dc05b852701560d441a481570dd6040c12883e305ba191c513415791ee02dc53080ab0ec61d7c0ac8157176905663228066820b196445540b791ee02dc1a8834905ba03ac16a85e91a8503ae38a80670ec61d7c074c645176902de3b0875d16ba194c26a88f70ec21d743658291016e353c9b88dc702b217c46c840e7952e040a05bc7610eba1b2c14884d511ee0a9405b81590bd223b459240b781c6172c2de891109ed02be01580ad85ee0dd2055c33d0c92210c5ab80ab01ce02dc0ac80ad015e210c05580e716ae02dc0ac864910f607ba056cb570156039c05b867710860944056864900d21d8c54580310cfa203c548835d09da319c203820a81cf01a42e785c5085e00c421540b78156192407187610ebe172c2e285bd01ce00c4265854b01d202dc96e85cb0b8a132c5428dc71a0614d45ea40b78b96171426587610ebe0d5c1a8867b0fb20a3c5ec80b717ad03a62e285bd0a9602ac073803110861924034835b06a205944b58535046a1aca073cb45015603a442180eb0452210c3b18adb04a2041442182510c92) (ReplayFast.packedGroup 6 0xf340208ce7113b33ac1d88c3890a307b40f381e910a2030a444c0bf10a30f8407b48438112326a407c80f1952020c67648278006208a412c27b10472f74138480f8116021c64d47ef8be2329a3f3c3b100811f3613d827082b7079c0f581251219042e046808919d9032e6bf85f11b8102de2e685bf0ba2171c65284af195502b601587ee808317340f681e703d2171c0f580170016210c411802d0082235446388e3025a04ac48188f909a61a4c34c867b1212242c15b851105f2159c05b815b120e062c0d48ce71872337c3e680ad2672081436e40b783da079c47181eb118e07a446a8355069e0d641a3816b120a05046648c37199a02b41028cd0808f0be438f40419046210c0f381e903d60104496893b008e061c67381eb03ce010449d81e9125a210c4118047030e337c0f581e7008224ec0f4892d1086208c023818703d607a4496801706aa0d3c413837510421ebc09b827b19c5011e0f581e7127607a4496802d0016002400b81ed019602dc4b681891872337c0858047006e03344a48cc5193620940b440b7802e002c01680cb03d6079c49d81e9125a02dc4be818b19be042c00481ed03ce0d3c0668c9b101e03d2085c10b000e04cc59b40b7819607ac0f3893b03d224b442887e7026625e40ad897b110e252405b8147008e30da443c35506b208423f3c355069e07ac3f3410b800e1f6c0f681e9274207e41fd82210185032e61f8d130196042c1658851199a4aac01b87ff000e1e1c02e820303fe0a4469a827b04d921460f581e9125a0d540f3834f02d6056c4bc882782661f9e142895c821707ac0f3893b03d224b44b6818919cd032e0f581e7127607a4496897d0316339a020c823005a210c0058009002e209c0208c3f008a05d466680cb021609ec69a410b83d6079c0b48291258a34d2065c00b03d6079c0208843104600b461f8175199a05a40278009104e17342df835503da0d3c2e885c71a6a0a1413d8a2d14fa032c0fd80f519490106004800b104600b44138017110e013c428812b11d2010444e88888083079c1aa834f008203344554041809e094c159810b0f3a1e843f380410bda0822474c8230012002c016882710a204ac00b8887009e0d540f3834f113a222409e88ab850a28b2428c0170012002c411802d110e013c413835503d20d3c4288c3c913b022461c488983da07a43ba8007274220843ed83fb06ea030c098822103f1221e413835503ce07a41a781eb015a26644d8888703f605a44ef813f050a07a44ea827b1995221e0f481e71332209c1aa81ed069e03d44e480cf19422146142827b13a9209e0f681e703d207ac61d8175009e33240b48827133226c40fd80f510a22722413c1eb03ce30ec0ba8cc902d2013c0f6812b104e29f451681fb01ea2bec428c0cf193d209e1aa834f0509208e421801706aa07b40f381e9069e0d641a38c731156208c471899911d22272412c1fb01e9208e00588ab104604f463281e903da209c46a8c7103d6079c0b48291104a09cc3ff881f108631cc00b812d06e9209e00581eb03ce22ac411813d18ca05a400481ed019a01146308c3101ea07ec03b4825801607ac0f388ab104604f4632816903da07a447b88d510a223a40fd89b0904722ac4218c73002e0d540f681e9069e0d641a3882311ee235463488e90322247c00348239156210c639801703da07a441188d5104a04b463888ed0efe1ffa411c8ab11d2210c639801706aa07b41a78359068e07ac4118c3100ee31b405688869047208c455800b002e079c0f5888902ea2094632891702d61ffc26a88f2904722ac0f681e9104e4ac441188e912362352411c8231156210c639801706aa0d3c1ac8347123f2444636491b904a23dc48bc8ed18e1244694d87db06ea04c40fb48ed825609b2474c1ed03d6080c0278077186122ae4218c73001607b40f381e903d6231c496893b104a22ac638896912ae07ec03b89491862011c47b88e9054a319447684d5075231dc26d8c7d0cea12942559399002e20741ba48ed802e4ba40a880cb0f66318441388ec91d307ac0f4892d03ce24ec47b882512d231c4474852700160d541a38c8f054e05ac26a92c318fa13b42f98c7691ef062463448258016079c0f5829102d2319447b9309104923de0f381eb028a050c49d4825801607ac0f3829102d231944218c73002e0d540f6834f06b20d1c63680ad118e24ec474814912f6056c4bc813303ee1f743f1882511e71dc406588ed18c102b6096812b015923b600481ed03ce03dc21983a3011a31dc2278c78915700240f681e71155056e2e685c702b523a60f581e7127625f40c58c68915708fc06780f518c12276096812b015a31b2444c1ed03d207ac46a892d009e26c4443c85103f607ac0f4892d03ce2664005816913be04fc632485183d2079c4cc81ed11aa00244284843801600240f681e703d207ac01780311862210c46a8999125a05d40278c65136205a40fd885181ea221c4e44843805e00c461888510406210a428c02f006230c4005800906aa07b40f3834f03d621440ba812b18ca05a414288f9145a29f40fd80f515f6221e0678c6090a300c4428484380620d1c1ac8355069e31b44218205190121461a3835906aa0d3c63681eb050a31c413d895c90870d541a781eb129204ac1428a7c905b0ed41d78c428583)) (q (ReplayFast.packedGroup 6 0x1ac42b3871e83cb07b447f825714ca2eaa088c88103da079c0ee81e9128207940c482eb11ce04442d385af0b56142c282851114c6299c53582b1062206cc19b874d102e095c38b474d8b9a079c15982af143628cc34982e4866f17341aa81e7115e228c3a186a90dc619ec3468a7c862316fc1a386bd0ea10ac60f381e9061e0c5451b8a29036504460f381e5031207b447382eb12820d540ee81e9069e0c4450d804f04a60acc15881b314ca29a43ad8471066e0c3c51b8a2914d6180c0d0811102561e84519933911fa1b7219bc2b304a6013c19f87a511510ac64a082b303da079c0c488e704a6013c17581dd0ba20d643aa8315067e06843d2811108e20ac2188c1e703ca06240f688e7128222040ee81e9069e171c3a68311066e0aac15b82af146e29ac5198a6514d211c451481b314f61aa43608a670b0e1d0c456885d14c229fe347873694f717341aa86e4945316fc1a38a0f8d7e1d42188c1e50312079c5078311061e28a40fd8a36941f07940c481ed03ce239c2e88359141e095c1584a0f83ca06243a681e705d622042e681dd102e228c53d8a33141e29ac172867b0d1e298453ec71f14d9283e0f2818903ce29ec519894103ba1d341758a6514d2205c451834f0b8e283c39b8699025a298a53dc1e502562502507c1e505d6062444081e703d2298453687bd0e3e19fc30a867b14662e8434d4a0d80a211bc454c1a102211d360f3875b0e2f299453442b18cd629a20f2c94103d20d3c2e381e5141e1cdc15886db8d1e1a344ec813114090ac62e3834f03d2079450787350e6e19bc0f389a3062622d44a085d106b228343358a0b05621be436d82e713b21a5c2ef46db83d207b446d82570a220adc3ac867b03ba205c44685f50db90ac60f481ed11b60d642e88941141a0adc3358a0b04ae1d640f389a3062622040ee81b30b1a0b3440b88af05371aac3a141e583ce07a44d1831312820bb40f28a0d0e260adc288829b0e161d5c0f481ed11b616fc0ee85d106b20d1c3358a0b04ae205c44682b10db61aa43a842b183d20d642e8866b0bea282a14dc75703d207b446d81e7134622042df81dd0ba20d641a38deb05361d340d9858d056219ac50582570cb24cca158c1e703d2268c2c6875703da236c0ee8a651416095c2388817102a223438b86dc85371aa44408deb0eae07a40f688db03ba17441ac866b1bbe282c12b86030c2a205c4d989bf111a1b64158867b174227620f2c2ed0eae1c4c0f381e913460c4c0f688db128222042e6835503ba17441ac829b0e1606cc6f5866b0dca1b9c6ef8a0b0d5219ec32c825703ca22a4457889f102e1c7c157855f13b2202e3498a04853716fc1a3875105da1d5c0f381e913460c4c0f688db128207742e883590d521afc4f0813f055619ac505825705a6202c401829a910316fc1a386e90e9e220253cc1ed03ce238412b8a4693df079c0f48a49031627ba0b0c1e703d2058253bc1e703d207ac495818b127129d60d087e494e328340c48a6a94c306242b38a6c9283079c0f481eb1282062449849d18eb20adc28888130db522062e3834f0dd21cd40f681e703d217440d98a510dd623fc5308881049e095c4e893fb175522060f489eb0b8e0d3c3748735175e159c17c81e7148a1634190875503ba17441ac8881102e22bc3a386a914e229ce3358baa94e307740f5897503da23fc2e6835508e2205428886e5175922060f38a450b1a0c840f5897503da23fc3aa85cd06aa077415582b7055e2da45d68b4d14ca2eac23886e513aa1aa43608ba30e8e2e94280888094cb17441ac866a94c3079c0f481b30b8e0d3c374873514a21bac2e883590cd619145d54a59827e0aac9a781d294a3079c0f486f10dda0592375c1e703d21bac0b0c161149528e61a78359046928b620c8031178a0fdc3b181030721289e04582d70a722acc39d88389447003c3068547076e12842b88a218faa03aa50ac02902660dda508c359069e07a40f68bbe940f17b44ffc5f1227127f62b58bf493f717a47c549f9874e0eac1d684d50f2927de11281f48d8b26ac36244f78b2213da4efc51f0309275616186930dcd27260418774938b131426380ea9363105c1fb4827844e209c10e49ad81121dd24d5c3a908ea0eaa4c7c21d131b4b5c0fc430386060a12336c66d1615262633986090e211e6e3cd821e930f20ac29b932c92fb0fdc23983f892f7182433787250e1d25e6017838e92db15ac21748bf80fe08a420388be92d71db43d592b10272063c13845c5803e17124b4c83b07bd25762578375103a4b1c496495780624ad24aac5db0baa252634e82c30d49251620c83f2927718349ee4933877e4d121f1c4730cee06d433b93a707c6129a496c4af0919248627583aa923f089495d81f90f561f8248dc02d2511245e146859307ed243600580be921717c46434909842207fa483c1e903d6253409689b6920b0d641a382469207171c2e885bf0b9a329404b802d07a230d447bc3b5008123ce47b88f291f3137496148f780fa01ec64d48f398c2020c63448e983da079c07b48e38b9a07b42e881eb00de01dc01783ca91ab07b40f388c7889e03da455c20300dd22266ab85f11ad921460f681e703d2002c4444843821601e40428843011201fc63485cd03da07a41a785d106b212d44288235083e182c05f8763005a) (q (ReplayFast.packedGroup 6 0x2914023861103ba07a44bd86af03661d545328bab04ae070c40b85ab0a16228c5d187230d1a2eba38bc1eb12ea0adc1578a0d169a29cc349871694e707ac4ba82b7141a0aac4ee85cd06ad29c633b85de94df17341aa86e694d719ec0f5897514d604ac5a64a6b86aa0d3c1444a6983460b3242dc72308d62c0a331c25708e2198a38dc62b0dd51b66238885b1779079616681e514ee011c4bd867b0c22079c0f486af03661b640f381e9132e0c842c285cd06aa0584375855914d21c6a0f2c04712f619ec16686110b9a0d540f381e9031e065435781b30de2160c18a81e513520bb438e8a69913622943a186a90dc907960f381eb03d22494346868f03c91b6e0f381e9059a011c4bd86af0366250436d8a509417079c0f48a0b031229a2532c5d106b219a2506c2cd141a2eb20b2c2cd03ce07a40b24a4d8b9a0d541a785c7025a04ac14484cd169128d695d87a9000d286e0c489d8941b079c0f48a7093bb0b340f381e916d228d40c589dc93ab079c0f5800b02d5274604883f69327011c304870f0e2222b63048631256d227601d92ac910319d427584a8853b04fc155829c9027182c048841f07ed1f9667a85ed19d51c7e97194348df3339c2e685d1113a1bbe1e680408d5f16fc1a3874e8d2f30e41da8cf48d2b10f45b84661856e14449af464d8e9e0cf619e86ef0dda29ba19eca4d1489011e02382cd99ea17a467e42b1811e23a2088c23f01e9011e0f48111008e06540f3818f14ca2694440834f0b8e0b3439b82b103d20444023819503ce063c2e3834f0e6e26a417685590cc207b44668a65134a11c43ad888103ba0d6419e8811113e1c8430a82350d350cf60f481e703d62494282851113420c444d342cd8cc207a40888047032a07b40f3818f119a29944d2847104ae1d6c0f589251102077433d82cd13521564176871f1142217428585050a22267c4d089a70d260c444ca81b3055e0cf2166c66103d20444023819503da079c0c788cd14ca269423882570eb622c40f5892503ba0d3c2e387350cde193434786990d2e269c4cf85df056e14442aa86f910ba06cc18a82cd067d19362e3834f0e6a19840f48111008e06540f681e7031e233453289a504ae1d6c0f58925110207742e88359068e265417382af0d2a06cc35783150c1a0cfc40b87a5115e1d043268993048e03243f28097085e08e44cd809f0d351a560f481e7132a171c1a78735116207ac49286f90d1204c44cf46618222011c0ca81e903ce063c45881eb124a16fc1a785c7068e15fc2c185310a5a16044d081b3133a1d443a786c3116618342ef870f0e6e1a5434b81e5933e04c44ca404783da079c2e8835903ca238445685d106b219ac0888a77008e27bc28881dd03ce07a40f289970ab6204c4e881b30b06217443a81ed11c2291c4ea86450cc127560f381e50222011c4f785f5148d27460888a77008e27bc0f381e903ca265c2ad85bf03ba17441ac834713aa19ac3a88a470d5217d44e848a985e622a24eac11103ce079453b857f0a6214b42c08a43147e079c0f48997116e16fc1a785c7068e1d443a786c31166183438785df0e6e1a5c47e48b38b7e174422a84eb1b35011e40981e703ca04440f488b313aa011c2bf858314860c440d9481383ce07942e883590eb6204a4eac1e703ca07a44cb811114ee17342858a4113aa23f60958a2a9167079c0f688e10ba20d64456c4711025011e08881e703d207944cb855b03ba21744508046902719ac52340478222079c0f481e5132e156c53b88810b9a0d54023867b0dcd011e0f381e9132e0d3c2e3804714961cdc3468339825a29020f2c11114ee07a41a785c703160ce439b81e513de1b66346868f13d21ac609889d283cb07a4088818b14ca27b42c281e703ca06cc3aa81ed11a611c42e3834f06721cdc33d87350d5e183453b82b70a2217d40ee8d9f0dba14a4409433983d204440c58a6513da079444082b18e1637ac6fb86591bbd07960f48111031617441ac81e50cd627b20f2c111031616fc0f483470ea21d3c354833913de07942ac89f10df20ac20f2c11114ee144415b81ed03d2062c469847104ae1d6c0f2858503ba0d3c2e38359102a217444586d90cf61cdc11a89c286730d1c0f4818b14ee0d540f3834f06b207ac514831113ba05bc09f8cd519ae196466842b183d222cc1a785c70ab215544f889e90d121cda0f2c1ed03d204440c588d314ee079c19c8321037e06ec18e83190366271c4ee8a65145227b44f78471039e013c0fd89ae822304442e8835914e607ac088897503ca2eb428882b7056207a44f581ed11fe079c52281dd04ae11c435881a303851ac60f5897503da23fc0f38a45037e06ec18e8319039e2c245b48653809e07ec54341c3838611c412b82f1834a20520e1c2570386070419f87a514e90796158811103d625d40f481ed11fe079c52288810b9a0bc40f282b305560abc5438b69169a29945148bab036611c42c682e503d625d40f489eb03ce29140ee867b0d261a3c5d186b10ac2142c32942b1822217441ac875b14e5079608887a105e207940f5897503d227ac0f38a45110217341aa81dd269a227c0968ba305621b9a3d0c1e7148a07a41908319036628a45b442f183d204444f581e7148a0d3c2e382f105f22d3453f86b08e2f04b45d145af8f4a2832158c67b0d1a) (ReplayFast.packedGroup 6 0x43453b80470b9a07b40f381e90b8e23844cb81bf03660aac0f2846b08e228f4523862f0c561a6c385809b192604b421384d3148106fe0f381bf143207b447081a7021a0b3402385bf068e07042358471147a291c3a8874f0c4218ac17841c194ee079c0f688e1009e094c0f489970c2222a443b81c114ca291a0e0c603177906fe2e88359037e04340f381e9132e156c0f688e1034e0b3453b82b70eb2011c30881dd038206cc0f282ab08d611c42328a3d148e28fc317862b08c61a6c0b08a2505ea1c8418f941a85570b3408681e703d206cc0f28583132e156c0d38a770a221d64023861103ba0d3c2e3885d11421ef40b087330c121c4433b8a4c83cb0d3c2e386e90e661baa0e7c05108de070e45485b4838304340f381e9132e156c0d382cd14ee14443ac81c103ce07a44cb81ed11c217441ac81c30cd2291a0e1c35503ba0d6423885b51152010c10841c183ce22dc166810d008e16fc1a385310a5a16042bf8a3f14861d443a788b30d861b1c304870f115a0d6c4828200837f19a453c41a7821a0b340d3818b03ce063c52481eb127206fc0968a410d2623f20dfc2cd021a069c0c781e7031629bc52441a7821a0b342e68355034e079437341bb89e60ea20d3c1e703d227bc0ca89a6821b069c08682cd03d227ac0f688db04ae29945054191837207043d1817a821b079c0f481a7021a03244d181ed11b6033c48289ce82cb144415b87b8821b04340f481a713d60b340f389a3062607ac49881dd069e171c0b286e9059e1ccc33d86af03661d5436d8a0d0a220adc3e99339032105960f581e9034e24c40f688db02ca013c4d98043110d06463ec85eb0db9059608681c303d2069c4f581e713460c4c0f688db008e17341aa81dd021e1e940c881bb141a1b8c0b2882f12f6276461782e7067d06ee0f481ed034e236c0e181e7134607ac4988355068e073c09d813f054e27820c8c1e903da069c46d81c3021e1e7445287a513d6079c4d1831303d624c416686a9032228340e7813f028206f44f08a090e861b1c0d94191821a07a40d389eb03ce268c18988b5008e07740b28191067e0ba417389bf13b2189431981bf0d72177a0c8c1e9034e27ac45a82cd008e079c3ad8755185e282c0d986090dee18a42ef416583d607a40d3893105560abc4f089d9145206fa086c1c303d2069c4f582cd03ce268c0c8831303da236c0b282bf0b4a158c2af88cb140a06ec08681b30e160c44222810f0f3a0cdc4528aa8888b07ac0f4893103da236c028804d008a27d49d0833d86f235e219bc1bb03d2069c4f5816505da1d5c0f389a3062607ac49880470c2217341aa81dd0f3e1e9444f833f0e3a0adc33d86e314190c46086870b03ce07a416682bf0376069c0b2855f140a158c46589a303da236c02385cd0b7e17442e380c90372034466e8a0108ba116c0ad8417099504360f481e7059a059415f85631196069c45a85bf068e043450085bd0e9e19cc4c9410d83d2069c0b282bf0abe28140f382cd0ac6232c2d289eb05da1d5c0e189a3062607ac49881ed11b607740688a5913c228a450682b70eca1df4422810f021a010c028809713ea2ea45db83d3072e111215fc165057e06ee37485bf068e079c0f482cd02ca069c0dd89ea857f07a40d389eb05da1d5c0e181e713460c4c0f58931059a011c30885cd06aa0774390889b1142228c452881705560adc15789e1141a276451481b30b1a1d0c42e86a90a16202c37141c383d2069c4f581e713460c4c0f5893103da236c45a82cd008e18442e681dd0b6616b423584711196282c31786210c5605944e181c30e42228c40b82ab056e278415f8a0c83870b342df81e703d20d1c37481bb8dda1d3c0d941a7859a06ec0e1831105a2069a188c1ed03ce0b340dd818911ce011c0f4875b0eae282c536862b0c5a295c061809d1841070e0f681e7059a06ec0c488e7008e16fc0f48347049e095c34d8a0b0c4618b40e1874f0ea20bc6339870e838707b40f382cd0376062447382571416011c0f4824f0d3618b40b2870b067a0b4c6a941a783ce0b340dd818905d625040ee81e9069e171c0d385a70b561414285851114ce298c50683110e9a06cc40b83370dd229443468732834f079c16681bb03122504023861103d2069c15582b7055e28dc5068a33145206cc0df816514c229443de889b114a070c2c38a670d8229ea0e1c7430d5229ea0dfc0470b9a0d3c2e3882f0d1e262439941a783da079c16681bb0312239c175894103ba1d949a6833f107e278c2d781bf034e0bc416681bb0312079c52780470c2217441ac81c30cbe19a450541c38b4a03240f382cd0376062445c81ed11ce011c30885bf03d217441a3844314ba116c22e83d30c160e94533858703661d3c3a886730e1e22b452b809d0815069e0ee81bb05d64d340df881711461d943be81ed03ce0b340c488e7008e18442df81e9068e069c08685a50136027434d88cb0c6e059439086e90c9906fe0f681e7059a06ec0c488e705d6011c30881e908d611c44658a0b0c5618bc0b2869b01360b8a0d3c765102a1df40d3810c837707ac4ba87a1141a14443ac871714d207b447f81e7148a0b340ee8a651756095c23881c3037e06ec18e8319039e2c2432989dc8acf159c39147a18b9a0d5437382cd0f421c5c5358a6903da23fc0f5897503ce)))) (q (q (ReplayFast.packedGroup 6 0x13422aac5fd0d09154e3ed87f72565154629a808b255d1346a0f8374899f13442e084ce8a930b54296453181120b4c61492b28a5b089c4c688268a570a4436986cc8a530b4c95945058ffe149c40f83f707f621e227fc2730dea0a4439c86d088e3107407544658a9a0112222c2d70a6e4b321ddc4b91fa10ede048854704ae204c20e893a8693149c19d433f87ea0cf633e83f886770fec1fb433982724a1c19bc19f0442031218fc3fb075a4e8218dc84b09190c563aa831a8627078c33043118042247a175c0850f350b8e17582e2843301fc10c42f5812228b2179c08b0a910bc6018890285db00ac48841db877a076a173c07f27e105862398160825f19c4097429d86320a72168c02313ed0b3e20b8916859b003c42842c9805a0eea15fc5e52759069e2f181a6855f182c4d842ab8126231a14dc1250d410a5e048894484c716441a442578c1a0eda0e8c60d03a1093e04988d48493167c27f420b8a420b920f2c2c9041507362f181cc839f0b2413141c38a4650920e0c01f076a0dd20dfc2c50301069e20b8900832317b47c3416584f607da0b0c5c30b9211d41c8838f0bca1332097c4c3094a002c9a2410f8aa616dc2a8410d854a0802084c56d0e65014628e86e6809b0d4c1a68284808f032422e40458b7e079c0f48347008e0b3402881b3008a1d3c3a8860905e101160f381e9059a01440d9810d008a06540c780470212013429885a90b4a069c0f58925056e07b446688b10eb218440ee86af0c121bdc45685df133618cc34d809f08162104168810e82131ba4357404d859a011416881e703d20b3402881b3034e0434022818f03d60654492851111621d6402385bf068e0424097869b05d201342ac85571352266c456874e809b228c30881e703ba07a42da8721009a26a2097c1e903da079c46681dd025e16d42358471133618bc4d2412f83ce07a40974109834e0b340868045031e079c0f581e9032a249415b81ed119a1d6402381dd021e1a6c084812f8ab2155c4d486371335042616681e903ce0434022819503ba069c3ac818f03da23340f58925056e043c34d8051036622c402385bf068e04244d486250c664adc3a7410f85d2093c40b4109834e0b340868045031e079c0f581e9032a249415b851103da23343ac80470c2207741768721102e228412b824f10ba269434d846b0c5e266a028c1a7059a0434022818f03ce07ac0f48195124a0adc28881ed119a1d64023861103ba1bc42c1831500a226a42ac82ed0e422284451885d102e11ac238824f13362694317869a80a3011418a810d0b061bc40d382cd031e079c0f581e9032a249415b81ed119a1d6402386110b9a07742e880510aae15544cd899f0c5618dc4d2869b04ae0ba433188170c0222bc4cc87410e860de432586ad079626741d289a080a3011c166810d008a063c0ca804d062a160c37881a703ce07ac0f489250a221d640ee8783114a0a6a026c1e903da079c466846b08e2266c31589a4808b069c3ac810d059a011c30881ed03ce07740f48a770a22043c33d897b008a062c2ad88e10d5e06cc2c1804d00a211bc0e7810910ba0cec12788a10e461a6c3168160809b04340f381e9059a011c087897b008a062c35781b30b0607b4470855b0cf6069c53b85110eb20774026846b10ba222c0b2404d821a0b34022818b03ce07a4023810f0bc225ec45b86af0366160c2ad81a714ee14443ac8a3d009a0424310812b145604b42ef868b148104260f381ed11c207745238a7908e2070a026c1e7147a28ec2e685d100860f441bc8338808b011c087897b059a043453b81ed03ce07a44698997032604bc028804d008a279408485570aaa14ac4f393a1067a27a2084c10d059a079c0f4899703da234c53b8047021e25ec35781b30642161433d81a7056e14443ac81dd02120644445888d10ba205c235847113ce27b4317862b1385064628881658d561f62084c1e903da234c166810d14ee04bc02789af03ce265c023810f12f61abc0d983210b0a069c28887590c22077412b824f049204244f689b9138e1e0c42e862d100622840b08745052d04be0f381e9059a011c087897b0d5e06cc08689970b0a07b4469867b034e29dc15b85110eb218440ee812f02ca27b40c8833b049e26e4317862d13ce216c0b0419183d2077453b81ed11a6079c4cb858502ca27b4190819108d6070438d89e682cb095c2388190825f079c0f48997059a011c087897b0d5e06cc190810d03da234c53b81a70eb207742ac85570aaa14a429581e502c2279c4f48db513da18dc34c841704ae26e44e98d7905de04bc1bb8165104204f44d6410f83d2043416681bf031629dc15585570aaa27a41578047059a043415581bf031607a42ab89e70aaa27a40f688d314ca27b40d38611021e03240678905138d0abe0f482af13cd043e0f681e911a611c412b85cd0b8e043c3d28875177a1804269837913c90abe0f681e911a617342e8804300a24c644f242ab83da07a408682cd037e062c4698a6513da16140d38a770a221d64023861103ba17d436c429783d20434166818b03da234c0c981a714ee0adc026804503f61dc44ee87ff027e09c414b41e583d215642ab81610c56279a0c8c1910b6a0bcc08741c183da07a4469861103ba16b423589e70c5e18ac4e18161102e228c39041bf859a) (q (ReplayFast.packedGroup 6 0x175441788878226002c00789d1110e0d7a2c2d3510b09244674085e91d09241600d83b10991240e257837491ff00fc26d85808fb31f642db85bb0b720d7c463837b0795231e089800b118d23f62f6921a8e7b0ec439e48e78bda40c2470c53501160c6a46dc5ed209123562f68e2891a7022c29a857f12d1232e11a879c918f0b240dfc1bf00e50966089800b001e096430d475b91721d6c1af48b98b6e170c22a48b7804e0a0c25c81370e3221e20c0c18100dd22d68fd85e923ed22ce044874290eb003c43a48b19406206a456c5f10bda48fa454d1c90bd2472a452c1751295228e2f891ca911b17bc921488b8be248fa443c56f017d22162f8925090eb044c3ec859701ed216e01b8857a5264a62428c5e92081212e08282c88b9712bc0e0c02b040a00dc0ba83b50382172c02e4845a41621062f492148fb3003c3ec482f8832107c2f3481d8962009c4e88527091a211c3d487db0673002c00782830671205e2f49210901717c489747ef838200dc99147d982264a5c07b87d38662075a3d1c4af0f451ef650387b9a2261e962f491168f47003c2ea848987f20fd429383fb09111b3e36793e08f434fd440d40bba6b202ec3d040b5a6b202d43d0c56f13a106060be81810f3f148c039479d817a03042bc9358815f02ac0574429885203aa3cdcbf907091e363f1878b903e4a849dd8b648f07207c964877da7de0dd23bdc4ed07511d96048841301d6111c1fa475b88e610aa3acc44d08251d56113808925211c8e0f481ed01791c6e1138bf68e2f1e2c3f146c7807e1dc2314c02b0c5116d623f842a8b4b215c3ef43b7a582122a057c0af0abe16941db86248b67108c08c80c087770b4c40089ad029609ca1dbc7170e460eec25585d70b66129427586c709720eda2d9c3bb0dba00ac25585d70e3616cc95084b91f923f5c2da852709361d3667486828b6b128427585eb0d8d16ce33087e30ffe16cc2da46dd8122107c58988130a76111c22686dd01d6002c24d83a9078a060c9ac830b060e0d343b0863e8e8b30a4138474387624e823a0c08905a6089c397cbf705222e22388c2d30a591b1e25c8fe68603175c2ea86c70e221c1c18093108e4712e47bd471d86661b2a238c32301d1104e209847086bb024420983f508f202fc1ae80c08e3712e47d046c38122126c27183f7083a1b0a38bc4b91f190eee25783ba8def0f0c03846af86461aba378c341069a0d2c15389088db7175c36d46eb8dd61bc44ca818f14651bc60ca8a1a8dd7274c5a6818b14551b8e1e283a88dbb17642eb80150db203ac36dc4e10faa129236cc2f1195d1b4e16982708d8702441ebc3f912fa0f5a360c2310d734c4416d86af864a0802356c5b70b72134a355c20f03fd19f641083748b5f2d2c515814112b514ae15e818089a312942d784a8876f17ac7eb4191832217bc2f58fd483233f642f48fe2815f06442fe83690bae169426883b70a561a6435580af024a13b414d84a50faa16ba057c52b005609bc14881ff040607dc05787e110b219f47eb8f6b27223f62355c02b0ffe1fdc40f885510f20dd41fd83ad0cfa0e9c2318fd68d333e6c2f58fa28cfb17ac2fd86851fcd15567ec85ef1fa914ae29585eb05063f5a295c2831fcd134627583a9075a1344015866106ea02bc410881d0406200442c81ff052209bc7d085551f3513462eb8f8d1efe00a4268827f10422074400885904de14ac3424661850609ec7d045b583ee05941418fa08b5f15a426943b79f1e17bc7c5430f85a64a12111c221018106462d783b703221a6433086a9050600ac2da826f04e20a4418781ff0402080c11f81f7015e1f8c3ef87e10f5a4a0c42c813702721a1c34282f90eae17ec7e18313011a088c10d45b5850600ac3ff87f70f5a207c3ed85b5026e0dd40fb8fb502e60eb410193db0cf91a860fb8ad10fc11a6e3f78cb68d333e542f88f9e8d1f15b439743b78b5e17f40c88369076e184458988130b2614ec141868f08b919863308fbd0bd63ed2347c5c908ea11e423b84d316b22d4447d85f711091a2e118822f01d119f62f683b11c3d198e23c845c876f06441db86631f6e17c47ee4663850600ac33185d513a214ec397867d0a5a0b541698f7c8cfb039c7b98fa50e2a0b645a7466387f621e441092db044e4a1a330c5f10be63f8a2fec6250bfa197e7e785e91f99194e96d88010c01193620f875d0c7d18de29a8b33091a0eb43c645fd8bfa18da325c5e91fc117f61b485e70b5a00ac141864b1042207496d880110b207dc34282030bfa07fc5c28f9a8c970a0c015887906ea0fec1d683a9074e135423188470915118e3ed885503ee07e4343820304421c4c0fe84630c7d18de7f085e91fad18be13e86008c5b3e6c315c5e91f3d18a63ed929b10aa07dc1ba86070d0918962fa85bc8c4714d416992cc8c4314d41ee46038fc61ffc300c5b303ed17d62f885ed1fa9169e40f92c90b4d16f67da85e91f7116d601587db25364d9415a45b38406504c13745af9f7617c47f045ad9f1616ae2f48f86832306447c145a98052213c41085a789160e6c1ba45a586d2179a1dbc0910bae17541db854707f225f42cf845c8b0b1f8c0fb45838ad215c41fb45818afe213c42f457f81161dd22b1c5350d05157e25c8cba8ab717643bd43e38a8e095c1f183f88ab315a407545579042) (ReplayFast.packedGroup 6 0x17b48c74a2d8bda407a515c283233128a61128bf6941b089494349ed854a2fda4d4c4af134b22cc4c4c7750b51256e03e82831469247603e8774922b1ea43fb49058d8e0b4c4fb48b387420e743ca487180de21c403a41c98392281a43bc13b024d219e43385e31dca14a479348679dda14a47ab48279e423bac2f285e305a63d3c7a592b304fa209a425c5f11e4907260e48023008e17c42f68f4c907b418c7fc8ed704fa0b4c1128822905f3fe42f08ffc8393072404485ed0be2011c2ea800f13ba4b243b883a1091e149c1fb83fb011227743c98f4d044a4a3239fcff71dd601fc36341c98bda17cc02389dd0392435c77582a5044a01fc5fb41c9808e4b242f681c90e7e01fc3b886c707424e5482d473f9e9e3b54258873e839317b42f285e1105e01fc3b886c70742415c0e49030905f17b479084af0b4d2066112880ba86a1e3e49a82d08e7b08944f645c5939e3d2a104c8670fc617b42f8820884a709f430142098eea001c410878f045a10240fa861d16ca171405382531736082441e88768cc71024359435d80fa1dc210ac821017724b41a48878816b12bc2d440478baa011c2f285e30832256c10a80c910960d7405a4047808e02ec4c64047808e02ec2f68027220918960ce87c50ffd011e2f68046842b0e5c4d4404781761894023812523aa4284818827f01120b4c01f874481bb022450540478176011c8e440bb805217b405d80dd024a085431285d521223e6c8c8901f011212e401f8775278620841fd8905110e399a05dc02901ba085431285ed007a02143b38797024a17540078a0d2122407c25c81b927860fec05d433b85b2247206ec047042a21d205dc3f5017610cc06e42cd8baa003c0ce81970a4e0cec50a42158c4a0e5c33182cd122e0fec20f880b024a24544178215097209fc39e837705a6206210ac27d042a00e401f8e210e2238aa10ac4b906ee4f0c41092db10024a1c10a92b2905f24544178989210622cc72c4989905e09ec4c4808927424a441d882271d55262686e8e45139e4b942e2482f807200fc717480b8c4a0e5c33182cd07f6245c023882f101609f401589a5103e180a417d1311d3a00ac01c83b12742022486546639312189441786629313011c312898904fe28a43ff89dd04e20b4c83d4a29805227d601e89f4944b009c8754a1b804e4422506c5f1233d1cf67f6873d1c6927b613d81f8934b00a4a02488b8be2491a43ac5f12309212e02388ac8e7300fc220824103720baa312ca070bda1892331c3970baa003c4e883f5059a02ec2a080c90cc51b0e11f928482cb009c0b24625872e222c4f68625059a268c007800b0bc2284420e83fb024a00ac36189a71cce22cc84846c3801e002c2f08a11008e1b0c2a0849b134a104c39c884b0bae1b7c36446c3801e002c2f08a110bae17541fc8451082612f425086c3109717c42f9925e883b107409285d70baa003c43a83f908a2212a4f6c9ed1345212e20984bd09421464425488b808e222a42dc01d10b5269e01c89a6934b149c0158a0d0a8e269486c8a198e82496a4d2c02b134a0b5c37a889910021f324d2c9a521a1283686287412479282e113827b252127ce4f9821e93db17b42f0802b14064634848808313da282611387e30fe6281649e92a6940700f450046d38ffe1b4a500c9f513b927de3f9821c93eb02143b849ef8016003c20e89d10ade03124f6c03d164d279e8ea85e123a1278e85482d322c120761698027073709ec29640478baa0e6c20c8bc513a2164c242800b02c20e5c023881c93c3009c4d249dd804e276613d8602939f009c13d9314938f080415d81fc87370e6c4d140dd81fe03724c3c2d7130d209e3fe8826938717944d149b3807a27223cfc27f0da50e6e2ea839b13a2003c1fa8593072e1e7c06489b2937f0b4c10e49b9854a1c6a4d9c663017521ce2f885ed21a51e8e0ff940f03f90e6e1fd83970f3e00f42f885ed140e0e6c01593a10106434a3cfc2cd0c4a281c3cf802b0f451e7e228802b083e0fec2f885ed24aa374c20982270f3e3a8401c83b127420224869479f8016044c1cd8a8304061e7c037439b873621ca4d4c82f059b207416685e5134617844d449b183fa26be10082bb042126a600785f10bda281c92a918f247e00ac12b9261134b09ec2a442cd903a18942ea89d1059a245c4d289a9001e17541fa84490b26002c2f885ed140e268c91f925d231e178c0928257092e14ec055827d24aa4164930868f071e03ac0ba87150a46259a4d4c5f10bda3a824d3c03f1c4926962f885ed140e48fc92e8ea1231e00ac092827d0e7a41624aed40b23091cf60ba873c903b20742f2895d134717c42f691d292bb18944d18a07005617544e885270be217b475083b112b9268e2ea8886903b281c2f685f10baa207492e49a1a20a178c89b499f86d218442f3499980e2265603783ad04062a0a302c61d0c0a4a9a458c99515062d942fc88b0932f051496149958bfe17dc95385a58b4a187205ac00b001e0fd405d84790242060c1a680b493270a940ff40bb8016003c06080bf060e02ea4c6c5ed22ad26262f8924c90eb0f8443a435d978a10644e8859300160d724b5c3c901d5256e0058945801e28424a0c097015e3ea2498c80111310d7629d849706ba03ac1e48978922f245c312491f8eea25ac427848c922f))) (q (ReplayFast.packedGroup 6 0x2bcc87b4b079e1e2c162f48f1296072bbc8484affa322248e2f4919e86df100429a8621106220dc94d92c712460dba57ec5d5001e2b22573c40115cd218e3ac91668c0b4a6c5b288630fb6181257dc35f118d2be62f490f695eb089c5764af395423e7a578c5e922f12bbe2f490948ecb044c05f47598bd245aa2a2c7590a8a14fc3b24aed80762bae1209400867b1754007917521e63504550833d1f352ba60578eba953300ec54c4ae7811a4e92572c6e905aa043c073827302922912571c06b074d22c611388b095c306740a4827295bf17a47bc4add8f86067256dc23f01c12b66043940695af17a47e34aaf955e47aa3acc3f90eb20fda56ac81f25920d261a4837695a7011c566ca8d215d2b26127833c958b124c560c84f10421df23c1c4af00521e0a55fc5eb22912ade2f790848177003c40f92c901750d261a4848c956700ec4e44aaf8bd247ba556cd25067a3e2a555cd1d0baa003c19e8f87007606e41208aa705d52aa611389be954f10cc19f4aa1844e2a7254fc5e9217d2a76015803b010a001c3b487db2506281254dc5e921012a5e01d84929523011c546c5e921652a2e3668a89865e174a542c4e5075129fe24288768ec71394371433d8ec6113c19e4a7da09229ee2f4904c86bf17042e4842b06bd29e60458535253d29de2f6918c8c43022c3104a75a1e204948014a73a02e04948aa4a41a04204948c149e7896212324d9c02909724f0a4b4d01b024a45ca473c08b087626cc4b44047808e28d2451d08f024a3fba445d181024a407a413c5ed22e91b0688181252009078e1fd861a808f281c3608827008e078c2f18a6f024a222a0f1c0470d82078c47381251145011e13d89e70962011c3118a730bc6209c52b404794e6178c4138047148129ce4f384b104f6078c02385ed2142188c8de49e7904e279a537c5ed20ad209e4138a6910e50e7e42f839f07bd29b66058c1694c7427c0928ff08d83009c53186c093cf078c2f689a593ce17942f192568d8300fc0238027134a14c436049ffa61a09b24fac23f2695269602389a5104e09f44fa803f004e27fa534c2270ffb0b4c4df87fd256527fe113808d2521209e2f688269387054c0ca8272904f078c2f889c324b9078e2f681e313fd1dfe89b85e12275169e895812520190e7616a821e83c7011c2d3882703c629a41ce85ed14d90e76169802b097214c495987ff073a1dfa536ca43024a29ae82b85e120b529a62d388270bda299e86281251fed17f631487f683c700ac11389cf0fc61f7c3ed881f25424a0c4df81e3011a10041c285fd000d078e85d81251fe507860f081e3026926fe04489be94cb3bb4720861b1eed209e015882714c70234482c6c713b9209e01f802b008e209c4828531134b17b451e4905808e1b02413c02b008e089c2e786c18bda42f22fec39906e5173e04489048b4f17b401584af134a00ac13d84af090a169c2f08369099e02ac023800b001e42f404482d3123e0c445a4803d00723cec2fe8e8d02261b042e7879c8b4f0da4023827b095e169c2f6882714c5269604689a494c728f43118a3e8b4f12bc01589cf0b4e1f8a530c08d2179296604482d32821295e2f690d0814b02940928a510bc2404a528d12d024a403a527d2c90c05290e91e85e1248129062f69224947b48942f092288e334aec38c8376945b28b490d4a378056009477e4a2d8bd2487a4fac04712d717c42f6922690cf17b479d483d875e4e823adc75b0fb1209e33d85e68e7f12b4459420980fe022477141c980423be2023c047140d029689885e12259011e1048827008e04945164047808e0724104882714a2089403f80230e7e1754005800f211e283414181a10fc609dc18887930f5a1f144fa8039097202a4052813507f603fc0b983f707ea149c2c992d105b234f47cc8e6522aa462c22480710a7e25aa413c73f0412011c13e8867024a209c13e867b1d9e009c16992b30a5a1fdc41e85e31da63b5443ac4b90c51219e39f827d147a209e011807f044a302c5f5473f84120724023873f14a2008c03f8225104e04947f790250bca17840d0901f202e40842048663105f4e0c0544827839221d439fc209008e1cfc4138125146e295c412c023044a0b4c412482794821cfe10481c900561cfc1128827024a09ec0fc87e30fc2207c958827105a620bc3318ff6904f0894015827b03f21f8c3f0881f256209c416990c50cc6431c2f090ca8e7f08240e48047149d08261048a348b8b46342f09190841300fc02382090b8a09f413b85ed104d09de01182768b8b082401f813b008e00ac29882530bda1cfa13bc07f044a4a42104c03f008e082413b85ed148509de13b85c50112009c36345c59de2179477242778fc61ffc4e788670bca178479142098bda00fc2e2802b00fe1b1c10482250fe626fc51f42098056089403f929104ee08222e2c02b008e17b452c87e30b8a29762f08f4e94b304ec36380890e7d295e7fe85e51fe1294678681251da128f60e480471479293e2f68f45024a3b52526c523079529262d081d6948f1f6c0b24a43804609ec52185e50bc6435492b807d045a4a42521c02313ce08b4948807d214129060e485ed248217948e44a3fa1aa1784868409980560a0c25c813901320dda51ec5ed1e8928ee2f69090946f3b6c2f28ed28393072451ac5f11467) (q (ReplayFast.packedGroup 6 0x3aec36e85e680eb12e4015895b09720a0c015800b0ee21dd400393c30fc620843d483fb01da0dd409b833904060eb40b9817500ea38320f0c03b005606a404187710fc61d9c0dc807301822e2c076407383520264060807301120782039c0c10132011c25c8283035219ec01583690276002c007803b006e3e5473083111e12245c08987d922c610cc126916900e61f8c3d6881f027221e40cf848680e7002c007928701da088410185b300e62934037424d870a4a749ef41e1897200ac023895b27861dc40038f0907f61f8c3d4833883830894201878b0fc61fcc40541a99606026604c80c1035200ac13e8603103e1eb40e0867b06d2179c25c887906ea1d6c9d141a9805614c204cc0c103820934042827d0cf600ac30182e90f5a207c43f81a90c0a042c25c8099027221e41ba86871622067c1fd83ad0e260ea41d3849b09c212542be41a980560304174887f04fa180c40f87ad14fe18ac0e0824d010a19ec1b4833d15fa0c4c25c81e1013204e409b887906ea1a1c2b2850f07f60eb4233875705f20ea41d381a909aa10cc23187c90f9e1f4497d87f7100620fc450881104e209bc9c8829d08161c8429786ed0b1d0c4e046921c849b030431581c1049a00dc01d827d0056180c3d6881f097204e409b887906ea050c1fd83ad17da0e9c11080a30eb62992174d2db100218ba126c27d00561dc400392910fc61ffc43e87a903ee09c41379391049a0ba414984b90c5204dc34386850eae0c4a0e0c1c1011200ac0e0827d008e180c3d6881f0ee212e45ae92bb10f21fdc1fd8630838320642fe867b008e01fc04684b91dce42ac8578917038238e22fec27d0056011c30184b9215e1eb42fe8770903309f4015803b010a1e763b886028afb15f45ba45fd8bfa2d723adc3fb005609f425c8b5d08c61fda318c7db0c520ce4798462b818219ec4cf46058cf62bf404c8b10867b01fc4a08ec0835717bc91140c1827622c443b8b9901820cf42e2841d011218140238b2115fa2cb4044802b03561784736863117ee09643158f1484b3002c089877904b207ec039806f078a14aa318c5e11a9a175c2ea800b001e08841128f150b66044c30d87790f3a02f41fd863105fe1e2c3f98259047e24648d3870f09361b8c0ac42598226003c94b80f508a6075a0d5cafd00560da473481ab17ee0964788862b88061e2c5f7425986d2002c12c811306be0fec463852b132906ae110822503563c42302c02b006e0ed40ba820526d106ae005800f0355107659e8fa0867b22c4044841d0c920cf20d5c25902260d7c3ce80bd118e06ac1e1842a867b0cf431580c1173204ec7cb822710b645e473186590eb61814569475b8c220fec20482591e150cf620e88b1067a0224324c4010f162822315c41d01822e641e98afd0c560cf220ec61101822e6443b88b100560da409d804722da459c7ca8089044e216c730841d22c61d6c2008f090c0a4a3c3f587910fbe2c5a20ec0471a721074784916b0812068432c864881832a84443802b007622c4041876925fe1dc43f1876703722e64005800f173e2cb440c85e115b6080c56c8a9d05a20fec11080c11e2920665cc8aa1173e2cb4443802b007622c4041876925fe1dc43f987e30372002c0078ad9153a20641fd82211e22030606280c1033e03fc1c9821301b52e7e5508887173222c401585d5001e2e7c2f08d4d067e10cc579919e973f00ac0078d45067e465c5b6c43315e7090421f4aa1910e2db419e80c9173217a4579433d97320cf2443cb99008e45b42f08aa122d116c61da85b0883b175420e888697372bf43154b9991622e5e04482d3148f09ec13887a30fee080c5234b959fa617847eb4b9381d6056426084a097234cdc5b24b8f895613ac2504b8b84062b6a5c3c241043d2b6e0ff81fd05222b6a5c2c02b0e812e0e0d0857913812dfe041803b16f31dc44ee4b77a40617849034b7588a6112c0754b7389e2114c1d54b6f8a32231a500c3ab1356175c5004b2f8fc60592569c7eb0b4a2c5a511d1fd0bc247e2500c44d144522c65008ad3165e2804569840111612b4e5699091147e1e6e4ee8401103e4a843cd8b6496db00ac2008ad8952300ec3b84a0194022a445b7802b007602145b64b718bd243225b7ca9f15fa2b7a5b6c77113ba2bba5b5c5eb249d2da62f49184940300ac0239091217a42bc57e8f75007628025b3c59d01ed2d8e256802b04fa18a43fb884716c6001a323d2a90c8e06725b1c48b029609ba312c62504e52be657c90f296c31e0c4ee4259801e044c12c877901ea292494b47a18f420dda3a6c5350e992d7e29a808b0eea1d36427883b10be13543a64b5d826e050c1374b578eea2b025aac5e9245d2d4e594918c96a32c9c8684b4f9eaa17a47a54b4b8bd23c025a2d22f0bd2489259fc28325752cf62f08f9c967317a47ee4ac5895a2b1259bcb350bc217a48a34b358bd24502598cb290b892cbe59385e10bd24382596d17b0bc245da595d1410bd244da594c5e9232d2c9e2f490da964b0a44361c6c304012c8e2fd8684964345a42f0916c963f48342f09210963b01f475f4b1ba1022c662f4907c962f089c5024b11815e3ada587cfc70bd23f0a417c22d105d2c3654f90bc961745e42f49174905f01f44174b0995fa18b2417c0290812068441783768c93187432480a895e7) (ReplayFast.packedGroup 6 0x70e0e1810d100609442d094268a23487c0d18b6a86df176c1b744678092004c00785df093a127c1d483ab07ee0eb422783fb12ba2a647cf44638bd2118c2338013009200a428885df056e17ac87184eb07520eac1d6844f07da0cf47bc45118cea1442233c4630bd200a455f80130092049433a84eb0bbe0ea41d583ad089e0fb425084ab06ea20847c58ab32021118e23384630bd214462f590e288cf00a423384eb0802133e046937c88cf2a7c231c5e9157e17a489181a38802068a1fec71307f910763068a7087fb09d4352436f87520eac1d6844f07da3e7c19ec4a1152e12ac33e40a5814a0562159c43d15e5068e014808b26fa02ee27984eb024d029625e86df09421bfc34e407390a240f2024c047009201cc857804700922a34039c049008e01cc8b38073008e01243ac4073809201cc02380a5024a02ec0d18b77097209fc8fb808905a6188c20541a380521d040248047222502ee05281250092011c2ea82b3067a09ec1b784af034602ec36941a38346188c8f685e123e10dbe13d8a230972068e31481a2867b0294092804900e6011c888833d07a644542f0808905a6102c88c433d895e01240239115221e178431182e384fe4462159c0290e82011c02487a4834b14d404584010f4102960248073008e029481e41a38fee14a2052c04700e62144024c0a50092424402480a515dd012604483fd014a118c20e804906de45d457e833d01d905ee2f78e6a81db18748c94049883a118c25783fd024a119c01580a500e60da42e2867b050603b405584cf0dda1e0c5ab87af10fa04e409b92bb27fe1a140d281a305660124288817b0f6e227c171872116921ba4073441d88c612bc1fe8467014a1aec20e80c9067a1bb43c187af25b621f42d388110bc2248c14180ed250e4ffc980820304421c4c405864d03f920461b485e70cf62cc2405d1a5167e3c5a31bd1970bde466a20ec6bb08c612bc1fe8467014a169c57e841d067a0a0c3c18fa310fa4c022d3c5a708c612bc233802b0c6d200e12881c301e6043235dc3fd0d76032419e80a50fa317a42f591a08d77118c1b780a51736169e0528af0867b175c27981c3054a0cf2076c467005603b496d86ec8a1f17bc8134467814a2be2231c3fd024a0294039888b014a2da21fec0a500e60ff4994888a87fb4ca405280730bd225721dcc5e91ff502960528b6107710296052907d014a2a6a1dcc0a500e6299c2f482b79ff6049486441a985a614d460084d5075610cc4329421152502960d4808b00e6011c01482d3014a12e413f82710ffe1fdc3d6881f0096215409b837706ea1a1415b850f02f60ff42fd83b8814b06a4169808b148e029219ec6bb0da102962318073067a0292231c1a9005212bc31b433d805206a4045840126fa0cf409284f308c60dbe257836e88c701cc23185a6867b06a4014808b08024df4039900d024e13ac2f5901483530cf4039808905a6102c3e886ed100209c413d81a8881700a425c827f04e21ffc3fb87ad103e012c42a92bb026e04e41ba83770d0a0694287846708151f46039833d172e02923ddc089148d102e15b817b081620fc3dd433d8fa20cf23ecc6ed25b6273a19ec0290e8201cc2d38687024a0cf23adc75b02191f4637687cf8eee200404487c985a627ca3d4c5ef20b9070e15284f3038606ea3adc2a509e606ec2269427038707fc0e1816e8eaf41742f790588e3317ac83446ed80521b762578ac08d0f17a480846478bd61a1a318c7ff27ad050e00f863080e701cc02381430f71155e17f81ac8287191c039814303532cdc3bf41438dba06a4046887700e6175c33d84b904fe02ac0a1827104de0b4c148829503fe421427583a904161b320a1c0290ffe20043d687710aae04dc24a813d028628c41568b428dbb01cc57c464780e606a4046802908024df443b84eb0c8e44f4343c5ef2271191e43b807303521004046802926fa13ac2f48abe8c8717a48794631876a00dc9d0462b8bd618762f7918e835306a403980470baa003c30e862b21da2b247bf462b80e6011c3dc80730baa003c5648f71155a0b4c2f48aaa8c3b01cc302d1230bfb17a489041a990ee021401d80730bae17f40148a970ee21da441087ff0f8206a483c90ef03720b4c9ea819d224e149c27583a909420eb4166c4ab06e906a6042803b0baa01cc2fe80290ed21f043b887ff0fe62a5c410800f0c0a06e41668d0f035243da166c2d3059a087ca10826c8c0b01cc58d45fd810a00ec0398047221e41dc87682d3037200a455987710ed220843ff87c1059a09c22d9cadf1ee9163e2f491128afb02343234565a5ee1872297cb692301121e2f4923c85d706e416982ea88c717ac8994429a25e108e2f4912a867b17a489741e180560782189c5e91e8909662f48e98849b108c21441e1850612e419e41a984822a9c21f40c1844e086a04cd0c900eb17a4862407383c201cc0d48099018200ac09d824d01160a0c25c8075006e0cf4189802b050612e419e808b160e096419cce6b0bd2399a12cc02b04b2044c5fb8339070b08840f1433d88061c6219cc4b9050600ac00588b70c8605cc45543138cf62ba214ec93d05a109360f0807310ee06a404c80c10cf600ac1b4813b050612e40448075006e09347cb8e6306223c2c12c81ff17ee080c11081e30c85093657e8ca10622)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfec94184850092003c305848907ee164c2a6856d0c8208843e5c0890f952f4e2f7916e979f0b5c9684a239766459c5119112918f212442787c1118e26b25e6c08d217d0cee906808906752f262f89234978f14dc29a91f49783438c2f890b6977f14dc8fa4bb3890a2eca5ded0150bde40425ddc5ef21ed2ca61b88b2897732ee4304860b22fd2ee68ce860d22ed04861338120976f166c3a54917922e468a594c0a5165246325dacbff12312ece1b881270386267a3fac73b0fe92ea624183d0965302945944ba792621bd25d2c03b1743021c3b84907920e2aea2d8c0290b610dc61b88b9f88ce18a25cccb9922652e7620f86409737490c2f4924e973317ac89543b789ba12b41db939096df2dbc8a1419589ba0a543b6936f0f664ac40a9819527a92e2e20f863c970b0a5426e888296e317bc8a74b6f8bde45025b5c74722952da68a485e922792d7e1208918930f05144c34b5d8bd644fa5abc241010a2c5259fc2d50076021459bcc2927a92cb60098b2c86e3119c59b8b3f16c20dc45a1c0890f910dc62578029014a003c40f92c9125a1f5c245852709aa0ea41d6837107f60fdc305860d22892cfe59b8b61167b06a43024b3796c22adc8404b318fae4b243e44b2d8c124d52174c02b095a0ba45604b21a6564b42244c4af00521222588c7250d492ba622683aa95cf17ac2f790d281c306e40704151806e05d40a84ae1a4b217bc92a4adf8a96011238cc5e90e312b7601a8b5e95b74b244964ad98eb23a42569c01f183d2ab60dc819c955720043424aa78ee21f22550c535273618823e4c7ff0fe61f2254ec7c125622b8254dc7a521c12a4e2568ac0951b14cc545c77526de20ec6d24a898806089454a477d895a1df2538c08d05aa4812533c6570de9299640890e4949b1c4c3204a2384f612bc22243b987723fda4a0c08d07bd24f6009888d8ce64c5a3ecc7770e9911961a385c7069e0b7c23245a584fe1112233c1c3024d0dbe1018164834716940fa40a586de17bc2f487d91282223405281a312aa208449e919286df25043ec888d024a121405281a30056119c811836f09d614a248cc08912311f6609381c3111a1f64446852893f3256c8c24941911a25045854995a2f217bc8be49558eee4b6c0448b1691470b5c9ea803b010630a2446c0a5170a068a267c8211076133a314c88d08c74f4c92740a588c618a405290950a22121445181a3005613ac49e83ab1042113c54b8f728c53068c13d80a50056012400984630ca6049420e8821127a18a413d82270a92305c14a90e8927b068c0158049002613ac33a83ab0752177c1d683ed0f3750241ba40a583460294324908c8c533fec2f78ffe814b18a449e81a3005609ec3298821014a089c3248c17052a430a314c93d024a12143cd8ff2814b068c01580490026002c00784eb0cea0eac1d489ab0bbe0eb41ba8373095612e41fd8409080212848608ee919da164c052854f0ade15b406286a512aa0c0a052c6750149118e231862910ee2652446c5e9111927ce2f49244932b265415b46298c5224f2231c4631279267e29487d98bd203b2294d1a10bd6463a231c7d908c61bb4294844f034600ac54b862c8a53068c23187d90dda1ddc96d844f212a17a42f78b17212e02142948f6a932b17bc866495b8bde462249ec93d128222bc85f49418c92068a3cdc8a30f36068a49ec4af0fb22b9c84647d98fb2068a491c5ef1f45245e2f49194918f051c0ce48b185ae4f52457c5e92435228622783aa913f17a48284651810600ec0dc86510ed9221e1138089179921fe87188558bd2435a324c08d0c9121462f49228907f14dc16b8819810600ec0dc8add0ed920462f490d88f9f2a2c364435d804a0d723adc5e90eb519463d98152834b17bc7c741a39022068c3768777034a118c2278b1b0092004c3e785ef0ca21d4c87d4811834a068c231844f0dda00a47c58a97202214a49f291488ca3022487e8f7f048224620c1c5750305191629b88930c8a19445ce480ba50608844df47b78b8616ec23d87b6900717a472147b78a9a0fca3d2c5e921a91e0e00f87ee8f0313741db93d48eb317a474647218bd248b20d2c721034600a42578759034a42023acd1230e431c8458c47478bd244fa390c1a3005212bc0d285fc8d77113c23146a38e8e074c3c088ae88c700a425789f8867b14e41ee41a383460cf4231923e8347068c19e8463024e14a444641a38d460cf4231921b14ce068c44646a3867a21da34fc6a30d3e1c9c265433d88c60cf489c449d893a177a267c40101164ef219ec029099e1aec2318a670e420124009867509d6177c1d483ab075a113c1f6833d1ee91aee267802908c61d643c186ba8f4317bc87d478380260124092867509d6177c1d483ab075a113c1f684a109560dd4410862d1566407a3acc4cf08c61d643adc5ef22791d660098049005219d427585df07520eac1d683ed094212ac1ba87cf104114462f79096899f144423190bd0802133c27587218bde435a267c029099d1aee2f791928d0b06740a282728cfb1b343648a890755144623185ef2242068c89e432986521d42231c51108c62dc22d8c0370b6119365b782c886a31a9434e82c306a1144628884630bd217ac9278629824e14a640185288c3b18342a245a7806a2722294c75b04a1144623185e90a21) (ReplayFast.packedGroup 6 0x2cb659692010a7242b2596c5350a6642e2592c4a3094219d45a04b1f8aea1332572c4c1143111c615c84708b4b12c42d245658aca086a556c08315592b5656a8ad795ae14d429b91c695af473c29c91ba95ab42a484f853321392b06560908720f614cc83c4ac1a66214e429b911e82cf059c2d0942704012886510845c87af160c1eb4a9d8ad60f842a74a498b8213f250dc0f5149203e250cc671094d0cae195825f01d104de0ba801b026d280631e8639061215cc39949fb8ce2130c25243d78a260f5a4e1c5690a26164407543fd85ae0ff20abc1572689265e040840307b9261e4be936307f1055e1ca8157094d185e9a283910a26185a463c4190721211e0488ee0907f12b41a445878cee2e4a057c097015d0c562c383148f6f11d43db481794021492331c0250cc510761b2841c8ea70d943a947818052286a1f1c60d07c504be2f2812e859f182c1674503805e140a15fc671057d012e014804a8c0300a430040a7814e17b41b2818d0c02005c012802b16fa3bfa300c2d30112029c36387f309b600fc9b787670f621ffc59289c28bf74b6c400858184f618021ddc36325110ede798814b8bd23cd2053c029014e052c0d483b70776160404485e91f8e2b549194581a4563f0c0448ad487770edc1dd84dd8bd217ac91944898cde13721ddc489076e48ac1698781095a48a433783bb09bb18242f0815489130edc2c085e905a6137429b848924650ede1db85fb102e2d542f487412245205e1b186090cda17a491882e922450ede2fd8817076e0eee91284af06c606341dd8ac1081226b479d803712363a3240bc3630c1219b489082e9245117ee59685fb15ae17ec0738485021e04ec5b98bd703ae1374044853705ae261c5228147029248122fdc0e7090a043c09d922d01120b4c29b883f130e3f0c5b98bd703ae2b9452287ff028e1dc22dbc5e9246516069158b85245913762f49234876f2cb47e1421585fa0b6a0cac7250e0d052e0ca82d3029506560538aae829714d4045814b0b021da454e876c829714d40458195033a1f043fd884904e6052c42f4195828e265a053c0a7032a2cb41b48485031a04ec0c883650676024c22788a10c1a182c1d385150f6e13e41e885b70b22246c21883f2832b029c10a8083007606544234215814e085488985eb2235085605383b709ba2ecc05383b706ca17ec04982148bf717ec5e68fbf0a0b17849aa4215895e022440b821489bb19ec1b2920909ba0a543a0888324062ddc905860b26a90ede05383b717c202245b143b7a4120edc90340a78a0a2cb4053464b8bd23f92053c64b014e0da4242818d0276231c4fd4817902e1dd2325c0a706d212140c6813b118e3e1a053c369090a063409d88c7014e1834305864b107e28642f4874124d5192e58f87411fa5029e59680a705d20da4242818d0276231c1b2864b0cda2c7e3a08b38814f0ba41b48485031a04ec4638365165a3f5c3a0866d1fa5014e02980a6918f16a419d8093089e22845b98bd70c1a0e9c27281d70f6e0f4402f82aa8a0b14143dc481785a60eec1fd83f70a4e123499788c7132d14160448505163e205c306860b179a20fc4204bcd8e823eda40bc505163e2d8c40b436f887e08fc1b781fc963f0d947da87410076480c298860b0cda481a282c0890126141458f8bb38c1a12bc2f4891d24292c7e049850516c6024c282881786ca205c40685e90e822c7a282c36505a61d04901860b0cda481c2568504965b2acc37649878a6e220c4c3936e8bf704ec29b82d7091217ea56ac03b03292b262f8923294470b4c13887fb250626fa498c23f052221be04593e68693213c41083488a8b183469285451e010eee1bb886f07762082282c27d259a14149594215909e085248fc07d0d0a23e2459c4d519d22bca3d7c9310de516a61b293768677024c564418d831a0cec2d480b5095e00a445985f1179a1dd22d4cbb3031a2b32205c725264d0cee0c6833b17ce102a19dc33b031a288a205c5f30be2438a0c6c5a91766218c2d4840b031a2ecc8878535125a1b4e9648b4288170cec30684af00522b545a1418d831a00a413d86d314fe0cec5d987af04f600a4024808905a61c4420591ed165a47c23d7c535149e24b20c6c27b095e00a405a87af100204e4138818d123d1b4e13d84af00520cec3068ad50da52fbe8f985ef23dd1e56015879495872b0c90945ff8bde17fa5f3c33b0092004c3a94a2397660124009875314452f8e3638b4297c3485c2f7921095ab003c56a4bdd8bda43625edca8722e12f663b88a0897af0a8c122820097ab17cc5d6c5f123410cee5d6833b10e52eb65d9833b1599288e85b85ef216516a625780290b510cee014833b095e16a651185a8923f22cc48f4bab8a4e204a5d1c5f323512a9e0448aa696631c8491a4a878be2468a19dc33b1766211219dc33b0a6e2a1a48ec08916611f26044891d0f912a1e01484af125a213c511c8b3135924769648771074220aa47cc0251239211e90985ff8bd248221fed2b1112a09c41fe86f28bf7411440c8fbc89130a5447c433b8a6e2ecc01484af125a2124423929b14460ddc24485e90675122616c80e7005214dc4968847253612bc5118375090a0da4244810f174617ec2fb85ff175a2eac543851d04d2132c2e18668891314dc4968849005212bc423929b06ee)) (q (ReplayFast.packedGroup 6 0x149c0f681e9096a181c3318275109e200413782d304fe3402331c2d319e1181e1aa834f06b20d1c13987ff0f8a4b2413a8cf125a231fa13ac48f091a13642588dfa819b0334232804f072e09d418d846504ea079c0f582a502d109d62e385cd0996013c023866f072e16fc1aa81e703d604a427a86e502de1a7c34e829104ea1c9413787ff103e181c0c680291b7236f4359866307f602e463e46078be635d2094c0470c0d013e455804f0252063423288d711a3358c2f48d6c863717342df81e703d64fca094c1290b9a16fc0f381eb181d04a645581e703d605a40e1816b09aa0a4409480450a4e123c427880104de09ec69685eb1a3907be13d8d1282530d3c1a382da819b235c232404f869e0d5414485c70b9a133445581ed03ce07a40f5804f19d6340413f84b113ae23ec4b08a3102520d3c1a382f105b6093c02289991936149c066831a809f22ac027827f04f634a20c4c52716c5013e1a783550512171c2e684cd03da07a41ac81eb031212bc2588d711b1e140c62b88eb12522344027821103dd23ae2df81ed03ce07a42e381eb025a068449b8c8b031612d42a589628313079c0f489d71462062c0c492cc915735fc0e188aa91af224430682f088cb16fc23246078ea6181a467cca9117e32ca31acdab1366356a068c1ed03ce18d406888cf0146237c06c88ea919f07b40f381e9119e036446640d183ce07a404f80d1013a264231ac8d7013a18d246bc1ed03d223bc05188d6937f17a4629499d82ea31121d9c3b3105a355a486cc9725da30d2455cdc90bd636e23f7cd930bd6360a3f4c7890ecd11061fd8a94876720b46b183b3187d0a3e2208d7d051e362a220c43b0882369a31ac1e703d22734067899c8c0f0494178c5bf069e171c1a38ade81630d3c1ac8235046602c405c805506c2178c17840b983da07a4007890c80ab02c41ac834f046608d40f681e900aa02e405f801105e3189c3048bb30bbd0a3e21c843d194d035e2df85c70cee1fba05cc359069e08cc01680170172025c11085cd0ba20f44020828f076a30ec62280d704f630f206bc08d0012005c0f681e703f21f8c3ef92a12506087410d82cb047e011407a852705e20f7c06b9290851f20b41aa835904420d3c1a38d1d1b3e312c046863503f2181c3f184af25560a3a31ac27b1a81181e0fc804b0fc50a3e668815b1b71015605c80b106b20d3c1198097046a17341aa81ed03d217442e381eb0bc21b9c31a80bf005a08441e884d3051e01043038d1d1bae312c14184b912c201540f7460786aa0d3c14781e903d60ed461d8c5709720a0c5ad860703dd18d61108359069e08cc05c85d7046a17840048079011e18d43f488ab19ea375c3fe8d40915708841ac834f046602e42eb82350bc2002403c808f0c6a1fa42e681ed0ba207ac455855f15060f440378203254e1f7c94184b91a0226fc6a64a8383da07ac03884b918ae239e01a929324f922ae004822101720d641a782350466175c2f08079011e18d43f488ab0b7e174460688e6915717340f685d103d60eb41e888ab0705239e2e681ed0ba207ac1e58071105a0e0c1028c048fd316fc2e38d191a3a327c3f487ef8a962e4a3f4ccdf1a521fbc25385270972239c3f4815b1a2d1fbe2e685c709a51fa60f681eb19921fbc54b8c3b10422bdc0384635805202e60588359069e08cc11a822101720024047862719462e4c3048ce71ab6344c2df85c70a4e152c33b86350bc235c43fe8d348c6b344c2e681ed0ba207ac31a801d187e01c40aa83ca8c6b239c0aa8d56817307b40f480bf001a00b45d980b90bbe1824313c5bf0b8e153c5f340b9987e344c2e6835503d20d3c2e3835903d617846b884d3051e08446b18283040a07ba058cbf506b20d3c11a8233084e356c05880b90c6a189c2e681ed0ba207ac69a8bcd187e01c43f483cb002a05545418d5f0352339a536c02714d92f366038bf506b20d3c11a8233084e344c00e8bf504420fec1a78359046a08cc2138ccd1ab600dc04687750ee220ec3f98bcc980f16fc1a785c706b20d1c11a8233083e304c603812515bf0b6c56f4c138b9a16fc0f381eb06c6004c1b38c0f82d205ac15284f4980f02e498e4a5f805607b40f593a1000e0eb43ed8a5f00ed30162f68c42980732042f68c7697ff505c3e54bfd98e231946348bfb85a620625fcc02527412fd634a8359069e08ca5f9c1ed03d601c25f3c045069e0d1c1704b8598ba4aac66e49998112021464d482d905a312c1d88d82901f17a46c14695816202e434a83fb069e0d6411a841f0c4e18d44cc469586d208841fd85d10b8e0f4c215842d0c4e18d405c80b1170a203c34a8be18b7e07b40f385d108aa03da407cb8507a616fc2e88359068e1154474880f048e07f410192a70fc61f7c9509283179b4aa410e8bbf8a4e0b2c022474380721d0a5d9c5bf0b8e2e4c9a485bf0b8e152a5c9c34f068e2d8a5c2c36302aa00540c68a8306e234f2541c34f068e2e1234acd250d2a327a4ccc2211a32266468c834f068e2a0c1b18155002a06346cd8b85893e2d8e16d8044950731146be83b1150608146cf499983da07ac4cc4163a5924a840b1473583fe096c1004731841a090c0fe46b58e621ad4572873496ab0b6416a90729683144c2b980ea865b0cb40b681d49673132c9d784cc965b2cb48558bbf23d1) (q (ReplayFast.packedGroup 6 0x7ac63c8d19044a027409e836c80ab07b402a81e7069e0d1c11980f501ee08fc219818925dd08ce0f681e90162030c4558037000a249c6188c3b080608941194927801207b40f5806f00e2080c1d681ed03d202c40618927125732042f48c86924f100c1b9882125b60b4411ecd250bd2347202ac8ab007600fc0508ca71952327c11e89271966122465d805503c2318202ac00f00120152493c8ab0076327c01f8ca719522554267423d915600ec01b8c35193e00fc65380a1069e0d640f587e718c2100c4938489047a32cc1168951027a0272493cc9f03c232ea489c037007630d246fcc61118b093c60148998a724aba44bc5391031222604988e886db0db446246f383da079c3ba8b15107608fc1ef843301f502760f681e703d2287c4c8809d11bd1ad61278888846722ac0f381eb043a254450f82330fe51ac603f8225279e0b421b6c1e903d6249c04e895086bb0214455803b0ee21fcc10f8241190d0b761208b14851306840ccc03b0372066213ac82d0ddd08ce09e877081a3093c65040a18b9a0d541a785c7068e0b7405080d10512134c119827503d207ac4e5835d1a0206844f486b112550d764e5836c84eb07a46b88ce704fe272c0d089d28467034405081ed03d208cc6b88c7319ce030c11087fd1a2508ce31380a10b9a171c269834f06aa0a240688465068e0b7435a8093049e08cc1ae8c8a846717342e384d3008a210c02781ed03d2030c47a80bf04421be413a89cb04662e1235ac627069e0d5414488ab068e0b7402288430a4e013c0f681e90052124404880c311ea088413a8ad3170a30e416a823284eb1f8c3f982751a021f2c6ff427584fe12e49438275169112460278bfd18c10d762488c92822308943fe40d1869e0d1c16e80450a4e22ac0f681e71a6a354c3138ce301a20b6401288191942024c1278d39007e0d743f981112509124616a836d897209fc5a440a18142119205cd4212679028605c834f068e0b7431380a101a222ac022884303da07a44e5836d18d2339c04880c311ea088466f8c3926a227da1b6c1ed03d20db463980c3044207bc511436d808a149c45581ed03d20db4649809111ea02fc62e815b002e365440c824f19810db61b3804503da07a4119822101860db4942823f09221ffc2e7d2792679124629388ab03da079c3e28aad18c2024c07a436d9156011442185270fe61fc43e292b1155a1a14630877101264c12119c8ab008a210c29381eb0f962e243f987f10f8a4ac40ce8685027e05243b8896f12e60db4248897081a3189c1a7834705ba011442188ab03da07a469a8d5318e2338c04880c311ea08845ff8c3c8143189c05c834f068e0b7402288430a4e22ac0508d351aa6338c01282d91032328412780d11a71028645586270ce201144218527069e272c0508ce71a12009411987130d6a1bcc2f0860b112e05543638cea8467025c1a783590466275467c85e10c161902050c9cb0c4e011442185271156173c4898d7913ae02844a786f30c162932050c89711321f143bb88010336087434280a10ee1275e11087cb0fe61f1496849138c4e272c2e78097069e0d644eb860b0466272c02288430a4e22ac0f681e90c821c4c4f28d31044a244a4f2c6f3112e22643e28aab06b9275e02285271156009440c809710860d3c1ac823913aa32cc1278d8701a300fc06845cf812e0114293834f06b2178411c894f13aa3484112802511562064659824f0b9e361a4eac40904522b1a4a7c8ab008a210c0f381eb1ace08a45c48a1d027e253a05cc0b913aa17840248d3518e6359c6738d1303de008438849d5801e189c1a7834705ba011424d80b90ce20d9c45583590bbe182c1f6823911d20eac1238739019e328c6508ca7193632cc01289cd8452173a39cc8ab18e231a46438c6118ee0b4c39c49cb85a60b5468449bd844a086a4dbc03d0ee123d601688f50fcd25860f681e90162030c2e885c706b20d1c30482470856023c4b049998cde17442e385df11221784215400d8022003439149638c120d84983496180621c8a47dc09f137923d65fa872291df178c51c48eb8ce61b32268c5cd001612941c084d091af10fc66f8ce300761dc459748ab809e0d541a78359068e335c2f48cd090d7020443547ef8fd2016a377c0970b9a174401886ee8f2b12bc3ca404f809e35042f48d488fcf07b40f4802d017d1a7e21e85628d2b009c64f40d3834231da068c76d0f864b42067c1ed03ce07a406888f5019e2ac404d89ca819f033c0698a52879b00ac0fb431b8bc619020adc5cd0ba20e5c0ad416f83da07a43918695017d05a64db8927026226f20adc3cd0fcd01560f681e9018602fc0488054809f05bc027815b024a079c0f58169054a1fba0b7c04f024a079c0f5816b09de05ba178c31b0ffe0bc2331c0b10185181e61492b889eb105c26f431b8f8a149c42185470ee200e461c8c31179e3172178c26f04e60b2c022854704f609d61aa834f06b20d1c99082d719bd05be2f885f31be504a6959801d18510336232875305e1013e066804f08ca079c0f582a5025205a2066c34f068e2d8c027839703d6079c2e685bf09ea05bc18d829113aa03341a783550512171c2e684cd072e07b40f485d1068e07ac16d8275079601c41d98607171a27940998b468c0f198c0c682d319cd09d62df85c70a96) (ReplayFast.packedGroup 6 0x14c1278c9b007601f418f40a391a222ac02083fb00fa028a04fc00d00fa010446883fb115617442e38431012223d404f8c390147050c67a409f91a200342e385d1008210c404888f517ea00a4029824f014e01f41fd93a10ece1ec49e187230016027c1d6800d049e23444558175019606e4051855e81970eb445593eb029d028e255800d049e010405b8a1907c20e9a04fc04107f601f400688d117ea17442e38431012223d40148053049e029c9e184ab0ece1ec4391800b115630d44d984af0372027c62b8c49025a19c40a784d50949014e006804111a22fd42e885c700a610c404888f504ea1c8a04ec175273e1eac09a40538146027403e8d1711560034020841f0196080c4688c77004a0fec11288e3188600dc9f193a10f22014a065c8d118ee009402083fb05a208943f1879301a602a2051c09d00fa0034020841f11a2028c012890a814722ac01f804111a20fec3ba88210d664e8446887710ffe1da43e0804107f620b49e184ab014612bc6dc40a38ba217341e580a3001a0104455804f0b7e032c27e8675094e149c1f483e10a8e23a46ef8caf05b22ab2065c8ab094a14946a086751bbe22c46ed40a383da07ac0058070813b01f4468804107f622ac675803f013a31a4012883d19e902760068091008223445fa809711ea1be4391407d801a01f404e88f3049e1f9204ec07d00f201044688bf50b9a174404b88f50e4630e41e888f719e901f603c804111a22fd4041807d0e461b64468800d00f201f447a804117ea1c8c127827480fb01f400688c511e5003604e80a31086032c46885c700821734006867b09a60fec45581e703d612e40ba88b7130624fc0c98cde819730e40458c4481472344006809d0052171c2e88041085a0fec45584b913660ddc01b80a71036311428682b0801b189c06b85d10b8e0104215842d0c4e182408588d117ea003405189990b8e1744020842d013a2344014809707f622ac6d58c57006e056c9ec8d8e8147042c2e385d1008210b4313809d11a200a41fd816f001e023c0538769106a032c25580d11b56340405185510a4e129c6e240d18ba2171c020842b0c1223445fa842d001a2662065c09d11a200a408585c70ba20104216816f011e029c1fd93c2814f244c45540a3a55236aa04ec5d10b9a07b42e38041085a00b40f588d111ea01c42158627079601bc1d6808f00f2080c468804107f622ac244809b00562d949d0882100764b6c15a8cba8137234402083fb1156327c66f80291531010645581ed03d2010404d8ce7013a08840538ca3010600ec0518c73012202fc3f380171a2630fc3b887e324fa358a051c041014e328c67380830145029e02086b501350276020809b19ce22ac04e81b90d6a328a051c0210143068404f409d808207b40f480c3013a31ca04fc8ab00761db43e181888137010402a8c731a6a356c05085cd06aa0d3c2e380b11a260a140f7809b1ace102c2698225120d026e203822d157101560f681e90cc5010601488ab069e0d1c020809b00f6015416d80450a4e0a2202ac09b0082028402a809f04ae074400484ab00f622ac01d8775104207b40f58375075a01c434b409f9156026c01d804100f60d541a78359068e33cc3ba884f013e12bc245409f80f622ac01d87670f2e135426d8ceb07520eac67e83ad0866090457693a1013e037a04dc041014201544558355069e0d641a3809b1936024c127835b00fe095c675852719e6136c051409b8082028402a88ab014e002400780930196026c65540cb80fa183402785bf03da17441ac834703d6151c29283f109aa091c22e8201074a0a44038890c814f028402a8257014e32ac12780ca814f015445580a701a2015445580a701ea136c69c40f580aa028430683f70a4e010403e88ab03da079c0518ca7091e212494180f5047e345c1129434814700fc9b7409b814e3282020c0a100aa010446f8c6911560d541a78359068e2acc427809b0a4e151c4968c7e81370114165835c80830154050860d03da07a4061809113a208840b787e704ae210c04d88ab0b9a17441e88041105a2bb42a28dd318a6172c6e0409b812205bc3f386d9049e0ecc377405583da07a402a809b0cc631a204dc0550146026c2018cec81470204676409b80aa028445581ed03ce0504058809b013a04f43ba8769136620ec9418ced1a02092c205843319f2065c07d409d8146027204dc1e903d6026c4974197845230220a0c8ab0142015464d803b0ee21ffc3ba883b109e26cc2e6835503ce0d3c2e38359068e07ac680866f032e01141658ce327aa34140cc8cf3099612bc245897f028229520ccc775104233d435993c3171e33aa0cbd31b19d9026e0f681eb12a2026c46441898372065c5df8198814707b40f381e90146266c04d88e4814707b40f381e90146027c466405580aa08cc05080b106da102c05881e90312368c0d08409045226ea1b6c0b1046601540c485cd0b8e134c03e81ed03d236ac31a81a1097223ec46c418991f220ec1a783470312265a119c055115607b40f482330162030c63c86f306da3182379c10b18f20d3c1a386f28817178420546f383121bca1b6c2b3190d08ce0f681e905a602c40618c7080ab07b40f480b1018608cc02a836d05a631c21b6c2cb03ce07a420188dd05a60894687423383da07a405880c31156)))) (q (q (ReplayFast.packedGroup 6 0xa6c27680a8801b00340ab4185801a185a0bcc00d168105de006832a82df00341eb4165801a261a0adc00d138505660068470828700345104141801a093209fc00d067d04d60068586826300345ba410b801a1872082c00d102d040e00683e281f7003420940f5801a1a2a075c00d138903a600682f481bf003440340d7801a076a033c00d00cd034e006815881a3003408240cf801a040a066c00d26c5032e00680ea8163003407440a9801a0eac2c989ab094a1b6c2ac4051854a07fc36682c70d220142051c00d089a03ac2b980a2814f003420b85e308da0e3400483bf077a0b3c15780eb0ada028e31c864104ca1862050c44f0519027e04982ce813705ac03ec2bd0309015e1e0877a80a70d842f2880c8083178c20b828d00120e42006c041001a014c6c985f11be5015601785a880a717cc0068054809f19dc250400d868e013c0208355054e07ac00681ed0a060d644844045882e182c31c4041801a014c2e683550bca1b9c2f185d70d5201042df81ed03d20d3c2e3834700ae1ba423282df0e9e011436586c90936153c14884eb096a027c04d82f100f9027e050800c80af003402b809f014300bc0f5800d03da140c1aa834f0bca0a1c2f1836103d201c400a806f06f623bc1bf80790406030c0508d0f1a8a35346388283045a241a050c00d0bc6179402088ab014205943f180a30d8e360a051c04111561f8c36385e91b1502861ac85d10cd60d540f4834f068e348466f8d1d1a4a34a4636865904fe06844ed409f86b2174400685e30cd60d3c2e385e50e6e0d5414388ab03d6084404f809b0142348468e8d251876196413f817512c902861ac85d10cd6010445581e703d207ac13e80a10146373c67a8c4b006e05d449b896712ca24a430a81872521028e10289be8143010445581e703d6251c350813f142d026e1aa83590422174433588ab03d630f46878d411a8a352410286591149015e1ac85d1001a178c335834f0b8e179439b85cd06aa1b9c14381ed03d6003c005805703fe01bc148809f013630f46878d411a8a3524102865915022a9433f8aa2813f0d642e8800d0bc619ac1a785c70bca1cdc2e683550dce22ac0f481eb1a5237946f78dd718ae1964102894b136a2a94551817702f2072a04dc23d008209f45f686a104421c8c04d8205190208b46e7409b986208b4627407d8082363c68b8d391b06310c13e82050d41015e023800d06aa07b41ac81eb0422140c02ac80f1b15014e0068361019a19d42ef8041115607b40f4834f06b20d1c16d804500a612d430583e707da08e44448921048e1ce40678c9b194e32cc4e68ca080a70d3c1a382db008a210c293800d06c2033433a85df008222ac2df81e70ba207ac058862700a601f401880550e46258404783fb03fa116c05382030eea1d9c41d878907ba32a4622899d1012015a03ec00d06c2189c06686750bbe18241a7834705b601142e8896d00ee01f4004809b09d60ea44fd84d0813717441a7834705b601144b680b10a4e01042df835908aa2f841238491019e233c64d82d3194101f60068361019a0d3c1a382db008a19d42ef86270c1217444b687010b9a0d541ca93c10dae1b9c99f40778016125c1ca4053801a0d8406686750bbe189c30480b1069e0d1c16d80450ba200bc029800f092e1c8c4b6839480a716fc00683610c4e17440f581ed0a061154017807100de033433a85df0c120d3c1a382db008a079c00a805312da02541ca93c101f61b5c10581fb11d5014e0f5800d005e07b403782030b7e1744281845500e2189c2e3805512c20ac41bc820110a60a4426a869b069e0d1c16d804510860104455828f0ca2235c1208cfc80830034455804f0b7e0d540f681e90b8e0d1c0f580010006005c02084b500aa0fec04d8291054e014c03e850300e20dec1bc809f001e023c03b80cd0d2a2e4c0dc88530a4e135414783d91066054a04fc017008200340f481ed096a01542138a10813707b40208017001a07a425a8055084e251400b8041001a07a40f684b500aa0d8402785cd0b7e171c0f580530a0601c41bd83790c4e2e4c9ab84fd263e2584100407d801a07a40f68041096a009c68c4077804e337a029c01b004e30ea020c02112550036051800d0082027c20f8053049e01f446880771902028465740779156028c0068041013e107c029824f00fa23441fd814301360eb403b8bf3186230d4050c025014101de45580a311a201041fd807d0286003404f841f00a6093c00b80771862028461a40778016005c04d83ad1156028c02981ed03d601dc10183a7075210cc26a80a9016f10fca1086508153010400683e100a6093c46883fb193e032c3f1881f10f212ac2af8a19016d026e46888ab01460034020809f083e014c127807d07f6034c068801715320dcc04d8c61103606843c882250151034e45588d100820fec03e8143001a027c20f8053049e30c40538bf881a322ac051800d013e010420f8053049e23441fd835903d621c4101802915320dcc41092db0136032e0b28ca0814723440068041013e107c63480251156014c1278c9b0076308c03e83fb03da079c0ee81e903d61dd43b888210fc6028c61c80cb00ee080c66f8b6510f207dc52f8507096e0bbc1408131142a08ac49288c3038e07142378814819723440068041013e107c63480251156) (q (ReplayFast.packedGroup 6 0x1d740fe447f805205d4313447d8b520d9400a8071012250b20ecc00b001e03f407b832f03b2097219ac08914c10cbe007864128450ca613d8f8a864706344d1431d8b262a72059c47f085e10ac0599344849f0224169824f25090b8e3e98225044e3b12163c2d31629072601380290391037e06f80708587102410c41d38b1a074a15dc5150906032a06fc0cb0a32037a08ec4b10972455206fc11f023a099c06f42758d7a13f20bbc17722da0a0c876426b8ed61ad41418ef684bf17b492f42499f8a3eb42018ec483b311fc1c84195863a07720bbc27b05c503e619983250e1101362cd8328802319bc392869b0bc21a7400882c30605004633785e10e4a1a74304840b0c7611f4282836506ce01340bb85a3066a004438789fd01961b7c4604011809a102c282836506ce05dc19a85a30c121784392863b049219bc34e80110d360b0c17d80b104be09ac07c81d882ef06542b59312809b19bc2f087250d3a102c304863b08fa14141b1836709ee004c34d82c3009a0b1c0bb870f0e1216541978a0e82ef0bec1918177057607f2026c47d0c121c943378171009a09d4384404d865e1afc026875089ef145c27b81950d7a22ea27bc56b0b22032a163c66f0bc21c9434e8505058e0d9c1b184fb0a2e13dc35e8194858f0b1c282836706ca102c334856b0a9519a620586090bc21c9431d847d0d3625ec13ac2fb04e90b1e20586090bc21c9431d847d0cde1a7434d82c30b720b1c36886e48a0b182428242c78b720b1a13ac2750cd1013630487250cde1d242ca804d0e111d262dc81950e9250ba3f4c2a3053e02c21ddc02d07751f9e5d393d48fcb18342a383f08fa73ae41148f888f673b9c79b8f091e6629a477d4791882e178c27a851b07291dae13f86b48e73002c28683a881c3020c07042ef89d6113417783a88e6f207c964877c8e4719d4254471f8a6e2c843eb46fb8f960b6412740e381c64a1a37cc08f0226286a04ec01b01391bce04280c08ddf035c1ca46d981ee1f4c07c46d7801e00240e2c5e503891b3600e92e0863b081412642c78e920b1c37240d9863a036214cc85d102a201413c82988d974974258923e8d6b3c0c13d8f148d673cf41138efc86ab1bfc1aa46a3881e032a34dc66f0bc22c42145c00b054a0a2a0cac66f0c12065234bc3f102b60eaa34ac4c314311a46223870c81d7027c04980eb08920a32345c093020519fe2738159897e032a026c04d02b116d6007800b017a16d40624663877a032a320c475090603da31cc44907e918d63d9814e8c4f1fa402c461d808e0052145c16d05161b3230bc571019518563ba8a928ba307fc49881fc873f14d495092c9073d173600182d52795171e1b28b7c8b7f00a4010801b1c1d0a1e14382a68b0f3ebc2f48faa8afb42942f490a085eb0eac38682f48a13021c284457b8b2e509a2b7c009071e0f941d345698016159e275855f895215662528551875626ac2c985690faa032a085c0910215091e199824682b30bec0ac45458df64cfa28fc59308e6032a286c5990309141e048810289b7183444844d184de245409b44cb88062e42264c085170d12de01484c8896b19d425384a50a76138c065446d90262c4c2c9841f006213d42f1816108da146c4ac80ca868309f4011822517d50a1e1a082868237099c08d44978c1a19bc0aa449184060f320f2c4f3054a05b40f286cc80a3175c277805105ed11c6238904f09da47ca238c4eb09de40e2054c5d7015212a2237c3ab13560332232c547094d0d3e19a834e88bb07a49ac856f0e150aee13482bb01610996306826481b3163406c86570d4511562e4851707521172209c341069a091a1f4c3c1074d0f8e2c9845a87c310f4043889c87bb179433893b687b312fc1eb83d1074a0f741ca93b70012176c1ec43dd897e0f441eb83a50baa175c253800f07b30fdc45c43d7871e0e3400585d7094d0f4625084a30bae4ea21d9c3f107e61754004839486ef0e5459d838c85f30be42b3436d84d218621acc51d06b10d7616a91b886b31a34373420b8b2e0762095c12b129a04b455d412b826604ac4a940978416025a1aac5d517bd0d3e2d181d6868f15c419fc47b01950c1e016808f0c360c1c05f432d865644541148efa8657089c1128f32863f11cc9a3422d8cea13a425441a3804608b4203865903450c2e14685e3055e033c27a42f5a5b2056c14b414392fa13b4227844d0946160c0a142f18a660b5432e848d10924a0c4268a67043d0bbe29082df88ea032a163c3530cd10af627883aa856b409c80a827d20d90ac60a4902a853b109c1ca428f8a6a0b4c2be4289844a008c38f4281865a076204bc0971dc109d61a282da84cb14fc1fb424f8fe61f140cd424d84f60a0c8c8423d84f628aa11cc2650cd1083e2f48efe812f025c114820e846708cc8ce82d9212508ce16a82d321bd08ae1158f1905a63bd2115c2d905aa3b8a107d07f041708941138eec83df208496d881b250601e4112829c80fb05ac0b8851f00f907b602385de83d7083410780b083d315ec185935883bb0774724827f1cb1079e71d8e8f1c9e3a4c5348e6283bb09ec1418e6c83b70dfc0bc83a8839716641c884730309071e148933c838b19c4261800c83331dac10e4197a19e0b5484741938c1a0cea0c4c5270945003600684a4830f003c07c41578bae) (ReplayFast.packedGroup 6 0xd401c82bd972a0cec5bb42a1934a12bc3ae877e84ff1da43ba88351042505212ac32508260b6a10ec3450439081e2a9869a817b02f405f8221088106f63c78288830708a42b2417f8482132407087ec81d3011c005800f08324b642b480e904aa24043ea83bd089e11340c180ca81d3011c07483ed05e905364be83f70836032a05dc047001e4b642b48bc50b06146c02ec4510195016625e84e3094101262d080470016003c1d382bd01ae032c4ac83f2808f1c942f280bb07a2016489d907d227243cc02382a12241011e39285e50176016489d8047201a43cc13f8125225612c4055804920fa178c1e8840d0a6a2a8459987730c260dfc5ac405987a2011c05d85e90bd640440e19148808f02ec58d83d1008e04ec05d87250daa43cc09380591c924f1c27585eb21f501661e887250bc6103402380bb21e6012402c865921ed016609d80430e4a0f4409383ff02fe006c0ba8037008e02ec2eb805907b60d3c4c580890ece1ec40a6814f0522135435b86d121f5016609d80430e4a0f4409383ff02fe05d400d8037008e02ec68690f31a2201240dc81bd1efe2bf487780890afe001c41d8787092a0eb41bd837f00ba01644c08985040e11ac202840709664bca24ac72507520e9c24d849508662c041eb43ff877e13841d443db8276010c0ba817f12850cd600d8e5683cf06e404181750c6a4e7a023c04703ce0cd21e8c047066b02ec3dc42c9858a05f20b1c08d0a66058c3f987ff01720e720f3c1e70bd229fc0f3813b01761c942f2913b225609fc055907d0592448419a81d507a23e1c0dc843d145d0cd639280bb20fa04ec0f382c92242022c2f2913b04fe0124511879f04521ffc77f92ab07fe394a164c725017641f42f2913b05432bf440d8f8683cf02ec89c8abf0e4a179405d91470bc6103409d80490bae168453f912f015613ac1d489ab278e09fc1bd837f1cae05fc250817501a61a3c4af89650c26259a024c7250bc602ec0248b351341063e044807f1dcd02ee05d8335008e45ac2f480bb066a011c8b340bb81760cd484880bb066a2bba05dc3350b262c240c78227017602242c983350e4a17942f1800f0542387473681e701c64a1c0138e650fbe049494180c1047e0b22150c18f0112164c19a83db05423e6c7cc812510b63d9a1edc18f044e0cd439285e5090a038c093917b0fb2469c43d81c323490a860c78089066a0a848ba885b12d10a8600e818f044e022439285e5054200dc42d824d25210a8600e818f044e02ec04483350e4a17942f185d70baa222c102929903321f7c16582d92506030411f83db024a462c38d81c313620a841a686ce87b7003c164c71b03fa26c415382a3043b099c50d418f817602242c983350e4a17942f1918d233208f47ce8e690c762bf43f1917725921f4c4028a408273170428c82c9064d02ee39293c7066a178c05d86370e4a4f1c05d8593066a1a6439293c701760cd457e89950e4a178c1e0840d044e4f1c1d383350bca002c09c9191233e19645999187024a125427083ff071e04c411b8b831e2904e639283c1074e10cc11380890016009c14192870fc61f7c3d692a125060f7c1ed821d031e0fec5f881388b270cd439285e316a622740138083066a089c07192870fc61f7c94185931522257244ec3350dab1c942f28afe8c9b00740118e0c8b430efc54243ff8e4a0f0432693c683ab0ffc0ea85a107550b1616286d491131c148c5853922e51c1629a853722fd0f463928705075226ac1bd837f07c60f42153c201138e26c41a282a690e300d43ce42eb84820baa382c3a50e0a16649f4483d806a20f2382c7250baa002c007838f074e0ea43ea84951672160c3cc421186860842206c40d0e0a0e9a19ac33510a21c942f18b9710e217a486848718e4a178c86d485184f6009c4e7871b0fc20a4456845b3874e1664334845a866b022404685b3153e0cd22d9c089010a011c5668afd0b65173642892308a93089c2e6854890bb17ac81a42eb80760baa421c5eb236d20f60138b78906717ac853482d873a0b549e4481b8f3e0b4c3a1c7430ff509be3fc826e902f17a4819476b8bd64782392c7250ed601242f49106902b478c2f791e68ed71dac0248725172e17a4852480f8bd24702404c01d1c4d201e0118ebc900b18ec9a887e28fb31f643e5476b80921dac8ad47d38a6a279a071c4b10506009c0448227250e038c3f187df0f5a4a0c09c818f04391eae36c806b17511dae2f487248ebb09ec1884749a73e1eac09b4743a5061322392c0492142455c5cb91048df7441c372c5e922090e76046839c8d7f003c1d58b670db11ad629d80ca8d3709f431d4685854a05c2286c02f278e0f04334850d074d19a60b0870c8c8311bc368463b840a00740fb42f1811a0bc2144c07f0511050e09281428c4f0214576447f806e11fa22ac0890df50ae62908454850f0ae414344cb8102132a0b4c01f0e8504ae0958168873f022c1cf40e38962038a19ec08b0679030604680c08c3b02044de43218052240a0e9c32103a5168e2ec861c87bb130c1ee44658cee11922c9c08526a50c7e2b5831e83db004c0f640a78c16029a022c5e30089028604980a08b1b00ac1ba45698062231a2a5c6750ad1147e2b5851e82af04940ab43478a360d1a002c0050d0913ee04692ac8243120c035812089ef))) (q (ReplayFast.packedGroup 6 0x1c92218c5ed20ed06fe29e8ae480e306fc03841658cee10c421784c3097618340b2893a841b11cc30b4117822e0834037472589da0494251471b85aa1d12371c27b0e891b7603f82250046504236dc4e102611b5611294328b3f167c3a5463d8b3e116a262c227044a3c4225ac5330a72423a253cba322e10a06140816a82df19d4253816f0e450d5e36483570da1026e27681250135120637992d725310c6e305831a88fb179426292d887d300bc48083e907824f1c02384470f4e11f223bc675096a1504253404188ee120402045c58bca130c15f80d10719112616b82708213178c3058045055e042431e43bd88ea0332184c60b14010176224805c82130c240844171877a05c2254c12525bd11be01880910615114629d83d907650e46005804707210efe25f841101960fdc237800f0951092e33a824a877b12ec1df82df0db60e320b8c1710d221714208844d08a105c61d285d50bb64eac25d84bf07520ef457480ca8137026c0b846cf9e5a109c8f643798cea11cc44084a1008e0de439c46b78e76471235ac12500f91a8e069804e8d1f15ac2b884a28cff1cec3f346398e760b5c3f346358c6a0b4c16c91708c6b422c16a90b88c27068422a45d9898619c425045138952128c33886ac893700bc00a42ef8cea0bbc3e743d7889a1b8c20641598a2605621d2c5d909ce138424d8447074a19fc20883d68bb31c3427384e1093619fc20883b28b8b1a4420883f081d303a42c9c0310b8d03ee049841107e603ec091458181261b6415d83a6893b011c24e4139805e145428981388adb11e41f4438f8bca19c41a885770ada0f72193c02f078213349ae82df071e0c9c2eb81b4867f00c42f284c3278215fc19f93448aff12fc4ab44f5844e0662259c3bd09660e32266c3bd12f212ce239870c89634f7402693b0868b00bc23e42df8016011c9a2425d893612fc3f282df0721048e36c812304ba0d14a01449b882a1a8a0a6c40d0c1605341fa8447082112568b0873b22b511fe275804c82b7182c05384170d22056c15783f100120e9427a446f8b2216641f8446b812618e2228c3d90195108621083c7005e137a220c4c30021106e16c841a887720cc850441b8a6e224a0c5ca4b13e2062c5d744118a821ad2206c41b0822032a202c9e305b20b5484443db806a0a221e8c03526d107ce113933b03e509de13d82768763023400e8856837b01fc94981bc8733089403f92db0eee2812183c113060d03ae04984170f220abc1ca895901d613321bfd043095a40ea1bdc73f13110dae8779079223e1804804434f8e521c9c2f343258b06146c06541f3844e07ca0abc5eb1e9900f60ab803d16090bd69f7858c85a317ac16840a9808e02a2168c5e91eb9084e78785ed1e1105a6410858c807b084c01e802b02d1084e109803d969e00f42f185e91e49084e1098b4f007a17842f48f5a849711bc364421382d200f413e8213266a21d43fb4213a61a12e401e8169042609f40fb87e110b22c8a109c27d03ee1f8c40f84b682d32d2c01e409d808e02720abcf0f007b00f40258eff04fa05a4138403d9dfe3d2c2f18f21009609f43fb87db079a080c01e8f3b0ba23baa01ec03d1d863d2c2f18f211dfe012c13e87f70fb60f3410187fb2506200401580470baa024c41f8f4502063bac7a988a7123100f677f8f4b0bc63c84015804b04fa02143ce8eff1e96178c790802b009609f401e803b1e623b540ab8f450e6e180a0f3c27d0a9105a61698eea813b13ac054404b82d228f40258b9503ce2ddc21d803d0efe269401584fb010e26dc3ff87e3147e092c11f820103fa0a4410192a704260272125c7670f2e4f1458a41e780962e540b48a3d03ce00ec5358157147e17140d48a4283cf05a451e804b172a1dfc4d2802b008e28fc0f3823f04020a442e281a9148602a40ab84d50ca229aa0f3c169147a26940258b95010e1dfc0158a3f058e171204ec2730b89020601b83fb00564a443a4809d04420dac0cf847f01fe030a025c04b0ffe1f8c1a7404b81020c940b48a3d011a1dfc4d2802b255629ac2e2827b0ee2012c01c84af03ce2dda040c169147a1dfc4d2802b008e176448d82f508060a845bb82bd103e4a8404083730732092a15ec7e30fe60b4449a861c8543100c04682a10f16080c3f981fd047e1872040c169147a1764023891b05ea020415e42db80564f6215ec77f134a00ac3b842a1811a100c3c682d082d305a40448a3e83cf055c521416982d20c9402381e705ea085e01685c683cf079c51f821714d6171415e8b95007a2ddc0ab82a114850af651f85c505a61dfc0b4832506fe4e4c3f042178baa00ec01f82bc83cf1dfc11289a50056001c3b487db25060b4410181fd047e085c2e282d3147d05a63bf89a500560b6c0b4809105ea28fc2e2822505a6001c3b487db25060b4449a821682d30f445ca816916ee0dec3bf89a50056079c36e8a4283cf0b6c0238157015228fc53584d503cd0e8e2ea84af069105a616d837b104220a43bf89a50056011c2eb85d507620e8c0b443d185b60dec41088290efe269401580470bae175419d809316ee0ec45b283a386ea0fec25583f508660e8c26a84a5095e290a1bfc77f134a00ac02385d912361cf417a437b90024b6c1a7c77f134a00ac2c085c4864b3a8c2f08e9e85eb29747a542db8baa) (q (ReplayFast.packedGroup 6 0x115a163c08515e9093604482c6800b00141e981670aaa0afc126905f227e3f6c3019264849b0afc1e98099119a10cc1d3892107820644043824d201a44f489d803b052a181a126c24d0f3a416c3f38e288f3b00ec3ce4005800a0f4c276812511a30eac4d583e3119f144c22d4005800a155680f91951f36463c1f08539212100161e9800509d6233c04c875705ae225c2aa4169a3ae17bc8e9400587a60ea41d589ab075a10cc1f188d10cea12842558099000a417c89f8fdb23b22acc0b448d187a60eac2198099119e0016045853905ae2ad495688370f864ac4002827104f64032467d2670bde4982466c08b0a720b5c55a92ad106e1f0c958800504e2403413e905a8cff3e447c78f8b05ae14e433f48c996ba453a31ccf931f5e3ec431c8f68918f17bc7f5427f814a09fa462c36d09ed230e0cc82271183089401e48bb956a1a0441b85cf847e4ac42e748b98d9a1ffa45bc5ef202922c62f79266915738c401a8f6e914f0a5436a48a59c661f9c837489d844a0c02449cbbb21f5222e01d90228e1b1c3470e803b1c491c3601a80371ecd112e225870c9103006c724418781fe061a42ac8551ce921fe169809890eb3a6c1dd8f4690e73c2448d8e6090e33a9448d8f5090cb14d404582d310de21944fa862481fb4b9c07e4859844a288a42bcf0f1236399a42acbc31c25047608e84af230d210e8cb8505233d1c1e2f7915e809b1c1c026870e860309f418048398056008c78f483590f6457a14dc3610935082e21c856280fb19dc14d84ed0a861294140807d13be0d0c105451d8a3a1b22419c843235d20a61fd938c9037178c1c648118ce6258a401c60120c11e6e51e815487f3022c0418b1c82b319dc2a3860d001e002c023825707f2056420a84a101a24d1239cc7390d15141e2838739808e1072067c031019e15a236fce570d5717a4729469b898a189a2c5c0470e71156e11286268aa743fc300900689e33e040128eb889af442c0128f048043008400d8e0a881f178c20b932482cb0ebc2c641598cee103c2b884170a8e0564007816482b3151c34a852502b212c62cd893a88ff00ac0118f208177106423580ba877309f416983018aa607e2172c02b1449065e292819709ce138420641f389d21ab4250419788ca149433b85470c1a220427384b10ae61c3c23f8706819b0afc1ff84eb124226ac1ab87990199059e1ff936700ae059c04d4145808e156a04cc431161a026458d881b0f360514581819707720c04586808d03e6072c1e093c70bca178c1d384d50dbe10cc2c5881083e7200c71f4197811a065c17284d7039607cc04687e526a2439c86c87e30d35135e2f1809d219e431c0f390ca83e738f40f98e4686031f9453242e5a0023fd40f9c2d51051026658d881b0f360514581809908622c34046867312c60d842d0883316a207cc401802f03960f049e380470bca0e9c26a80150866135c293830103fe080439a86ab05ca03c420984f083e7023471f81cb07824f1c2f283a709aa4354219827d09ae149c18081ff0402080c11f81f29067023400e8b51044e0ee49a880c18fc61fcc0fa8935018102660a2879b08620de404c48298cea0afc1ff84eb0f460b9433e481b8f36070c21847e585aa00743f241978bca0afc0e58e3d003a433c7fa81970fca38f226cc4d926dd1d2614187488f1f00dc54547018bde21521c7c6770a3d0bc611f80c0828b15f4439838f0f361e3c58d8b0d028a42e484590b3095e0bc20a2c1c3090a043c5868701011a07540a28a648e032f5c5b981d714ca02340a2c5330e02039c01583b915160b545228145028e2f92380c3630056063484c8fef0a660234545803b006e1c043f6c3991076265a3c7cb1b161a1fb4218878f0c922c9a3f6c38f163610c42448b0305d22a6a3f3c27d003a21c21c7c099071e15f23f2c0370f7d0e3e1c78b1b161a2c0c3f285e90fb243923f2d0d90fb309ec13647d385aa1efa16ec03b05b91efe0468a7128422c521c7c79b0afa2c341c784310ace1dcc023893d164e1e3a218c873159901462778050871f41f42188567013a0e3c49e907e8def046437b479b95ce21fa3c8c08d14111e3e32490d08c0709f45d286028f0f1e1c5e0478d8fc61ffc4ff83cc8f0f17bc2f990b284db00ac16a8787052209b43fb87fb0fb64a0c0fb893507391e1e0ff8201040608fc1e692d70739124613e84908dbf436c87281e721c1165614a803b258911e623c845a884320e44a04355806e4b1217dc2fb0e15016633a80590dbe0d521bcc2bf09d619d41ff83a913560eac1ab80d306f20f641de422d805e178c210800d097e12ec06584e9045a16541ab477f8b86153a3b9c0a50acd1cfe046802b0eea13ec41085270f351566256837a85b7100416d438f8ce613ac05285591101072e01793c70782072c1d342bf871e0afa1f5c4ed07d51c7639f83a88e0338dc7b9891b1dc5147e276829b024a1562094c2d5010a04a2278c7e901621c7410044b38d9a28220c2c02f07820ea433484f10309014633a8367024a0bdc15280510e461b442ef85950e02296a15fc5d9057e0ffc28f83aa871f13ac27384e10bca130c1c784b301951d2e33880110f7e12821f5c671024a15641f5473f8db60e9a39ec4ed0ab20a6a394c7010d911c9e41084b68acf19d42b34617846e0c32239c4ab0a4e) (ReplayFast.packedGroup 6 0x48948908a09237906c616281b0823306fc08c80ca84ff0014283807d013205fc33b855f09c2019c08cc3c3023201c2133c4710bd641220bfc029056a09248e091c502cf0b4c08fc29502fd01f67d3802b1f090016002816700fa099c08f83790b7d047e1338167000a047c0e4426787a6059c03e824b06f20d6200fd107003e395a125c4eb0cee1d8c9e38567075226ac1d582a901a61a8c3cc83bd0496134c320868d0e164c4417f82fd0b6901f6002807d04ce09fa0eec027110101f60028167097a01f40ee82c704cf059c25e807d08b1047e03e8005002e0f4c1e08327097601c42b6807d023e0d4c13393fd0f0909be013802083bb059c25e807d000a116415f83d301320a9c11f82cb0036077413780271cb509be14a80e104dd12f60028029097a2894002449d8052127223ac02908e9132e0149106897b00140b383d301320e3c014849d08f2064224ec027200911e61698475052a05fc013910688eb009c8854473902e40c2215c68720190d660638004856b202493f416782ce13ac1e983ab000a0334219867507a602640148a25056a009c88640cd8cea0332063c027018d085601480271f01059e10a83d302cd085610a842b000a0d647b2802b08b23da2215c359085611661e08005002e0f4c1d483a707fe139c23c807088570f4c10a8099085619fc7bf442b842a00140158fb30a7218e21b9c4f10056201a1acc215000a0b2e00d80271c35006600c801d0046381200cce1b00323ae2163c2c7003638c2163c5eb283109fe13f85eb003639ba13fc01b1ccd0926014801b1cbd08560028215004e2ef210ac2150492224a10ac249119208540024249804e001210ac00307a602640dc82d70a7208543b78295087a452210ac1b905ae14e431241698aaa05a20ccd14d0e2a450a076c2050b6102a6788803d0c120552002c3d306c6001433b80a909d6159c2a58379124202744d5800f055202342ef83730f320f8c02c863d0c8210ac125804f053e0a8c1ac870b05964d6c12a8215018a07f410180ed05c609243b981991f0109261e98379124210cc2b382a90492284a076c363013a0f4c27589ab124219dc2ef863d07c60de41b980590f32190414f824b009e0d643858567001e152c1518215055210ac9ad80c5059612ac148808d071e03b4163877304fe405a076c3d306f202641c780ed0ee6116413985e90ffe2e9481944599e421d7488240ed8ace0aa41c780ed0bd22e248a082251ea903b692a905705664342054c005015203b40c8427f810e19dc01d8ba504fd0b1e1c783d32042465c159809884ff09fc06090ea81db03b415f8489071e19dc163803b0e310b1e04385e90bd6478413f926881db1f440c8838f0e322e9422c40a9800a02a40c882bf09120e3c33b80ed220a40c48e982c723a103b62398ae0815303b40028191071e19dc054896315c221ec89e905d174a0302054c087071e02a48ea9105206209f43ce40a9871e19dc1b1847308ea012c3ab80a909aa0f4c5d28253227a0a54328809888eb19dc2ef860915c111ce043864904fe00ec8064373875626ac22d83e30d5a013a002c3d3000a13ac33a8921075226ac21983ad013218f436886c9053e148437382bf06e611d455a82b510623e4c94d877306ea11cc7ce447589d60ea433a83d3124226ac31e86c90a421b4414f86e7057e1b1428f852b05460eb42198f911f66132c3b98ecd1fbe045c07a87610fd21cb45c0437389d619d41e98921135618f436483a90a421b4414f86e7057e0eb4219851f010e0dcc24e9161205243f401d8474893b021c1e98567013219d427583a9075a2484219851f090a14e455a92ad106200ec94d8a7320061dcc2c6902108e712ac3cc874a86e713ac33a83d3124226ac31e86c907521484368829f0dce0afc28f852b052202640ea8433056a0dcc0738087206e101401d8ba503720e4c3ff88ed12710dce275867507a624844d5863d0d920ea429086d1053e1b9c1518099075a10cc28f877306e6100c1fd84730f3223143a584ab06b20dd431f882101ea2acc76f4473a0ce451401d873e856b14e455a82d7106e4ac444a84fe800b00140c8426d806e1f4a002c5f7097a09b400283d3056a059e9b384ed1356049422d83e302ce144a15ac03b093a00ec15a82bf10b90ad62f59035202a0ad445581cb0a92178c832426d897a00ec002847304d912762f5907088e70fac38c426d810e09b424e881f254217ac8a7847320e109b61e985eb04da4d9c21988bb013109b680a82b504d90a0629182808bef1f4400245558bd21daa24ec5eb093912f600287d10bd217ac3e99272893b453c129927488b317a42f5914904a649ba0c4c77510420ea41d583ad08660dd495684ab03110dce22c837280b717dc2fc805a80fb049402b807c88eb1dd495688210a4e50242c6447389da0ea49b383ad0866163423983de877f183c2ef4137897204da166c2cd0e49030611380c0825300d4094425d897609721a2c4bb077d04761b4811c83e719d40f9425b87820d12125c4eb0495042620b8108843b096c10e41d9808e07620a1c14326cd03ae2f180ea80b312f402c42758a2e09d209cc5c902710ae62dc82b88637105c18d4117805a045a228c3670939105620a845088af184401e4077808e01da154c04712790a661548298814711d405141df83be))))) (q (q (q (ReplayFast.packedGroup 6 0xac2ad4095812a04140a68f8b1eca04940b3414d820a0254026814d1eda04941f585c71fc23de40888ec6829b041404a804d000605340928b971ec505361b185670b8e00541b9807902a6231a082c095009a0d8c082814d220e4044092877b26ce0fac2e38015075a0fbc8a390811e021c9401284ab06ea2084400879e829b041404a804d090a053402381250d820294528860b02aa19d45de414d820a025400183630ace005403c8b71156e0b5c1208b7b05220804a148331095222da082c095009a000c242810502ae003c0238125029a0adc819827b01060b5c052878d20c21b343058e2d08a204fc0aa83d7093e0fda0abc3630ace171c00a8197039e00ac03c811f02ae3d720e7d033214a3c941f5811123bd065e83590e51ebe0fac1698023044a0c049384105812a01340018105008e04940a68197014a069433a81550c162e5c7fc41a58e321ea20cbc48514c609ec16b874304e105360928047001e400481b8083014a419c3058451027e05541d4844d0ce205341e288a4820b0d8c2b385c7002a04140cb802b0bde06947ff8ef30ef64d9c0f783ad07de0b320d2c02b00f20b5c1208b7b052208045fb9429044a0cc42548edc832f17bc81a90a71e520fac08891e4820b17bc83890e91ec20fac11287fd24e902560268095020a3e2c7c08167008e02947c4860b02aa19d40d241678ace0692082c095009a000c0828faf1fca00ac0b38047014a0ca47ee86530c1620842288155075219c41d684b71fc1059e2b385c71fc6229c7634105812a04ec0268003020a011c10a81d502ce065c27586750cfa24841778155039e0fb407384a1098202ac33082d50b5d065e04a819082cf011c7d980a504f63f7c305845102aa0ea433883ad0ca61c9c7f4410586c6159c2e3801506e601e408281538bde3b2c08fc22517ee0a44a1941059d9a3fac7be8225052a0b4c4364095809a000c0828153023e441c0b38047014a132c840914101060b5c305809502aa19d48a441678ace171c8a48f01004a2cfa08fc03b02ce047c02380a5032e19d40aa860b046600a45ab4197814a2adc01d808303720b5c0148819012a0e4c29391430342204c782411f80760d8c2b385c7002a047c42382d5004a2d5a08fc03b05ae019c08f84d682cf41d42f7910b124210cc1754153800601340828153032e00ac0b38047014a07cc33a81550c162e5c86d41f3805605fc59f90e2832f00ec852802704f6020c16b874482a7000c02681050076054c015806682ff00ac01d808302f30b5c3b8807c82cf00ec1b1801500f22de20a9c003004e00ec08bc40516ad041601d8105022e452c88690870052048208bc047022e478c872802b014a020c13d926b0b2a182c939867502a9045e023803b022e00ac05281530cea0554305823316ad054e5bf85ef21d104861698b56822f42a4041802704f616548f38b6d124104161b185670b8e005403c81052296453c0b39086820b04148f1927321ca00ac1698094820b00ec082802b0bde06f47b04105a3ce101408f90a881eb0b5c3e6409580762cda03ec27b0f190136002804d00fa0254092809907f203d489190ef20120b4c16e8f8481eb025409281d50006039c04c8047009a001407a84eb0cea19f449083a91356055446281cf05721e641d683e30c1e18f43628357035e10b4250868d0d2612ac31f86eb044208ec101838304f6454a07ac099000a2e5c4ca406785aa2d5a026c095024a02640028485009a25a45cb9008809b000c0738095024a011c04c8005020a0ea41d589ab075a10cc3cc845b07c616e402686750cfa07cc320815509421b140e786930dc21a34151860f0956045c05880f5061a067c033912321de0bac7c240678112009c587803b03722acc1c988210b1a1012026c00f00ce054c0268b971f2d01361d680890076013421f8771153208fc3f183fb03fa080c0908223254d0416002808909aa13ac0828152812b0264001800506c6005403c809511a20e5c2768266812b159c0028153020a13542af83ab135619c41f184a3095605fc0a9810509aa0ea41d6803b012a2acc3b888210b1a454c12991c282a7448c877912705a6047c7c2410582fe00ec04a86510ee20a443f98201047e041448c917e820b0a54919923b05ae132204ac02b009b47042f791c48007000c2a3860d0cee0d8c0aa809d008e041423284e7009a1a240bc8197088e0fc2001c0030cee001404a81250132011c03e81550c12054c0b982110076189c12086b3049a0a24877409586c60054001809480fb28dc78e80232201000e283800301320494023800f0cee00140aa860902a605cc108807d018e092c03342119f4e02947e2407d916601f20b9d1c1014a48ba0a9d02d014a412a03ec651016e0a44219873503fe08041d381210826232a033c07d093a054c01484788007000c28380050ace019c0b9817f9f8e17bc7e54173813219dc2af851f0ace135400282a714fa194414881198e6a07fc108942880cf141c04c86770a3e000c0028a7d161e0d8c00a80790cee157c27384e109aa06e401d86510ece0a443d887350402053c12a824702e61bdc03380d302f21c2a001c5670cee1cf4002850700fa19dc2af84d509c2139c04c817f04fe098c08c8475093a134c0dc8573009a1824001829502a700a48a94003800600040a985eb0f6a) (ReplayFast.packedGroup 6 0x14e4219808107560e9c7ae84e109ce023c3d54179852a01f40b8809905a602249ea87ff00fa000c5c48b7b044217ac032823f227249848e982a700561e2c08f83fb0c363d320b8c17100060264169808902f248cc8f0926f22920444015825326a21e2c3fe8f5d070a3ac20bcc29527aa1fdc3ed8b7b047e17ac0fe913924ba12448e94175811a21ec86d8bcb1d5105c62448171246647849348649229105c62f5806510f649520b3c4b90e91045e305833a80fb01f438040fb82ce396a03ec0fb00fa069207dc0030126113c19d819301ae22841d385d50bb6182c07384e109ce160436c85c30a7603fc07d83f300d6044c1fd83470aee15e40e481ff03fa0d4414382ad047e0224375826b043208cc11e87a30c8501f6001807d07fe045c0a985ef01fa17a489e92671d4a1f9491541538782072c0cb80470535045e03e867712c60afc04481170bde054c8c9919b1cde216c87d41538bd244f49318a6924b1045e33b80030782072c38e83a7008e14f40da83d881fb17a48c94081932e20dc41d87c32562247a03ec117000601f400780890bde11d404090fb22fa457c8d4853905b22a2478b81711cde00dc9f18153255a1f0411f843301f905c608986bf0ef210cc37c80db847e1a02040c4750112000c1698b97229e449c0bc88bb0f4610cc57186be80fb045c073800306c602242f7807d21f645f48af91a9005614e416c8a891e2e246c737803702ea06240a992ad176e06c432b897680fb022416980db02e200a40bc807d0102055203ec7d91d2a2b4c03e4081a4763ad401b827b01024f620bcd14f1cb609b4893417180060eec23a8171229e449c78288bb0a72068432a824e82e302240aa811f0fb23d020aac8251ec1050620192a5132d045e0a08677008e05543048117014a17bc8a18b972335055e9a880c0828319dc00183630abe139c0b88179018e02242f781c1039e0a9c378823f048a1ae43a8845d0282055c01b8eb303de39ba0e7c5e9227a48ac32492588383479473d910b22be00dc298414189ce138433b80030c1205040aa8709069e18cc38e82bb018505e6001867706c6010c1dd8179011217bc0e7860902aa115c0e081ef21f607848be41c1a29a070491b41cf86c6073c0f790fb22fa19248cd41cf839e48da0f7c5e910e2044489e41cfa29a1924936419780120e9c0bfc0e500e105e62f791e52216457c0888f2882e3000c33b855f09ce138424481bf0db61c7406582bb07861b6415380c700f2023c11f85ef01b6055c01b8e5b1d2a059e3248eac82af1da4126928321f645f430e8f16829f17a471f40b9817241a20a6c76b23a5045e2f780db8bd2475a066c5e923b102e62f59058812b0d0c3a74005962a1ffc05c40038006035c04a800500060334919800501b5041e2db922a812b000c04a80d7874a05c41d483ab089a035a05bc1590a49025600280658bde02da001c0030a96019434c80650006001404a810722f2045c8114107820e025403280030a96045c287409580ca000c04a915b21ee002c004800522f2040c8d1803b002e4254041877114120b640de919710322eac789409580760194001800b0012005c0838103012a43f483980830482054a04ac003020e0194002800b0012040c2a580950076005c042824102ad025601d8009002e458484c8083000e1dc43ed87f315e62c5c2198bb9027d0196001854b03220194001854b0016002400b8005012a448c8a4814d022e40420a6c0052246040c8a588a3210102560018065029a002c04a814f022e40cc00580171ff6020c0bc80351c5a085c08f8ed8829f002c0048103022e41aa04ac005012a41320a6c065029a000c0a7800b0012040c2a5927323c205fc871414f8006005c59f8003001600240a6810300ca17ac930414d8006152c0328005028748cc05bc5eb244d019603280030a960642032c00300ca152c3ad409589da0252032c003016e01942a581a5022f002c00484ed0a3e26ac3bd93670bb611340a18281082102de03280030a96002c00283970bde413c23880958a3e26ac9b380b7119d01960018065022e005c04a41178bde00ec2a58017024243a2083c0030a9600142f780db8bd248aa05bc499075626ac1f140658a96002c00480050cee040c2af84d5013200ec00b80830372272405b86510ece20842198443086e0a4414a82930f2e1ec41d381ff040247146d88daf029e0eb41018065047e0dd45b292951d2a036c2ae850b020e0a62082c27b1445025601d8066809b13249c987f0800701340018485012a04148758f7f21ee045c02380a514ea00a483990f51566182c410845102aa0ea433883ad096e43e208bc5670f41041624281051f3e456c0158117008e257405290951566465c410860b08a205541d48671075a12dc8cf41178ace14a2082c005020a011c08b8f93014a3e7430581550cea248a08bc48505ca0494023814d022e29cc0528a410c16055433a850e822f0b9401d8117014a00ec17280850482189c5ab85ef0512054c11082330456425c3058b1313de13ac177414d824a011c8149161213202945598bb9104211440aa83a90ce20eb425b91a6820b0d8c2b385c7002a248c03c81050e0e143c3bd9367075a0fbc2f787251e2e12ac0f7858c820b00ec0828241029a00ac0abc51102a70b6458a414d85123c1a082d1611e32)) (q (ReplayFast.packedGroup 6 0x1aec886421580363972108c367024a4dda103c43911a5018627782a51326018410341ef802e4a242df41e18e7614e40f0416d89de04340f7857b0d090186030816c841b0bfc17042078cea13bc14541f38c1619b20f7c4ef0e45078616c842083a3105c2f1860b0cee095c0e88345001216ec12e41d585aa087c2e7876c80bb00c420c80910b52168c03b83910afe4b6414b851b00b9073e005800f01d60c2a0ddc41709861b5c20a81ba8383105c15782cf0a9a17042e1858306ed06ee2e2828c8373182c049805d081a0fd20dac17507a602643a680270bf506c611293ca834b05d41e9817e832f00d40de40e5844a03920c4c24107b50616299873b17d23604210418382ea2d840b4417f835202620bccb611cf105d60ba8003085105d61e98171972e02620b5d3511685057e0018b430bde2b4c89981c3201504e6443829100d104c636689d881e30e642048821095e21e2038c363005e000c2868047002a0f041d4866900e206c4a1640e58046037e60583408087010c04c406d8376264c152806d0bb9026e28c85c101bd010e0218b0b02620f0404d802f00060d8c07281850ec606ec1d3804702fe0052072c02f0782000c1b1850d07520e9c02385990272005427c80f101ca08040af8502813704c404d83c107520e9c26a816b09561b4c245416b8b32133422d41318262010c5854153895e053616b871e828717a48de41318086026c09891bd0c0241240e18065245504c6021809b101e180409881c314f504c602184dc823f203c8de409b8086000c90f8003115d01f615e92a110d5010e021807d0782000c28683a9074e011c14d80f101ca08043d3850280fb000c021802f078216cc1d440578cb2060a021c07d00ae026c098818d077614d402190f70fda3c4a021c07d00ae063429a804306c62ccc2f483ad023e215a098c07d013b000c297409b80fa0252012c0250cf101f60d48057013a000c1b883bb00860b4c2e8820300fa17a489586b11e8901f6001912f0d6221d202bc057000601f4444809b0116050c0a681c302623dfc801803b00522a2a098c1c3011600ac545862d0262222a0a6c07d133d050e001888921e23e640158135038640741f09184826b000c4fc4133833603be099844880fb015c04d81a90006197c001810f00fa2b0489a82d701de070c0ea900b0372039c52240ef80062e6203ec003021e03bc03e81c3005604d416b81d501ce291445d80d50f7d04d60018bfb20a903be001853901de070c82a802b011600ec5d287e327b20f541b740ef8006494c2f592448137000c02b8ad7013605a404a81c30e9a1f1c2c380ef05ae2ab423940ef819a478a04dc003239e3ea48aa82d70136070c81781b910321dbc21e91ca8137000c8e791cd239610f45134057826a015c04d81c301de2be4300842a826b015c04d80ef0056070c0d4862d06c604c4811803b1566238426784ad108504c629a85e907c2407a077c0ef00ad03ce3e38aac81df06a404a40638bd23c8202bc0030852026c001852f0386022c001809d0056015c30884cf00c617a47e78ab320a5018e001806320a1015e001802b0386022c1b180570c12141498f80f301de100c01e80af0566227a079cfcf20a6180c92640ef80561e2c3f187ff0bd218bc0254057890e015a04ec0031151026e03e81a9133d01f60018b9b000617bc231406380063f3491e912b00760b6a02bc803248d000e03e84ed0006228402b8b0d00c6015c03e81250ace050c4ca809b06c601f4092800301de00540db84ed13f62f0c02b813507560ea41ff813101e60df4044809d04020f6416b82910a4e1892077c07d000603bc9b3409b80fa0494276836302d6026c35a942b0e49015e02b836907a6050e0a1806380fa13b41d483ab024a000c1b1814d002a4e0403181fd01e605aa0a6c07d09da0ea41d58125000603bc078816b00da07f202bc05707a6050c001807d024a159c27689fb17860f4c1d583ff086604c434783d90136149c04c808d036e03cc1ef820110620a443ed814d0c56469487d8a0d1e2d05361698624828701f409284ed00060eac36284530b821f54429405780fa015c0928567029a050c8eb414d80fa015c09285670aa9050e03e8057028504d61c7807c813b44a491c81111e8502568ad85e922ad01f6001807d09d60ea44908b730cea04d404e87cf0a42025415f86c4813b19d41b1809d0bbe13ac1d483790d8a1f542908729094102561ab80950dcd04d603e800312421d8c098867506c602742ef8567001e152c27588a1075226ac5b98bd70e6223140a6834b026a1f3c2e9860f0dce1b4439684c1164a1a9418e83030c7d04d633a86090d4604d43958575041a02ac1ab87650e06185a0a6c7e903d607fa0a1c5ef02e10506121821d03f9047e012814081730b541699000814b2edc2cf83aa810302340448b0c80fb01f4294807d017201f4052808081af01fc08f40a581ae050c15f80a5029a438c92f926f1d620b4c1039148829b023415f80a5052a05340a9803702ea006c3034175a4e2006c53841538bd63a820a6c67712c605d2052c00307fe054a040c07d00060204049844f0676228408b85db09ce160429d83f3036a05e4052814c82f349a42f59254810301f4040852882e317ac8e9408180fa02e4001807d02e205e491990e323c249cc2e882d31176) (q (ReplayFast.packedGroup 6 0x2dcc36c812300be087a0e9c0c7028e228422781170b52074c4cf42078486457a0e9c4d5074e0eb43ca801704f6074c202852d214604348ee41d389aa0e9c00b838106fa0ecc2938a4f091d051e063801b21ee051c0e0c17f2245051e87b914b11421354840810d9056220c424829125062ed2063c1c1018e0434888920123d24594046827b05aa074c13893cb047e1fdc11281fd0fb63cbc10183cd178646b2086c1c1018e04343dc8099021e2cb404080e70c6a081c45e8027041a094406d8f0910e62f0c8a884af028e23841528037203108368b8827b0c46288c257822523722f0c79c4207a3ea036c8b141d384f620b20a3c2d9125a212494186c2821b031c12640db804e032413d89e11686169407a8b4d0f8a4b243b887fb05820a14182819b033a123c4268baf05f2051c37a889b1a56074a063c1c101b6031c04c8a070d52221416c8081021e009c47e853904a204348c28f0d0872081c27d80391cc9043629c802705b21f4c07a8b43007e1fec3e292a1250621340ce8ab51232036437a40db8382031c0738a0701020264087820b0a6e0b6445e820d02aa0b6429b802704a223fc10782071e263b4421c80db0219083e47f82d9041e10e473590230072043411f92f0841f1a04469823f021a269a106c53704a2083448d8866841b14dc1288827004e09ec5a184450ee212bc01c885484172f240aa8a86818f031c10742079236023c089802d117a02f4357820c818f0704503810f01ce031c14980990a6a055410391a905b2094445e891b1e2d081e179843903b505561cf8b42818f02041498099018e077412a8e6f234200e410340c78a6a17cc0aa808f018e2d0c9508771041600e4758415584de055414c803904a2386214cc2d30f7d095629a82f309b210e412a41ab8356487a14ac5f10bda4982149c06515910a36089802d03010a2e2f88f5e850f00e401f8e32850317c483540c7802e00541b080c6838307043dc863510c609fe3dd843084db42e4135c9e12161099e0c7832b0e5d07060e088ac83e70d940f94263a4961d048c5425781ae3d1a0e0c5a9140e005c04985f1038217b412b918e8383468c872827b016a1c448f181c124d5095e00b80d704ae1f2412d425f8ee20e84247425b816a429212bc01717864ee47778039154d095601c8e6a84a702245548b1722c109461128612849f0874126c5ff1585092e87481552351070630585e30381091e4f0920c848b022409c4243a112458424a841a847b0684112853708a908ee9e891fe844700dc0de421d8be217cc12f420f8be2083a10cc03f037902d613d8653016908568f189e123b5083e2f9924e83b717cc8d041d9a30a491c4f09250839749a44f09272836746e42a491b0835b459490089e123f1069e2f4920b240627848b34199a2aa0e6478641858a7e1c3a091c44f01260614074812281f3113c0c280e903b1025e88d887b2229006e5038097003502c6345860d0176056200dc21d0332006c05884230086190c306833b0dca0dc401486ed0bde17a489e8f8700da2a5c80640b18036066410e806780861a440c283c10c1a14341d483a70bae166403383e50ade0fa40ed820101f250a2037c06f058a02c20ccc643031708740d280a082bb13dc13487608143028450385fd04561aac077c5ab006a17a4090907c8143190c10e801b0326057c04c81a90bf9026e01781c48037006c50380978006163a00dc09721fa41cc8788537043a006c02180e716aa02847bf809b16be43ac56d87f28143010c227873111421d8426a8644812f087458c874705ae025c00d804301ce026c21180a106e2085c257814d01de3ae2050c0ef1f01026e01783c10a1a1a440d380e9278e0e9c02385e50b32026c033825b019601c42b783ef02ba15cc0e185750316167c0d9873b0331025e10e801b00862c6450380e705a6028404b41858396011c02a40a1889e0eac1d384d5118a1914211409780860cec10c85d50395019e1b183c10b16126a00dc643043a06140af8099012e02840d68099043a057c503801b0352019a099c08305ae14dc01a85a70ee21db442787ff0f8604cc3eb4185812e061405041ad81de386a0c2ca070456088a050ce5d042a421c7c880350241025e10e8747012e43c472481dd014243bc839808b0a6e2d545458185006e43ec0e19002814343c483985371c92113c5aa8089075613545f4936f21f600dc1289002812f0874050809702bf05d488f40978e8e028404b821d01322b0408780e7035a06a41b591008143025c10e80a11ca2440c83d808902bd028610e80970e8e083c050421f874e1edc3af420f85ae14dc227809311421354415884901121f04941819d250a06dc30f40a1889e41d41d388a1075a135410f40978846039c3a3821d012e043c56080a11786049c0d6c09905ae070c0528bb10e7606a489340a181320b5c0d48efd0342093c4f5823f035a07f41a689ae812f113c34880a101d2199404b82d70a6e0eac26a882b10921f04968820e812f08dc83f809720fa2d5432c8aca81df14dc5af82410fe61fc412792c9256203bc2464233a61e011c9a2893312ae2dcc331422b818e09bc074801b1c99019e88790ef1f0a44a40218067006a393a111c5e90445056e0ad82af0aa2029a111cf871ca600d4033421f864212bc547421d940e163a10cd11d226a) (ReplayFast.packedGroup 6 0x46c45fb8291110e426a019c7bd00a6012402f80b50066085c2d4801701260d944c68089018a15643088505027239b2062c0890b52005c1b280c5007239a425780e2806702d43de80530b52005c024860d06ca04ac01941398c1a0d9401c89ad0bda17cc41f804b263e4692095c5050c2208244c6811d0be60dec8d28f15263e0e64025882102c903163b885ed14124632019c237016a017c3de80530b5200cc3988049018a16a400b82091351038e4178a0910ae207c0b240c5898a18348ad91591e0e038c0d0915d0cde455c3338659138207a42ab8185035d02d602f87bd00a616a400b80c5016a204c2938b4301124b2412f40c5818a012208bc27d0ca620fa063d1df113a3c92062c0170126031c1b285050c2218342f685f10be6031498f803d0222012a063c017016b17c405a874123b5017e51a87bd00a616a400b805e818b47847ae926f073220fa02fc5f104b5014e2d4801701260124306836517860a6c02f8431018a19cc98f805312c60e241c580ab046e0d6c1328527035e031c10484c517ee0a7c152817d0255031e13d8653109e1234063810f904a1eca063c5ed0be21b2a062c43101260a6c02f8bc30092136c062810f17aa031a087c0db065a05dc51140db8be617c49378a6924d1031e8b680e322d10316049860d12c60abc20b86fd08d6029618d82390089017e5039117031643b2024c049014a2e7c02f40a58092028645688b480930124062805f01b6063456a8099021e101407380a10386029402180990102031c80b915304921e3c72f40c7968606a473a9351205902960c6910121d6058c88640a1831a02945d880c70142045c0c186b72381045e24a915e818f0634880808b018d036e02f800f018a113c1d387b71142135408b8049031a101407380db0332070c0a086bf0cd604e40ec915b0c8a42220ecc10d0af904e60c6840522c242a48ee808902721e8c0358e7c8333017c0628049114213540c68815040e043421d40db831a43ac886810d20e902868e3818322c1012602f80c50142012423381b5133d012602f80c50092119c03240a180be031423380db00be031402480470a1a0284299810f0132039c04581d8814343bc050912281b7017c062804901b62cc40da891681f306944cf40db8332421a024c44b089e228407c83a7009214549fb40c5818a017c0c6800f0192076c0f080db237235648a8835d235614cc04680991686219448e87c525424b240ce819b2552250442f81df8b120c642b0846103bd078e0f192a881b7017c0c6809915ae043c0738405031a2634044818d02aa036c8e341e183b6017c0c68a0721fd076e0f581db018a1ef402f81e1178e218c023800b123a2d0c25592a1072a0fec19e89e104a21b3a0f5c1db018a1ef40f080e7146a043c044825483c3031404c41db818a017c00780c903b648548b88d9723ea023404c8bc705a62d0c43287c525424b240ce819b0ac6123c24685890632158421a81df829214040ef41db818a082c04c41d5807e03ae0de828a81b3002c00782d901121f2c19b819a818b03643de805f031a0754075840503ae0634005800f0646426c29b808916861f140cd819f03b6107c06282210209076e4f091b081d7075406c87bd00be011c00580eb25b212ac0ed81e10c6a422c8b480890fae089c1c341e194ee011c96c84ab044e28ec3eb936d0f95076e02f80d903aa011c96c84ab123a10c20eacbdb0f7a0a545cb90b881b31ef402f818d03aa03640ed9089047a3c1a0edc18d03a6076a06cc7bd00be002c07581e101b2084c4318023098a08341048bf70be20a9481141e180be002c07581d50f7a074c08383b683ab017c0c681d50f7a017c00580eb03c22f6c0f5802300fe089410f8bf7052221b431a820d0171087e112807f004627b20f0c4a703c23bd440e8f5883c3092c2f981e0820f17c4083420d804608620f5c28b1e710786112807f14da45c20edc84b1e35041e78989e11ea90196032810683b302645aa80c683af456c2f8915083ab46e42f891e2818f06640528bb103aa06a487d80c721ed0756893873b2245066687e81a92251057e0af90f0804b4554786819910420092091c1232045036606c85f117a5074e01180d6835700ac0118f2483473b6406b906a80df07ac037416ba432035c79b41478ed24a0c0ea4123a042407c0d18ed081b3076c8b540c78a720b6439d81e10fea10cc327823f074e30441b681fc80bf031c06c805f230a44bc0ba81d9022e487a02fc0e7018e036400d81470386017c0218099021e0204164812322e6411c0b58e8a824705d48c58e65096a407416c890e80bf2f5c0e18b7303ae16a4049844f05560e9c02f84830246087a0a3c01b018e03640a381ab02ea256a0d8c27b0279051e0138117028e17bc8c489e12491051e13190ce827b01fc0d8412d8bd222c206cc147018e074c087829917ae2dcc0e181d700860b24073809905260224382802717ae2dcc3a786a90086083412182d90e9a2a2c5d88975148a1f1c3bb813d0336246406c812d0cb9090e0138e710f1e40a2106c02704862f0c106429983a6043c0638147133e0a4e073809916c2069413d80811446089412a91c717863d0a12ac2d30a6e036a121c0431cc6454c107d01b0b9645d2106c0431cc63c2c111901a83a7031c2d48093089e0e9c3db81d30386)))) (q (q (ReplayFast.packedGroup 6 0x282c52c807f1de9045e13b8f58820b281c0508011020a014446d4105802219d45eb8093020a043e305816f0a7615040dc874f0b92138c28e8476820b00442d48061050203e64f08a6e81c700e446a40c58056008c78340bb85a6230a05ac2d3110e23045c440a1802201a6001824e8093011c305800306ce177c24f867110261e040b585f30be249ba019d1591cbe4a648ab401180d2004402480330912064c021815f018a20440e180bf145a05d40468e65230e059c80e4069809200cc3048011091218440c980b500d2031433980a1034a064c30884890c1219cc1b1888d014205740e1802b0086023415080a9020a047405d802b0e6e21f49d283fb0c7e1c4c14193fe817739b402587832049028658582e9246217a43cd4069809200440198069014220440d280948143004407c8069809200440c980330176204408f4033814201240088193006648740ba91828067004402481930066028405f80690852070c3249047008619247459173139e1f743c480ed243502fe8dd817522a902860088049032601a40e180a1017e010c071810f022b39a481085cb2319043e00880490326028405f80e3036a2d848bb40e3806600440248193017e02848df81b522b102fe0248011032600cc03481c3014202fc071808d031a010c04c81a90492405c0ab8e5e81c705cc0c68142817f02fc024801100d2028432481930086070c5b0820f1cc502fe05f803300220d8c024819300d2010c0f780a10386023406080e31cbe4d4480b40e3802206d405040bf806600440248193023d028601980bf01422caa05fc18d0df5028605f80e3080200cc00883630092064c034804303de070c04693d90142392401b900281c700cc37d40bf802201240c9860480d302fc0088069006602ec0c18636817f00440348033017619240b440bb809200440c9806480d32dbc024801103264c2c43d8b68806701240088193006602ec05f817501c6010c8c18e65011a007403480c1054a4d4480e40e3806618a205fc033009200440c98a2c817700cc02480110326057a019c011016a038c0da8b5301c6023400880b5017603140da81c3008e1434005800f017e1934060810f022a39ac706865900650456046885b040a048a087ce6726a2407a05fc2270022112c2d08b73019614341198425098e2c7c0ee8053017e1f7c08a928305e226c2071c0110092064c5858049002202d405d8193168a0044023850d0092064c56c80110092064c1228098818b0044024819301f2019205dc011016a2f0c05d80e30386012400881930086043c32684c5011a03148c690211cd2309493e40c5811a01240088193008603147878e0d10b63b42062c0110092064c0628098821f45dc7858e6322ea043c80d40e3933e02ee5e18049002202d40c98043017606d40e180e30bd23cfc748922f209a043e03f885a81c73a3479d9049003a088a06dcb43048a4d4482540bb809200440c981a500c902d657c80a1809200440c98097967a0262045c02b025501f6011801d1c2101be011801d1c29004605080b50022218a019c0c10f260234113840700fa15941738433047e061a008c0b5002200cc02480470026038a019c011016a00cc05d800b147602242f980db027600fc5d68bd70be245e48cb8097044e022c00e8e6b02261cc437c806f047e0c1c10d83fb022e1fca06dcbd50be2465c8118027137102ee02480470026183498f8bd4816b00440c6800f019202ec05a80db1ab246ac046809905a614d44328b430f8a4a84964819b033a18842b1885f03be123206dc09916864a849648aaf008e002c3108535105102d605a80bb8022063402380130092183498f80db0176073c41940bb8022036c02380130092183498f818d1066004406d804700260124306931f0f7a02ec26d810f0f0d036e02487bd01b6063402380130092183498f81cf0271036e02380130c1a4c7c0c680db027317c42f991e081b7011c009860d263e136c2f885f301b6438a095c01d1ced004600888b5002222b2082c221045e08c43f48bf681c722345ea40c58046101c08b80c0812f17c48cb8f130046101c0de83a1193900460088863002228d2045c771018100ce50390ec802301240198099012e031408280e30ce6258c045853505a630045a1801109aa1f1495092c9033a158c24681b70d0a04ac300814923661954437412b86fe40aa08bd2a10c41004629a801109562a8424683fb1092202c20541058066031455740e3818a093204bc0c50066012404c8097155e038c045853505a62d0c60087c5254213540ce81b70d0a041408b91b10c0240fa08bc88714f20ac2082cbc3065a0412071c535222a0b4c60088bf09aa3bec5e1855321fe1a1420081b7051d025e5f780970a6a2d0c56d80e2812f2f0c1968105012d038e8d8887b236d031601980b5813205544b5405f8056007473a4033806622d401988ac80a707d40ca81f880671ef402980490066218c2d480170126183402f80b5018a05dc25786530691031630683650cde177c13d8653074502d61b280b52362204c282909b0a4e46d436989e6816b085c73982452135017e2d48017012618341b2805f022e02d43088505242217bc2f4921700964c7a05ac05f0b52005c13382d31dce03c4858405f86ca3c6c03f805f0a0a03948da405f9e3601fc11285a9002e) (q (ReplayFast.packedGroup 6 0x17bc8be881100ba454a029c6110032014c4cf86730552079404a802b00be085c054806300cb00ac8cf90230076038c84a4063844a17a4313901e80bf0064029899f0ce6025415481e50e1a0176015805d092617a442788210efa464202ece6b233e00d456240538c121a442f1815b082e029c00484df0faa0172025c0850032014c02191791cc6012c8bb40538032021402f87530bce19cc3a9804703ca000c03380e90c9a1c3426280070fb6014a02fc019133d015e01885e3053900fe3e292a10ee2067406a8682805302141208056803300643dc801908620086169827e803f00ac0118f1a8033006400f8029007e00847c281a91ee100fe001803e8043007c01040298032007c0018029012e057a025c6cd0482089c97c4029803e010c0258489036a021403281c30052036c04c404b803e06d404280430b9a1f9c014c0f91d21007e00180470ea602b41b881688033007c00c8028807f05d47e040298b5a00860da8b0e8033007c001865f003e16b400f801916c2161a00cc00300ce03a426d801902ba03ac148802917da008403f8ec88053088420782e280432fb45c482d31ef5007e00180850042007c021802902ea02fc0af8e8b00be00d401f848917b2487201fc00302ea010c745815f010a041a014c021003e010c01f804b091205fc0318035010a44040148771021d018e0428e4b1c9e3954014887b080203ec9ec81c30076388a025c01f010a012c01a817f220200a43ba910115264492025c04302fe393a01fc021003e010c042803f00c612240258098807f010c042803f00c71b34087403f836a00fa025c1a900be1d04747401f8006007c214801f010a000c02582171072018c8e5923f1e8e0894037924d0912125c9238a09081243241cc881f16ca02ec434886080df0ee486440638006007c02582171072018c33d84970006031c03a4063842e0214031800301ca0c4a031c0030bd24902025c0850006012c33d8489092e018c8e58e9b0966491a031c0030482018c001808b018d018e8628e3d0902431a025c0850006012c74d87e72499012e00180850096000c3f382588097022c74e80350242432a00fc04b003e2c6c03191072272180480885eb00da4522031c5e9220a191c300913d0386403200fc08501d60a44031801f1cae00d43b88b431635018e042824116f60b4c58d404b810a01bc10b80630cf6122424b804b01e206ac05a40f1a14a3bbc07890da816b125c10b80b5261a02ea025c04b0bd211fc063404b8bd2428402580f11dd5031e2f487410095018e037821700c604441748f2500462af4063411196c2477a031c21700c617a423f4063842e021408882e901ca018a088c241042e02140888b7b0bd20a445148f4e82230b4c3d2406f810a20f403740ef810a1b343f9824103121bcc01e406f82f203ac148808504822dec169814e8043000c033802102ea01bc0af8e8b01de487a083c7e7244103be01a801d02420262037c00300ce03a426d8429010a000c03780ef006a1f9c8658121249903be71e8e1502223a72010c00300ce008407780eb05220704042824110fe2dea077c10701dd043e5a18098820f021436687ff01d60a4443f827281f306d43ac40ef836a2b62010c00300ce03a426d80eb052203bc010801d01f103be075829109b603a404281070dbe00d407787710c624202083c08501f21f9c36687ff04e60b4c54d40f981f23abc1a08e1681f302141208b7b05a639140728e0881d7046410040e38106185206ec01d15b9033e00d83348173011c0078bc50832033c1fb40ad808e002c007860d0d2204fc226858b064a1bba051c02b003a39ca03cc833031a08ea02ec0a30d2d00fe0018e751d160ba474940398a720942000ca350022028401c873900ba02645038081007e004439c80990552049403c80010e8229ba03cc125004e29642f8822720c1017601c80a100221ce404c8081140e047401fc02717c500e650381710142004433a803903da0494503860b00ba0a5407c803f0be2085401582d513c2436c04486e280bb049402e807905aa03ac01f86dd020d01e602e802700f200fc10c811701ba3bd203cc02720ce02e41cd4039815a00e450380e3007e043c03c801106ce246c16a86dd0be23c9479f802b0f7d01e6008836712360a6c04c8079168617c436385ed00463d32087c0ad00220d9c01c891b140e02845eb810f023d038e00880e30141047600880e381c604162f885ed20b103ae4f081d31dad038e030821100a102b6503801106ce00e448d80a101c603ac056805103aa0a02075c02b00463caa056c0a1140e00e4071801106ce246c5eb85a9021e072403080ad007e03ac1b3891b00fe0a2a075c7710fc6273c08b40ad9dbe419c81b8409045209ec05683af20bd038e008867500aa026c04c822d0be249c4534926a8073281c050810500220f4c028836701d600e40f787d3007e038a01cc2d500220f4c0288bc304de1f4c01f80390362381a075c08d00220f4c0288367050203ac0f7890481d700441e98051050e2f0c13780ea820b04144b580a100222f5c08e810f812619d4087411d8b52005c503811d13c20b5401f86e30112295a08fc1d3020d04762d48017140e047408f808917b9047e01f811f0be249aa08fc7710fe61f8c1298a09215104762d48017007e281c5e18117044e) (ReplayFast.packedGroup 6 0x42040018429003605342d281530956451c37d85e526b9001e002801904de006c8a58f8b1cae3c0401a807b028d00160028863000a16f400e8019000a001c5578845004e00a404c82d7112e4104028824c8053026429c8509106e4ac407a40218c761c5c076401d800e00140108aaf116a021c0138533003a277416b803e8043001400c92010032001400391f513ba4854950869f0131007629989dd2542142485940078042001c0028019005200ec00e82170c6a00cc136808304f609c43fb87db005500ce023867b06ca182c4068048803b00840028365003a182c2f08032803b0064002801c8077179426192d88067203412640298042001c00280190066085c023836504f600ec025860b0051012e0d6818d036500ee23681a7048e4852019c021000e001400c8033014609ec00e88130a4e00ec025804d1cfe00d4042871a809b09ec25782d52599012e13d835d1ce6021445c8270807748048dc8e89125a02149cb401d803a069c123403388da17940188419072a06b4255827b004e15a423e8653109e1234293829702c20f3a00ed20f1d120214113801d111d00a64068078804300640028007108a0084019860b1026149c31a90b5010a09f401d93cb0052085c1108713008e2e72019c033108900ee0948e38806742d40f390b080430014010402b83660f3410187a280531ebc95940258172164a003c0050032001c90581d31e61001e00c80051082074c0a54005800a18b40428005000600cc0128029008600ac8c08e65007645541da8035003a081400382ed07a100ee02180031cca00d400e820522e602144738769076208843e09183084e07341d687ef01fe030c0cf8099096a0b640cd402b800a00cc0128029010a00ac00e803500762a348ba403b806a00740428a8d15e100ae0198005004a00a40218e631cce14cc2f58e6f0132070c3a682d901e63892014c0030a5e00a4015818d042e0ce401a84af09260132014c0e90129009601980050006006401483690076010c025918122e600941da8e6480770014001852f003200140198029160e00ac1b48085044a2fdc4cf82a500c6019401d81f3232d00a600180290086193402591811e1a3994080803500b5012e04280530095016e112927d0fba1f7c3c4928300b650d411f81fd1362046c134826111e1014e01a80430c9a021454691751e160894473404b808619347318e0d044a01745fb8e6f054a1c340de4029812a057401484c500960ce4326808511ce014a025c04b133d0136427882105e900ce00c8917000b00640028033036a2c3c001865f009a2d8403f806700bd01365b0804c80bf3b1c2f48ec2809b057416a804d01d60a445c486d500be019e074858680bf0b8c0148ebc809b064402585868067001400c864b1fb5001600c803300be0b54042804d003a00d43668004809b06d4019804d00863a4202fc043010a06d441e8e96809b00cc00c8241008602140da80eb05221a9c3904033803200cc001804d00560dc402f8067042e095c0018371042e00ac06b8f4d05a201b477786010345019e001802b06d20214075829100ce04c474d406785aa021413987ff0d9a05e202fc00316c24942026c0850006013402f80670c52012c8e5406785aa0574033804b23a601bc30581f323be09f407293cb1e4a08840488145171501be6b582d523b6089c2a48b8904f20a4410087352852104c3578333046a2b2c567865b062a0434852406782ba05a401493c709aa072c0868ae680bf03ac14882d5010a09cc5c486d50ffe089c3668ea91cf211bc70b404d82ba02148f1802910a249aa019c085000600cc0158371009a0b5426485e90bde1fac3f887db2562071c0ff80eb17ee080c10b8225044e0f347a88f4b04fa07cc7a7404d8066000c5b089f2806700cc16a804c806700cc09680cd00971d8c07493c709e601c2019c5e91d4e47640c480e91ea500a61b1860b0bc6105c05380450d120c2200cc02900322be2014c0290032218a014c0190c5a012c244801900be02140018029230646048aa82270c922ca48b991850482196424085651cca102410b8f0c8053012c244801900be00a41e980430492019c0e1870d17421f8c06081150065019e31b8649106900a6244899f005245dc8ac818d0056465c033806d042e1a6c8104067a32e09048ac802b010a39a40e180eb006a4084148876701c2424a014c99f010a00a40218e6322a6092401a8bd88053089c24b804700de01b410b80c50076189c80b8ed1081200a480f403b810a408c01d806680df089c042824903861c34575806797b2456a02fc00300ce012c07584890032136c02f806f054a2d4c11380751cce407c8c7801d0c4d01d604285e92046216c735406f96a621ec07e91a080bf45dc8bc8e63048212048ba404b86c60064025805f00de3e4c32482a11f3a3aec30480af263e1a62037c3d30086387400e808d1f361a644088f9d2532070c3ed870d000d017e00c809d009600641e9805f07a6010c19c405f81ba026202ec3d3008605ea029c64d1cce065c787404b800600640259173026a19cc3a9804703ca40740299155005601740ae80031f3200ec8c282410c4e0a241108f0d02162c4c409841f057213942a2863e80bb179c3a94053800646147cc806701d203bc732404b803218b400c804b00a6010c8bc8e63006a))) (q (ReplayFast.packedGroup 6 0x2341ce9351047e07f410183cd1e3600a47394013800a000c8fa8f39011a00a40138e88801f005c0018634800f005c00180070c6a04f2003c017000618d400b800500160054009800900060d9c4118227000e483c01b87450006003a00bc00d000a002c00a800906ce141400e813d003500560018367002e007c04780148037001439c80210102006a010c01300060d9c00391ed006e023494a893516290076002873910fd0036001800d00fe008c112885917ee0a445f690b4801b000c00580050012003479b91b500523a1c0109206801b002c002800906ce003414881ff0402080c11f801d005200c40fb87e30fbe1f843d6928325620c3c95982d5004a1ce404c402580063a2409b835c803b000c00f81f70fbe4a0c1878ee6801b002c01d8675000a000c1b3800d0052007c3508bed0406089c19681fd007a009411f85df1e72182c02586a6801b00ec004800312224cd43fc87b10cea134400e8150801700140048003001a002c019802f040607f40ff823f052200d4016807d00720d54708403985120d0401b8e86806b00340018176805f00340018177000a002c019800d0012000c016807d0b0a00ba016c005001600b401d402f805e3842019c003031d00be03f822503e21f8c9a880df1d0d00b60068675000600b4017809910b21eca00cc0510422006200ec4d509560072003c007008500c600381ee805f001c019402d800e0152014c00700b9007600384a4802b001c00a401381920012005cbc3000f00bc02f802f008e000401d80130cea177c003800b003a05c2013c80524150076001860b083a42e440e920e8017001c0238013005e00ec33a85df0002000c00580810c16003e044826a8017001c017800100061ba431a8a46800f011c009802f007619d42ef80050002000c014813b0016422c013801d000e003c8b88635011200b48b1860b22d2282411384f525562fdc1018e61053e07f41468181047e3c2407f82c2805b000c8458539004e00a4018802d1cc200dc9a893e3009e2262007c0030002422c01d8005005204ec0238013001e00943a9916922c602243c88bd1044e10049a8879308664b4c730804d1e1100be43b8028803b004400181d7000f00bc000800322d2000c0039163001a05dc84580ab004e011c009800b003a45c40738635009214e47848b4d084e01da017c00d0006009c014813b008e002c3088a35211605dc002803b17ae0224113875500922fdc01b87b3053e398414681fb0df100a601481250021001e02380068053049c004c003020a01ca003c1cf0012002c00781cf000e0c2a012c01106ce0076446803a8013003405880090c1a009400e400d805e00a401a800d0006000401d916321da13a4271833f1e1200e404c402f805e0fec014800d0ce217942618003013200fc0008b97221d00fe29c803e805f00d426185e5071a14541ee8591005200ba01ac6710bca130c2ec93ab00a600d201fc33d07fa20da01ac00d0dd217943388361077e27ec04c80030f7a176400686e90986179433893ab0ad6153c2cb8527063a04bc36b805701020014000832f01ee18d403587a300630944784402f801a1ba42f284c300060f743bf8376801b00a400684c30006000404c911d22e2009c13d805a805319c42618035005200bc00582df278211ec1f384a10a2a032c274803a805f00a401a802f0dae19c42f284c30d2a12941f3854107da00141c682bb0db100be2618060801b00c400284c30bca00bc9a283c707921a8c04d81250dae000c01f84fd001a16742cc845e8063001426185e5008a00c49a293c108f6000c1b08069263e01641e7404589861b5c33885e5000601140058695094a06fc2a1806301a20aec36c82f706a21bfc44840638bca000c022800b0d2a150c05884c3037e110436b838d01660c7c36c806185ee00ea02fc0030f79016e00184850e222164907805700b5014e1f38028801b026c01785e509860564220800c807f00bc0e282df079217941e393c105ee19d435180d309d2032c2bb805312921a7401f82fb0509014e2b885770d49001e0dd860b082e00d4049846b013e0424065800700a5017648d8367002100fe35e8517007e000c27c405b9e72000c7a44053882e12ec40d4049844a07e418887e309561e4c0248394809b044c48d8afb06be1b642dd83ca805b044c016808f0a720b64026404380863a0a027c3fb0fe61f0406c404d817a067c0cd84550f86088441b81e280970234025400d8cee000c9a28395001a11a423d896d024a10bc524804e809701fc796404987f64b4a022c4410089007633b81d102b200742324045898607149e0934502b211ec21785c1079d0026004800b0205001e0038619069a1cca021cfb712363cca020c12500c100fe2cd827480030004002403b8142001201ac4bf0829004600880048067026c116402b80061ee2014c3670ce20c5a00dc227131d001e0228041014900160028007140d0066092816c800f009c003801b0031007625f8547016e12c412e4019800a0064519401b9406001200cc5f10009001e2fa8005800a1ee40028af90006001400380190086085c07483710df5006600285ad003a0014001809902be006400d80cf0266395a00ec019000a16b4001801b1cae006c11584290266420200cc00500322daa003c0050032006c0038f012296) (q (ReplayFast.packedGroup 1 0x141274007946a000410e800580820062000c001005609ec005803b0012000c0068017000e07cc007813d002609c43ff87f70ff61f6c9418aaf000a) (ReplayFast.packedGroup 0 0x440018001000e218a000c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39460 : (runProg 6 (evenMask 217) (s39460,get4 s39460 0) p39460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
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
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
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
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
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
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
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
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h67 h74 h77 h82 h83 h85 h89 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s39460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3561,(R Z7306 u77 77),(R u1 Z3 1)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5167,Z7781,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1930,Z5852,Z1930,Z1930⟩,⟨Z2645,Z6708,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z201 1),Z3854,(R (R (R Z7407 u77 77) u82 82) u119 119),(R u1 Z201 1)⟩,⟨(R u10 Z1321 10),Z5348,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u112 Z2073 112),(R Z6078 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2962,(R Z6850 u116 116),Z2962,Z2962⟩⟩,⟨⟨Z354,Z4858,(R Z7523 u82 82),Z354⟩,⟨(R u96 Z1549 96),Z5518,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2243 48),(R Z6338 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3145,(R (R Z6955 u82 82) u119 119),Z3145,Z3145⟩⟩,⟨⟨(R Z614 u74 74),Z5025,(R (R Z7712 u89 89) u116 116),(R Z614 u74 74)⟩,⟨Z1753,Z5701,Z1753,Z1753⟩,⟨(R u48 Z2403 48),Z6576,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,(R Z7085 u82 82),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3641,(R Z7348 u89 89),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1095,Z5217,Z7800,Z1095⟩,⟨Z1962,Z5879,Z1962,Z1962⟩,⟨Z2763,(R Z6764 u77 77),Z2763,Z2763⟩⟩,⟨⟨Z264,Z3878,(R (R Z7447 u77 77) u116 116),Z264⟩,⟨(R u83 Z1403 83),Z5411,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2130,(R Z6126 u89 89),Z2130,Z2130⟩,⟨Z2995,(R (R Z6870 u116 116) u119 119),Z2995,Z2995⟩⟩,⟨⟨Z404,Z4902,(R (R Z7540 u82 82) u116 116),Z404⟩,⟨(R u32 Z1582 32),Z5564,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2285 112),(R Z6382 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3182,(R Z6995 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u10 Z676 10),Z5067,(R (R Z7728 u89 89) u119 119),(R u10 Z676 10)⟩,⟨(R u51 Z1785 51),Z5731,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2436 112),(R Z6608 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3394,(R Z7125 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z113 u19 19),Z3679,(R Z7366 u119 119),(R Z113 u19 19)⟩,⟨(R u21 Z1164 21),Z5261,(R Z7820 u116 116),(R u21 Z1164 21)⟩,⟨Z1996,Z5992,Z1996,Z1996⟩,⟨Z2785,(R Z6788 u77 77),Z2785,Z2785⟩⟩,⟨⟨Z296,Z4732,(R Z7465 u77 77),Z296⟩,⟨(R u96 Z1450 96),Z5441,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2168,Z6166,Z2168,Z2168⟩,⟨Z3035,Z6894,Z3035,Z3035⟩⟩,⟨⟨Z519,Z4932,(R (R Z7557 u82 82) u119 119),Z519⟩,⟨(R u96 Z1643 96),Z5586,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2332,(R (R Z6510 u89 89) u116 116),Z2332,Z2332⟩,⟨Z3233,Z7014,Z3233,Z3233⟩⟩,⟨⟨Z739,Z5098,(R Z7744 u119 119),Z739⟩,⟨Z1848,Z5764,Z1848,Z1848⟩,⟨(R u112 Z2477 112),(R Z6638 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3445,Z7145,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z181,Z3764,(R Z7388 u119 119),Z181⟩,⟨(R u96 Z1238 96),Z5291,(R (R Z7839 u116 116) u119 119),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),Z6030,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2865,(R Z6830 u89 89),Z2865,Z2865⟩⟩,⟨⟨Z326,Z4773,(R (R Z7483 u77 77) u119 119),Z326⟩,⟨(R (R Z1516 u77 77) u85 85),Z5484,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2217,(R (R Z6296 u77 77) u82 82),Z2217,Z2217⟩,⟨Z3082,(R (R Z6932 u77 77) u82 82),Z3082,Z3082⟩⟩,⟨⟨Z550,Z4984,(R Z7696 u89 89),Z550⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5646,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2361 48),Z6544,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7036,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5133,(R Z7764 u119 119),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1899,Z5811,Z1899,Z1899⟩,⟨(R u113 Z2553 113),(R Z6672 u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3493,(R Z7167 u119 119),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z7312 u82 82),(R u65 Z20 65)⟩,⟨(R Z1014 u19 19),Z5178,(R Z7785 u116 116),(R Z1014 u19 19)⟩,⟨Z1943,Z5859,Z1943,Z1943⟩,⟨(R u113 Z2712 113),(R Z6716 u77 77),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u21 (R u1 Z211 1) 21),Z3862,(R (R Z7434 u77 77) u89 89),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5369,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6088 u119 119),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2978,Z6855,Z2978,Z2978⟩⟩,⟨⟨Z372,Z4865,(R Z7528 u82 82),Z372⟩,⟨(R u96 Z1560 96),Z5537,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2254 48),(R Z6346 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3153,(R Z6983 u89 89),Z3153,Z3153⟩⟩,⟨⟨Z621,Z5051,(R Z7716 u89 89),Z621⟩,⟨Z1757,Z5706,Z1757,Z1757⟩,⟨(R u48 Z2408 48),Z6584,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3352,(R Z7090 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3651,(R Z7352 u89 89),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u21 Z1105 21),Z5230,(R Z7805 u116 116),(R u21 Z1105 21)⟩,⟨Z1970,Z5942,Z1970,Z1970⟩,⟨Z2771,(R Z6773 u116 116),Z2771,Z2771⟩⟩,⟨⟨Z272,Z3882,(R Z7452 u77 77),Z272⟩,⟨(R u32 Z1414 32),Z5415,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2135,Z6138,Z2135,Z2135⟩,⟨Z2999,(R Z6874 u119 119),Z2999,Z2999⟩⟩,⟨⟨(R u10 Z470 10),Z4908,(R Z7545 u82 82),(R u10 Z470 10)⟩,⟨(R u96 Z1602 96),Z5570,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2304,(R Z6390 u82 82),Z2304,Z2304⟩,⟨Z3192,Z6999,Z3192,Z3192⟩⟩,⟨⟨Z695,Z5071,(R Z7732 u89 89),Z695⟩,⟨(R (R Z1815 u67 67) u115 115),Z5742,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2458 48),(R Z6616 u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3412,Z7130,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z149,Z3701,(R Z7371 u116 116),Z149⟩,⟨(R u32 Z1209 32),Z5265,Z7825,(R u32 Z1209 32)⟩,⟨Z2007,Z6002,Z2007,Z2007⟩,⟨(R u51 Z2794 51),(R (R Z6795 u82 82) u89 89),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z300,Z4742,(R (R Z7470 u77 77) u119 119),Z300⟩,⟨(R u96 Z1458 96),Z5459,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2183,(R Z6238 u82 82),Z2183,Z2183⟩,⟨(R Z3046 u115 115),Z6898,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z531,Z4942,(R (R Z7562 u82 82) u119 119),Z531⟩,⟨(R u96 Z1647 96),Z5601,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2342,(R (R Z6518 u89 89) u119 119),Z2342,Z2342⟩,⟨Z3249,Z7021,Z3249,Z3249⟩⟩,⟨⟨Z743,Z5105,(R Z7748 u116 116),Z743⟩,⟨Z1859,Z5785,Z1859,Z1859⟩,⟨(R u112 Z2481 112),Z6646,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3451,Z7149,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z185,Z3817,(R Z7393 u119 119),Z185⟩,⟨(R u96 Z1245 96),Z5303,(R Z7844 u119 119),(R u96 Z1245 96)⟩,⟨(R u48 Z2044 48),(R Z6042 u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z6834 u89 89),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z335,Z4783,(R Z7488 u77 77),Z335⟩,⟨(R u32 Z1521 32),Z5499,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2227,(R Z6312 u77 77),Z2227,Z2227⟩,⟨Z3105,(R Z6938 u77 77),Z3105,Z3105⟩⟩,⟨⟨(R Z559 u67 67),Z4992,(R Z7700 u89 89),(R Z559 u67 67)⟩,⟨Z1712,Z5658,Z1712,Z1712⟩,⟨(R u112 Z2375 112),Z6552,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3321,Z7058,Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5141,Z7769,(R u112 (R u96 Z819 96) 112)⟩,⟨Z1906,Z5815,Z1906,Z1906⟩,⟨(R u51 (R u49 Z2576 49) 51),Z6684,(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩,⟨Z3515,Z7171,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3617,(R (R Z7316 u82 82) u119 119),(R u65 Z30 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z5186,(R Z7791 u119 119),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1953,Z5865,Z1953,Z1953⟩,⟨Z2734,Z6722,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R (R (R Z7438 u77 77) u89 89) u116 116),(R u65 Z227 65)⟩,⟨Z1360,Z5374,Z1360,Z1360⟩,⟨Z2110,Z6096,Z2110,Z2110⟩,⟨Z2986,(R Z6859 u119 119),Z2986,Z2986⟩⟩,⟨⟨Z379,Z4875,(R Z7532 u82 82),Z379⟩,⟨(R u32 Z1574 32),Z5543,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2261 48),(R (R Z6359 u82 82) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3157,(R Z6987 u89 89),Z3157,Z3157⟩⟩,⟨⟨Z632,Z5058,(R (R Z7720 u89 89) u116 116),Z632⟩,⟨Z1761,Z5714,Z1761,Z1761⟩,⟨(R u112 Z2428 112),Z6592,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3375,(R Z7094 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R Z7356 u116 116),(R u65 Z68 65)⟩,⟨Z1141,Z5240,(R Z7812 u119 119),Z1141⟩,⟨Z1976,Z5954,Z1976,Z1976⟩,⟨Z2777,Z6777,Z2777,Z2777⟩⟩,⟨⟨Z283,Z4124,(R Z7456 u77 77),Z283⟩,⟨(R u32 Z1426 32),Z5422,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u10 Z2146 10),(R Z6148 u116 116),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R u51 Z3007 51),(R Z6879 u119 119),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R u10 Z475 10),Z4916,(R Z7549 u82 82),(R u10 Z475 10)⟩,⟨(R u96 Z1606 96),Z5578,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2310,(R Z6398 u82 82),Z2310,Z2310⟩,⟨Z3206,(R Z7003 u116 116),Z3206,Z3206⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5078,Z7736,(R (R Z720 u74 74) u77 77)⟩,⟨Z1822,Z5746,Z1822,Z1822⟩,⟨(R u48 Z2467 48),Z6623,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3424,Z7135,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z159,Z3755,(R Z7377 u116 116),Z159⟩,⟨(R u32 Z1216 32),Z5276,(R Z7829 u119 119),(R u32 Z1216 32)⟩,⟨Z2018,Z6012,Z2018,Z2018⟩,⟨(R u51 Z2804 51),(R Z6799 u82 82),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z309,Z4755,(R (R Z7474 u77 77) u116 116),Z309⟩,⟨(R u21 Z1480 21),Z5469,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R Z2187 u74 74),(R Z6270 u116 116),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3051 u115 115),(R Z6921 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z536 u9 9),Z4957,(R Z7688 u89 89),(R Z536 u9 9)⟩,⟨(R u96 Z1651 96),Z5610,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2346 u77 77),(R Z6528 u89 89),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R Z3262 u119 119),(R Z7025 u116 116),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z748,Z5114,(R Z7754 u116 116),Z748⟩,⟨(R Z1870 u116 116),Z5794,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2485 112),(R Z6656 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3456,Z7155,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3829,Z7397,(R Z189 u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5307,(R Z7850 u119 119),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),(R Z6058 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2927 113),(R Z6838 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z342,Z4809,(R (R Z7515 u82 82) u89 89),Z342⟩,⟨(R u32 Z1531 32),Z5504,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2232,(R Z6322 u77 77),Z2232,Z2232⟩,⟨Z3121,(R Z6943 u77 77),Z3121,Z3121⟩⟩,⟨⟨(R Z564 u67 67),Z5005,(R Z7704 u89 89),(R Z564 u67 67)⟩,⟨(R Z1734 u33 33),Z5671,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2385 112),Z6558,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3325,(R (R Z7068 u77 77) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R Z904 u17 17),Z5146,Z7773,(R Z904 u17 17)⟩,⟨Z1918,Z5832,Z1918,Z1918⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z6692 u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3522,(R Z7297 u77 77),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3632,(R Z7344 u89 89),(R u1 Z36 1)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5197,Z7795,(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1957,Z5869,Z1957,Z1957⟩,⟨Z2754,Z6729,Z2754,Z2754⟩⟩,⟨⟨Z256,Z3872,(R (R Z7443 u77 77) u89 89),Z256⟩,⟨(R Z1382 u19 19),Z5393,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2121,Z6108,Z2121,Z2121⟩,⟨Z2991,(R Z6863 u116 116),Z2991,Z2991⟩⟩,⟨⟨Z392,Z4897,(R Z7536 u82 82),Z392⟩,⟨(R u32 Z1578 32),Z5555,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2275 112),(R Z6370 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3176,(R Z6991 u89 89),Z3176,Z3176⟩⟩,⟨⟨(R Z640 u9 9),Z5063,(R Z7724 u89 89),(R Z640 u9 9)⟩,⟨Z1772,Z5724,Z1772,Z1772⟩,⟨(R u112 Z2432 112),Z6600,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3385,(R Z7121 u89 89),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,Z7362,(R u1 Z92 1)⟩,⟨(R Z1145 u85 85),Z5257,Z7816,(R Z1145 u85 85)⟩,⟨Z1989,(R Z5970 u77 77),Z1989,Z1989⟩,⟨Z2781,(R Z6784 u77 77),Z2781,Z2781⟩⟩,⟨⟨Z292,Z4236,(R Z7460 u77 77),Z292⟩,⟨(R u96 Z1440 96),Z5434,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u10 Z2156 10),(R Z6156 u119 119),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3026,(R Z6887 u82 82),Z3026,Z3026⟩⟩,⟨⟨(R u10 (R Z484 u9 9) 10),Z4926,(R (R (R Z7553 u82 82) u116 116) u119 119),(R u10 (R Z484 u9 9) 10)⟩,⟨(R u32 Z1629 32),Z5582,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2315,(R Z6498 u89 89),Z2315,Z2315⟩,⟨Z3211,Z7008,Z3211,Z3211⟩⟩,⟨⟨Z735,Z5091,Z7740,Z735⟩,⟨Z1843,Z5750,Z1843,Z1843⟩,⟨(R u112 Z2473 112),(R Z6630 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3434,(R Z7141 u119 119),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z163,Z3760,(R (R Z7384 u116 116) u119 119),Z163⟩,⟨(R u96 Z1229 96),Z5281,(R Z7835 u116 116),(R u96 Z1229 96)⟩,⟨(R Z2026 u119 119),Z6020,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2841,(R Z6803 u82 82),Z2841,Z2841⟩⟩,⟨⟨Z320,Z4761,(R (R Z7478 u77 77) u116 116),Z320⟩,⟨(R u21 Z1486 21),Z5476,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2203,(R Z6280 u119 119),Z2203,Z2203⟩,⟨Z3075,(R Z6928 u119 119),Z3075,Z3075⟩⟩,⟨⟨Z542,Z4971,(R Z7692 u89 89),Z542⟩,⟨(R u96 Z1655 96),Z5634,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2351 48),Z6535,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7030,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z774 u77 77),Z5122,(R Z7758 u116 116),(R Z774 u77 77)⟩,⟨(R Z1893 u33 33),Z5800,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2509 113),(R Z6664 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3467,(R Z7161 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z194,Z3842,(R (R Z7403 u77 77) u82 82),Z194⟩,⟨Z1312,Z5320,Z1312,Z1312⟩,⟨(R u112 Z2065 112),Z6070,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2942 u89 89),(R Z6844 u119 119),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z349 u67 67),Z4828,(R (R Z7519 u82 82) u89 89),(R Z349 u67 67)⟩,⟨(R u32 Z1535 32),Z5508,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2238,(R Z6330 u77 77),Z2238,Z2238⟩,⟨Z3133,(R Z6949 u82 82),Z3133,Z3133⟩⟩,⟨⟨Z574,Z5014,(R (R Z7708 u89 89) u119 119),Z574⟩,⟨Z1749,Z5686,Z1749,Z1749⟩,⟨(R u112 Z2389 112),Z6566,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3331,(R (R Z7078 u77 77) u119 119),Z3331,Z3331⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5160,Z7777,(R (R Z908 u17 17) u50 50)⟩,⟨Z1923,Z5837,Z1923,Z1923⟩,⟨(R u51 Z2635 51),(R Z6700 u119 119),(R u51 Z2635 51),(R u51 Z2635 51)⟩,⟨Z3555,(R Z7302 u77 77),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R (R Z7309 u82 82) u89 89),(R u1 Z4 1)⟩,⟨Z989,Z5171,(R Z7782 u116 116),Z989⟩,⟨Z1931,Z5855,Z1931,Z1931⟩,⟨Z2646,Z6712,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z205 1),Z3859,(R (R Z7408 u77 77) u82 82),(R u1 Z205 1)⟩,⟨(R u10 Z1327 10),Z5362,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u112 Z2074 112),(R Z6080 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2965,Z6851,Z2965,Z2965⟩⟩,⟨⟨Z356,Z4861,(R Z7524 u82 82),Z356⟩,⟨(R u96 Z1556 96),Z5519,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2248 48),(R Z6340 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3146,(R Z6956 u82 82),Z3146,Z3146⟩⟩,⟨⟨Z616,Z5037,(R Z7713 u89 89),Z616⟩,⟨Z1754,Z5702,Z1754,Z1754⟩,⟨(R u48 Z2404 48),(R Z6578 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3340,(R Z7086 u82 82),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R (R Z7349 u89 89) u119 119),(R u1 Z41 1)⟩,⟨(R u21 Z1096 21),Z5221,Z7801,(R u21 Z1096 21)⟩,⟨Z1966,(R Z5895 u77 77),Z1966,Z1966⟩,⟨Z2764,(R Z6765 u82 82),Z2764,Z2764⟩⟩,⟨⟨Z267,Z3879,(R Z7448 u77 77),Z267⟩,⟨(R u83 Z1404 83),Z5412,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2131,Z6130,Z2131,Z2131⟩,⟨Z2996,(R Z6871 u116 116),Z2996,Z2996⟩⟩,⟨⟨Z405,Z4903,(R (R Z7542 u82 82) u119 119),Z405⟩,⟨(R u96 Z1599 96),Z5565,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2286 112),(R Z6384 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3184,Z6996,Z3184,Z3184⟩⟩,⟨⟨(R u10 Z677 10),Z5068,(R (R Z7729 u89 89) u119 119),(R u10 Z677 10)⟩,⟨(R Z1787 u33 33),Z5733,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2437 112),Z6610,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3395,(R Z7126 u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3680,Z7367,Z141⟩,⟨(R u83 Z1180 83),Z5262,(R Z7821 u116 116),(R u83 Z1180 83)⟩,⟨Z1997,Z5994,Z1997,Z1997⟩,⟨Z2786,(R (R Z6789 u77 77) u119 119),Z2786,Z2786⟩⟩,⟨⟨Z297,Z4733,(R Z7466 u77 77),Z297⟩,⟨(R u96 Z1452 96),Z5442,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2170,Z6168,Z2170,Z2170⟩,⟨Z3037,(R Z6895 u116 116),Z3037,Z3037⟩⟩,⟨⟨Z520,Z4933,(R Z7559 u82 82),Z520⟩,⟨(R u96 Z1644 96),Z5591,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2333,(R (R Z6512 u89 89) u116 116),Z2333,Z2333⟩,⟨Z3234,Z7015,Z3234,Z3234⟩⟩,⟨⟨Z740,Z5100,Z7745,Z740⟩,⟨Z1851,Z5765,Z1851,Z1851⟩,⟨(R u112 Z2478 112),(R Z6640 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3446,(R Z7146 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z182,Z3810,Z7389,Z182⟩,⟨(R u96 Z1241 96),Z5293,(R Z7840 u116 116),(R u96 Z1241 96)⟩,⟨(R u48 Z2038 48),Z6032,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2866,(R Z6831 u89 89),Z2866,Z2866⟩⟩,⟨⟨Z329,Z4774,(R (R Z7484 u77 77) u119 119),Z329⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5487,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2218,(R (R Z6306 u77 77) u89 89),Z2218,Z2218⟩,⟨Z3101,(R (R Z6935 u77 77) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z551,Z4986,(R Z7697 u89 89),Z551⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5648,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2362 48),(R Z6546 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7053 u77 77),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5137,(R Z7765 u119 119),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1900,Z5812,Z1900,Z1900⟩,⟨(R u113 Z2554 113),(R Z6676 u119 119),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3495,(R Z7168 u119 119),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R Z7313 u82 82),(R u65 Z21 65)⟩,⟨Z1015,Z5183,(R Z7786 u116 116),Z1015⟩,⟨Z1948,Z5862,Z1948,Z1948⟩,⟨(R u113 Z2713 113),(R Z6717 u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3863,(R (R Z7435 u77 77) u89 89),(R u1 Z212 1)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5370,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6090,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2982,Z6856,Z2982,Z2982⟩⟩,⟨⟨Z374,Z4866,(R Z7529 u82 82),Z374⟩,⟨(R u96 Z1561 96),Z5538,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2255 48),(R Z6348 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3154,(R Z6984 u89 89),Z3154,Z3154⟩⟩,⟨⟨Z622,Z5053,(R Z7717 u89 89),Z622⟩,⟨Z1758,Z5707,Z1758,Z1758⟩,⟨(R u48 Z2410 48),(R Z6586 u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3357,(R (R Z7091 u82 82) u119 119),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,Z7353,(R u1 Z45 1)⟩,⟨Z1107,Z5236,(R Z7806 u116 116),Z1107⟩,⟨Z1971,Z5946,Z1971,Z1971⟩,⟨Z2774,Z6774,Z2774,Z2774⟩⟩,⟨⟨Z276,Z3884,(R Z7453 u77 77),Z276⟩,⟨(R u32 Z1419 32),Z5416,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2136,Z6142,Z2136,Z2136⟩,⟨(R u51 Z3004 51),Z6875,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u10 Z471 10),Z4910,(R (R Z7546 u82 82) u116 116),(R u10 Z471 10)⟩,⟨(R u96 Z1603 96),Z5571,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2305,(R Z6392 u82 82),Z2305,Z2305⟩,⟨Z3194,Z7000,Z3194,Z3194⟩⟩,⟨⟨Z717,Z5072,Z7733,Z717⟩,⟨(R (R Z1817 u67 67) u115 115),Z5743,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2461 48),Z6618,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3417,(R Z7131 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z150,Z3703,Z7372,Z150⟩,⟨(R u32 Z1210 32),Z5266,Z7826,(R u32 Z1210 32)⟩,⟨Z2010,(R Z6006 u116 116),Z2010,Z2010⟩,⟨Z2795,(R Z6796 u82 82),Z2795,Z2795⟩⟩,⟨⟨Z302,Z4750,(R Z7471 u77 77),Z302⟩,⟨Z1466,Z5460,Z1466,Z1466⟩,⟨(R Z2184 u74 74),(R Z6250 u89 89),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3047 u115 115),Z6899,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z532,Z4948,(R (R Z7563 u82 82) u119 119),Z532⟩,⟨(R u96 Z1648 96),Z5602,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2343 u77 77),(R (R Z6520 u89 89) u119 119),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨(R Z3258 u119 119),(R Z7022 u116 116),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z745,Z5106,(R Z7750 u119 119),Z745⟩,⟨(R Z1865 u116 116),Z5787,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2482 112),Z6648,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3452,Z7150,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z186,Z3823,(R Z7394 u119 119),Z186⟩,⟨(R u96 Z1247 96),Z5304,(R Z7845 u119 119),(R u96 Z1247 96)⟩,⟨(R u48 Z2045 48),(R Z6044 u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2892 u116 116),(R (R Z6835 u89 89) u119 119),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z336,Z4799,(R (R Z7512 u82 82) u89 89),Z336⟩,⟨(R u32 Z1522 32),Z5501,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2229,(R Z6314 u77 77),Z2229,Z2229⟩,⟨Z3108,(R (R Z6940 u77 77) u116 116),Z3108,Z3108⟩⟩,⟨⟨(R Z560 u67 67),Z5001,(R (R Z7701 u89 89) u119 119),(R Z560 u67 67)⟩,⟨Z1723,Z5659,Z1723,Z1723⟩,⟨(R u112 Z2376 112),(R Z6553 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3322,(R Z7062 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5143,(R Z7770 u116 116),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1907,Z5816,Z1907,Z1907⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6686,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3517,Z7172,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3618,(R Z7317 u82 82),(R u65 Z32 65)⟩,⟨(R u21 Z1044 21),Z5189,(R Z7792 u119 119),(R u21 Z1044 21)⟩,⟨Z1954,Z5866,Z1954,Z1954⟩,⟨Z2748,Z6723,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z233 65),Z3869,(R (R Z7439 u77 77) u89 89),(R u65 Z233 65)⟩,⟨Z1372,Z5381,Z1372,Z1372⟩,⟨Z2112,Z6098,Z2112,Z2112⟩,⟨Z2988,Z6860,Z2988,Z2988⟩⟩,⟨⟨Z380,Z4879,(R (R Z7533 u82 82) u116 116),Z380⟩,⟨(R u32 Z1575 32),Z5547,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2269 112),(R Z6362 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3158,(R (R Z6988 u89 89) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z633,Z5059,(R (R Z7721 u89 89) u116 116),Z633⟩,⟨Z1762,Z5720,Z1762,Z1762⟩,⟨(R u112 Z2429 112),Z6594,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3378,(R Z7118 u89 89),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3663,(R Z7358 u119 119),(R (R Z87 u74 74) u82 82)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5242,(R Z7813 u119 119),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1977,Z5956,Z1977,Z1977⟩,⟨Z2778,Z6778,Z2778,Z2778⟩⟩,⟨⟨Z286,Z4148,(R (R Z7457 u77 77) u119 119),Z286⟩,⟨(R u32 Z1430 32),Z5423,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u10 Z2152 10),Z6150,(R u10 Z2152 10),(R u10 Z2152 10)⟩,⟨Z3009,Z6881,Z3009,Z3009⟩⟩,⟨⟨(R u10 Z478 10),Z4920,(R Z7550 u82 82),(R u10 Z478 10)⟩,⟨(R u96 Z1607 96),Z5579,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2312,(R Z6400 u82 82),Z2312,Z2312⟩,⟨Z3207,Z7004,Z3207,Z3207⟩⟩,⟨⟨(R Z721 u77 77),Z5083,(R Z7737 u119 119),(R Z721 u77 77)⟩,⟨Z1828,Z5747,Z1828,Z1828⟩,⟨(R u48 Z2468 48),Z6624,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3427,Z7136,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z160,Z3756,(R Z7379 u119 119),Z160⟩,⟨(R u32 Z1218 32),Z5277,Z7832,(R u32 Z1218 32)⟩,⟨Z2021,(R Z6014 u119 119),Z2021,Z2021⟩,⟨(R u51 Z2805 51),(R (R Z6800 u82 82) u116 116),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z310,Z4757,(R (R (R Z7475 u77 77) u116 116) u119 119),Z310⟩,⟨(R u21 Z1483 21),Z5470,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R Z2188 u74 74),(R Z6272 u116 116),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3052,Z6922,Z3052,Z3052⟩⟩,⟨⟨(R Z538 u9 9),Z4959,(R Z7689 u89 89),(R Z538 u9 9)⟩,⟨(R u96 Z1652 96),Z5618,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2347 u77 77),(R Z6530 u89 89),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3264,(R Z7026 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z749,Z5116,(R (R Z7755 u116 116) u119 119),Z749⟩,⟨Z1871,Z5796,Z1871,Z1871⟩,⟨(R u112 Z2487 112),(R (R Z6658 u116 116) u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3460,(R Z7158 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3830,(R (R (R Z7400 u77 77) u82 82) u89 89),(R Z190 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5309,(R Z7851 u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z6062,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2930 113),Z6839,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z346,Z4812,(R (R (R Z7516 u82 82) u89 89) u116 116),Z346⟩,⟨(R u32 Z1532 32),Z5505,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2235,(R Z6324 u77 77),Z2235,Z2235⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6944 u77 77),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z565,Z5006,(R Z7705 u89 89),Z565⟩,⟨(R (R Z1735 u33 33) u50 50),Z5673,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2386 112),Z6560,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3326,(R (R Z7071 u77 77) u89 89),Z3326,Z3326⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5147,Z7774,(R (R Z905 u17 17) u50 50)⟩,⟨Z1919,Z5833,Z1919,Z1919⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6694 u119 119),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3524,(R Z7299 u77 77),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3635,(R Z7345 u89 89),(R u10 (R u1 Z37 1) 10)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5203,(R Z7797 u116 116),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1958,Z5870,Z1958,Z1958⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6734 u82 82),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z261,Z3873,(R Z7444 u77 77),Z261⟩,⟨Z1383,Z5394,Z1383,Z1383⟩,⟨Z2122,(R Z6110 u77 77),Z2122,Z2122⟩,⟨Z2992,(R Z6865 u119 119),Z2992,Z2992⟩⟩,⟨⟨Z400,Z4898,(R Z7537 u82 82),Z400⟩,⟨(R u32 Z1579 32),Z5561,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2279 112),(R Z6372 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3179,Z6992,Z3179,Z3179⟩⟩,⟨⟨(R Z643 u9 9),Z5064,(R Z7725 u89 89),(R Z643 u9 9)⟩,⟨(R u51 Z1773 51),Z5727,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2433 112),Z6602,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3388,(R (R Z7122 u89 89) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3670,Z7363,(R u1 Z99 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5258,Z7817,(R (R Z1146 u82 82) u85 85)⟩,⟨Z1990,(R Z5974 u82 82),Z1990,Z1990⟩,⟨Z2782,(R Z6785 u77 77),Z2782,Z2782⟩⟩,⟨⟨Z293,Z4512,(R Z7461 u77 77),Z293⟩,⟨(R u96 Z1444 96),Z5436,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2164,Z6158,Z2164,Z2164⟩,⟨Z3029,(R Z6890 u89 89),Z3029,Z3029⟩⟩,⟨⟨Z512,Z4927,(R (R Z7554 u82 82) u116 116),Z512⟩,⟨(R u32 Z1633 32),Z5583,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2326,(R Z6504 u89 89),Z2326,Z2326⟩,⟨Z3222,(R Z7010 u116 116),Z3222,Z3222⟩⟩,⟨⟨Z736,Z5093,Z7741,Z736⟩,⟨Z1844,Z5751,Z1844,Z1844⟩,⟨(R u112 Z2474 112),(R Z6632 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3436,Z7142,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z164,Z3761,(R Z7385 u116 116),Z164⟩,⟨(R u96 Z1232 96),Z5283,(R Z7836 u116 116),(R u96 Z1232 96)⟩,⟨(R Z2027 u119 119),Z6024,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2853,(R Z6804 u82 82),Z2853,Z2853⟩⟩,⟨⟨Z321,Z4763,(R (R Z7479 u77 77) u119 119),Z321⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5477,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2204,Z6288,Z2204,Z2204⟩,⟨Z3077,Z6929,Z3077,Z3077⟩⟩,⟨⟨Z544,Z4980,(R (R Z7693 u89 89) u119 119),Z544⟩,⟨(R u96 Z1656 96),Z5635,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2352 48),Z6538,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7031 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z775,Z5123,(R Z7759 u119 119),Z775⟩,⟨(R (R Z1894 u33 33) u53 53),Z5807,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2515 113),(R Z6666 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,(R Z7162 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3847,(R (R Z7404 u77 77) u82 82),(R u1 Z195 1)⟩,⟨(R u10 Z1315 10),Z5324,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u112 Z2067 112),Z6072,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2946,Z6846,Z2946,Z2946⟩⟩,⟨⟨(R Z351 u67 67),Z4831,(R (R Z7520 u82 82) u89 89),(R Z351 u67 67)⟩,⟨(R u96 Z1546 96),Z5511,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2239,(R Z6332 u77 77),Z2239,Z2239⟩,⟨Z3134,(R Z6950 u82 82),Z3134,Z3134⟩⟩,⟨⟨Z590,Z5015,(R Z7709 u89 89),Z590⟩,⟨Z1750,Z5692,Z1750,Z1750⟩,⟨(R u112 Z2390 112),Z6568,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3333,(R Z7079 u77 77),Z3333,Z3333⟩⟩,⟨⟨(R u83 Z967 83),Z5161,(R Z7778 u119 119),(R u83 Z967 83)⟩,⟨Z1924,Z5846,Z1924,Z1924⟩,⟨(R u51 Z2636 51),Z6702,(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3557,(R (R Z7303 u77 77) u119 119),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3578,(R Z7310 u82 82),(R u1 Z8 1)⟩,⟨Z1005,Z5173,(R (R Z7783 u116 116) u119 119),Z1005⟩,⟨Z1932,Z5857,Z1932,Z1932⟩,⟨Z2647,Z6713,Z2647,Z2647⟩⟩,⟨⟨(R u21 (R u1 Z206 1) 21),Z3860,(R (R Z7409 u77 77) u82 82),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5363,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2083,Z6084,Z2083,Z2083⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6852 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z357,Z4862,(R (R Z7525 u82 82) u116 116),Z357⟩,⟨(R u96 Z1558 96),Z5520,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2249 48),(R Z6342 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3151,(R Z6957 u82 82),Z3151,Z3151⟩⟩,⟨⟨(R Z617 u74 74),Z5038,(R (R Z7714 u89 89) u119 119),(R Z617 u74 74)⟩,⟨Z1755,Z5704,Z1755,Z1755⟩,⟨(R u48 Z2405 48),(R Z6580 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3341,(R Z7087 u82 82),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R Z7350 u89 89),(R u1 Z42 1)⟩,⟨(R u21 Z1101 21),Z5224,(R Z7803 u116 116),(R u21 Z1101 21)⟩,⟨Z1968,(R Z5930 u116 116),Z1968,Z1968⟩,⟨Z2769,(R Z6768 u89 89),Z2769,Z2769⟩⟩,⟨⟨Z268,Z3880,(R (R Z7449 u77 77) u119 119),Z268⟩,⟨(R u83 Z1406 83),Z5413,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2133,Z6132,Z2133,Z2133⟩,⟨Z2997,(R Z6872 u116 116),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z447 65),Z4904,(R Z7543 u82 82),(R u65 Z447 65)⟩,⟨(R u96 Z1600 96),Z5568,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2287 112),(R (R Z6386 u82 82) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3189,(R Z6997 u119 119),Z3189,Z3189⟩⟩,⟨⟨(R u10 Z678 10),Z5069,(R Z7730 u89 89),(R u10 Z678 10)⟩,⟨Z1796,Z5738,Z1796,Z1796⟩,⟨(R u48 Z2456 48),Z6612,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3397,(R Z7127 u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z146,Z3684,Z7368,Z146⟩,⟨(R u83 Z1191 83),Z5263,(R Z7822 u116 116),(R u83 Z1191 83)⟩,⟨Z1999,Z5998,Z1999,Z1999⟩,⟨(R u51 Z2792 51),(R Z6790 u77 77),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z298,Z4736,(R (R Z7468 u77 77) u116 116),Z298⟩,⟨(R u96 Z1456 96),Z5453,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2176,(R Z6234 u77 77),Z2176,Z2176⟩,⟨Z3041,Z6896,Z3041,Z3041⟩⟩,⟨⟨Z529,Z4936,(R Z7560 u82 82),Z529⟩,⟨(R u96 Z1645 96),Z5597,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2335,(R Z6514 u89 89),Z2335,Z2335⟩,⟨Z3235,(R Z7016 u116 116),Z3235,Z3235⟩⟩,⟨⟨Z741,Z5101,Z7746,Z741⟩,⟨Z1853,Z5767,Z1853,Z1853⟩,⟨(R u112 Z2479 112),Z6642,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3447,Z7147,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z183,Z3813,Z7390,Z183⟩,⟨(R u96 Z1242 96),Z5297,(R Z7841 u116 116),(R u96 Z1242 96)⟩,⟨(R u48 Z2039 48),Z6038,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z6832 u89 89),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨Z330,Z4775,(R (R Z7485 u77 77) u119 119),Z330⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5493,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2223,(R (R Z6308 u77 77) u89 89),Z2223,Z2223⟩,⟨(R Z3103 u116 116),(R Z6936 u77 77),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z554,Z4987,(R Z7698 u89 89),Z554⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5649,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2363 48),(R Z6548 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3317,(R Z7054 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5138,Z7766,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1901,Z5813,Z1901,Z1901⟩,⟨(R u113 Z2556 113),Z6678,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3496,(R Z7169 u119 119),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R (R Z7314 u82 82) u116 116),(R u65 Z23 65)⟩,⟨(R u83 Z1021 83),Z5184,(R Z7787 u119 119),(R u83 Z1021 83)⟩,⟨Z1950,Z5863,Z1950,Z1950⟩,⟨(R u113 Z2724 113),(R Z6720 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u21 (R u1 Z213 1) 21),Z3864,(R (R Z7436 u77 77) u89 89),(R u21 (R u1 Z213 1) 21)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5371,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6092,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2984,(R Z6857 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z377,Z4867,(R Z7530 u82 82),Z377⟩,⟨Z1570,Z5540,Z1570,Z1570⟩,⟨(R u48 Z2259 48),(R (R Z6357 u82 82) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3155,(R Z6985 u89 89),Z3155,Z3155⟩⟩,⟨⟨Z626,Z5054,(R (R Z7718 u89 89) u116 116),Z626⟩,⟨Z1759,Z5710,Z1759,Z1759⟩,⟨(R u48 Z2411 48),(R Z6588 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3359,(R Z7092 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3658,Z7354,(R u65 Z62 65)⟩,⟨Z1114,Z5237,(R Z7807 u116 116),Z1114⟩,⟨Z1972,Z5950,Z1972,Z1972⟩,⟨Z2775,(R Z6775 u119 119),Z2775,Z2775⟩⟩,⟨⟨Z277,Z3885,(R Z7454 u77 77),Z277⟩,⟨(R u32 Z1420 32),Z5417,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2144,Z6144,Z2144,Z2144⟩,⟨Z3005,Z6876,Z3005,Z3005⟩⟩,⟨⟨(R u10 Z472 10),Z4911,(R Z7547 u82 82),(R u10 Z472 10)⟩,⟨(R u96 Z1604 96),Z5575,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2308,(R Z6394 u82 82),Z2308,Z2308⟩,⟨Z3202,Z7001,Z3202,Z3202⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5075,Z7734,(R (R Z718 u74 74) u77 77)⟩,⟨Z1818,Z5744,Z1818,Z1818⟩,⟨(R u48 Z2462 48),Z6620,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3418,Z7132,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z152,Z3704,(R Z7373 u119 119),Z152⟩,⟨(R u32 Z1212 32),Z5267,(R Z7827 u119 119),(R u32 Z1212 32)⟩,⟨Z2014,(R Z6008 u116 116),Z2014,Z2014⟩,⟨Z2796,(R Z6797 u82 82),Z2796,Z2796⟩⟩,⟨⟨Z305,Z4751,(R Z7472 u77 77),Z305⟩,⟨(R u21 Z1474 21),Z5462,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R Z2185 u74 74),Z6254,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3049 u115 115),Z6900,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z533 u9 9),Z4953,(R Z7564 u82 82),(R Z533 u9 9)⟩,⟨(R u96 Z1649 96),Z5603,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2344 u77 77),(R Z6522 u89 89),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3260,(R (R Z7023 u116 116) u119 119),Z3260,Z3260⟩⟩,⟨⟨Z746,Z5107,Z7752,Z746⟩,⟨Z1866,Z5788,Z1866,Z1866⟩,⟨(R u112 Z2483 112),Z6652,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3454,(R Z7152 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z187,Z3826,Z7395,Z187⟩,⟨(R (R Z1275 u9 9) u17 17),Z5305,Z7846,(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2047 48),(R Z6046 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2921 113),(R Z6836 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z340,Z4802,(R (R Z7513 u82 82) u89 89),Z340⟩,⟨(R u32 Z1523 32),Z5502,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2230,(R Z6318 u77 77),Z2230,Z2230⟩,⟨Z3109,(R Z6941 u77 77),Z3109,Z3109⟩⟩,⟨⟨(R Z562 u67 67),Z5002,(R Z7702 u89 89),(R Z562 u67 67)⟩,⟨Z1730,Z5661,Z1730,Z1730⟩,⟨(R u112 Z2377 112),(R Z6554 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3323,(R Z7064 u119 119),Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5144,Z7771,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1911,Z5830,Z1911,Z1911⟩,⟨(R u51 (R u49 Z2578 49) 51),Z6688,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3519,(R (R Z7293 u77 77) u82 82),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3619,(R Z7318 u82 82),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u21 Z1050 21),Z5192,(R Z7793 u119 119),(R u21 Z1050 21)⟩,⟨Z1955,Z5867,Z1955,Z1955⟩,⟨Z2749,Z6724,Z2749,Z2749⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3870,(R (R (R Z7440 u77 77) u89 89) u119 119),(R (R Z244 u77 77) u85 85)⟩,⟨Z1376,Z5388,Z1376,Z1376⟩,⟨Z2113,Z6100,Z2113,Z2113⟩,⟨Z2989,Z6861,Z2989,Z2989⟩⟩,⟨⟨Z382,Z4895,(R Z7534 u82 82),Z382⟩,⟨(R u32 Z1576 32),Z5550,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2273 112),(R Z6364 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3163,(R Z6989 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z634,Z5060,(R (R Z7722 u89 89) u116 116),Z634⟩,⟨Z1763,Z5721,Z1763,Z1763⟩,⟨(R u112 Z2430 112),Z6598,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3380,(R Z7119 u89 89),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3665,Z7360,(R u1 Z89 1)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5247,(R Z7814 u119 119),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1980,Z5958,Z1980,Z1980⟩,⟨Z2779,(R (R Z6779 u77 77) u82 82),Z2779,Z2779⟩⟩,⟨⟨Z288,Z4172,(R Z7458 u77 77),Z288⟩,⟨(R u32 Z1431 32),Z5427,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2153,Z6152,Z2153,Z2153⟩,⟨(R u51 Z3016 51),Z6883,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u10 (R Z480 u9 9) 10),Z4923,(R Z7551 u82 82),(R u10 (R Z480 u9 9) 10)⟩,⟨(R u96 Z1608 96),Z5580,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2313,(R Z6494 u89 89),Z2313,Z2313⟩,⟨Z3208,(R Z7005 u119 119),Z3208,Z3208⟩⟩,⟨⟨(R Z723 u74 74),Z5084,Z7738,(R Z723 u74 74)⟩,⟨Z1834,Z5748,Z1834,Z1834⟩,⟨(R u48 Z2471 48),Z6626,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3428,(R Z7139 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z161,Z3758,Z7382,Z161⟩,⟨(R u32 Z1219 32),Z5278,(R (R Z7833 u116 116) u119 119),(R u32 Z1219 32)⟩,⟨(R Z2024 u119 119),(R Z6016 u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u51 Z2806 51),(R Z6801 u82 82),(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z318,Z4758,(R (R Z7476 u77 77) u116 116),Z318⟩,⟨(R u21 Z1484 21),Z5472,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2189,Z6274,Z2189,Z2189⟩,⟨Z3054,(R Z6926 u116 116),Z3054,Z3054⟩⟩,⟨⟨Z539,Z4965,(R Z7690 u89 89),Z539⟩,⟨(R u96 Z1653 96),Z5621,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2349 48),(R Z6532 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7027 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z772 u77 77),Z5117,(R Z7756 u116 116),(R Z772 u77 77)⟩,⟨Z1873,Z5797,Z1873,Z1873⟩,⟨(R u113 Z2507 113),(R (R Z6660 u116 116) u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3462,(R (R Z7159 u116 116) u119 119),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3831,(R (R Z7401 u77 77) u82 82),(R Z191 u67 67)⟩,⟨Z1307,Z5312,Z7852,Z1307⟩,⟨(R u112 Z2061 112),Z6064,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2933 113),Z6840,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z347 u67 67),Z4817,(R (R Z7517 u82 82) u89 89),(R Z347 u67 67)⟩,⟨(R u32 Z1533 32),Z5506,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2236,(R (R Z6326 u77 77) u116 116),Z2236,Z2236⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6945 u77 77),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u10 Z567 10),Z5007,(R (R Z7706 u89 89) u116 116),(R u10 Z567 10)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5674,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2387 112),Z6562,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3327,(R (R Z7076 u77 77) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5152,Z7775,(R (R Z906 u17 17) u50 50)⟩,⟨Z1920,Z5834,Z1920,Z1920⟩,⟨(R u51 Z2633 51),(R Z6696 u119 119),(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3525,(R Z7300 u77 77),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3637,(R Z7346 u89 89),(R u1 Z38 1)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5211,Z7798,(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1959,Z5871,Z1959,Z1959⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6737 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z262,Z3874,(R Z7445 u77 77),Z262⟩,⟨(R Z1385 u19 19),Z5399,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2125,(R Z6112 u77 77),Z2125,Z2125⟩,⟨Z2993,Z6866,Z2993,Z2993⟩⟩,⟨⟨Z401,Z4900,(R Z7538 u82 82),Z401⟩,⟨(R u32 Z1580 32),Z5562,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2280 112),(R (R Z6378 u82 82) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3180,Z6993,Z3180,Z3180⟩⟩,⟨⟨(R Z644 u9 9),Z5065,(R Z7726 u89 89),(R Z644 u9 9)⟩,⟨(R u51 Z1775 51),Z5728,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2434 112),Z6604,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3392,(R Z7123 u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3672,(R Z7364 u116 116),(R u1 Z101 1)⟩,⟨(R Z1147 u82 82),Z5259,(R Z7818 u116 116),(R Z1147 u82 82)⟩,⟨Z1993,(R Z5986 u89 89),Z1993,Z1993⟩,⟨Z2783,(R Z6786 u77 77),Z2783,Z2783⟩⟩,⟨⟨Z294,Z4536,(R (R Z7462 u77 77) u116 116),Z294⟩,⟨(R u96 Z1445 96),Z5437,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2165,Z6160,Z2165,Z2165⟩,⟨Z3031,Z6891,Z3031,Z3031⟩⟩,⟨⟨Z517,Z4929,(R (R Z7555 u82 82) u116 116),Z517⟩,⟨(R u32 Z1636 32),Z5584,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2327,(R Z6506 u89 89),Z2327,Z2327⟩,⟨Z3225,Z7011,Z3225,Z3225⟩⟩,⟨⟨Z737,Z5095,(R Z7742 u116 116),Z737⟩,⟨Z1845,Z5752,Z1845,Z1845⟩,⟨(R u112 Z2475 112),Z6634,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3437,Z7143,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z165,Z3762,(R Z7386 u116 116),Z165⟩,⟨(R u96 Z1235 96),Z5287,(R (R Z7837 u116 116) u119 119),(R u96 Z1235 96)⟩,⟨(R Z2028 u119 119),Z6026,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2856,(R Z6805 u82 82),Z2856,Z2856⟩⟩,⟨⟨Z322,Z4767,(R Z7480 u77 77),Z322⟩,⟨(R (R Z1514 u85 85) u89 89),Z5478,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2205,Z6290,Z2205,Z2205⟩,⟨Z3078,Z6930,Z3078,Z3078⟩⟩,⟨⟨Z545,Z4981,(R Z7694 u89 89),Z545⟩,⟨(R u96 Z1657 96),Z5644,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2359 48),Z6540,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7032 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z777,Z5127,Z7762,Z777⟩,⟨(R (R Z1896 u33 33) u53 53),Z5809,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2516 113),(R Z6668 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,(R Z7163 u119 119),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3848,(R (R (R Z7405 u77 77) u82 82) u116 116),(R u1 Z199 1)⟩,⟨Z1316,Z5342,Z1316,Z1316⟩,⟨(R u112 Z2070 112),Z6074,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2958,Z6847,Z2958,Z2958⟩⟩,⟨⟨(R Z352 u67 67),Z4848,(R (R Z7521 u82 82) u89 89),(R Z352 u67 67)⟩,⟨(R u96 Z1547 96),Z5514,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2240,(R (R Z6334 u77 77) u119 119),Z2240,Z2240⟩,⟨Z3137,(R Z6951 u82 82),Z3137,Z3137⟩⟩,⟨⟨(R Z612 u74 74),Z5016,(R Z7710 u89 89),(R Z612 u74 74)⟩,⟨Z1751,Z5697,Z1751,Z1751⟩,⟨Z2399,Z6570,Z2399,Z2399⟩,⟨Z3335,(R Z7081 u77 77),Z3335,Z3335⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5163,Z7779,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1925,Z5848,Z1925,Z1925⟩,⟨(R u51 Z2637 51),Z6704,(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3559,(R Z7304 u77 77),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3579,(R Z7311 u82 82),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1008,Z5177,(R Z7784 u116 116),Z1008⟩,⟨Z1934,Z5858,Z1934,Z1934⟩,⟨Z2648,Z6715,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z207 1),Z3861,(R (R Z7410 u77 77) u82 82),(R u1 Z207 1)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5368,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2084,(R Z6086 u119 119),Z2084,Z2084⟩,⟨(R (R Z2971 u50 50) u57 57),Z6853,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z359,Z4863,(R (R Z7527 u82 82) u119 119),Z359⟩,⟨(R u96 Z1559 96),Z5534,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2253 48),(R Z6344 u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3152,(R Z6982 u89 89),Z3152,Z3152⟩⟩,⟨⟨Z620,Z5050,(R Z7715 u89 89),Z620⟩,⟨Z1756,Z5705,Z1756,Z1756⟩,⟨(R u48 Z2407 48),Z6582,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3351,(R (R Z7089 u82 82) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3647,(R Z7351 u89 89),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u21 Z1102 21),Z5227,(R (R Z7804 u116 116) u119 119),(R u21 Z1102 21)⟩,⟨Z1969,Z5934,Z1969,Z1969⟩,⟨Z2770,Z6769,Z2770,Z2770⟩⟩,⟨⟨Z270,Z3881,(R Z7451 u77 77),Z270⟩,⟨(R Z1409 u89 89),Z5414,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2134,Z6134,Z2134,Z2134⟩,⟨Z2998,(R Z6873 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z4906,(R Z7544 u82 82),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R u96 Z1601 96),Z5569,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2295,(R (R Z6388 u82 82) u119 119),Z2295,Z2295⟩,⟨Z3190,Z6998,Z3190,Z3190⟩⟩,⟨⟨Z680,Z5070,(R Z7731 u89 89),Z680⟩,⟨(R (R Z1814 u67 67) u115 115),Z5741,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2457 48),(R Z6614 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3399,Z7129,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z147,Z3697,Z7370,Z147⟩,⟨(R (R Z1198 u85 85) u119 119),Z5264,(R Z7823 u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2004,Z6000,Z2004,Z2004⟩,⟨(R u51 Z2793 51),(R Z6792 u77 77),(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z299,Z4741,(R Z7469 u77 77),Z299⟩,⟨(R u96 Z1457 96),Z5455,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2179,(R Z6236 u77 77),Z2179,Z2179⟩,⟨Z3044,(R Z6897 u119 119),Z3044,Z3044⟩⟩,⟨⟨Z530,Z4939,(R (R Z7561 u82 82) u119 119),Z530⟩,⟨(R u96 Z1646 96),Z5598,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2338,(R Z6516 u89 89),Z2338,Z2338⟩,⟨Z3236,(R Z7018 u119 119),Z3236,Z3236⟩⟩,⟨⟨Z742,Z5104,Z7747,Z742⟩,⟨Z1857,Z5784,Z1857,Z1857⟩,⟨(R u112 Z2480 112),Z6644,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3449,(R Z7148 u119 119),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z184,Z3816,Z7391,Z184⟩,⟨(R u96 Z1244 96),Z5298,(R Z7842 u116 116),(R u96 Z1244 96)⟩,⟨(R u48 Z2041 48),Z6040,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2888 u116 116) u119 119),(R (R Z6833 u89 89) u116 116),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z334,Z4779,(R Z7487 u77 77),Z334⟩,⟨(R u32 Z1520 32),Z5498,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2226,(R Z6310 u77 77),Z2226,Z2226⟩,⟨(R Z3104 u116 116),(R Z6937 u77 77),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z557,Z4989,(R (R Z7699 u89 89) u116 116),Z557⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5652,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2364 48),Z6550,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3319,(R Z7057 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5139,Z7768,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1905,Z5814,Z1905,Z1905⟩,⟨(R (R Z2574 u82 82) u116 116),Z6680,(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,⟨Z3510,Z7170,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7315 u82 82),(R u65 Z28 65)⟩,⟨(R u83 Z1023 83),Z5185,Z7790,(R u83 Z1023 83)⟩,⟨Z1951,Z5864,Z1951,Z1951⟩,⟨(R (R Z2731 u85 85) u119 119),Z6721,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R (R Z7437 u77 77) u89 89),(R u65 Z221 65)⟩,⟨(R (R Z1359 u74 74) u82 82),Z5372,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6094,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2985,Z6858,Z2985,Z2985⟩⟩,⟨⟨Z378,Z4868,(R Z7531 u82 82),Z378⟩,⟨(R u32 Z1573 32),Z5541,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2260 48),(R (R Z6358 u82 82) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3156,(R (R Z6986 u89 89) u116 116),Z3156,Z3156⟩⟩,⟨⟨Z628,Z5056,(R (R (R Z7719 u89 89) u116 116) u119 119),Z628⟩,⟨Z1760,Z5713,Z1760,Z1760⟩,⟨Z2427,Z6590,Z2427,Z2427⟩,⟨Z3372,(R Z7093 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3660,Z7355,(R u65 Z65 65)⟩,⟨Z1137,Z5239,(R Z7808 u119 119),Z1137⟩,⟨Z1974,Z5951,Z1974,Z1974⟩,⟨Z2776,Z6776,Z2776,Z2776⟩⟩,⟨⟨Z282,Z3886,(R (R Z7455 u77 77) u116 116),Z282⟩,⟨(R u32 Z1425 32),Z5420,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u10 Z2145 10),(R Z6146 u116 116),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3006,(R Z6878 u119 119),Z3006,Z3006⟩⟩,⟨⟨(R u10 Z473 10),Z4912,(R (R Z7548 u82 82) u119 119),(R u10 Z473 10)⟩,⟨(R u96 Z1605 96),Z5577,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2309,(R Z6396 u82 82),Z2309,Z2309⟩,⟨Z3205,Z7002,Z3205,Z3205⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5077,(R Z7735 u116 116),(R (R Z719 u74 74) u77 77)⟩,⟨Z1821,Z5745,Z1821,Z1821⟩,⟨(R u48 Z2466 48),Z6621,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3420,(R Z7133 u119 119),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z158,Z3706,Z7375,Z158⟩,⟨(R u32 Z1215 32),Z5272,(R Z7828 u119 119),(R u32 Z1215 32)⟩,⟨Z2016,Z6010,Z2016,Z2016⟩,⟨Z2797,(R Z6798 u82 82),Z2797,Z2797⟩⟩,⟨⟨Z308,Z4754,(R Z7473 u77 77),Z308⟩,⟨Z1476,Z5463,Z1476,Z1476⟩,⟨(R Z2186 u74 74),Z6256,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3050 u115 115),(R Z6917 u77 77),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z534 u9 9),Z4955,(R Z7566 u82 82),(R Z534 u9 9)⟩,⟨(R u96 Z1650 96),Z5606,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2345 u77 77),(R Z6524 u89 89),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R Z3261 u119 119),(R Z7024 u116 116),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z747,Z5110,Z7753,Z747⟩,⟨(R Z1869 u116 116),Z5792,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2484 112),(R Z6654 u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3455,(R Z7154 u119 119),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3827,Z7396,(R Z188 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5306,(R Z7849 u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),(R Z6048 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2924 113),(R Z6837 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z341,Z4805,(R (R Z7514 u82 82) u89 89),Z341⟩,⟨(R u32 Z1530 32),Z5503,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2231,(R Z6320 u77 77),Z2231,Z2231⟩,⟨Z3115,(R (R Z6942 u77 77) u119 119),Z3115,Z3115⟩⟩,⟨⟨(R Z563 u67 67),Z5003,(R Z7703 u89 89),(R Z563 u67 67)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5662,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2378 112),(R Z6556 u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3324,Z7066,Z3324,Z3324⟩⟩,⟨⟨Z894,Z5145,(R Z7772 u119 119),Z894⟩,⟨Z1912,Z5831,Z1912,Z1912⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z6690 u119 119),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3521,(R (R Z7296 u77 77) u89 89),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3620,(R Z7343 u89 89),Z35⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5195,Z7794,(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1956,Z5868,Z1956,Z1956⟩,⟨Z2750,(R Z6727 u119 119),Z2750,Z2750⟩⟩,⟨⟨Z247,Z3871,(R (R Z7442 u77 77) u89 89),Z247⟩,⟨(R Z1381 u19 19),Z5389,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2116,Z6106,Z2116,Z2116⟩,⟨Z2990,Z6862,Z2990,Z2990⟩⟩,⟨⟨Z391,Z4896,(R (R Z7535 u82 82) u119 119),Z391⟩,⟨(R u32 Z1577 32),Z5551,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2274 112),(R Z6366 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3175,(R Z6990 u89 89),Z3175,Z3175⟩⟩,⟨⟨(R Z639 u9 9),Z5062,(R (R Z7723 u89 89) u119 119),(R Z639 u9 9)⟩,⟨Z1765,Z5723,Z1765,Z1765⟩,⟨(R u112 Z2431 112),Z6599,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3384,(R Z7120 u89 89),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3666,Z7361,(R u1 Z90 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5253,Z7815,(R (R Z1144 u82 82) u85 85)⟩,⟨Z1987,Z5966,Z1987,Z1987⟩,⟨Z2780,(R (R Z6782 u77 77) u89 89),Z2780,Z2780⟩⟩,⟨⟨Z289,Z4212,(R Z7459 u77 77),Z289⟩,⟨(R u32 Z1432 32),Z5430,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u10 Z2154 10),(R Z6154 u119 119),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z3018,(R Z6886 u77 77),Z3018,Z3018⟩⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z4924,(R (R Z7552 u82 82) u116 116),(R u10 (R Z483 u9 9) 10)⟩,⟨(R u32 Z1628 32),Z5581,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2314,(R Z6496 u89 89),Z2314,Z2314⟩,⟨Z3210,Z7006,Z3210,Z3210⟩⟩,⟨⟨Z724,Z5089,Z7739,Z724⟩,⟨Z1839,Z5749,Z1839,Z1839⟩,⟨(R u112 Z2472 112),Z6628,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3433,Z7140,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z162,Z3759,(R Z7383 u116 116),Z162⟩,⟨(R u32 Z1221 32),Z5280,(R Z7834 u116 116),(R u32 Z1221 32)⟩,⟨Z2025,Z6018,Z2025,Z2025⟩,⟨Z2807,(R (R Z6802 u82 82) u119 119),Z2807,Z2807⟩⟩,⟨⟨Z319,Z4760,(R (R Z7477 u77 77) u116 116),Z319⟩,⟨Z1485,Z5473,Z1485,Z1485⟩,⟨Z2193,(R Z6278 u119 119),Z2193,Z2193⟩,⟨Z3068,Z6927,Z3068,Z3068⟩⟩,⟨⟨Z541,Z4969,(R (R Z7691 u89 89) u116 116),Z541⟩,⟨(R u96 Z1654 96),Z5624,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2350 48),Z6534,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7028,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z773 u77 77),Z5120,(R Z7757 u116 116),(R Z773 u77 77)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5799,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2508 113),(R Z6662 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,(R Z7160 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3832,(R (R Z7402 u77 77) u82 82),(R Z192 u67 67)⟩,⟨Z1309,Z5317,Z1309,Z1309⟩,⟨(R u112 Z2064 112),Z6066,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2936 113),Z6841,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z348 u67 67),Z4825,(R (R (R Z7518 u82 82) u89 89) u119 119),(R Z348 u67 67)⟩,⟨(R u32 Z1534 32),Z5507,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2237,(R (R Z6328 u77 77) u116 116),Z2237,Z2237⟩,⟨Z3132,(R (R Z6948 u82 82) u89 89),Z3132,Z3132⟩⟩,⟨⟨Z573,Z5011,(R Z7707 u89 89),Z573⟩,⟨(R (R Z1737 u33 33) u50 50),Z5679,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2388 112),Z6564,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3328,(R Z7077 u77 77),Z3328,Z3328⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5156,(R Z7776 u116 116),(R (R Z907 u17 17) u50 50)⟩,⟨Z1922,Z5836,Z1922,Z1922⟩,⟨(R u51 Z2634 51),(R Z6698 u119 119),(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3553,(R (R Z7301 u77 77) u116 116),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3639,(R (R Z7347 u89 89) u116 116),(R u1 Z39 1)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5213,(R Z7799 u119 119),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1960,Z5872,Z1960,Z1960⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6742 u116 116),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z263,Z3875,(R Z7446 u77 77),Z263⟩,⟨(R u83 Z1395 83),Z5410,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2128,(R Z6114 u82 82),Z2128,Z2128⟩,⟨Z2994,(R Z6869 u116 116),Z2994,Z2994⟩⟩,⟨⟨Z403,Z4901,(R Z7539 u82 82),Z403⟩,⟨(R u32 Z1581 32),Z5563,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2281 112),(R (R Z6380 u82 82) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3181,Z6994,Z3181,Z3181⟩⟩,⟨⟨Z671,Z5066,(R (R Z7727 u89 89) u119 119),Z671⟩,⟨(R u51 Z1782 51),Z5730,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2435 112),(R Z6606 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3393,(R (R Z7124 u89 89) u119 119),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3675,Z7365,(R u1 Z103 1)⟩,⟨Z1148,Z5260,(R (R Z7819 u116 116) u119 119),Z1148⟩,⟨Z1995,Z5990,Z1995,Z1995⟩,⟨Z2784,(R (R Z6787 u77 77) u116 116),Z2784,Z2784⟩⟩,⟨⟨Z295,Z4720,(R (R Z7464 u77 77) u119 119),Z295⟩,⟨(R u96 Z1446 96),Z5439,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2167,Z6164,Z2167,Z2167⟩,⟨Z3032,Z6893,Z3032,Z3032⟩⟩,⟨⟨Z518,Z4930,(R (R Z7556 u82 82) u116 116),Z518⟩,⟨(R u32 Z1642 32),Z5585,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2329,(R Z6508 u89 89),Z2329,Z2329⟩,⟨Z3226,(R Z7012 u119 119),Z3226,Z3226⟩⟩,⟨⟨Z738,Z5097,Z7743,Z738⟩,⟨Z1846,Z5760,Z1846,Z1846⟩,⟨(R u112 Z2476 112),Z6636,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3439,Z7144,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z180,Z3763,(R Z7387 u116 116),Z180⟩,⟨(R u96 Z1236 96),Z5288,(R (R Z7838 u116 116) u119 119),(R u96 Z1236 96)⟩,⟨(R Z2029 u119 119),Z6028,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2864,(R Z6829 u89 89),Z2864,Z2864⟩⟩,⟨⟨Z323,Z4769,(R Z7482 u77 77),Z323⟩,⟨(R (R Z1515 u77 77) u89 89),Z5480,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2209,(R (R Z6294 u77 77) u82 82),Z2209,Z2209⟩,⟨Z3081,Z6931,Z3081,Z3081⟩⟩,⟨⟨Z548,Z4982,(R Z7695 u89 89),Z548⟩,⟨(R u96 Z1658 96),Z5645,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2360 48),Z6542,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7033 u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5128,(R Z7763 u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5810,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z6670 u116 116),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,⟨Z3491,Z7166,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3849,(R (R Z7406 u77 77) u82 82),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u10 Z1317 10),Z5345,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u112 Z2071 112),Z6076,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2959,Z6849,Z2959,Z2959⟩⟩,⟨⟨Z353,Z4854,(R Z7522 u82 82),Z353⟩,⟨(R u96 Z1548 96),Z5517,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2241,(R (R Z6336 u77 77) u119 119),Z2241,Z2241⟩,⟨Z3139,(R (R Z6953 u82 82) u116 116),Z3139,Z3139⟩⟩,⟨⟨(R Z613 u74 74),Z5022,(R Z7711 u89 89),(R Z613 u74 74)⟩,⟨Z1752,Z5700,Z1752,Z1752⟩,⟨(R u48 Z2402 48),Z6574,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,(R (R Z7084 u82 82) u89 89),Z3337,Z3337⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5164,Z7780,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1927,Z5849,Z1927,Z1927⟩,⟨(R u51 Z2638 51),Z6706,(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3560,(R Z7305 u77 77),Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39460 ok39460)
