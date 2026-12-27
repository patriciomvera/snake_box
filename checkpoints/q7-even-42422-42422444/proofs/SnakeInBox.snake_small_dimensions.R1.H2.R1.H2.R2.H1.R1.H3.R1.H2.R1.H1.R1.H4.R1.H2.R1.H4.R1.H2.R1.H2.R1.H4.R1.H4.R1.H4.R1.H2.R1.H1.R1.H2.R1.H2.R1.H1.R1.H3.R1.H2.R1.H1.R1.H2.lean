import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s40932 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3277077) (lf 107764085456946) (lf 90119)) (node (lf 10920724715757726105608) (lf 9372080980121890029592) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 178126521466949) (lf 1098966829160628236) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832804045) (lf 9076599801972504543244) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887797121271134789642) (lf 3211591) (lf 137452242026566) (lf 9887797121271134789642)) (node (lf 3288702993) (lf 9372080982320913285148) (lf 3288702993) (lf 3288702993)) (node (lf 59928551710789) (lf 1157532867514368038) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 7305712371992677990414) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 9372026945722454507560) (lf 101717107957927) (lf 101717107957927)) (node (lf 185823237144659) (lf 17248698450) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664461493) (lf 7453286328980669349910) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 990895282853224588) (lf 6198817656675055681552) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685107373) (lf 9371927884122838220872) (lf 12685107373) (lf 12685107373)) (node (lf 9076798002144061571270) (lf 7453367386077380771848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658288700) (lf 9224263839749136498724) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4764803079) (lf 3293467) (lf 115460666966066) (lf 4764803079)) (node (lf 12483674284) (lf 6715371533333206204444) (lf 12483674284) (lf 12483674284)) (node (lf 5839069255) (lf 945833995731091470) (lf 5839069255) (lf 5839069255)) (node (lf 14967070927) (lf 9076707888363561631756) (lf 14967070927) (lf 14967070927))) (node (node (lf 25840603766799) (lf 3457359) (lf 9003074068540780544074) (lf 25840603766799)) (node (lf 1466419) (lf 7896017198347805163550) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 1157532868319674418) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135039063399366860) (lf 7748524301755060109326) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 100615582834835) (lf 878288799225069596) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 9372026949020989390894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385299) (lf 16778535034) (lf 5973385299) (lf 5973385299)) (node (lf 136905775538359) (lf 9002902903167637831702) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 999903581619609742) (lf 7527172381168909221904) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4228243487) (lf 9150566961834990714964) (lf 4228243487) (lf 4228243487)) (node (lf 14564384981) (lf 9002956938666584981512) (lf 14564384981) (lf 14564384981)) (node (lf 14093889002893308837950) (lf 7231925408891845099558) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 40134926016521) (lf 3391789) (lf 9002902928456405270596) (lf 40134926016521)) (node (lf 12684992653) (lf 7379508363183486566428) (lf 12684992653) (lf 12684992653)) (node (lf 40136939708425) (lf 1157540563022135318) (lf 40136939708425) (lf 40136939708425)) (node (lf 1056849) (lf 6124994650483552600078) (lf 1056849) (lf 1056849))) (node (node (lf 1187857) (lf 3473761) (lf 137455329034356) (lf 1187857)) (node (lf 1089971177462849682) (lf 9371783745845017919518) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14027448519) (lf 1157540566109143108) (lf 14027448519) (lf 14027448519)) (node (lf 1657395039200477232) (lf 9224317870850037137422) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 3825410057) (lf 981891933230809140) (lf 3825410057) (lf 3825410057)) (node (lf 12416622745) (lf 9372080995515052818484) (lf 12416622745) (lf 12416622745)) (node (lf 134704738771141) (lf 7453124191697502322696) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554777) (lf 137449020801046) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 160532187643941) (lf 7526974227183351070744) (lf 160532187643941) (lf 160532187643941)) (node (lf 1056831) (lf 137449759055994) (lf 1056831) (lf 1056831)) (node (lf 6376087627) (lf 9002650696090946486284) (lf 6376087627) (lf 6376087627)) (node (lf 3162371) (lf 9224254833649393369126) (lf 3162371) (lf 3162371)))) (node (node (node (lf 900812294652559497) (lf 3522871) (lf 137452107808836) (lf 900812294652559497)) (node (lf 1450159) (lf 9297996768450533867548) (lf 1450159) (lf 1450159)) (node (lf 972891882211803272) (lf 891802894830452772) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 9445732885817342951584) (lf 90169483231246) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7674566190327676371080) (lf 3252619) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134702322573477) (lf 6715425583125804515368) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448785) (lf 13288128545) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 90170020102166) (lf 2007157) (lf 2007157))) (node (node (lf 3959676939) (lf 5829855753602429288464) (lf 3959676939) (lf 3959676939)) (node (lf 12819325107) (lf 9298059835337991585850) (lf 12819325107) (lf 12819325107)) (node (lf 103367511432038939215052822) (lf 7748371176069194350600) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204578857179) (lf 7453286336677250744356) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 30239321546759) (lf 7527046284777389129752) (lf 30239321546759) (lf 30239321546759)) (node (lf 1515681) (lf 1125988426656464904) (lf 1515681) (lf 1515681)) (node (lf 1126020867820241098) (lf 6567788564747913576460) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260681) (lf 9002956955159259398182) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597587) (lf 3277079) (lf 7748524321546269409330) (lf 1597587)) (node (lf 92919941079177) (lf 6862900449926877265948) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377215173) (lf 1157562552583929868) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832738461) (lf 107761535320076) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552868493) (lf 3490121) (lf 9076897071433748742214) (lf 112711552868493)) (node (lf 7583703057) (lf 7895963155152276619294) (lf 7583703057) (lf 7583703057)) (node (lf 100344237589254090412032012) (lf 945847192018108454) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1639371844329504812) (lf 8707664921597154050062) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 30238247673863) (lf 3359103) (lf 30238247673863) (lf 30238247673863)) (node (lf 135802102669479) (lf 7527172396562072010796) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211795902611) (lf 1157559258746617938) (lf 118211795902611) (lf 118211795902611)) (node (lf 9298276040563618513076) (lf 9002812831175090257942) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6375596055) (lf 7526983229984559317008) (lf 6375596055) (lf 6375596055)) (node (lf 12685058205) (lf 9150539935839179931724) (lf 12685058205) (lf 12685058205)) (node (lf 9076798002144061472918) (lf 7748524298456525225992) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067245789) (lf 9002920925262728740900) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 2617434119) (lf 3522847) (lf 9224317890641246437426) (lf 2617434119)) (node (lf 1417261) (lf 9297915703657241051164) (lf 1417261) (lf 1417261)) (node (lf 47834057990151) (lf 1157554856136638478) (lf 47834057990151) (lf 47834057990151)) (node (lf 17114587351) (lf 9002956940865608237068) (lf 17114587351) (lf 17114587351))) (node (node (lf 43433863667727) (lf 3277139) (lf 9224480033421971603530) (lf 43433863667727)) (node (lf 168229171789875) (lf 7379517371482252951582) (lf 168229171789875) (lf 168229171789875)) (node (lf 8117504253868195217548) (lf 945853789087875122) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413527748780) (lf 9076689875064563744782) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 100615985488019) (lf 981891931620196380) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655833) (lf 9297978767246163886132) (lf 3825655833) (lf 3825655833)) (node (lf 5704933445) (lf 1126029660020228204) (lf 5704933445) (lf 5704933445)) (node (lf 140204310421687) (lf 111060741341206) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 270365) (lf 8043699229632225706000) (lf 270365) (lf 270365)) (node (lf 12819325103) (lf 9372026971011221946454) (lf 12819325103) (lf 12819325103)) (node (lf 14564368585) (lf 135249057988616) (lf 14564368585) (lf 14564368585)) (node (lf 17114783967) (lf 97867675353126) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 9740205152083120300038) (lf 3457327) (lf 111063828348996) (lf 9740205152083120300038)) (node (lf 130304007577765) (lf 6863008536317934354460) (lf 130304007577765) (lf 130304007577765)) (node (lf 12101460473106039095304) (lf 1098966829831716886) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827025) (lf 7453160223793056235534) (lf 1827025) (lf 1827025))) (node (node (lf 26939175837705) (lf 3244397) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638579237) (lf 9298059819944828796958) (lf 31339638579237) (lf 31339638579237)) (node (lf 14966972619) (lf 1157554859760517188) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011597390000) (lf 137448483930126) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 119307280507017) (lf 981891933633462330) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622809) (lf 9371864823832450269238) (lf 16711622809) (lf 16711622809)) (node (lf 1098997070630109380) (lf 9224011622776840503304) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153058410315055288) (lf 9224480004834669281302) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 125905692598437) (lf 6198817661073102192664) (lf 125905692598437) (lf 125905692598437)) (node (lf 1056817) (lf 738678858701897736) (lf 1056817) (lf 1056817)) (node (lf 8255135827) (lf 7305586270103599759372) (lf 8255135827) (lf 8255135827)) (node (lf 3293443) (lf 8707755006783841157158) (lf 3293443) (lf 3293443)))) (node (node (node (lf 122891) (lf 3408193) (lf 8707773038774536716358) (lf 122891)) (node (lf 11745419407) (lf 8043681221830785957916) (lf 11745419407) (lf 11745419407)) (node (lf 12175256455500821782538) (lf 17248321572) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16242213058) (lf 9224110705267177717774) (lf 16242213058) (lf 16242213058))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 7896017203845363302440) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448525) (lf 1098987171535028294) (lf 14027448525) (lf 14027448525)) (node (lf 1675405039931916340) (lf 6567788570245471715350) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1270046982769180682) (lf 7526956208386795044880) (lf 1270046982769180682) (lf 1270046982769180682)) (node (lf 1126004373065261234) (lf 8043708259921224646714) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804250415303) (lf 7305658325498614562824) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663513306) (lf 9002812838871671652388) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 3154436103) (lf 8043591147639215128600) (lf 3154436103) (lf 3154436103)) (node (lf 2105505) (lf 747686058225090572) (lf 2105505) (lf 2105505)) (node (lf 8389369947) (lf 7748380185467472363532) (lf 8389369947) (lf 8389369947)) (node (lf 3293453) (lf 134151559610406) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 13221568645) (lf 3408153) (lf 9076689894855773044786) (lf 13221568645)) (node (lf 101716168319113) (lf 7822131141761518780444) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377182341) (lf 1157516373229092878) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523604059) (lf 108861046964236) (lf 8523604059) (lf 8523604059))) (node (node (lf 918820095555379332) (lf 3244363) (lf 8707809069770579001418) (lf 918820095555379332)) (node (lf 11879702673) (lf 7527046288075924013086) (lf 11879702673) (lf 11879702673)) (node (lf 130306155323595) (lf 1062940782329954342) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057823917) (lf 7453367389375915655182) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47830836371463) (lf 3473791) (lf 47830836371463) (lf 47830836371463)) (node (lf 100617327796375) (lf 8855419034664868462636) (lf 100617327796375) (lf 100617327796375)) (node (lf 133605092909203) (lf 15839010924) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040562678857908) (lf 7748515298953851863062) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52231030431767) (lf 7379472327789397770256) (lf 52231030431767) (lf 52231030431767)) (node (lf 16980091037) (lf 9298140910026889052236) (lf 16980091037) (lf 16980091037)) (node (lf 8120901719) (lf 9076689871766028861448) (lf 8120901719) (lf 8120901719)) (node (lf 9445872513900345131196) (lf 8707809048879858073636) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13745036271623) (lf 3260709) (lf 137450899849266) (lf 13745036271623)) (node (lf 11068532865974057410572) (lf 8043555121041219354652) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 118211393167559) (lf 738678859641421846) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587295) (lf 134149814779916) (lf 17114587295) (lf 17114587295))) (node (node (lf 81605370723245044522893318) (lf 3359063) (lf 137453047332946) (lf 81605370723245044522893318)) (node (lf 133602945179827) (lf 7527109338470707314718) (lf 133602945179827) (lf 133602945179827)) (node (lf 52232104534087) (lf 1157554858552557618) (lf 52232104534087) (lf 52232104534087)) (node (lf 17114456239) (lf 8707773007988211138574) (lf 17114456239) (lf 17114456239))) (node (node (lf 819742003801809042) (lf 981891931754414110) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 3825541145) (lf 7822338320538517733428) (lf 3825541145) (lf 3825541145)) (node (lf 7852499029) (lf 6124949611188743929864) (lf 7852499029) (lf 7852499029)) (node (lf 1117028513516011702) (lf 115458787917846) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1319069) (lf 9372026932528314974224) (lf 1319069) (lf 1319069)) (node (lf 12819292319) (lf 9298276025712291807322) (lf 12819292319) (lf 12819292319)) (node (lf 14564270233) (lf 6051171644292049518604) (lf 14564270233) (lf 14564270233)) (node (lf 1056895) (lf 9224173768856100552742) (lf 1056895) (lf 1056895)))) (node (node (node (lf 92919001391241) (lf 3227955) (lf 115461874925636) (lf 92919001391241)) (node (lf 130303739076749) (lf 7379535384781250838556) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 1157560354231730198) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810641) (lf 9076473702282449567758) (lf 1810641) (lf 1810641))) (node (node (lf 82209907429036952849072140) (lf 3441009) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64324987412517) (lf 8043735266125826129950) (lf 64324987412517) (lf 64324987412517)) (node (lf 13893165199) (lf 1157560357318737988) (lf 13893165199) (lf 13893165199)) (node (lf 16443662515) (lf 9224470993237368012814) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878685320454294) (lf 981901280086278228) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8254890043) (lf 8043744286519220420662) (lf 8254890043) (lf 8254890043)) (node (lf 48934106587159) (lf 7453160220494521352200) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827377979451) (lf 7453232293481722200100) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 125905692565637) (lf 7526983234382605828120) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564849) (lf 891801246032773128) (lf 1564849) (lf 1564849)) (node (lf 122610245066955) (lf 8707538819708075819020) (lf 122610245066955) (lf 122610245066955)) (node (lf 3416479) (lf 7748542329347709157414) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42333143932939) (lf 3522881) (lf 115462009143366) (lf 42333143932939)) (node (lf 1433743) (lf 8043708243428550230044) (lf 1433743) (lf 1433743)) (node (lf 120410416455883) (lf 1107975679092113444) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443547845) (lf 7453232281387094294542) (lf 16443547845) (lf 16443547845))) (node (node (lf 3557007385) (lf 3187075) (lf 3557007385) (lf 3557007385)) (node (lf 1098981675520925860) (lf 8043600163634562908200) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027432137) (lf 1157540566511796298) (lf 14027432137) (lf 14027432137)) (node (lf 134706483601589) (lf 7748380190965030502422) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1286173) (lf 6198808649475800924176) (lf 1286173) (lf 1286173)) (node (lf 8389107771) (lf 9150566947541339553850) (lf 8389107771) (lf 8389107771)) (node (lf 122609976631447) (lf 9076545756577952743432) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144052310303523002) (lf 107763145932836) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 100067236446375) (lf 8043618169236979400728) (lf 100067236446375) (lf 100067236446375)) (node (lf 1663171) (lf 891801246301208588) (lf 1663171) (lf 1663171)) (node (lf 6241820701) (lf 9076545758776975998988) (lf 6241820701) (lf 6241820701)) (node (lf 3375377) (lf 9076861025044543668262) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 882795696314450053) (lf 3522841) (lf 8707773027779420438578) (lf 882795696314450053)) (node (lf 828755251310133384) (lf 9150296715071022415900) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8412670170696942895236) (lf 891801246435426318) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376054815) (lf 9224263826554996965388) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980976582788) (lf 3391821) (lf 129755928952906) (lf 7527046286980976582788)) (node (lf 16174686381) (lf 6715425577628246376478) (lf 16174686381) (lf 16174686381)) (node (lf 112713566560397) (lf 1107976778603741222) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 9002893891570336563214) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10256777031044749778950) (lf 878300893584719896) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 135802505322663) (lf 7379508373079091216430) (lf 135802505322663) (lf 135802505322663)) (node (lf 8929206032956583854226) (lf 16375619700) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528440148023) (lf 7453376400973216923670) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 122608365592719) (lf 8043591143241168617488) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341791) (lf 9372062994310682837068) (lf 4228341791) (lf 4228341791)) (node (lf 5973385241) (lf 9002920909869565952008) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 129753378816036) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40133852209159) (lf 3309863) (lf 7453376426261984362564) (lf 40133852209159)) (node (lf 15906250925) (lf 7379481341585722294300) (lf 15906250925) (lf 15906250925)) (node (lf 117661570228418) (lf 1157522970835828758) (lf 117661570228418) (lf 117661570228418)) (node (lf 778273) (lf 9224434963340837355532) (lf 778273) (lf 778273))) (node (node (lf 113260302041231) (lf 3318163) (lf 9224471030620763357266) (lf 113260302041231)) (node (lf 133603213631667) (lf 8043618172535514284062) (lf 133603213631667) (lf 133603213631667)) (node (lf 12322848423588720590862) (lf 891820489163980868) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 17047339182) (lf 115458251046926) (lf 17047339182) (lf 17047339182))) (node (node (lf 963870386419851410) (lf 981891932693938220) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416639145) (lf 8855392017465150701620) (lf 12416639145) (lf 12416639145)) (node (lf 134704738771155) (lf 6124958618387998687240) (lf 134704738771155) (lf 134704738771155)) (node (lf 13872528070710259515448) (lf 9224317875248083648534) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 29140078370853) (lf 6346382606463792283672) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325151) (lf 9372081032898448162936) (lf 17114325151) (lf 17114325151)) (node (lf 6241869907) (lf 7453124193896525578252) (lf 6241869907) (lf 6241869907)) (node (lf 2105599) (lf 107763280150566) (lf 2105599) (lf 2105599)))) (node (node (node (lf 756688309946753156) (lf 3359031) (lf 9224317900536851087428) (lf 756688309946753156)) (node (lf 11142112670088899641358) (lf 7896044218846057807900) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 119310502109321) (lf 882795697723179044) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105561) (lf 7231862345302922264590) (lf 2105561) (lf 2105561))) (node (node (lf 114908697059469) (lf 3539313) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973740197) (lf 9298140884738121613342) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965263) (lf 909835987185123398) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 7231862349700968775702) (lf 16846315731) (lf 16846315731))) (node (node (lf 6107160605) (lf 1144034165206794330) (lf 6107160605) (lf 6107160605)) (node (lf 11585104751533025091634) (lf 9372026953419035902006) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 65426781003799) (lf 9002686722688942260232) (lf 65426781003799) (lf 65426781003799)) (node (lf 1702429936633724986) (lf 9002758795676143108132) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1026919682631049348) (lf 6862945483724127797272) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1548465) (lf 17248092168) (lf 1548465) (lf 1548465)) (node (lf 9224371956933029675210) (lf 7305649320498383061004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3547567) (lf 9076707902657212792870) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217805837) (lf 3260741) (lf 9224317901636362715206) (lf 42334217805837)) (node (lf 12819226767) (lf 9150566931048665137180) (lf 12819226767) (lf 12819226767)) (node (lf 119860593516738) (lf 1157522971909570598) (lf 119860593516738) (lf 119860593516738)) (node (lf 974919) (lf 9002758783581515202574) (lf 974919) (lf 974919))) (node (node (lf 151736094523416) (lf 3342715) (lf 151736094523416) (lf 151736094523416)) (node (lf 65424633258007) (lf 7822320299542938452008) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027399313) (lf 1107996569813041226) (lf 14027399313) (lf 14027399313)) (node (lf 136905641205973) (lf 9076545764274534137878) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 6241361933) (lf 7600761199080276983824) (lf 6241361933) (lf 6241361933)) (node (lf 4094009373) (lf 9372080998813587701818) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068487) (lf 7453286321284087955464) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727732084797) (lf 108862657576996) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1384489) (lf 8043699234030272217112) (lf 1384489) (lf 1384489)) (node (lf 1459212463857270853) (lf 10805673996) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853205) (lf 7453286323483111211020) (lf 14832853205) (lf 14832853205)) (node (lf 3490065) (lf 9224480013630762303526) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 17314168838) (lf 3293461) (lf 8707746006181656166450) (lf 17314168838)) (node (lf 10920724719606218145800) (lf 6346391615862070296604) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 117111747322053) (lf 1157559254048997388) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353237) (lf 9224173754562449391628) (lf 16980353237) (lf 16980353237))) (node (node (lf 95117487743109) (lf 3342663) (lf 9003074066341757288518) (lf 95117487743109)) (node (lf 7583703085) (lf 6715371534432717832222) (lf 7583703085) (lf 7583703085)) (node (lf 42336231399437) (lf 891803996489564198) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 7453286324582622838798) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 17044108140551) (lf 3473789) (lf 17044108140551) (lf 17044108140551)) (node (lf 101717107957911) (lf 9372080988917983051816) (lf 101717107957911) (lf 101717107957911)) (node (lf 185823505580115) (lf 1157554860700041298) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664330421) (lf 7748434234160559046678) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302559) (lf 6346391609265000529936) (lf 1302559) (lf 1302559)) (node (lf 12685107357) (lf 9372026963314640552008) (lf 12685107357) (lf 12685107357)) (node (lf 8191327264458147414166) (lf 107761266884616) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672121417788) (lf 7748542328248197529636) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1543626759) (lf 3326235) (lf 8707809056576439468082) (lf 1543626759)) (node (lf 1425580) (lf 6862945485923151052828) (lf 1425580) (lf 1425580)) (node (lf 47833655336967) (lf 10805690382) (lf 47833655336967) (lf 47833655336967)) (node (lf 17114587355) (lf 9224281840953506480140) (lf 17114587355) (lf 17114587355))) (node (node (lf 43432789811215) (lf 3162451) (lf 9076861044835752968266) (lf 43432789811215)) (node (lf 32439284441139) (lf 8043591150937750011934) (lf 32439284441139) (lf 32439284441139)) (node (lf 130305886822541) (lf 891810593559330866) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399366828) (lf 108861181181966) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 118207768879251) (lf 878304192388087836) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 7527091336166825705524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51132995625029) (lf 17249026170) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204444672215) (lf 9076689879462610255894) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8191210140627843072142) (lf 7822320286348798918672) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341871) (lf 9298140914424935563348) (lf 8523341871) (lf 8523341871)) (node (lf 14564384969) (lf 9224317867551502254088) (lf 14564384969) (lf 14564384969)) (node (lf 17114816759) (lf 7305712385186817523750) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 40134926082057) (lf 3457325) (lf 9076689904751377694788) (lf 40134926082057)) (node (lf 15906349229) (lf 7822230220953321111580) (lf 15906349229) (lf 15906349229)) (node (lf 48933166964745) (lf 10805755926) (lf 48933166964745) (lf 48933166964745)) (node (lf 106390194915959185433296928) (lf 6567716508253387145230) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 9346855575561) (lf 3490145) (lf 137455463252086) (lf 9346855575561)) (node (lf 1089973376486105234) (lf 7822320294045380313118) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 122609439695047) (lf 13154656324) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577380161132188794928) (lf 129751902421006) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 5972893705) (lf 963877534855512118) (lf 5972893705) (lf 5972893705)) (node (lf 16711622837) (lf 8043618185729653817398) (lf 16711622837) (lf 16711622837)) (node (lf 134705007206597) (lf 7748272096877392019464) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775325369) (lf 9003074039953478221846) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 160532187676709) (lf 7600761203478323494936) (lf 160532187676709) (lf 160532187676709)) (node (lf 499769) (lf 725156514947497992) (lf 499769) (lf 499769)) (node (lf 8255168603) (lf 9076437672385918910476) (lf 8255168603) (lf 8255168603)) (node (lf 3195139) (lf 7453376409769309945894) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006739467) (lf 3359035) (lf 9076897070334237114436) (lf 1006739467)) (node (lf 11879702695) (lf 9371783744745506291740) (lf 11879702695) (lf 11879702695)) (node (lf 1663051) (lf 909817295487451172) (lf 1663051) (lf 1663051)) (node (lf 1990885) (lf 8707601871202370748430) (lf 1990885) (lf 1990885))) (node (node (lf 7674638256168252850316) (lf 3375481) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025317) (lf 7379508369780556333096) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965257) (lf 13288874054) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867093) (lf 8707601875600417259542) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107160587) (lf 6198790635077291409424) (lf 6107160587) (lf 6107160587)) (node (lf 138001528610995) (lf 9371846811632964010042) (lf 138001528610995) (lf 138001528610995)) (node (lf 119311441748167) (lf 90169080578056) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578857147) (lf 7748434241857140441124) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 3691323431) (lf 7379508360984463310872) (lf 3691323431) (lf 3691323431)) (node (lf 2105529) (lf 725157614727577612) (lf 2105529) (lf 2105529)) (node (lf 1126021967331868874) (lf 7231871351402665394188) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178765) (lf 9076743931454231822374) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 13020315780) (lf 3293463) (lf 108863597101106) (lf 13020315780)) (node (lf 97318121824393) (lf 7379409283991684235292) (lf 97318121824393) (lf 97318121824393)) (node (lf 125907571875973) (lf 725162012908371982) (lf 125907571875973) (lf 125907571875973)) (node (lf 16980353181) (lf 9076680866765797359628) (lf 16980353181) (lf 16980353181))) (node (node (lf 112711552835717) (lf 3539273) (lf 9224471024023693590598) (lf 112711552835717)) (node (lf 91882494582086001678942224) (lf 8043537107742221467678) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 100344827939109294114947084) (lf 1157540564095877158) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639378441399271468) (lf 9002812826777043746830) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 47830433718279) (lf 3383707) (lf 47830433718279) (lf 47830433718279)) (node (lf 135802102669463) (lf 8043699245025388494892) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410819158163) (lf 1108000967859552338) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040563618382004) (lf 9076599807470062682134) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 4228112399) (lf 8043492064049366286352) (lf 4228112399) (lf 4228112399)) (node (lf 16980091061) (lf 9298113888429124780108) (lf 16980091061) (lf 16980091061)) (node (lf 9076798001593970114710) (lf 108860778528776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067180253) (lf 9076707901557701165092) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4764917767) (lf 3178789) (lf 129754318340146) (lf 4764917767)) (node (lf 33538124849165) (lf 6862963500321660567580) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302181895) (lf 1098966829294845966) (lf 5302181895) (lf 5302181895)) (node (lf 14967038111) (lf 9076743917160580661260) (lf 14967038111) (lf 14967038111))) (node (node (lf 81604190059559036492267526) (lf 3293523) (lf 129756465823826) (lf 81604190059559036492267526)) (node (lf 168229171806259) (lf 8043600158137004769310) (lf 168229171806259) (lf 168229171806259)) (node (lf 8707854109071898132620) (lf 11946696754) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114734799) (lf 9224263827654508593166) (lf 17114734799) (lf 17114734799))) (node (node (lf 118208171532435) (lf 878300893987373086) (lf 118208171532435) (lf 118208171532435)) (node (lf 8120639543) (lf 9371765743541136310324) (lf 8120639543) (lf 8120639543)) (node (lf 7852433491) (lf 1157562559026380908) (lf 7852433491) (lf 7852433491)) (node (lf 140204310192311) (lf 8707773012386257649686) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270361) (lf 9371864802941729341456) (lf 270361) (lf 270361)) (node (lf 12819325087) (lf 9372081014206750490710) (lf 12819325087) (lf 12819325087)) (node (lf 16711885013) (lf 137448081276936) (lf 16711885013) (lf 16711885013)) (node (lf 17114783935) (lf 8707664934791293583398) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 9740205152083657170950) (lf 3211569) (lf 9002920942854914785348) (lf 9740205152083657170950)) (node (lf 130304007577741) (lf 7379517370382741323804) (lf 130304007577741) (lf 130304007577741)) (node (lf 12101460473106039078920) (lf 1157559254720086038) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2105567) (lf 7748308128972945932302) (lf 2105567) (lf 2105567))) (node (node (lf 44533509398537) (lf 3309933) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825639475) (lf 8043699237328807100446) (lf 3825639475) (lf 3825639475)) (node (lf 122609439694991) (lf 1098986072023400516) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577896691) (lf 9003074035555431710734) (lf 16577896691) (lf 16577896691))) (node (node (lf 119309428007049) (lf 1144026468625399884) (lf 119309428007049) (lf 119309428007049)) (node (lf 9150418326558640242840) (lf 7896161326730020814902) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1098999269653364932) (lf 6124994647185017716744) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153058410180837560) (lf 6567788577942053109796) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 99517145063557) (lf 6641539518842936737816) (lf 99517145063557) (lf 99517145063557)) (node (lf 96718788214909369626001440) (lf 747686057956655112) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8255135819) (lf 7453160222693544607756) (lf 8255135819) (lf 8255135819)) (node (lf 3318163) (lf 9002902911963730853926) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033287691) (lf 3440961) (lf 9002920943954426413126) (lf 5033287691)) (node (lf 1433767) (lf 9150485866255372320796) (lf 1433767) (lf 1433767)) (node (lf 1486230763086635018) (lf 1062939682818326564) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16443613413) (lf 6567788565847425204238) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161207443) (lf 3473785) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675520925874) (lf 7379517376979811090472) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14027448521) (lf 1107994370789785670) (lf 14027448521) (lf 14027448521)) (node (lf 1675407238955171892) (lf 7231871356900223533078) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1270064574955225098) (lf 7822104113566684741648) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 4094124085) (lf 8043735281518988918842) (lf 4094124085) (lf 4094124085)) (node (lf 119311441649815) (lf 7748380183268449107976) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144052860663513274) (lf 9076599815166644076580) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 3691307015) (lf 7379517368183718068248) (lf 3691307015) (lf 3691307015)) (node (lf 9445588753034933305504) (lf 801729253753634828) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869853) (lf 91268860657676) (lf 6241869853) (lf 6241869853)) (node (lf 3326221) (lf 135251071254566) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 11074117765) (lf 3424537) (lf 9224263847445717893170) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 7895918118056491204636) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172896167502018) (lf 801729253887852558) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087583) (lf 8707754992490189996044) (lf 6376087583) (lf 6376087583))) (node (node (lf 918828891648401540) (lf 3260747) (lf 9002956974950468698186) (lf 918828891648401540)) (node (lf 16174686383) (lf 8043555122140730982430) (lf 16174686383) (lf 16174686383)) (node (lf 114912724082829) (lf 1157554857747251238) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091597) (lf 7748515294555805351950) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447049751) (lf 3506559) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418983) (lf 9298140892434703007788) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929206034056162730178) (lf 17248911468) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 107762206408726) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572614550765582) (lf 8043555114444149587984) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564735) (lf 9150666036628746534988) (lf 1564735) (lf 1564735)) (node (lf 5973401625) (lf 9224263824355973709832) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345000124) (lf 9002956954059747770404) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 22541129293831) (lf 3309861) (lf 9003074055346641010738) (lf 22541129293831)) (node (lf 90673421238059478307602444) (lf 9297933718055750565916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 963883583378350274) (lf 747686058896179222) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778333) (lf 135249326424076) (lf 778333) (lf 778333))) (node (node (lf 113811198713999) (lf 3424599) (lf 9003074072938827055186) (lf 113811198713999)) (node (lf 102816485367955) (lf 7600896314765679738910) (lf 102816485367955) (lf 102816485367955)) (node (lf 43435743043599) (lf 1098976176418750514) (lf 43435743043599) (lf 43435743043599)) (node (lf 17047617742) (lf 9002920913168100835342) (lf 17047617742) (lf 17047617742))) (node (node (lf 963857191877664914) (lf 954870334661230632) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8120639529) (lf 9371864822732938641460) (lf 8120639529) (lf 8120639529)) (node (lf 7852433477) (lf 6567671468958578475016) (lf 7852433477) (lf 7852433477)) (node (lf 1144050661371592886) (lf 8707809041183276679190) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1319065) (lf 9372080975723843518480) (lf 1319065) (lf 1319065)) (node (lf 17114325175) (lf 9372081016405773746266) (lf 17114325175) (lf 17114325175)) (node (lf 16711884953) (lf 6124958620587021942796) (lf 16711884953) (lf 16711884953)) (node (lf 1056893) (lf 7305793449980110340134) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110511187435657) (lf 3277107) (lf 8707809066472044118084) (lf 110511187435657)) (node (lf 130304812884109) (lf 7527109337371195686940) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912455614601) (lf 1125988427595989014) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105565) (lf 9224047654872394416142) (lf 2105565) (lf 2105565))) (node (node (lf 82209907429036952849072136) (lf 3457393) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7852171315) (lf 8043744273325080887326) (lf 7852171315) (lf 7852171315)) (node (lf 14966972559) (lf 1126007669787672644) (lf 14966972559) (lf 14966972559)) (node (lf 16846348531) (lf 9224480000436622770190) (lf 16846348531) (lf 16846348531))) (node (node (lf 972878685320454280) (lf 981902379597906006) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341811) (lf 9371909859828724056118) (lf 4228341811) (lf 4228341811)) (node (lf 52232641470487) (lf 7748308125674411048968) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727731871803) (lf 7748380198661611896868) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 810742502202318980) (lf 8043492068447412797464) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1564833) (lf 909815644542287880) (lf 1564833) (lf 1564833)) (node (lf 138003676356819) (lf 9002686724887965515788) (lf 138003676356819) (lf 138003676356819)) (node (lf 3449251) (lf 111061815083046) (lf 3449251) (lf 3449251)))) (node (node (node (lf 24740957921293) (lf 3547567) (lf 8707809067571555745862) (lf 24740957921293)) (node (lf 105015105872015) (lf 8043735265026314502172) (lf 105015105872015) (lf 105015105872015)) (node (lf 981897982156300482) (lf 1125990077601628196) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16443547813) (lf 7748380186566983991310) (lf 16443547813) (lf 16443547813))) (node (node (lf 5704491033) (lf 3219847) (lf 5704491033) (lf 5704491033)) (node (lf 1499191) (lf 9371765736944066543656) (lf 1499191) (lf 1499191)) (node (lf 16174948557) (lf 13557309514) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028069) (lf 91269531746326) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 237581) (lf 6641530507245635469328) (lf 237581) (lf 237581)) (node (lf 4094074925) (lf 9298140900131284402234) (lf 4094074925) (lf 4094074925)) (node (lf 135804116164807) (lf 9224119709167897591816) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 9076680879959936892964) (lf 2072701) (lf 2072701))) (node (node (lf 11678318759) (lf 7822320290746845429784) (lf 11678318759) (lf 11678318759)) (node (lf 1728707) (lf 909815644810723340) (lf 1728707) (lf 1728707)) (node (lf 8389369933) (lf 9224119711366920847372) (lf 8389369933) (lf 8389369933)) (node (lf 3408145) (lf 9224434977634488516646) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1006706695) (lf 3195163) (lf 9002920932959310135346) (lf 1006706695)) (node (lf 828759099802173576) (lf 9297870667660967264284) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8412670172895966150788) (lf 909815644944941070) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6375989279) (lf 7748542315054057996300) (lf 6375989279) (lf 6375989279))) (node (node (lf 1171471) (lf 3457357) (lf 134153975529546) (lf 1171471)) (node (lf 11879653521) (lf 6862999530218191224862) (lf 11879653521) (lf 11879653521)) (node (lf 130306960629963) (lf 1157560355305472038) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127590573) (lf 9076680867865308987406) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10256777044238889312262) (lf 954870333587488792) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135801968320663) (lf 8043600166933097791534) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929206034056095482002) (lf 17248977012) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8523800631) (lf 7748524306153106620438) (lf 8523800631) (lf 8523800631))) (node (node (lf 855771900802154638) (lf 7379517363785671557136) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8523341883) (lf 9372081008709192351820) (lf 8523341883) (lf 8523341883)) (node (lf 8120901705) (lf 9076707886164538376200) (lf 8120901705) (lf 8120901705)) (node (lf 14093889002893577470014) (lf 134151425392676) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 40134925950983) (lf 3424553) (lf 7748524331441874059332) (lf 40134925950983)) (node (lf 12684992677) (lf 8043564128240474112028) (lf 12684992677) (lf 12684992677)) (node (lf 1646665) (lf 882794047717539862) (lf 1646665) (lf 1646665)) (node (lf 761945) (lf 9076897039547911536652) (lf 761945) (lf 761945))) (node (node (lf 113261375783055) (lf 3375457) (lf 134156257230956) (lf 113261375783055)) (node (lf 133602945163411) (lf 8855274911780210950174) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858300615) (lf 891820487016497220) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 8707809036785230168078) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 981891932828155950) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 9298113875234985246772) (lf 12416639129) (lf 12416639129)) (node (lf 121510330785989) (lf 6567680476157833232392) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445950812216) (lf 129752439291926) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1315079681447624741) (lf 6641530511643681980440) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 516157) (lf 88520082333708) (lf 516157) (lf 516157)) (node (lf 6241869899) (lf 7748272099076415275020) (lf 6241869899) (lf 6241869899)) (node (lf 2105597) (lf 8707745999584586399782) (lf 2105597) (lf 2105597)))) (node (node (node (lf 900803498022609028) (lf 3424567) (lf 129755526299716) (lf 900803498022609028)) (node (lf 1360121175480778766) (lf 8043618171436002656284) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 972891882211819716) (lf 1157532867380150308) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1777825) (lf 7305649321597894688782) (lf 1777825) (lf 1777825))) (node (node (lf 97316511015049) (lf 3178869) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702591025331) (lf 9371927861033094037534) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436465169) (lf 909835985037639750) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 7305649325995941199894) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959660555) (lf 1144046259834699888) (lf 3959660555) (lf 3959660555)) (node (lf 12685107379) (lf 9372062982216054931510) (lf 12685107379) (lf 12685107379)) (node (lf 65426780905495) (lf 6125057697579801018376) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204713140467) (lf 9076545771971115532324) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1368103) (lf 7379454317788934766616) (lf 1368103) (lf 1368103)) (node (lf 1548449) (lf 1062938031873163272) (lf 1548449) (lf 1548449)) (node (lf 999920078253867210) (lf 7748371178268217606156) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3383707) (lf 9224281855247157641254) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9887652997286160605194) (lf 3293509) (lf 129755660517446) (lf 9887652997286160605194)) (node (lf 3288719405) (lf 9298140883638609985564) (lf 3288719405) (lf 3288719405)) (node (lf 1679437) (lf 882796790993436705) (lf 1679437) (lf 1679437)) (node (lf 974887) (lf 9076545759876487626766) (lf 974887) (lf 974887))) (node (node (lf 151738242007064) (lf 3375485) (lf 151738242007064) (lf 151738242007064)) (node (lf 65424633159703) (lf 9371864816135868874792) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 1157560357721391178) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 9224119716864478986262) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 103364831715468) (lf 7822122127965194256400) (lf 103364831715468) (lf 103364831715468)) (node (lf 8389107757) (lf 9371864833728054919240) (lf 8389107757) (lf 8389107757)) (node (lf 122609976533143) (lf 7748434226463977652232) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727732019261) (lf 8707755005684329529380) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 26940786663461) (lf 9371864807339775852568) (lf 26940786663461) (lf 26940786663461)) (node (lf 1459212463857270853) (lf 17248124940) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853197) (lf 7748434228663000907788) (lf 14832853197) (lf 14832853197)) (node (lf 3522833) (lf 7305793456577180106802) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 1204357) (lf 3326229) (lf 9002893911361545863218) (lf 1204357)) (node (lf 10920724719606218129416) (lf 6420178592157042720796) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 125907840344261) (lf 1107974028415385612) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832803997) (lf 7305793435686459179020) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293082253) (lf 3424585) (lf 9076861042636729712710) (lf 95118293082253)) (node (lf 3288670225) (lf 7379454321087469649950) (lf 3288670225) (lf 3288670225)) (node (lf 59928551710733) (lf 909818394999078950) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 7748434229762512535566) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 30238650343447) (lf 3506557) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669491) (lf 9371765739143089799212) (lf 135802102669491) (lf 135802102669491)) (node (lf 185823505596499) (lf 1098993768604794962) (lf 185823505596499) (lf 185823505596499)) (node (lf 134705544077493) (lf 97866601611286) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 2080563215) (lf 6862900443329807499280) (lf 2080563215) (lf 2080563215)) (node (lf 16980091067) (lf 9372081006510169096264) (lf 16980091067) (lf 16980091067)) (node (lf 9076798002144061571222) (lf 9076680864566774104072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792886373586534460) (lf 111061680865316) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 9002956961756329164850) (lf 2617368583)) (node (lf 1523884) (lf 7379454319987958022172) (lf 1523884) (lf 1523884)) (node (lf 4899528711) (lf 17248141326) (lf 4899528711) (lf 4899528711)) (node (lf 14967070879) (lf 115458116829196) (lf 14967070879) (lf 14967070879))) (node (node (lf 43433863553039) (lf 3195219) (lf 9224434997425697816650) (lf 43433863553039)) (node (lf 1378133375436881971) (lf 9297969747952281223198) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 130306960629901) (lf 1157533967831318578) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994217999302828) (lf 8707754993589701623822) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 100615985504407) (lf 918841536836894748) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 7822239241346715402292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820755) (lf 1157559260491448428) (lf 6241820755) (lf 6241820755)) (node (lf 140204444672183) (lf 9224263832052555104278) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1318945) (lf 7896107262643771342864) (lf 1318945) (lf 1318945)) (node (lf 8523341855) (lf 9372026969911710318676) (lf 8523341855) (lf 8523341855)) (node (lf 16711885015) (lf 129751499767816) (lf 16711885015) (lf 16711885015)) (node (lf 17114816735) (lf 7453286337776762372134) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 9740061028098951421958) (lf 3506477) (lf 9224263857341322543172) (lf 9740061028098951421958)) (node (lf 15906218125) (lf 8043591149838238384156) (lf 15906218125) (lf 15906218125)) (node (lf 12101460473106039095364) (lf 17248206870) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1827037) (lf 7231799294908138962958) (lf 1827037) (lf 1827037))) (node (node (lf 26939175854093) (lf 3514795) (lf 9224471044914414518380) (lf 26939175854093)) (node (lf 1089973376620322962) (lf 7896107270340352737310) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 13893198023) (lf 17248583748) (lf 13893198023) (lf 13893198023)) (node (lf 16175177937) (lf 134149948997646) (lf 16175177937) (lf 16175177937))) (node (node (lf 84628054252200188107210760) (lf 981891933365026870) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416524441) (lf 9297996782744185028662) (lf 12416524441) (lf 12416524441)) (node (lf 990910679573217476) (lf 78074452492296) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905641107641) (lf 9076861016248450646038) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 99517413531813) (lf 7895909108658213191704) (lf 99517413531813) (lf 99517413531813)) (node (lf 499761) (lf 725157614459142152) (lf 499761) (lf 499761)) (node (lf 67626072694859) (lf 6051207673089068548108) (lf 67626072694859) (lf 67626072694859)) (node (lf 3227907) (lf 7748524314949199642662) (lf 3227907) (lf 3227907)))) (node (node (node (lf 106507) (lf 3350935) (lf 7748542346939895201862) (lf 106507)) (node (lf 11879702671) (lf 7527172387765978988572) (lf 11879702671) (lf 11879702671)) (node (lf 50033081294923) (lf 945846092506480676) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876163) (lf 9002749776382260445198) (lf 1876163) (lf 1876163))) (node (node (lf 7674638256168252850312) (lf 3408249) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 134702859460773) (lf 7527082322370501181480) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436416017) (lf 13288611910) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 9002749780780306956310) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6107389983) (lf 6862873421732043227152) (lf 6107389983) (lf 6107389983)) (node (lf 16845889723) (lf 8043699252721969889338) (lf 16845889723) (lf 16845889723)) (node (lf 135804250415315) (lf 6567788562548890320904) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578660539) (lf 97867541135396) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 2751782919) (lf 7822230218754297856024) (lf 2751782919) (lf 2751782919)) (node (lf 1450145) (lf 738678858970333196) (lf 1450145) (lf 1450145)) (node (lf 6241869909) (lf 7305658327697637818380) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 9224317884044176670758) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 9463472261) (lf 3326231) (lf 8707755013380910923826) (lf 9463472261)) (node (lf 101716168335497) (lf 7526983236581629083676) (lf 101716168335497) (lf 101716168335497)) (node (lf 125908377247941) (lf 738678859104550926) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376087639) (lf 7453376395475658784780) (lf 6376087639) (lf 6376087639))) (node (node (lf 112711552966797) (lf 3162443) (lf 9224480031222948347974) (lf 112711552966797)) (node (lf 11879702701) (lf 9297915704756752678942) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114897932) (lf 11141390374) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091621) (lf 9076599803072016171022) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 47832447000599) (lf 3408255) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841255) (lf 9150503889449974857772) (lf 105015642841255) (lf 105015642841255)) (node (lf 133605361377491) (lf 1157560358258262098) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150688575524852891828) (lf 7305793441184017317910) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 6375596047) (lf 6641584550441164013584) (lf 6375596047) (lf 6375596047)) (node (lf 12684992669) (lf 9371900864724097204300) (lf 12684992669) (lf 12684992669)) (node (lf 5973401685) (lf 8707754990291166740488) (lf 5973401685) (lf 5973401685)) (node (lf 139105067180221) (lf 9224281854147646013476) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4765048839) (lf 3195173) (lf 134152364916786) (lf 4765048839)) (node (lf 59926403915789) (lf 7379472334386467536924) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839052807) (lf 1107974028549603342) (lf 5839052807) (lf 5839052807)) (node (lf 17114587343) (lf 9224317869750525509644) (lf 17114587343) (lf 17114587343))) (node (node (lf 81605370651179753903570950) (lf 3342675) (lf 134154512400466) (lf 81605370651179753903570950)) (node (lf 102816619602099) (lf 9371765731446508404766) (lf 102816619602099) (lf 102816619602099)) (node (lf 8707854109071898083468) (lf 17248436274) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114734767) (lf 7748542316153569624078) (lf 17114734767) (lf 17114734767))) (node (node (lf 118209782145171) (lf 878304192522305566) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639449) (lf 7822257255745224917044) (lf 3825639449) (lf 3825639449)) (node (lf 5973385285) (lf 1108019659557224564) (lf 5973385285) (lf 5973385285)) (node (lf 1144050661371822294) (lf 9002920917566147346454) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 270353) (lf 8043708236831480463376) (lf 270353) (lf 270353)) (node (lf 17114325179) (lf 9298239996915272777818) (lf 17114325179) (lf 17114325179)) (node (lf 14564368537) (lf 9076861008551869251592) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099733975230) (lf 9002812839971183280166) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110510650499205) (lf 3162419) (lf 9076707919149887209540) (lf 110510650499205)) (node (lf 103915460010125) (lf 8043600157037493141532) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455614661) (lf 1107974029086474262) (lf 114912455614661) (lf 114912455614661)) (node (lf 1826977) (lf 82472901722126) (lf 1826977) (lf 1826977))) (node (node (lf 82208726765350394861289480) (lf 3285391) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094074931) (lf 9371864810638310735902) (lf 4094074931) (lf 4094074931)) (node (lf 13893197967) (lf 1157559257807093828) (lf 13893197967) (lf 13893197967)) (node (lf 16846332147) (lf 9076861011850404134926) (lf 16846332147) (lf 16846332147))) (node (node (lf 828750302635278472) (lf 981897981551394894) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1531963) (lf 8855392018564662329398) (lf 1531963) (lf 1531963)) (node (lf 1098999269854716100) (lf 7231799291609604079624) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2056315) (lf 7231871364596804927524) (lf 2056315) (lf 2056315))) (node (node (lf 99517413499013) (lf 6862900447727854010392) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564861) (lf 801729253485199368) (lf 1564861) (lf 1564861)) (node (lf 121510733439179) (lf 7748308127873434304524) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326211) (lf 9076689888258703278118) (lf 3326211) (lf 3326211)))) (node (node (node (lf 614411) (lf 3473729) (lf 9076707920249398837318) (lf 614411)) (node (lf 12819226767) (lf 8043699236229295472668) (lf 12819226767) (lf 12819226767)) (node (lf 1486237360156401674) (lf 1157554857613033508) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 15906676933) (lf 7231871352502177021966) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161436819) (lf 3506553) (lf 14161436819) (lf 14161436819)) (node (lf 1098979476296319140) (lf 7600878305864728363048) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16174948559) (lf 1126008769299300422) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576213) (lf 7305658333195195957270) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1270064576834273290) (lf 8043465042451602014224) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 4094124077) (lf 8043744288718243676218) (lf 4094124077) (lf 4094124077)) (node (lf 135804250415255) (lf 91268592222216) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144052860663316666) (lf 7305793448880598712356) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10846928735012546469894) (lf 9371765728147973521432) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1614019) (lf 882794047046451212) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 8707610877302113878028) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 137450094542886) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 13221601413) (lf 3473689) (lf 7748542335944778924082) (lf 13221601413)) (node (lf 828759099802173604) (lf 8043492070646436053020) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7822338331541218279556) (lf 882794047180668942) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376054863) (lf 9002902897670079692812) (lf 6376054863) (lf 6376054863))) (node (node (lf 918828892453732493) (lf 3293515) (lf 9076743951245441122378) (lf 918828892453732493)) (node (lf 11879686313) (lf 6862972508620426952734) (lf 11879686313) (lf 11879686313)) (node (lf 121509793849541) (lf 1098969579348983846) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091565) (lf 107761669537806) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832446984199) (lf 3539327) (lf 47832446984199) (lf 47832446984199)) (node (lf 135801968418967) (lf 9372026947921477763116) (lf 135801968418967) (lf 135801968418967)) (node (lf 8043744303020015894674) (lf 16375513121) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523817079) (lf 9002893895968383074326) (lf 8523817079) (lf 8523817079))) (node (node (lf 105014031999119) (lf 8043564121643404345360) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228341815) (lf 9372026965513663807564) (lf 4228341815) (lf 4228341815)) (node (lf 5973385289) (lf 7748542312855034740744) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513899808129212) (lf 9076743930354720194596) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 40133315338247) (lf 3326245) (lf 9076861031641613434930) (lf 40133315338247)) (node (lf 11879686309) (lf 9371720694350722990108) (lf 11879686309) (lf 11879686309)) (node (lf 113263121064130) (lf 1157516373765963798) (lf 113263121064130) (lf 113263121064130)) (node (lf 778329) (lf 137448349712396) (lf 778329) (lf 778329))) (node (node (lf 113811198828687) (lf 3473751) (lf 9224435001823744327762) (lf 113811198828687)) (node (lf 133602810945683) (lf 7822257243650597011486) (lf 133602810945683) (lf 133602810945683)) (node (lf 52232104534031) (lf 1107983375673507890) (lf 52232104534031) (lf 52232104534031)) (node (lf 17047617710) (lf 9076707889463073259534) (lf 17047617710) (lf 17047617710))) (node (node (lf 963870386017198226) (lf 981891932425502760) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8120639513) (lf 7896161325630509187124) (lf 8120639513) (lf 8120639513)) (node (lf 102762974726248130400632900) (lf 76974940848136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144050111280234678) (lf 9002956946363166375958) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1319057) (lf 5829873772398985314328) (lf 1319057) (lf 1319057)) (node (lf 12819226783) (lf 9372063014101892137072) (lf 12819226783) (lf 12819226783)) (node (lf 9150562459341049888920) (lf 6567680478356856487948) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056889) (lf 7453367402570055188518) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110512261177481) (lf 3309875) (lf 9002956971651933814852) (lf 110512261177481)) (node (lf 8707709976289488437388) (lf 7600896313666168111132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119310502125705) (lf 747687708901818404) (lf 119310502125705) (lf 119310502125705)) (node (lf 1810593) (lf 6125057700878335901710) (lf 1810593) (lf 1810593))) (node (node (lf 82209907429036952849055752) (lf 3482023) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094074917) (lf 8855419026968287068190) (lf 4094074917) (lf 4094074917)) (node (lf 8191291231262545068174) (lf 1157562556342026308) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 6125057705276382412822) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080612363) (lf 1117012567442522202) (lf 2080612363) (lf 2080612363)) (node (lf 8254906427) (lf 9298140897932261146678) (lf 8254906427) (lf 8254906427)) (node (lf 65426781003847) (lf 82472499068936) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243499579) (lf 91270471270436) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1026915284316102788) (lf 6641584554839210524696) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 2105535) (lf 945844441561317384) (lf 2105535) (lf 2105535)) (node (lf 138003676356811) (lf 6125057699778824273932) (lf 138003676356811) (lf 138003676356811)) (node (lf 3482023) (lf 8707773021182350671910) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42333143965709) (lf 3178821) (lf 9002956972751445442630) (lf 42333143965709)) (node (lf 12819226791) (lf 8043744272225569259548) (lf 12819226791) (lf 12819226791)) (node (lf 113263389532354) (lf 1157562554194542628) (lf 113263389532354) (lf 113263389532354)) (node (lf 15369543845) (lf 91268994875406) (lf 15369543845) (lf 15369543845))) (node (node (lf 5704687641) (lf 3244411) (lf 5704687641) (lf 5704687641)) (node (lf 30239992635415) (lf 7379535391378320605224) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027432081) (lf 17248632906) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 8707610882799672016918) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 499741) (lf 6862891436130552741904) (lf 499741) (lf 499741)) (node (lf 4094074909) (lf 9371927876426256826426) (lf 4094074909) (lf 4094074909)) (node (lf 118211661586583) (lf 7231925392399170682888) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732084845) (lf 7453376408669798318116) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12215189671) (lf 7896107267041817853976) (lf 12215189671) (lf 12215189671)) (node (lf 1613893) (lf 945844441829752844) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 7231925394598193938444) (lf 6241755165) (lf 6241755165)) (node (lf 3440913) (lf 9076897053841562697766) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1543577607) (lf 3244315) (lf 9076707909254282559538) (lf 1543577607)) (node (lf 828759099802157192) (lf 9371657643955939688476) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1630279) (lf 945833992576573454) (lf 1630279) (lf 1630279)) (node (lf 8523603999) (lf 111060070252556) (lf 8523603999) (lf 8523603999))) (node (node (lf 17043571204107) (lf 3490125) (lf 135253487173706) (lf 17043571204107)) (node (lf 16174686377) (lf 7379508364282998194206) (lf 16174686377) (lf 16174686377)) (node (lf 121509793849485) (lf 1125991177113255974) (lf 121509793849485) (lf 121509793849485)) (node (lf 130307497500845) (lf 9224254820455253835790) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256777044239291965446) (lf 963877532842246168) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 7010591510958326464662) (lf 8043618181331607306286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 16510099574) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 108861718052886) (lf 7986667575) (lf 7986667575))) (node (node (lf 999887088878010510) (lf 9371765723749927010320) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4228309023) (lf 9372026966613175435342) (lf 4228309023) (lf 4228309023)) (node (lf 5973286937) (lf 9224281838754483224584) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186634616894) (lf 135250937036836) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 22541666230281) (lf 3457321) (lf 108864805060676) (lf 22541666230281)) (node (lf 11611185293) (lf 6715425576528734748700) (lf 11611185293) (lf 11611185293)) (node (lf 44535120453701) (lf 909815645481811990) (lf 44535120453701) (lf 44535120453701)) (node (lf 761937) (lf 9224479999337111142412) (lf 761937) (lf 761937))) (node (node (lf 927837191354318991) (lf 3408225) (lf 135255768875116) (lf 927837191354318991)) (node (lf 133603213598867) (lf 9150422816960100646942) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027448523) (lf 909834887673495620) (lf 14027448523) (lf 14027448523)) (node (lf 1657395039200706640) (lf 9002956941965119864846) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 1677910025) (lf 878301994975412276) (lf 1677910025) (lf 1677910025)) (node (lf 16711622839) (lf 9150566944242804670516) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206611) (lf 7231763262812585050120) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259286072) (lf 134150485868566) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1315079681447624741) (lf 6862891440528599253016) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 516153) (lf 88520216551438) (lf 516153) (lf 516153)) (node (lf 8255152219) (lf 78074720927756) (lf 8255152219) (lf 8255152219)) (node (lf 2105593) (lf 9002893904764476096550) (lf 2105593) (lf 2105593)))) (node (node (node (lf 900812294115631236) (lf 3473719) (lf 134153572876356) (lf 900812294115631236)) (node (lf 11879702695) (lf 8855274910680699322396) (lf 11879702695) (lf 11879702695)) (node (lf 7969930299079227113608) (lf 891802890870751265) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105553) (lf 7453223274187839537166) (lf 2105553) (lf 2105553))) (node (node (lf 97316510998665) (lf 3309941) (lf 97316510998665) (lf 97316510998665)) (node (lf 103915996995749) (lf 9372026940224896368670) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436448841) (lf 945864784204152902) (lf 5436448841) (lf 5436448841)) (node (lf 16309182643) (lf 7453223278585886048278) (lf 16309182643) (lf 16309182643))) (node (node (lf 6107144203) (lf 1144052856904466556) (lf 6107144203) (lf 6107144203)) (node (lf 138001394393267) (lf 9372080996614564446262) (lf 138001394393267) (lf 138001394393267)) (node (lf 103367511432038939215151126) (lf 7305649318299359805448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067229371) (lf 9224119724561060380708) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 30239724216359) (lf 7895963151853741735960) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105533) (lf 1098966828892192776) (lf 2105533) (lf 2105533)) (node (lf 1126021967399051474) (lf 90169349013516) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3178761) (lf 115459861659686) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9887797112474236461066) (lf 3342661) (lf 134153707094086) (lf 9887797112474236461066)) (node (lf 3288719377) (lf 9371927859933582409756) (lf 3288719377) (lf 3288719377)) (node (lf 44535388921925) (lf 882796797234806822) (lf 44535388921925) (lf 44535388921925)) (node (lf 581671) (lf 9224119712466432475150) (lf 581671) (lf 581671))) (node (node (lf 151738242203672) (lf 3391869) (lf 151738242203672) (lf 151738242203672)) (node (lf 93694038668630720082395158) (lf 8855419032465845207080) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 50033618231379) (lf 1126010968322555978) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641074869) (lf 7231925400095752077334) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120958896832669) (lf 8043483056850111528976) (lf 120958896832669) (lf 120958896832669)) (node (lf 8389107741) (lf 8043744296414825070664) (lf 8389107741) (lf 8389107741)) (node (lf 135804653068439) (lf 97865662087176) (lf 135804653068439) (lf 135804653068439)) (node (lf 114852675792889672658419804) (lf 9002902910864219226148) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 22542605918217) (lf 8043744270026546003992) (lf 22542605918217) (lf 22542605918217)) (node (lf 178125984563269) (lf 1062938032141598732) (lf 178125984563269) (lf 178125984563269)) (node (lf 16980353243) (lf 97865930522636) (lf 16980353243) (lf 16980353243)) (node (lf 3178773) (lf 7453367409167124955186) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 1597573) (lf 3211543) (lf 7453376416366379712562) (lf 1597573)) (node (lf 97318121824421) (lf 6641539521041959993372) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713432342661) (lf 1125988426924900364) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353229) (lf 7453367388276404027404) (lf 16980353229) (lf 16980353229))) (node (node (lf 112710479126669) (lf 3457353) (lf 9224434995226674561094) (lf 112710479126669)) (node (lf 7583703081) (lf 7822176178857304195102) (lf 7583703081) (lf 7583703081)) (node (lf 59928551661581) (lf 1157536166049300518) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 97866064740366) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47830836387863) (lf 3539325) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 8043618180232095678508) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410953392339) (lf 1098993766457311314) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618513108) (lf 8707664925995200561174) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 4228112407) (lf 7379409277394614468624) (lf 4228112407) (lf 4228112407)) (node (lf 12685058221) (lf 8043735291414593568844) (lf 12685058221) (lf 12685058221)) (node (lf 9076770979996205891734) (lf 9224254817156718952456) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067245805) (lf 8707773020082839044132) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4764852231) (lf 3490079) (lf 9076743938051301589042) (lf 4764852231)) (node (lf 1523886) (lf 8043537106642709839900) (lf 1523886) (lf 1523886)) (node (lf 5839118407) (lf 1062938032275816462) (lf 5839118407) (lf 5839118407)) (node (lf 14967038159) (lf 8707809035685718540300) (lf 14967038159) (lf 14967038159))) (node (node (lf 43432789794823) (lf 3227987) (lf 9076897073632771997770) (lf 43432789794823)) (node (lf 168228903354419) (lf 6863008537417445982238) (lf 168228903354419) (lf 168228903354419)) (node (lf 8707854109071898132676) (lf 909824992068845618) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135039063399170220) (lf 9002902898769591320590) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 118209782161559) (lf 954870333855924252) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 8855256909476329340980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135158341) (lf 1157560360003092588) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775308983) (lf 7748542320551616135190) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270367) (lf 8043681215233716191248) (lf 270367) (lf 270367)) (node (lf 12819325111) (lf 9372081013107238862932) (lf 12819325111) (lf 12819325111)) (node (lf 14564384921) (lf 134149546344456) (lf 14564384921) (lf 14564384921)) (node (lf 17114816703) (lf 7748434242956652068902) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 9740205143287027277830) (lf 3522861) (lf 7748542345840383574084) (lf 9740205143287027277830)) (node (lf 97318390243469) (lf 9371756723147742019612) (lf 97318390243469) (lf 97318390243469)) (node (lf 12101424440460528091144) (lf 1062938032812687382) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1827033) (lf 7305586271203111387150) (lf 1827033) (lf 1827033))) (node (node (lf 26939175854089) (lf 3539297) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 8043681222930297585694) (lf 1482805) (lf 1482805)) (node (lf 113813078204559) (lf 1062957275004371012) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177905) (lf 135249460641806) (lf 16175177905) (lf 16175177905))) (node (node (lf 101715094462601) (lf 1144021519950659638) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622825) (lf 9371846809433940754486) (lf 16711622825) (lf 16711622825)) (node (lf 1098999269854716114) (lf 9076437670186895654920) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445854497302812229816) (lf 9076897045045469675542) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 95119098552453) (lf 8043483061248158040088) (lf 95119098552453) (lf 95119098552453)) (node (lf 466993) (lf 725162012505718792) (lf 466993) (lf 466993)) (node (lf 6107586635) (lf 7231799293808627335180) (lf 6107586635) (lf 6107586635)) (node (lf 3260675) (lf 108862791794726) (lf 3260675) (lf 3260675)))) (node (node (node (lf 5033271307) (lf 3375425) (lf 111063962566726) (lf 5033271307)) (node (lf 12819226791) (lf 7896107269240841109532) (lf 12819226791) (lf 12819226791)) (node (lf 50032947060747) (lf 11007172644) (lf 50032947060747) (lf 50032947060747)) (node (lf 1990851) (lf 9076536752677232869390) (lf 1990851) (lf 1990851))) (node (node (lf 7674638256168252833928) (lf 3424633) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 846777897163571364) (lf 7822230227550390878248) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 7583965201) (lf 17248600134) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 9076536757075279380502) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6107389963) (lf 7379382255796850196496) (lf 6107389963) (lf 6107389963)) (node (lf 16845856947) (lf 9298077849736501100602) (lf 16845856947) (lf 16845856947)) (node (lf 119311441748119) (lf 7231871349203642138632) (lf 119311441748119) (lf 119311441748119)) (node (lf 138005018534075) (lf 8707664933691781955620) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 3691372583) (lf 7896017195049270280216) (lf 3691372583) (lf 3691372583)) (node (lf 2105521) (lf 1157515273583230988) (lf 2105521) (lf 2105521)) (node (lf 6241869901) (lf 7453232280287582666764) (lf 6241869901) (lf 6241869901)) (node (lf 3260685) (lf 129753513033766) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 11074084997) (lf 3375385) (lf 9002902918560800620594) (lf 11074084997)) (node (lf 97318121808009) (lf 7600770212876601507868) (lf 97318121808009) (lf 97318121808009)) (node (lf 125907840311429) (lf 747686058359308302) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376087631) (lf 7748524300655548481548) (lf 6376087631) (lf 6376087631))) (node (node (lf 774704907479523460) (lf 3195211) (lf 115462277578826) (lf 774704907479523460)) (node (lf 11879702697) (lf 6862963501421172195358) (lf 11879702697) (lf 11879702697)) (node (lf 114912724082885) (lf 17248337958) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823949) (lf 7305793436785970806798) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 30238650327047) (lf 3441023) (lf 30238650327047) (lf 30238650327047)) (node (lf 105015642841239) (lf 9371864818334892130348) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410953375891) (lf 1126015366369067090) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298262528114529304756) (lf 7453367393773962166294) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6375858207) (lf 6715371526736136437776) (lf 6375858207) (lf 6375858207)) (node (lf 16980091053) (lf 8855419052257054507084) (lf 16980091053) (lf 16980091053)) (node (lf 5973401673) (lf 9002902895471056437256) (lf 5973401673) (lf 5973401673)) (node (lf 139104664527037) (lf 115459727441956) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1122313) (lf 3227941) (lf 135251876560946) (lf 1122313)) (node (lf 11068316686594672459788) (lf 7527046286976412385308) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12027664488512367419398) (lf 1125988427059118094) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 14966972575) (lf 129751768203276) (lf 14966972575) (lf 14966972575))) (node (node (lf 81605370723237347941498886) (lf 3539285) (lf 135254024044626) (lf 81605370723237347941498886)) (node (lf 100617462112403) (lf 7379535385880762466334) (lf 100617462112403) (lf 100617462112403)) (node (lf 1695823) (lf 1062947379399721010) (lf 1695823) (lf 1695823)) (node (lf 16174932143) (lf 111060204470286) (lf 16174932143) (lf 16174932143))) (node (node (lf 118209782210711) (lf 963877533244899358) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639541) (lf 8043618184630142189620) (lf 8120639541) (lf 8120639541)) (node (lf 7852466261) (lf 1157562559697469558) (lf 7852466261) (lf 7852466261)) (node (lf 1144050661371822262) (lf 9076707893861119770646) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1319071) (lf 8043744265628499492880) (lf 1319071) (lf 1319071)) (node (lf 12819292335) (lf 9372026973210245202010) (lf 12819292335) (lf 12819292335)) (node (lf 16711885001) (lf 5534662810227242549260) (lf 16711885001) (lf 16711885001)) (node (lf 2105473) (lf 9076599816266155704358) (lf 2105473) (lf 2105473)))) (node (node (node (lf 92919001325701) (lf 3195187) (lf 9224281871739832057924) (lf 92919001325701)) (node (lf 130304812884133) (lf 9371765730346996776988) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125765) (lf 1107967980363235350) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810649) (lf 8707538820807587446798) (lf 1810649) (lf 1810649))) (node (node (lf 82209907356971112272592904) (lf 3408241) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3557187621) (lf 8043708244528061857822) (lf 3557187621) (lf 3557187621)) (node (lf 14966972615) (lf 1107993271278157892) (lf 14966972615) (lf 14966972615)) (node (lf 16443662547) (lf 9076897040647423164430) (lf 16443662547) (lf 16443662547))) (node (node (lf 972865490711134344) (lf 963886881576763476) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094124083) (lf 9371900852629469298742) (lf 4094124083) (lf 4094124083)) (node (lf 1761367) (lf 7305586267904576503816) (lf 1761367) (lf 1761367)) (node (lf 69827377979483) (lf 7305658340891777351716) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 125906229502117) (lf 7379409281792660979736) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564857) (lf 882794046778015752) (lf 1564857) (lf 1564857)) (node (lf 138003542139091) (lf 82472767504396) (lf 138003542139091) (lf 138003542139091)) (node (lf 3350935) (lf 9224263840848648126502) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155085) (lf 3506497) (lf 9224281872839343685702) (lf 1155085)) (node (lf 1564847) (lf 9371864809538799108124) (lf 1564847) (lf 1564847)) (node (lf 1486237360290619402) (lf 1098968479837356068) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15906676901) (lf 7305658328797149446158) (lf 15906676901) (lf 15906676901))) (node (node (lf 115460667523219) (lf 3539321) (lf 115460667523219) (lf 115460667523219)) (node (lf 1098981675319574692) (lf 7896026211044618059816) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14027448465) (lf 945866983227408458) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576181) (lf 7453232285785140805654) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1270064576834289674) (lf 5829873768000938803216) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 4094124061) (lf 8855419042361449857082) (lf 4094124061) (lf 4094124061)) (node (lf 122609976631495) (lf 8707610875103090622472) (lf 122609976631495) (lf 122609976631495)) (node (lf 1135045111048782010) (lf 7748515306650433257508) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 100617059377319) (lf 7379535382582227583000) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630403) (lf 1157532865769537548) (lf 1630403) (lf 1630403)) (node (lf 8389369941) (lf 9002758782482003574796) (lf 8389369941) (lf 8389369941)) (node (lf 3244303) (lf 9003074048749571244070) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 13221798021) (lf 3490073) (lf 111062620389426) (lf 13221798021)) (node (lf 792726454291169416) (lf 8855148809891132719132) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8412634141899923931268) (lf 1157532865903755278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523604055) (lf 9076689873965052117004) (lf 8523604055) (lf 8523604055))) (node (node (lf 918828892453707908) (lf 3342667) (lf 9224317903835385970762) (lf 918828892453707908)) (node (lf 11879686289) (lf 8043564129339985739806) (lf 11879686289) (lf 11879686289)) (node (lf 130305886871749) (lf 1157559255793827878) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 8707745986390446866446) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10256632915856673923078) (lf 878288798419763216) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015642742935) (lf 9372080991117006307372) (lf 105015642742935) (lf 105015642742935)) (node (lf 8929188018558074372242) (lf 16375881844) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69827109511223) (lf 9076680872263355498518) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 122606218043535) (lf 7822230214356251344912) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341807) (lf 9298276018015710412876) (lf 4228341807) (lf 4228341807)) (node (lf 8120901717) (lf 111059801817096) (lf 8120901717) (lf 8120901717)) (node (lf 9445872510601273245884) (lf 9224317882944665042980) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 22541666164743) (lf 3211559) (lf 9224434984231558283314) (lf 22541666164743)) (node (lf 11879686285) (lf 6862972507520915324956) (lf 11879686285) (lf 11879686285)) (node (lf 117661167575234) (lf 801729254424723478) (lf 117661167575234) (lf 117661167575234)) (node (lf 778321) (lf 9076861010750892507148) (lf 778321) (lf 778321))) (node (node (lf 95668115996815) (lf 3539287) (lf 9076897078030818508882) (lf 95668115996815)) (node (lf 102816619585683) (lf 7896044219945569435678) (lf 102816619585683) (lf 102816619585683)) (node (lf 100948774286038799349235726) (lf 1157560356110778418) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16107815086) (lf 9224281842053018107918) (lf 16107815086) (lf 16107815086))) (node (node (lf 963870386419859607) (lf 954870334929666092) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416639157) (lf 8043735278220454035508) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530437) (lf 8707493781512778776584) (lf 119311307530437) (lf 119311307530437)) (node (lf 2039929) (lf 9076743922658138800150) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 6198808653873847435288) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 9372081028500401651824) (lf 17114325167) (lf 17114325167)) (node (lf 1794139) (lf 7305550241306580729868) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 7748515307749944885286) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110512261243017) (lf 3326259) (lf 9076743947946906239044) (lf 110512261243017)) (node (lf 1433647) (lf 7822257242551085383708) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 801730904430362660) (lf 114912455598217) (lf 114912455598217)) (node (lf 1777873) (lf 6567779558648170446862) (lf 1777873) (lf 1777873))) (node (node (lf 79724190736521) (lf 3506545) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852171301) (lf 9150566932148176764958) (lf 7852171301) (lf 7852171301)) (node (lf 5436465229) (lf 909835981346619425) (lf 5436465229) (lf 5436465229)) (node (lf 16577880243) (lf 6567779563046216957974) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959676957) (lf 1135026965952036954) (lf 3959676957) (lf 3959676957)) (node (lf 8254873651) (lf 9371927874227233570870) (lf 8254873651) (lf 8254873651)) (node (lf 47834326425623) (lf 8707538817509052563464) (lf 47834326425623) (lf 47834326425623)) (node (lf 1702428837122097210) (lf 8707610890496253411364) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1026919682362613892) (lf 6715371531134182948888) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1548473) (lf 10805641224) (lf 1548473) (lf 1548473)) (node (lf 138003407855819) (lf 6567779557548658819084) (lf 138003407855819) (lf 138003407855819)) (node (lf 3514795) (lf 9002920926362240368678) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217707533) (lf 3227973) (lf 9076743949046417866822) (lf 42334217707533)) (node (lf 11745419407) (lf 8855419025868775440412) (lf 11745419407) (lf 11745419407)) (node (lf 119860459299010) (lf 801732003941990438) (lf 119860459299010) (lf 119860459299010)) (node (lf 1099008066820014244) (lf 8707610878401625505806) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 5704687645) (lf 3309947) (lf 5704687645) (lf 5704687645)) (node (lf 65424633258023) (lf 8043618178033072422952) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948553) (lf 1098989370558283850) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028021) (lf 9002758787979561713686) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 761885) (lf 7379400270195359711248) (lf 761885) (lf 761885)) (node (lf 8389107765) (lf 9372026955618059157562) (lf 8389107765) (lf 8389107765)) (node (lf 135804116164759) (lf 7305712368694143107080) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732084829) (lf 7748524313849688014884) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12215238823) (lf 8043681219631762702360) (lf 12215238823) (lf 12215238823)) (node (lf 46734412161093) (lf 1157540562351046668) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369885) (lf 7305712370893166362636) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 9224471006431507546150) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 2617319431) (lf 3277083) (lf 9224281861844227407922) (lf 2617319431)) (node (lf 12550791341) (lf 6641584557038233780252) (lf 12550791341) (lf 12550791341)) (node (lf 5302198343) (lf 945844441963970574) (lf 5302198343) (lf 5302198343)) (node (lf 14967070935) (lf 9002920912068589207564) (lf 14967070935) (lf 14967070935))) (node (node (lf 17043571204103) (lf 3359055) (lf 137452510462026) (lf 17043571204103)) (node (lf 16174686353) (lf 7822230222052832739358) (lf 16174686353) (lf 16174686353)) (node (lf 130305886871693) (lf 882803394304573490) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 7453376396575170412558) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87421443301523) (lf 981891931351760920) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925158) (lf 8043708253324154880046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972369477) (lf 17248993398) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204444672243) (lf 8707754997987748134934) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 999903581619609750) (lf 8043618164838932889616) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8523341879) (lf 9371909876321398472788) (lf 8523341879) (lf 8523341879)) (node (lf 8120901657) (lf 115457848393736) (lf 8120901657) (lf 8120901657)) (node (lf 14093889002893577273406) (lf 137449960325156) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 40133852274697) (lf 3522857) (lf 8707755023276515573828) (lf 40133852274697)) (node (lf 15906218149) (lf 6862999529118679597084) (lf 15906218149) (lf 15906218149)) (node (lf 48933166964805) (lf 945844442500841494) (lf 48933166964805) (lf 48933166964805)) (node (lf 1056857) (lf 6051207674188580175886) (lf 1056857) (lf 1056857))) (node (node (lf 113261375897743) (lf 3440993) (lf 135256305746036) (lf 113261375897743)) (node (lf 1089973376620331187) (lf 9297996769550045495326) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 114912858300559) (lf 945863684692525124) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132188794928) (lf 9076743918260092289038) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 5972893719) (lf 954870335466537012) (lf 5972893719) (lf 5972893719)) (node (lf 12416622761) (lf 9372026952319524274228) (lf 12416622761) (lf 12416622761)) (node (lf 134704470319301) (lf 7305550239107557474312) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872528070710125068344) (lf 135249997512726) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 160531650773029) (lf 7379400274593406222360) (lf 160531650773029) (lf 160531650773029)) (node (lf 516145) (lf 111061479989322) (lf 516145) (lf 516145)) (node (lf 6376087635) (lf 8707502790911056789516) (lf 6376087635) (lf 6376087635)) (node (lf 2105585) (lf 9076680881059448520742) (lf 2105585) (lf 2105585)))) (node (node (node (lf 900812294652502148) (lf 3506487) (lf 135253084520516) (lf 900812294652502148)) (node (lf 11879702671) (lf 9150422815860589019164) (lf 11879702671) (lf 11879702671)) (node (lf 972891882211819656) (lf 891802896977936420) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1712289) (lf 7748371179367729233934) (lf 1712289) (lf 1712289))) (node (node (lf 114908697043081) (lf 3342709) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702859460787) (lf 9372080983420424912926) (lf 134702859460787) (lf 134702859460787)) (node (lf 7583965261) (lf 1157540566243360838) (lf 7583965261) (lf 7583965261)) (node (lf 9224480056519836713138) (lf 7748371183765775745046) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6107389981) (lf 5756068777307456864272) (lf 6107389981) (lf 6107389981)) (node (lf 16845873339) (lf 8043681238323460374586) (lf 16845873339) (lf 16845873339)) (node (lf 103367511405016791359471638) (lf 7453223270889304653832) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139105067032763) (lf 7305712384087305895972) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 3154452519) (lf 8043537104443686584344) (lf 3154452519) (lf 3154452519)) (node (lf 1515697) (lf 1107974028146950152) (lf 1515697) (lf 1515697)) (node (lf 1126021967399051466) (lf 9002749775282748817420) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3211529) (lf 8707809049979369701414) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9887797121270329483274) (lf 3162439) (lf 135253218738246) (lf 9887797121270329483274)) (node (lf 3288703017) (lf 9372026939125384740892) (lf 3288703017) (lf 3288703017)) (node (lf 51132458688581) (lf 882796795087323174) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 7231925395697705566222) (lf 1941613) (lf 1941613))) (node (node (lf 151738242203676) (lf 3416479) (lf 151738242203676) (lf 151738242203676)) (node (lf 93696104730989123407757334) (lf 9298140890235679752232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1522266157846528083) (lf 14094180434) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664461525) (lf 7305712376390724501526) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 990895282853224588) (lf 9371648630159615164432) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685107381) (lf 9298140907827865796680) (lf 12685107381) (lf 12685107381)) (node (lf 135804116066455) (lf 7305793433487435923464) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658419772) (lf 9076689887159191650340) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 89462576903014139050622984) (lf 9372026936926361485336) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 178126521434181) (lf 1157554856002420748) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832853149) (lf 9002812825677532119052) (lf 14832853149) (lf 14832853149)) (node (lf 3227925) (lf 7748515314347014651954) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p40932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bcc02b89eca3cf0a1c1448af300aa26728f2c65907d20f8c0a951e3906a1ee43df8b590f762d7420191e196921a0468951df906a1ee43de8b5b0f7e2d643dd8b5d0f5e197432c865307d20f742a6817d0dc2293c39f91d702e6239c34186810fa62c145a487f5095a02244ce828923b3139c06a48358f721ef45ad87bb16ba196432988350cda19ac68d86e30a9a2d3a41ac7b90f7a2d6c3df87bb0cb2194c350883523b2165c2cd8b4f168e100c2a24cf18b92172c67851dd8512139c36151db86ee1e128ecc8350f7e1eec35086a30f72194c1f483dd23b2476c527808d0301476e33f87b90f7a2d6c3df8b590f762d743d7865907d20f8c2fb837d0f0a475c47e83c706660cd43e88af313da233c0a986c300ae138c5a351d98f721ef45ad87bb16ba196432986e10dc6151c5a751d786fa17dc39f8785238f2394601c8ff11f920d63df87bb0d421a8c33f87b90f7a2d6c5ac8b5d0f5e194c1f483dd18062bcc1998287106a475c39f88e511ce1f443e988fd11a21b0c31e84e70f0a26741be8089238d475e3df87bb0d421ee43de8b5b0cba19641f483e30b22165c2cd859f16a62d3c5a389ed080605442ba845a906b1eec3dc87bd16b62d744a383e307ba1b843728b2b106a0baa8ead1d1133a00f48e9c15313d9474632e83e907ce022407351cf880221f488681c2a39b31a466287cf0375472e419887b917221ea41ac6dd0cd11f3e41a87cf0801300e3df87bb0d461ee43de8b5b16ba251c1f191c90cd21b748b28b2b0dca1efc3dd86a3048a300a8e4c6cf0cd120663ec881896af33d469187b90ca6192c2ec8d010b8a2d5a8e3c17f149d300e60187b90ca60f741f491c582fe05cc52751c387ba0f545938368a38301ac23550e58ce61b4487251bf8a0a22a600188a9119a1f1a8dec7bf0f721aca8ddc65d0cb200540068460a37304f4001804b0f821f7647887dca36f15d445551b585ae070a8d9c7bf0f761a828d8c7b90c5a19828d7c3ab034146b614a81c5042528ce8d6837106da28ca8d6ca2b06f629828cdc4f1233546ae1ea864b034146a630291a2a33306c42ff9198a34f0a3c0f7821aa34b0e0c8d1c1b102f946860d88383074e0faa8c5d18b0bb5467e33a81d6a33b1b34334519b880611728ccc6210cc1465e2d48546a30f0fb427586212322461c33084710b52106a8b5c7bf22d52fbe5f68bef07d54656325864d07d5464e201860109511b263df86c8a32317e42fd841aa31f1ef42d7874aa31b21a41e5518789d6461c330518b8a2a145c36c85dea3130fb420c517ba2f60f2a0cec1af0339461e22784d4a30b1b5c16151838fb2231a8c0c1ef063945fe3e988e6918723fc42047d78fae230c321517d86f617cc3438233091a211444ec8c5113945ee433890992162422403c8f3100d45e60fb8212a2ef0e9c1d481f6a2eb140c8b9c16f22e3229c40ec8e1103945be27d80eea2db0d8c36d830d057d45ae27b86c897cf0d8c18686db05892f965f38be507d531d61d3822698e731cc63a83eaa2d3071410e51678da619a28b2c1c522c70e1c1745161870e0a541f5515f8cde19d4253414d836605320cdc1af033545762018460a2b718942ed51598c0e1e5a8abc1af036627228aac3ef0015454e1359134a21f14148878806a2a311ec235514f8cda19a28a6c1af0756066a8a5c46d229322444535147869a451612b8226a2870fc4005514191c21fba89fc6d7226544f61f884788aa3154c2a88642a27719d41f691398db619a289bc7a30d71218e4858862a26b0d9c11351338cea19a2898c7bf09e60a64364512f8f461cd2219c3ef086544b63d186b28f431ec43d0512b8f6e1b04894c3cb11a623544365127914e23d647088f4a24b08f40474e3b8da21b5c71d51238ce619a2890c6d70cd122c648588b0913f242c44f48ab87de10e23e5c50311561bac3e588dc90132334404511f8cba194c0058011001a12b288ec3e707ba005c00a8254a23719741f483e70112038a593c7bb0f722c9c88cc6db06ce1daa88bd0e908dd1f163e2800299bf439c40e4ca5830605ba3e7c7cf10f91f2600187cb0f912c9e0ed87bf0f7a1eec3dc86530c96445c36987690ed62c9c359872d0e5e16dc1a685db0a9e0bcc2628ca521f219f466f4ca58cfa329288bc67b1a3d206e0c2816f0162206c3f6c8f30fd9445632e864b0bae03ac26a85750271444e3668706a2230044005510f91e62292448c8e1112121d643a88f1109944363e78834a2170fc400a84990835442686f88a2a20f019486750fb8f7e1eec87d50d38006434c0e147fd91e21ff2882c06502e605b2881c6e50dc6440615490f70a0543fe45c88aaa1fb233445450fb847e1a8a87cc505055643de45588b910a92ca600a800a964f1ef43dc83e307aa1cb4397857706392c8e3df87bb16462c9c3408b28a1eb05cc07f50f385ea3142878c2f7055543be426882b91e220aa876c2d105511f8e47887e290a7233442950eb88da43a6001889121cf23843e250e58f7a1eec1708708a1c343841fe489591722252871c48108d9438644690df91e221d286ec7bd0f7215cc39650db81ae02ea86cc0e90015435e0e090d58006434e41588f10f814346036822d090a433e0b98080910323cc44050cd8aea146a865c6850d0e2eb241bc8f3106d43263df87b904d61ad2863c1ef0429) (ReplayFast.packedGroup 6 0x197432c8461170a00fc5ec4b7b8e322ea25adc7bd0f761ee45dc871917551a163428b1695f71efc3dc8afa96b31efc3dc89ff16022e0c599c04317b12c3e65b90f319352bee340868716292bce1f183dd05cd29be20089fba39607024d5c26903e51fee3ec87fa929729bc57987b907ce0f74587825516b22bec4a591bb001a020c5bd8bd9008226aa4a5c7b913f6252c0054acd83fa323a4fdc9fb0f7232b45378c6907c60f741738b3293f700143dc8a6f15e62c3c1ee83e704aa252c329864b07d20f540748b5702fa31140cf89fb012204f45668b8d17b12d665378af3161e0f741f382550f72252c32583e907c60f5410e800d00162d645ad8cad01d22d5c622819f00b62b345c6c0d7030a30925adca6f07c60f7415082e714de1ee46348b33859e2cca5accaf307ba0f9c5378255001a194c1f4805502fa0242587caf30f721eec5cd87bf161e2e52537caf30f721eec5cd87bf172a29bc587d1e3161d29be11e8a6e96a71ef43dd86590ca61c2438586cf0a892d3e076800a94df2bcc3de87b917321eec5cd87bf172a344c3418b0f14de19cc0e78d1b0dca2cca537caf30f721eec5cd8d13129629bc68d87751a4619a43698b479a3e19ec8648c8e94df1ee44a586690f721efc5ca87bb17362bcc6898683161e252c3de86590ca60fa41f183dd0d9e2d1c599870b169e44740c081d7082e29bc07889fb00ae054a5a7c6590ca615125a4c5910e7d2d1e3678d010f72252c37891d5171a14a46624af38f7e1eec5798b47058e1eec3df86a704521ee43de8b991736346c3718b49236619b463491cf19892d263dd8b470f7e1a9c0e791b2968f1eec3dc87bd17322e6c5998aad0dca346a595c3fd160b472c0df4af38cd61a82556c66b2365234e3ea88d2949f0f9c1ee800b039a003412a4a47843a07d24f6c7bd0f721cba475c73f0896221e475871191aa221a385c7110cc61c2a4cec0f501e6291a4a3c6d70e5d20fe009800a906b00340054597801e002a0c8c7bf0f7a1eec3dc87af0cb2194c5ae8b5916b62d4c5a384e30b36165c5a78191160a0a0c34186c311a21f4c4428835107e112a41ac83500de1ee44a389ed16a62d1c32e83e907ce00bc01f80e7133920d63dc87bf16b22d4c5a384e30f7a2d6c3dd8b5d03222c1434187af05061b0c46787d110822d3c41a8d250dca2cac1bd83e307ba08cc445c1b705e106463dc87bf16b220d43dd8b5d0322478241fc3f50a9906463dc87bd16b6251c4f6833503562d4c5a3859b0f7e2d6427190d9107e02340448a4f133a0a248ec87f50fee1f4c3ea881310da23040c88144907f43643dc87bd16b61eec5ae8aad0dca2cac4a389ed066a1efc5ac8b53168e166c27188350cba194c1f383dd095a09541fa81b7038a112c579888b050e08143ec883e955b1ee43de8b5b128e27b419a8b4f0f7e2d645a98b470b36138c41a87bb16ba1ebc32e86531a4a1cfc34088eb16921f5444390d908962ab41fa84aca1b31ee44a389ed16a62d1c017803f23a226724a3c7b9169e20d486c8597128e196432983e907c615342a38151223a4716075800aa1b31ee43df8b59106a1eec8f38b5c955b01bc3dc87bf16b21ef45ad8b53168e166c27187af066a1cfc47387d3155a06ac3fa8a4f010a267414480d4955b01bc3dc87bf16b21ef45ad8b53168e166c3dd8b5d0f5e475c5568681133a02245a44b578cb20fa41f190d902a12d3e37085970a3a1ee43df8b590f7a2d6c5a98b470b3620d43dd8b5d0cba194c68986830d022c145a48b4f095a01bc044808d133a293c5568333065e2bcc59581c523992d3e3dc87bf16b21eec5ae88350f7a2d6c5a98b471a261a045a48683160a1b842cb859b128e19641f483e307ba14fc3388b4f00de1264044808d16ae267452786cd155a1c24199833515e627b40e2815302a20b9c074911e969f1ee432983e907ba47145fd45978f721efc5ac87bd16b62d4c41a87bb16ba251c5a786e30b2e332488e91e7960a478e3418d12999310643388d1a8b2f1ee45a786530cba20d43dc87bb16ba1efc5ac8b53168e33245a484ad00de1ef45ad89470cb20fa41f183dd1a261a0c5828089011602344ce8a4f0b2e0ccc19a832f15e627b459581c50016054407482e699931a041fb8cc8a3ab1ef43dd83e307ba19c4388870708361b4400b82e696a720d43dc87bf16b21eec5ae91e10f721efc5ac91e315e62d4c01787bb16ba19641f483e323d61a0c8ea8b04a3cb022c0054aad8f761ee45ae85f70f7e2d642738289035a1ef45ad87af07d22ab22cbc7bb0f722d742fb87bf16b2139c14481ad0f7a2d6c3d783e90dc6165c556c73f11ce1f4c3fa88bf01a2190c0c6809b23562ab28f1cb53005e0f9c1f191df8436474e13581f6832304043dd87b916ba1ebc32583e907aa17dc1be8643079606440cf8aac96a720d43dc87bd16b61efc5ac87bb16ba251c32e86590ca647ac3418681160a2d248e991e723c612b4044899d035a477c2a285910b3e2d4c4f68509223e47928e9c7b90f7a2d6c32c83e907c60cd48f491d2a3cf2f643dc87bd16b62d3c2cb87bb16ba1b8c3d7873f11d61f5441e88e70fa61fd43df8b5923d61a045a48683160a20d432e865307ce0f748f391d9095a095420281b71a36081438881c515e547660378089133a06b48ec51eb906a344a8f4c333066a)) (q (ReplayFast.packedGroup 6 0x17a141c10d18a108be368866884570fbc1ee83d5045e1f441b490e50da2194c1ee83e902fe1b8408f87bf0f761ee43d789ed08f21a9c4a584df0d0a238c5ff8c6d150228d411585f305061c643c247d187de1b3423c86cd0e9a1b841f789ed023e252c26f865307ba0fa40bf87bf0f761ee43d786a70d0a238c5408a350be61df4141871991fa1f4446786c288f3197432989ed21b212b4203c6710cd108be32983dd07d205fc3dc8719045e27fc33182271362101c21cc84114fa298c0b28a1c880f0fbc32e86530c960fa41ea819f235602d423c8439086a12a40958407001521064208ac102b22dd24d8c65307ba0fa40bf811f0f7e1eec3dc894b0d42291c47186811361291e08f87bb0f722a0453e8a630ea61a0469549ff87de08944f6c99d0cd126c65d9815f16f126761f383dd0ce619ac12a47198f761ee4366876a845f1974329864b0bba1b3c112822f133a19c438c499d8ca6192c2ee86cf12b70fbc334422f87de448c117447987de131c23c494787de03ac36790cc90531eec3dc876c8fb31f6441448e382e62ffa434d1290d852186228805c9083057c0ab8ada845f0f9c1ee8aad04a9047e3df87b90ca60fa41ee811f045e05fc53f47d388a2016a399c6a70d0a2ffa38cc66b095910662838544865719d420c42af86d20892117c11f03ff05cc5fd411f8f721efc0ff8b3f023e479c4ff41ff8f721efc399895b023e27fc0ff832b045e1c64872800b01d203b415791e31082064238cc1ff0e661ee43df871915ba047c4ff895b0fa6002c07482af23b6312a3e9c1ff0f721efc3dd8bb712b61ef45da86590ca61b8c5d2854d0a8e03b4594422f8f7a1ee4189894683ff0f8c1ee82eb06561efc3dc822f0cba21a432c88e308be07cc0fa899d16021c6456e87bd176a047c4ff83350b3e06ac3dd8bb70f5e0f8c1ea86e10ce22bcc0db81ff06421c4c365872d0e761c1c21888e708062e743e9894b0c36135c45f886083ff0cac0ed87b90f7a1efc5da811f13fe0cd42cf81ab12b604044f689b1007a0a140a281ff102a20f646a883c93db2164594812d1155238e4ce822f0e66047c1f183dd00b2238c06b82e70ce208bc39987b90f7e256c0ea911b23aa1bc43dc87bf12b619a24cec22f10d21ee43df8733023e27fc4ad865d0cb20f8c1ee846100b2238c173867303aa021453f80f3174a1bc433448e387c60f7417548698e66047c02f8b58845f1ccc3dc87bf0656197432983e907ce0f8c1ee82e7036e08240e28b15045e07dc0be808f04d20392420c7b90f7a1efc5da86590c9631442c28b7a84f71ef43dd853f0d9e1c1a117c7bb0f721efc5db837b0e322b7419587bd176a047c4ff8335035601bc3d781ef16420e8413d83cb10d21f44420822e90d70f2c0a2886b102723a440948598cba0fa41f380b301c91cce1f383e300261cca38cc7b90f7e256c38c88e300160054009811f13fe196432983e307ba21648e848e38c960fa41ea80e9033d216638c90e507ce0f8c399c00d043a003408f91d68e33047c3df87b912b60f9c1f183d50e321ccc19081290016004c00691bb043a2d62399c7190656192c1f483d50636067a38cc19106561ee43df895b0e32002c009800d0e651f6e43583ca8e670f9c1f18a468e331ee43de87bf176a192c1f483d50e661c645d4812b033d1cce32583e907aa067c080832b03b61ee43de87bf176a047c4ff83350b3e1eec5db87af0ca60fa41ee83d5133a05f43708a7f0e7617dc1be88e311ca1f6c3e8885911fa0bfc3c083950e9a0da45bb432b8f7e1ee44ad87bd176a4764195800b01d227b456e8129025606445d487330e32326c65b8b27238634bc1ab8b7693db1ee43df832b23b2256c005811f13fe267437087bd176a0cd42cf87af13da1f44472873e93db1eec3dc87bf176e0f7419591d912b6002c32983e902fa29fc1be85f7023e27fc4ce86e101d61ebc32588fd0f0205643a685dd175d26763dc87bf0cb2194c1f483e307ba03a407582eb0a8e05f44ce8ba4865747643dc87bf023e27fc4ad864b07d20f8c1ee83d5188a002c8f491eb06564784175432b8f7e1ef43dd87b90cb2192c1f183d50ce64394195831d0e0e06440868ba90a1227b42c251eb8f7e1ee459f87b90f7e479e32983e907ba479a8f4c7b90f7e047c4ff8c4512b64764005865307d20f748f18b3f23cf03c40be8a7e86571efc3dc86590c960f8c1ea86cb0d9e0c942c2832aa3c71efc3dc864b07d20f8c1ee83d505ce47861578191033e041456e51db820a06428ecc11f07ce0f8c009800d0426475e8dd8b58a3a315341788ba501ea2cfa8e5c7bf0f721ad2430c5f30c85164640988e90fe90cae5d4810d0321047e8e591d102021efc3dc87bb176e1ef45da87af023e4734091812101d203ac56e8a7f1752064439985910e320cac1ce8d0d196e05640ab910316ee1cec8e188ef05fe1f6443051d1a39e1efc3dc895b0015242e4858858a39f19641f483e3001a054a8e6c65307d20f740be51cb87d20f8c32c8150a1e71b948ed50d98f7e1eec692c66b0d4533ee1f383e322d1209641288ba8fef190c40988e9117d1f563ea87f6904b242c4124cd18a0243dc1534b998f7a1ee42bf872c95f70f9c1ee809104a91a163df87bb0f722bec3428bb6972b19cc0eb4b3396662c0a5c6ccd1090233ea5c1c7bb0f72) (q (ReplayFast.packedGroup 6 0x5fe0d8817e88eb0fc423a41a3835e068a0cfc1af033d10561f6841488370fb420d451787e6145a28ac3f30a29144e1f9851288270fb4209443787de10da21ac3ef086914661f985188a370fcc28d41538366054a0a7c1b3029d05460d9815088e70fc4239447787e211da3cbc7bb0f2d1d2e3de874a8e931ef43a447478f7a1d1a0d0c1af03411eb63dc87ac8f2b1eec3ca47938f761e4a3c8c7bb0f21049e0d98126907723a441d48718796190c8c1887090cf219c1e54b01879621cc4384afb89a222aa579c0d701252b7e06b80b695bb126412a43e987d219641f18153026d2a06008845e94ff091411247c78f8e000a53ec26903ed298e06180ae949f0d3487c4a4785a206f251ad0c9191e19f467346ff80d21bfa50ec7bb0f724462473c6530c96177a0c8c8e711ca1eec0c888e70ea22d52500c7bf0f76047c5d6875116dd27fe6898481198927b610f86a2936714144d8c06d1151267603685cb08dd25764ae8c35161e0be463c49958eb2449c282495d961e0bdc17d8c3891d7324c69382f71961239e3dd819116861d3c5a248e58eaa1d4c02748e38f76252c5b3874f16c92346442898b01522652442c0a3014a2a5a3f7cb91171e1a0c58546ff830a008c058800321ce1fba376c6ed0dfe19a2412c29701c5205e31485808ff30e443ca47d189e217ec33046c18f6e1b023d7c4f901c51ce638186030f251cce3dd83430dee1d1a373c37d0f05049e093833b03011b0e336841689c719b420d44df8b46189c2758660865f190c41281928397000c66f81688303169c0a8404f87ba0f8c329865907d21ee43dd895d009e072c26f84e3140215341978ba703022a0407b8b4105e20bac0078b5689c7072c02787bb0f720fa432c865307ba1534197818109c5137e3dc87bb07d219641f184df02a6280226fc7b90f7619741f383e9065e039c4d981cb17050cbe3dd87b9065e473426f8a80865f072c0068013065d137e0e5804f0f761ee44ae86590ca60f8c1ee854d174e03dc0798b4114022d5c17541cb8f721eec26f8ba70f7a2ee40278d1b0dce2d044ae83e307ba14ac0e582eb1a02005c5a744df8f761ee44ae84df03961a1600b800a89bf013c68d87bb0f72196432983e307ba151c07684de8aa309a411344e3974e03cc54044df85d632b41698b4088972c141ff432f809e1eec3dc83e90cb2194c1f183dd05e2054c2a68b41140203d45d341cb809e346c63487bb0f720f8c1ee81ca850f19bc87d420586660812141c6d521b908ae24c809083ff0fa48d541cb85e20b5c5a0417d918a1fe204cc28909ce0342027c3e90ca60f740be87b90f7602645a0895d07d2197432c83e707c60a0c027815308c228045c289b117b2010c09e8b03188a087407581cb0015013e3dd87b90f7a2ee4027859f066a00bc1418a8103521b844ae87af07d2192c1ea89b10e7e03cc4768ba7118a205c0a2810103fe0034005850b11c507fe3dd87b903fe2a02027c02f05061eec3dc8a8103521b843de8bb9023e1ebc1f4865d0cb20f8c5008151009e116c0298057045626cc581806f0512139c19980d513621fe42ba88c5175623b45a4404f87d20f8c32c87b90f7628040a8828301322d0437087bd1772257408f87af170a138c2cd89b101d6013c581828706661cfc47388e911a21b0c33f8a4f0d0a447c5cd404f8f721eec500895d009e002a141c7b90f7602645a08a8103521b843de8bb9023e1ebc1fa827b05062e14271859b065e00bc399844b078e0ccc19a88851606280447480510fea26cc0b980d4865f1eec3dc8d0107d2197432c86530c960f9c1f1815317b22804021803f160626cc10e8cfb01ce072c04b849919ea176c2e38bb2850709ec1fa87b90f762a040d486e10f7a2ee408f87af07d2197432c86530c960f8c141815308be280411583350b3e01bc1978b9b09be17d4680873f11ca239c47f88e9113222fc244864308c616fc2ed8bb2865f1eec3dc840301e62e9a141c7bb0f721ef45dc828306660cd4581805714010a0e3dd87b90f7a2ee41418a010b3e1144017827b03521b8408f87af0cb2192c680873f01e6239c4768ba711d2231420188bf102e2e6c0a284df0bea04042a8858317550a0e228802f04f606a414186e10f761ee43de8bb9023e1ebc02989b30512139c6808ce7065e347c39c86cb11ce1c1c47484030fea2e6c03a80d4865f1eec3dc86590c961c4c2aa8581175502663dd87b915020a0c37087bd1772047c3d783e90cb20f8c163832f16a61c2c1fa80f11402054c0178733170a100c55680988e67138c2cd88ea81330a0c5a983e907c619640a980110f761ef438587b91502100c0298057173626cc5ca807515f6026439942838f761ee44ae87bd07d219641f183d50cc619cc4f687d1143a267400580ed01d614240a8872d14020c84141499d8ce61f4450e89fe8fa319c43dd87b907d2194c1ee899d0fa2060458b8b9b0e6601e45404a1d8f761ee41f383e32376473c0068b851402087459949ff93da0f741f186730f761ef438582e701da1ee44ae800a93db19c44d8c7bb0f7219643298545174e33142948d0085070a0c5ae48fd86d2089a471c19f1766056456f48cf84d202fa420c57502651cce3df87bb0e66252a3e8c65d0ca64364256427b8ce209ea141c7bb0f722d6c1418baa8e331b2c334447988a2) (ReplayFast.packedGroup 6 0x330291bca350506194c32585da976319ac3344b81858e0b025bfd2810ca6192c2ed882896c707e491b4aad8f7a1eec55684030e152d863de87bb17621d445b848e58cb2192c07680e90b091766335874d2502472c3dd87b90ca6192c86c8669043e1b3c2ec8b6311ca2d825b1c7bb0f722d7c5c0875116fd2d865b1874f16c14a0e86f83fe9223244435f5281a37a131451a49ed87e219a2414d1cb0f7e1eec3dc87691052198c4f6527f80d21f2293ec245044549ee076851a83030f8c005805f0247048c0c052798cde19a20e6c005039a0b0a26cc4d924ef300c436527588f6147447f52738a6614a46844c5180c631425bdc06316f52d4e1f183dd05ce2d4a488c8d3122149c610481f2a4df127c23a526d8aae2e0a566cacd17b149ae19e8748a4d317e42ef5267802e105a932c3b50341498e02b834502a5305e60a8c170cc1498605f80b924bf0a44073525d803e36226a7c01f0052353a5dbc257176d496e21d8436988b311462183eaa4b31fac44b52579806463292ac481080211b428e85b70a31494e17981f4a4a305cc04087e50f89493e27686c8a49b008c5c7524b8a661002924c7c7103e05aa923c387051a0faa922c01b171d490e3b8876b0bfa47ea5fbcbf717ea0faa920c481170548fe29386eaa47b0bdc1535227802e19d4913829d082e13cc364523b8caa197c0d881b5094e024291cc5810265475624284811bc50fe61fc8877112211ac25791d5115533ee36d82dd19f548de16381d6a46b0ce40eb51818ab24602919c4ed086948c600f87cca2f745ec3cf522f912211b2916c33f043548ae17082c0a453153c4555227802e19d48b5829d053207528f4c67b23d148968728c3885c70b8c5ca52238b6e140a910c4f51049487e299920c87f30fe421d843723ab153c8ea521d8a02486e21d92198a9e10da90bc47b0835485607682c4a2f345e40f8521386721e9c190521190f61002907c01d0f8948362408400971f1f148e78891171d482e1698401241321d415452078556481642987c6a407095c37f52018db2146428b856323d547fe2609122a3fb1dc43b483850f2d47ee1c58796a3f30be415551f781da0b0a193c451086d0c8e19383cf064547d62db85190a3a47ce8728400a3e30ff45c7cb8f08d547be38888baa3db476c28c51eb8b9e174c33051e98cf23f1a8f3c67b1f71478e3388416a3c319ec7ee51dd8a7e145c8edc0050835476636c851aa3af437c1fe51d58a02229c451889121be11ac5c783f8a3a310ec21a51cfa1ca0ff28e1c01d0f8d46be23791ada292140a8d5c52b0a01466e2e38baaa3274524237519185f2439a8c1c41b0a3a140a8c0c2fb005204728b2c7eb10f945864558437095e10ec8acd0e108d544a600884512311449619a8870a247113421a511f83fa06fa88dc8070239446641383caa1f712e445088baa1e716dc28250e785a20a9a872d0df0005437606b805ca19b04f400e811b10121f1a697c01b0f91349e3e48855054d347e3e6889708d533ee1ae82c299cf0ce41904cdf85a60a9a479c67511e5332627a80e4996f1d6c3344cb18f4a1aca103c263040e07ca649d0df07f131b645e884c8943128420d4c51818601fa625c4ed053a1b2261cc4810a5210025dcc1f9037d2ede17981f6976b23242378bb38a9e2ebe25788aa975b171c21a8437095e153c5d5c46f229223225d4c01d0f912e9e87f8832974b134421a4b9d871e1e5a5bbc2cf16ed2e6e29582d319a12e3e21d84af08692e1636687890edd2e0e29488f096f7006c06187c50fca01fa5bcc2d116ef0a9c5bad0ef03852d9e36d80e906220b125aec3ed0d9a101a5adc2cf0036434a5acc2c7045207625abc3ef11c12d563eb8912969319d420d48ff8cea005c20d48f3802e0762478c50111d3442420048e18d9a448a46dc48508d5235615588cd90ae225a464c5c70a09231e35f88d3117523162fd85dc91830fb46644479802211e2430c01110c11b9e3d986e691731ed48794889867e4582439c33923011cfe3da873e8e7b1ed439e479d8f621e723cfc7b10f3d1e6e3d8879a819b06b406640cf835a033a39dc7b50e751dfe3d9877e81ab06b406a40d1835a034235ec7b70d7905160d581448f031ecc3c047858f661e123bec7b30ef91e0e3d987828d7f1edc35f484790e6211a432c8c51111209e46288268f9b21943e6485790ca215a411c86510452036432880c900b219440247eb90ca1faa410c8b91041202e45c880a900722e440147e991721fa2450c8d51141226e46a889a90932354424484391aa210a459c8e91165216e474885a913323fc44c481f919a207a400c8cd100122fe47088c88fcb23843f2428b91e60a2a3efc8f30fbd22f647888da8c87231c32148bb9182190a437c8bf0c8521b645e8642909722ec32143cb90de0f2a3e0c86d07950a2e425828a80071f0400147cd8f9a000a3e1c7c300052d161f68b2881a706b40694193834e064a39cc7bb0e711fe63dd87f8904b06d441247af836a1eba115c015045506060d981808657005c19546c387da1b0a271c3ed09c502660d6809896831edc8ee4b3f87da4642599c5a923352c860d791ae962f0cfc8d64b1589e2464a587c01322492c163dd915896070cfc8b240e7836a039a070c1b501c103960da80e4882f0fb420b40e3836a038a0bdc1b102f5)))) (q (q (ReplayFast.packedGroup 6 0x54471828319ea014c2408717050e316c2e3888f0fde087c50e81f716a632841798b791999013e3dd87b90ca6192c027895d0cb2239c13d83dd07ce0954007911d0cba071c2308a35043e07cc57e404f9616238c0278a3507de014c33482250ece223c59387bf0f7a28ba593ccf50b8e28d41f780530cd21b4c38a8d0c9617238c67a848517f5239e47391551469239e51a83ef00a61eec3dc86530c962c2c47380eb0bb62c9c334876d0d9a0d340748b3d219231e259ec65301d6192c2ed8cf52192196432985470f76322c64b85c70a56440c5d148e791ce2c9c8648c349617014c51a83ef0cd21b345858a1d0cb2194c32583e307ba2c9c2ed91a30a8e0bac59e8b472192322a5a3c5c719e92cf63de8ba114f203dc59e4b31874a1e7a432ca3500a62192473ca3507de014c4738b238506348a589c52711e12c4630e83a510e12c36179854f17352c2e0298aff8db219a2566c9090f3d239e33486d90da6432451a81010c9619642c288ab095e33d45938c8b193601b44734a9394da2b2c0ab8b64951f0af433449ff85d607624d4ca031526057c547495d8bb61db24a5c0d700b523ae3728b3091cf15648cd48e58db6256a471c27b1a25013e027894a911f1efc3dd87ef16162c4c3408b108fdf08a43df87bb21961fba42cc01703a90a0e51a885905062d1a42cccf51a0217143df87b92192472c64782710d663094257806b004a445a40dc01d23711c5e13d8d0309023302382ca8315de041c4eb43e985ea0a9a1eac87b07fd07fe2bf831e83232dcc0ab8a7a80a74a040298cf4830315d428d405380a6206c691405393524a0432e865300a6457c009823d10b20892029ca350cc6014c5cc8b4680a743241f18053000a2b340c0874d0f7228d4940866304f61ef43dd86590ca60f540c8867707d21cbc1419237063a15143858cf1055a07fa1f4d0c92502198c32c86530c960f8c1ea83250b0a0fa416087050bbe14621f4c3e307aa0c9413d83dd12ba0b9c6898c69195a0b3c59141919352014c51a91bb086d014e56681810e9a432494086650cc609ec3de87b907c60f5442c88e700161c5c3968053064a06444ae80ed19e207fe4ff88e280a728d421b86630f721ef439687bf0d6a09c433289a9001607fc864865307c60f741ea80e923460c7c048813700a60fa238bc66500161d34473818110b22b34864928104f60f8c1ea888f11ca0c7c0c888eb12ba03ac67888e3171a013c38b8b60911f198c4d487b90f7e28d42a7874d11ce060442c8acd0d6a09c4940865307ba0a0c5cc8cf111c6468c04880c1111e09ec32e86590ca6192c6148481182d223e3df87b90d6a095c35984af00d611bc44788930fda43f4057850500463102566c181135228d43dc87bf0d66198c3de86590ca619c400a8b470e5a0a0c218854708292306060886090b326a43df87b90d6a087c8e68096830343241f383e30cba4a04329827b094e08548de840d081e1d344d48a350f76239c0c0808910c223046898c69159a172c3ba8afe830319944d48a35086e1efc3dc86b50d6647340c08859011d28be5868b9291cf4a0447348e38f76252c5c8875111c526a64d4881b8ca61ee43dd86630ed24a0432585db164e1dac1a685b70f7e1ad412b86b3095e0f8c1ea90c904e2287491b8c1103420c7c40d9115186926a64d486730cea194c32592810bbe09ec32e84ab198a348a4d4cd1b0ca6192c94085df07ba05fc13d865d09561efc3dc86b507ce0f8c1ea825513521fbc2e58c73181208b41388a2f0342056454847ef8f7e1eec3f749a984f60f741f382551a36194c32592810bbe05fc32e84ab0f7e1ee435a8bff1a56172c5858a6d00e609c407189a89a3709ec5fd84851a25331613d87bb1a26346c66287750902172c5c84b97862204c2579c00d15e52c363de87bb172e1a0c58651d18b8e140a8ded28104f619743298405094d46ce44890d980da11ba66ad17f10dd321e42982a6990320ac0e1411f844a11dc1a685b70ead013e08f8681009d206e034802310352f6655b8aa7021a2732560c74f15812eb603491ce96ff126423a4afd964e322c6438aad80da2eb2500c23d00260752432c6d912b520a6389879c8d7b1b4c2c246a1801e082402f4447801e2ab213dd28104f633d2143cc81164e335213dca3516fe1344257841d04f64a048e582570cfe1efc3dd91b3184a0a1c8648b47246e01ac8e08c69191e0a0c414888f111a00946808d230fda20ac86f85c5015e03042728a010d7a235c43286a107ea19b422386a30452447a350c6a117b1280614383e707c6085463491cb0f7e280457e821f159a43644308bd8a36711ec8d9866d251233125ecccc524e610025bfd1d104f52ab610481d48bb30b5c0e0427b96fe46f413d8d01250233d433683ed146a0a1c8d990d916ba31a423d84a30452348c5fd85d90b8a019c2288aad08da2f64163888d112e1f8c41587cd00fe00cc0dd51bd9a3646f41438c6916fe19b48d984a317f64a0467a80670f7e1eec351822908f612bc946888d105646d2946d28108d633d25bfc6a116fe346a350d2810f7e1eec32e86530cd64364350928b848a12a25bfcb7f168d4a269408cf50f7e1eec23d84830d4e09145fd4b7f8dc233149408cf5146a0a0c680927316fe0ffc69188790b8a43f42815287a4e63334942c5330a56) (q (ReplayFast.packedGroup 6 0xf940d98aeb2506282c5128213147207bc0988a4b020a2f1c0188003013a29f46054a39836206bc5058a8507c206d41ed80b7147202845e2813d18162e5c6098a4185ce0b3c5204a8587c206d40d781b107ca06cc5e4813d007a30c40988a851416289410981ef016e2bd451c4a85836606bc5e4813d186204c401e83e1036a0f940788a8515c62a7410981ef016e2c6457ac0a118192a160d981af02620f841ed83e505ce2e5c156821315ea055c54252fb87aa2152941d0df10560ffc07a81c090ff4a0c43f52f9895e02e297bc1af0366043c08489ce95d703cc07881c68833196c32a8418933706d40d98aeb13d600f44cd52f58cf63012978c01517f12fbe1f081af03620f6c1f283d317de005c00a8be504262f0c9788be8a5e70ab41734bef87c206bc0d883db07ca0f4c5f78c7d179e004c62c821325e307f4512815515094bbe24f86a70ebe11da976c6db06ba1daa071c4ef01c54bae19f833703e94ba6331838707161aa2973c80310f61f2407e92e580720ffa971c01304a20762970c5c90a094b7e01384b31a27344c3e252dd80be01642d184f907d54b6e14484e70d81164633386650e0e1c341c5833f05dd162e19a859f028a164406945878b16191c2c352d987da0fbc327865108b54b5e1f983ef0b46160296ac3ed07de1924323845aa5a711f423f886ea34f0ce48d3514d866a1cea0d1c631034515c6012801b1ad104be07686dd025e0b148a683ab034215c4969412f8dba03b41d8812f03424b4e312851aa5a3172428152cf8b52168421b42b58e6a1cbc2b4874a849f198c15a81d8849b093c12482ee848f091c12682eea59b1404884d10907fd1ce61c58738a597131c23a52c987de10c426f92670c020caa919d16b24661b22963c4351156168c23052c5899a11d2961c31703ed4b062ab8500a57f201443e52bd8c16468a3d7c23d04491a8602c87af0d414aee21a88ab0b46161295cc3b90c62068295bc7950e1d4ab611e92aca56b13b43578223046a08fc36452b3847e19bc35252b1867a0bba957c6730e314ab6111822511c62802071c2910166038a955c527192d4aa611e823f09594a9e1db83ad044d31d61d78c74a54b1db43b886cd0f2d4a8e00b8675250d4a861c28224a53f18b41d987aca53b2d2423a529b8d664a6635c929785261b2294ac61f07d6168c2d0832a89bf137c313832b0b420faa5a4c0170cea2d2423b92670b5218842fc84eb07d54a4e23a87bda27a10d4455861f0f794a1611f866f0d51480631592649403004c11e8a0124024a140ec52918b8a46ba947c5c7235a4362946d2770f014a2612b8222a50f089411181d503b249cc1bf9286a50b0dfc942528787524a1614782eea503201407f527383b20cfc0ea5247801e08440ea5237801e08440eb5201847a004c500833f03b147ae31581a0a39b208c44b51bd801e08248de51cb8c020faa8dec1d5070e075a8ddc57f026946e611d8b0f00260e240ec51a18b4a1d2a8ccc383011d2b7624b8adca30f11041fe515f868e08725d5c5c5175534261348d090aa144762aa919aa22b175c8ec5113844e0e04111510384ba0a740f950e584d6088a865c7650c511ef62d187bca19345242824721867a49ac3a58721176134ae1218d2386be089268dc8771a2722448e04d0d844e34260f98223074e340e19c8cf49a03089c67a8222825f0ec4097862b034533d614a838105dd33c629983fe999b140c662c8051159330621884d4995b30c45e38ca1836a06cc0078ca0972f06bc0d98b969943082402c4c9b836a06bc6454c9798b61002647c3670bb9322e13480b698f311ec2004c69988201a46094c5ba212140a625c67d194531061388c35836a06bc05b4c29994619f463b4c258dba145a608c6a30d4a0e2c604c6070f252ffe315819c97f716845d9c62707d52e8e3d1872c97431ad435c8c4b03e52e662eb847697271b6c1614b91875618940cf4b8d8db60b025c5c0d7001a2bcc0488b89871a468a5c3c0e70522088a5b0c33d0e952d4e2d28748968f0e1c1c083d7079a0c848fb8584967b03ac2bb86d50a2d2c2e1a3874a9187230c11846298c522c2a593c0bd164718ac09783b1033d2c2e1d9872b0f592bf6113822307020a5c12a4a35892e11d2516c5b30692054a4c8ca2d00ea01e44c84a2d945a01dc4bb4a2f8b4616c409a4a1f8cd21a443644a1d8afe22aa4fdc5b30e9525764ea8ae701e6287a475c6ef0cd1239e135927c91c7088c1d48224911f17ec30085189113025c048829701c9219624e84748fdf008c3f6880701622ecc08e404f809e491a3e8c04f24011efe02791ea8f7b013c3e844df809e137a3ddc04f230d1ee602791988e2f013c4444661809e46821f5c04f0cc10bbe02783ea85db0bbc1eb82ec8cbb08e41114659809e088c0f981f704720ce41f54653a1ca0ffa325d10d037d013e940804e8957153c21743e78b6e44f21f1c48717050f760c88ad8850f05645304283880221ec46e427b974e140a0e3c9fb07fd014e0fc81d6809f2c8c473805310ca013a029c27b0cba194c2558015094d013e4738cf500a61ef43dd86590ca6192c0278015002615142ed81c70506444c32c86530a8a4a1c68485c7170d0a0e32c86530a8a1ef43dd83e307ba1b8494282f1171623ac5c441c78f761ee4329864b0bb61db4473804f0026) (ReplayFast.packedGroup 6 0x197c1f2858d160224543d0871316aa46863648b6e96ab06940d989f1036a267c32d83e109ce21c42cf874916e116360d78ab90c3a0e940d989f1036a267c3d8865b07c206941948335065a2d0c5b88b2f232a2dbc2738749052e1c4c3938b6b0f422db42c68b54a32b197c1f286c8a2db034c3ea87c0a233041419491190325457e0d781b10eaa1d441ee4b67835e06c43a78287850e2afa15ac1b503620f6c1f28255002a0242091c3130dae1e8c897872f25da169415a916d0582001400480ed01d207dc0fa866904c60d1c177919502462d9c0da858311c219ac8af923300b610c435942b58dae0c4c3d192ed0e5e44bc1a191a1056a1da41b1861f16ce1bec33483f107e6176c0fb865504c60bba8d0c7a306261b5c39786f716cf0c4c36b87a30e5e468489742b586261b5c39785a5057e48543b5877116ce1bdc15a9338a5db0d74976838b057d4d3619b8324a69715548d55349a59e0faa9a3c0f708014d161468254970b17ec5c25343886a22ac21d854f25994d062ff8b88a67f03a4317819f079a0f3c1d883ab05e20afa8d9d1b3114d4cf623084f709e21a9a99dc35b04494ce630f8582a66f16b40a95335842e087419c8a7ca66718ac0cf429786861bf43a540e7852e039a2a1c0690f9915062a0854307d54cc624b8476a65f09c4113532d805a1f328cdc06d23354cae21b84eb11554ca61c382e6a64f1b2c5d853258da61dc243fc87f085d45ce97085c922e54c8e23b84e922794c8636687870edd4c7e0088414a63b1f1c400885301fe4c6e0af82a8a633225c2375317a1fa4c1a98ac26d04be0bba250c01509414c4e161833705894c4624c8472a61f21f4456852908cf4c1c2338400a61b0b3c985c1c305524c261148d03869a08925a4c47116912e561d381d91a062e528ecc44f23112fee27486d9111e1b648ec8bfb0a314c1e294850286570fb41955305900220c2893c503224e1d5a981ca350c4211da980c6cd17614bf61e68365254e4a9297bc00501214bce11681bea5e306d40d880130121305e1f083db07ca0f4c5f28063181907fe1f081af07a606cc09881ff02652fbe034806517c52f7e671867d19192c660308af980b6003c10a4af584d61ada571c55921f12b262a78132958f33ac33d8c82958b19f433c8c98958719f464a4aa98a52325a54ec7750f952a1618d813094d7155c17a90f894cf06d40d780b8949719f46444a418cb606d432f81b300b20184008845a947306d40d78271099a02f2512c1b5035e131c05c4a0b8cfa303a4fbc1f900b127d63ba853305ae1baa4f9c5170df21cb24f7c461086927ae62080691845278e66e844113b707f459549cf96ea0aa24dfc6c90d6d269e2208032934b09c405b49a3859e0aa24c3cbc703fa30c2420c1af036603ac4204967990a2f4c88f8c628833322433e8cdc8407196c326865f0caa305c2948c1e806706d40d781b103660014978803312ee259c4c380f31346269420c8202934b06d40d789870366259c1f083db07ca0f4c09989a5020e3112101c159134d02761be8780806706cc0d7809d139e06c44df92f117f205540d981af139e06c44df89ef000a004c00681b3035e273c0d889bf040627dc0d981af139e06c44df8a2513c603dc4f9841913ea27ac4ed8653022200cc5e349eb87c20f9410e49e387c20f6c1f281b313c60b9c15689eb18622f1c10e81b313b607f40fa8c3293d706cc4f581af139e043c6338003105606d40d891cf038611ec114809493ef2f3c62c89f714160d345128c3b1752007442a80030fba012c0fc81fd18fa07d417990cd0a9e10dc65c855b199e0c4c64f82cf054928960d981b1137e0f840d783db026604c420c89f301ee4bcc4f14a0b836606bc4e781b1137e27be0ab89ee93ef06cc0d789cf036226fc101c15913ed02765fc800d00264bc400281af03662a141018bcf006204f401e8c3b026602745128b9714160b3c64f4a25979e04f461d865b07c206c432a83e518fa084c33e8a25197203cc2ba854515f1282e0d981af02620bcc5cb8d27193d027600281b3035e080c9788bf9001a2f3c09e8c3b026200f40098a850cb619341f081b507b6197c32a8bef172e327c17382cf153a2b8c04e81ef016e305a101c00517f2004c0068a85035e06cc51c803d141603c45208bc70266080c57a8a4b179619f433d8bd10afe2f7a101c005035e00f45fc800d178e004c1f083db0406027c0128a9d17962e5c1734203807a0a1419880cd0fea20ec0f2820294832fe40028013001a2a1450580f101e60ffc43e910d03860de451c8285007a4bc432d83e1035e0f6c32a8a411796292c57a810325ee008c0858ac3153a2aa40668ac50a9a1c0c17382ad0fe610643708ac9155e300c56385f70ea61e02525c1b5035e01a458c4a41800a2fe4009800d150a28e401e802915ea01a40da81af178a02e433e84d117a1282e0028bf90026003451c8285007a0cc454283e1035e06c41e98a0b149629049808bc725fa040c083813f064a2bd453387130e4e027453580cd0e7a45fc3fa530194962e5c18a8bcb25ff19ec5ef4a4187c206c41ed8a4117994bf60d881af141606d45e3810315ea027458ccc8b17892bd60da81b10f9a000c8e7887d105611ec1ff809501ea08a40e14a4b836206bc50581b30262292c0828bc694732a141f081af0362))) (q (ReplayFast.packedGroup 6 0xf48d38af681330264273828906fb05dc4384099851202620c7c289066a0df42f88099831e06341e5817d013117c61be85f709ce0a242cf833510e2190c0c587fb0131157631f8205036627c40d881b5133e06bc55c83c10cb629e42ae833106520cb457b8b43165e46544318b6f0872139c30e8b0b036627c40d88a5b035e2ae40d286e10dfa1bdc5b581910be21664946463f840a197c1f287b7234115761028ad714f215740d989f10362296c0d78ab90782196c1f081a5231a300c0798b6b0c7e1d2a56bc1af157206c41d2839d0872218c5a14a798362081452d81af15720f6c32a837506fa2cbc6238190911703cc5b5468382fa2db231fc6e10dea06442fb87808abb06d44cf8289232a2dba102c3c1036a06bc0d281b119aa15740ab836f1316081431a863f0c7616642c9859f15a22b4c56b83590fea10e4381883b0d062c0241dc65b035e0cc41968a8b15461bf458547038cb60f840d78915120e1e7438987470dc21bd438147f58cb60f84391874886b306bc0d8839507362aac4318438840b06bc2ae8157036a262c1b78cd507820f840d281b107b60d64545803d050a0cc453c8439177a2b543db84e718920e54555886315ae05cc06a80f10fea2a8c8bf883b0e7e0814370888a98930cc4142803d079605f453d4bbd836a06bc4c581a50d561ab456780bd152e136c4428397177a45b253cccd5066206d40d7815713160a1401e836f034a1ec41cd8b01079605cc48a817d01aa18dc3cf4359835e15740ab81b5131633541e081a503620f6c32a8a7906b20ef41948335065a2aac56b8aa3232a2b54273886308722f64389872715a6185c3ce89130fae4bb4623c6f70f2d2f6632d83e10e91218e32d83e10e4a1d221acc55d02ae06bc49883c103620d641cb839507362a5c555843903de1dec43188b38c9a0f841e987ad063e1b6c3b748638f4634823bdc1ef07c20f6c32a83e50f2a1dec3cb43598aba055c0da81af13160d64341c28911650d662ae815714f206bc1b783c10cb6069458089070d062a8c1ac8ad716161b8437b92ed0e071e0456c43598aba055c0d78683154633540d28a7906de465456a886710c62c0448383db0caa0d643cb8703160703cc56846838aba03c466a43598aba0dbc0ab83c1035e06c49768ad90dce1e0437286830dc22a8c4d48b0305420d625b6c03f09ca29ee0b980d494f306bc3db88b3a32a2b522aeccd503620f6c32a855d14f61e5c4598a598dee1bd452280f514e522ce32a83db0362157453d87950f2e1b340d78a15073224a466a865f07ca29e43648a7711660dac52288b78e0219a2459c1b1036a25f4144859f066a1ed437081a510332c04477873e8f3700bc22f477b91c208523bcc6cd0ee1186638a879c8abb06bc0d88a15073233541b8855d14f20cd40d881b512fa069432f83e50d9229dc14484e7225515761b887b3035e06c450a8399036a25f466a83c10cb60f840d2865f07ca157421c86c90e921d2c53b87130dc20a243cd890d122a300c5808781065a17bc522858d8dfa29ca2aec7730cb619341f083d30aba1eb43a386cd0edd15760d781b1142a33541e081b30e4a1c8c5268137020a1e8c62943c18c9a06bc0d883db0caa0f4c0d9874d0f2a16343d683c10e3e1c9439181370aba18641ab8cd50ef6055c0c8892914ea293408987788ef706bc0d981370caa0f6c3a6879512622b645558ad3021a1de66238c370eea0afc62486fb0cd118660d781b30caa0f6c3a68795036a06940d8865f07ca2ae44cf8b7314b627c45b68b430f6617dc1be85930c320ca41ce86c916de0a2427388708abb1d3432683d30f5a1c4c32a83db0f2a06bc0d281b30b7a17242e1873b137a0a1c3d9877902b227345ec8ab70b2621bc459855c8ef31ecc0d781b3026e06d40d281b1141225d45248a59020a0ca41ce85930aba311c45b88b10ef62064433884b0196051239dc1af03621cea1e0c58d0caa0f6c3a68795035e06c49a883c10e7705940af875314350f063a6864d07a61eb438981b50362297c1e0873b139a05644ba84e709b629743558a548e7726f42cf83350caa0f6c3a68795050e1ecc2e185bd036a06940d8865f07ca1f5c47686c90e761de4438935302b225d41448a5ca6a706d40d7898505122aea1e0c65507b61d343ca8287137a19341e987ad0e264d4c1e04a5f835e06c455e815914bd0a1e0d781b1050d4d4e0da81b1139a05641d08975146e139c3568a5c939b06d40d7898509ce136c55d86ab156526f60d781b1036626f40ac89cc87830efc1de83c10b8616f40d781a50362197c1f2859f0fae23b446b86c90e761dd435f8abb02b229729a8c74d0c9a0f4c2c687ad0e2619541ed8795036a06bc0d2865f07ca06cc364935526a62ae44cf8b7313e22dc45b787b306fa0cd42cf828909ce4d443fd8b01031602660b98098a6a706d40d781a506a20d5466a815715ae2b644c5935315a94d560da81a5036206cc52d8a7b14f225f44e38a7706a20d549a9c7b3066a167c14484e716024d4647788d90e761dd435f534f94f2055c56b52ed82ae17dc56c4cd5835e06c40d989d302ae271a5aac7b5066a167c66a873c8b1b19541ed874d0f2a06d40d781b10cbe0f9421c915f16ce267c2c68289234116360d88a5b0caa0f6c3a6879516e617dc1be81af157218741d287b1034a) (q (ReplayFast.packedGroup 6 0x1f0488c8849149209640ed831e82f306940d78ab9036a267c0d989f111162a9c3da859f0dfa05d40d8809d031619ac4a49321177a10e41d2809916de1874371867f09b6028c0bc8281160e1a541ee85f70fae24143c241798f8221c43ea817901a1062e0d989f111162a9c2cf87b50dfa05d40da899f035e2ae40d2818f16de0a2427380990316061c1d0839d0b162c742f88a48831f06bc55c81b1040a222c55387b50dfa1b8c0ba81b5133e027433f81a503622d7c580818f120e2c1c0398c01012a1a4c1ee85f70f092d7e0d989f111162a9c2cf87b50dc605d40da899f035e2ae404e867f034a06c4140827d160e2c7486486970d5a0f745b284390bee1e14270861d24ed222e32d83e10e960274335894916851bf60d989f1066a0cb45538b2f16be1bf44454b5f836627c419a8aa70652292432d8b608dc702741ed86550dc21b8c5b98793036627c44a4865b01e62dac2a685470cda2bfa371d17d154e1b8c5b586e5165e06cc4f89125036a267c8d08b0700e60a043708175013a19fc32d83e107b61954178854d036e100c1198b5f0d0621128bec6e10cb60f843a551258dc2196c1f08b65224a06d44cf84e123422c1c03982810dc2196c1f083db0caa1b943718b2f16d60bc42a681b707ea45f28d0c6e1031d45b60e282f0831f027486483dd031e2dbc34881b313e2196c1f083db0caa03c40798b2f05d62dac2a3912b8dba23aa0c7c7b3036a267c0d989f1035e2ae432d83e1034a063c892c74b154d43260d989f1013a0f6c32a87930d3643240788b2ea19325241f083db22720baa65bc8d30d7d314e3c284e124ed21a614484e710d1311e0d881b512fa296c04e8281051228c434a8a76977b19341e987190f592dc63498b668efb2dc44de809d26421b8433f81af0362248c59884390efa1bd437b8a5701ea28fa3bec1af036228241d28613050e2d9c2f48bbd0ef92dc604e93210dc219fc0d781b102be05944908b3108721d54308839b16e2286c1b8877f177b2b3447d4b71835e06cc0d889b50dea1bdc50880f5140d2b560d781b1013a4c844948b310872335452c915e94ef06bc0d88a7702ae2b525a1c71917b12cc632683d3264e1eb2553caa716e10f760d781b107b92cb632d83e107b6195407980f105d6151c5964b1f847e088257bd0f50ffa000a56dc15714892a9e0d781b1269d29260d781b116862a9c0ac8a4895af06bc0d9800502652b0622d805a957f1a6465b4ab78d621db24c9c1b50362264c03a8a3094f71e8c99249ad836a06bc56789ad01422c7a53cc6d50ae6146a509c4cd2279244e14486be918f0a2427388c6921b167c89248eb87e619a2459c49f08ed1dee32f865507e20fb4253475387c20f9410d463f88ba00ca1e0c26b03e50dde864846c832306443a9875115b506465608ab8813b196c1f081b5035e06940d883db0caa06cc1e08191013a05940af89b512de465450b87b709ce0ddc31f843911660e6c3ca879f1436243448485e906e2300c42587810b3e1b843a58a188c7f0ddc0d88191013a05940da81af02be25bc8ca8a1709ce1edc49081a507b6195431f92db11ae1f5c2f485e514361dec50846c198061e0a31fc1b1035e06cc4da85930b3e284c3fa8a1886ef06c40c8809d02be05940d7892107b619541bb837106d6286c50387970abb1c044754377813a06440b2815f035e06c430884390c1e283c3588a05072e06cc4da860d14261fd450c8335036a25bc8ca8a1709ce0a240d2912a813b06d40d7865f07ca0ddc4c2863f232a06444de809d14be167c0d281af03620ddc50485eb0aba244c21c86110d81244e32f83e50d9206bc1bb855d032226f404e8a5f0b3e06c450485eb034a244c360c7d711ae2aec9a986c094c31fec53d4913832206bc1bb860f15661ac411348b7898a33ca04ec55d035e0ddc0c881b1116e244c04e860d0c222adc3fa84388abb06bc1bb865f07ca1edc2ae4913835e0ddc0d88a09032226f432d8599156a0a5c0788a9a916f06bc0da89850cbe0f9431fc4e70ab902760c881af03620ddc50485eb034a1f5c482809c8abb1b2455d409d832206bc0d88377141217ac4de83c10cb60f8404e86e10e9502760d781b114120f6c32a809d157e1e5c37a80f315690dde0da81b1032205644ba919514ba139c0d7863f08721ec42ae8613137a0f0432d83e1034a0f6c32a879f122622cc3ca82870bd21f5c2cf8a5f06ee1d2a459c3db0caa4a921bbc6e1121a300c48981a5036217a43c087d706ee166451f86fd14ad18fe0d8819102b2197c1f2863f0d92297231fc1b1032205644de83c10cb60f840d781b30c7e297c43187f5149204dc0828c530f461d2231fc1b5036205644ba84e705121edc30989bd034a167c31f81b112460f6c32a85e90bca298452b877b8dda1e5a31fc7d711ae1b022aec1b5036206440ac89751246058c4de83c1035e0efc1d2818b030e0e841ce8439146e2924356886314ba297c273858b006200f43e48a2310721dec0f781ed193a1e8c4594205874a0e8421c86ad16390646102865f07ca06448d043758c3a2cc20c8c1b3040a27c42ae8b710b3e0cd431f89490362296c0da899f035e2ae40d283db0caa0a24273818f03221e543cb86cd14f202641ba88b7165d29e60d989f1036a267c0d78ab90316061c1d0839d0b162c745a185f1805e) (ReplayFast.packedGroup 6 0xf94017803d144e081455387b5066a219c3ed890922fe08cc3cf8329087109660d88099035e28540688a5b073206cc4e38929013a06941ed865504b1063e06881b10132296c0d78a15073206cc4e38929013a06941ed8655031e09663a683510f261b843358bbd08721ec456a8aa70b3e0cd440c418f8362026452d81af142a05840d989c7036a25f40c7802f007a00c451387c9106609641b6836b146206fc5228b17038a15446064259836606c404c89c701a206d44be818f007a289c1028aa7066a1ed452d81af142a00bc1cc8929013a0f840d283e507961f6c413917f04660964194c75b24f2087212cc1b10132296c0d78a15073206cc4e383e1034a0f4c21c93250ee2187436d8193223204041908a4c846706cc0d88099138e289c1028aa7066a167c1ed86550f261b8439f4205836606c404c89c70cb62964585418f81a2063c0d8809914b606bc50a8399036a25f404e865b07c20694069817d040a08cc553874703221ccc9908a4517820dac1e54233836206d404c897d031e034c0be80d114b606bc50a83990366271c04e865b0c9a0f840d283d30f6a0cd42c583cb02020414083836d06d6293453a8a31148a0c842c2869b056223aa102c1b1036a02644be818f01a61fc4484817d14b606bc50a83990366271c3898205154e162c08281070312293453a879d0e5610e2102c0d10362026452d81af142a0e64494809d034a064410283cb06da0dac5188a450d36062c38f8668840b06c404c8a5b125202740d787b70f622f0453b84390eb61a343344191836606c404c89c706520cb45268a4510c6062a068c18f0362026452d81af142a05841cc81b512fa0f740c886330be617bc5498a73040a034421c876d04660d6406987f104b224244144359836606c44e381b512fa00fc0188a69239e0d562018cd284b3064410281b10132296c1ee83710f6606bc50a83990366271c04e867f0cb60f840d287f302fa300c1e5877f066a1b843a38aa6846702640d881af142a06d44be80a314e2028451d80d108720644102818f14b6027433f86af06ea244453b40d1836206bc04c8a15036a25f40688a71046602843588a3a846702640d880d114e20f740c885ef14e606bc2f98a930c66296c1b887b3031e28541cc81b3138e06d44be81a5223229344318aa7066a1f041e587d5104e034c0c9802f007e041c5348a7508622cca068c1b101320f740c885ef14e606bc2f98a930c66296c1b887b3031e28541cc81b3138e06d44be81a5014644645268863154e0cd43e087d51142034c068802f007e01bc5348b151666118c20e84b6840b0f740d781b1013228540da897d14b624a404e864d07a61d343a8877702f210e453887ad01464c9c05c8c2a832306c404c8a5b07ba0dc43d9818f035e28541cc81b3138e06d44be81a503221d4421c817914e2028c30d9119121a29344318aa682f31d3432683d3035e06c41ee809914b61d4421c87ad0e2624a404e865b07c205e4993874b26a906460d8809914b60dc43d9818f035e28541cc81b3138e027433f865b07c206943c188fb120a241c4848b0106520cd41968a4d154e291443184390c3a1e743eb87130b3216343a3418f8362026452d81af142a0e640d989c7036a25f4494809d0cfe196c0d286410c7a138427384db152629dc53886970d260f7451981790f06241c5808329066a29343908aa682f306bc0d88751019b1aac21c4099813a19fc0da81af013233540ab898b031e06440bc83bd06aa0e5c1ac8aa70b3e08cc1ee92ed0dce2404481890710261f541028a61028a05cc26d86ff0199081604c8157035e06d44c58cd5031e06440bc8397152e0e541028aaa8467026466a8157031e06440bc8359154e167c0d781b1073610e41cb8a97072a2aac0da898b06de027433f81a50d5a29dc273823313521a7c56580750bea096446b817d113a1f5c068848b096a1ac45674259836a06bc5a0898a8467139c0398231108a05f406a8205805e00f48d38a8a832306d40d7809902ae262c04e81b10f6e1ecc53b8ad90d261a54565809500ea2eea0c7c1b5035e02640ab898b04fa0a2454b8a770d5a06d40d7809902ae262c1448a77013a06c414089a90d2e2b2c03a869507ba1db40c88a7f180d05e60d7809902ae0dbc66a81a503620f6c32a81790c6a18ec2c985990b3e2b4c5688aa70fea20ec21c8b010e061d348af86f50f2505e60d7809902ae335404e867f036205e41948335065a2aac5538aa310c610e40c583dd25da457c37388fb1212063c30b8ad30e4e2f620c7c79d0e262f620c5c65b07b6195439986f7264a1e4a0bcc1b5035e02640ab898b06de33540d287c1160246341e588431136234c483868302f231240c5837d0132055c0d781b513160dbc04e867f0c661afc53b818f07ba1e0c0c886ab0d5a2214567418f836a06bc04c815713160dbc66a809d0cfe06c434a869313522b2c039823315d612320c5c1a501320dbc8c681790f82234c3ea81b5035e055c4c5809d0cfe06c4068807300ea26a45498697122629da0bcc1b5035e02640ab898b06de027433f81b109c2139c5498a770d2e26a403988c2813302741f081b5035e06940d883d30366252455c89f1133e05d437e888b154e1ed42cf818b0cd64c845de8439074a187404c8b6f02f22da43578b1d264e19a413e80a10da2))))) (q (q (q (ReplayFast.packedGroup 6 0xcd42cf81b512de1ed404e867f034a0dc43c18b01120a0a2414087d7142e26a42708697141903360638099014a057c0d781b3036205944da83350b3e06d44b787b5013a19fc0d287550c220e6c0668a1b0bd20dc43c18905120e1f5c58084e109ce0a045068a170d2e26a2066c0a5073602643088755018e057c0d781b3036205944da8335036a25bc3da809d034a03342f38a0d0d261a7c50b89a905120db48bd40cd813a0264052815f02ca032c1cd86110eaa031c0d781b3036226d42cf87b5034a212c4848618819706c40da81af12de13842738a0d0d26285a052c099019605640d7809d014a19ac49689bd01e22a6c07986690de22ad2065c09d014a4c8404c89bd036a06bc0d889751412058c066803f0062294406585e70bca16f452991cf06aa295a065c099035e06c450481b512ea26f404e80a50cd64c844918bbd08720e9430986e1018e0cd42cf87b5034a032c06988ed11de1f5c58084e109ce294c52e86970d2628ca069c59f0e2a4532065c1b1036a25d404c89bd019a00f451181af14120274052866b2642248c5de8439074a184c063859f0f6a19fc0d28289050209f40658a5d145628dc42587d70d2a242c482828711720352066c1af03620274052866b2642248c5de84390132282430981b512ea1b8406389bd066a167c3da867f034a03340698a5d030e0f141408a2b0d2e1a545298c53050d061e0d881a5137a06d44ba81af1412184c0698a5d074a062c270820516e2294a069c28909ce062a066c1b1013a02642f485e7050e294c34f8224814b06c404c80a502b226f40c385e70bca295c0c7809d013202940ac81b1036a25d40668a5d09ce0a2406389bd066a167c33f80d3030a051465b8814831f06c40c78a5281a706d40d8897509ce0a24069817d11ae2d020c7c1b5036225d432d865f005e00fc8ae8a50830f06d40d88099014a05644ba80cd14ba184c06389bd0b3e1ed40c7809c81ab06c404c8159036a25d40b180c7137a0cd41f083e5005e00c410d91a70f92076c5248855020a0aa417e40cd836a06c404c80a502b225d430980c7137a0cd42cf87b5013a19fc0d781a504b2033451181870c8622ec3eb87fb113624141198a2b05020354529869303220a1c519874f10e210e41d086ad146d08ce12c81b10cfe0f841ed8695050e22e48b68a3e81ab06d40d889750cb6197c140807701aa1234017803f07ea1184528419184b219fc0d886970d2628cc3c18286830f02640528159036206d44ba80c7137a0cd43da809d035e138426d8a5314aa1a5c51586ab050210e41d281910409033604e809902b209640da81b112ea184c06389bd066a167c3da81af034a08cc27084db14a629543498287030e1d3c066418782b206c40da8975034a26f43098259046613845298693050e1a5c519803d050a19fc1028783030e2404409814484b306c42f485e7050e1a4c5294233807a0a140c5c18b0c861fec0694205836a06c44ba867f034a18f42708a530d2e1a4c51982871602241c3c140a5835e06d44c2809d036202949a9828104fa26a454a8697156213843568204814b02640d781b1141217ac0da8985018e26f419a87b5013a19fc0d280a50872064410284e109ce136c5588abb15661a5c34986af13520a1c54a83790f060e8c92b4205813206bc0d884390322184450485eb018e26f42cf87b5013a19fc0d283db0caa1f5c48286e7050e1e4c3b886db0db22cb20c8c3db0caa1d343c98b6682f300fc2728a610c85029604c81af036228242f580c7137a167c3da809d02f206bc0d88a09036a261432d81a50cbe063c55d86ab139a1ab4559884b0c862a5444f87fb14c2029425c8b6d005e107422f8aae831f19fc0d288c682f306bc04c89bd013a19fc31b85c10c1e2acc3558abb035e06c450481b5130a196c32f88b71226235c46c868314c21e6c55740c78132196c1f081af018e05640af8abd0e96031c04c815f02b206bc55e809d0cd606bc4968b42818f026432d83e1018e1df43a540d18afe10da063c1af0362297c0b28a188133027432d83e1036a06c404c892914b625f40688281051228c453b8691018e2a9c3a587190e91031e04e809901a206c452d81b512fa0a2453b80c7188e0f741408a310d2e29b42f984e10d220a14513827d14760f1c1e481af142a06cc4e389290cfe06941e9859f02f205140808105031229343eb8873120a22e452282b10cd105e604c80d1188e0f740d881b512fa0a04518809d14b60a2453b869714da17cc27083c5079206bc50a867f034a20444098c0310de1e0c30d817914e1062e0c2818d0fee0512063c1b1036a25f41428a2704fa28ec1408a3107c20f9401780c9018e087410d825104ee2f8a068c1af0362026450a81b3138e06d44be8a5b07c20f94068818f030a02840518a3b14e21ac40c883c306da0dac5188a4503162a9c2cf8205028a00bc01e9169144d08160d88099031e06bc50a81b512fa028451d80a314e21ac452d843904b206341cc8acd101d06460d781b1013203440c78a15036a25f40508a3b014629c435884390f6209640c6818514b60e640d989c70cb60f840d2820504662a9c0c888670fb62424409879d028a1c4c2cc87470dea29ca119c59f066a21aa102c259036202640d78a15036a25f40c7818d01a2296c1cc81b3138e24a404e83e1034a) (q (ReplayFast.packedGroup 6 0x227e1c28792911744f49918bb2910b4bec15448738f461da2437c20d03e91a3633186b30d1a1da2435c87d07fd21a636382630d6d219633286630c8e1ea4390c7350e421cb2423c847154204144f3486385ae3a9a423c113021a272a422c091071a024a41dc5171076146a362c4c10d8a1ada41dc5f90a99112e1ff887d10ae09ac111822704520d3422582ab105307e4413c2f303e120660e08c871061203e0b880968ff709ac88947f586b61fd23fcc4d50c42189c10c47f79d4619e4763424b84a6092c17747f585de09741ad8223046e0bba3f9cc2d0cf230623a7c0ed0e9d1fc6135836a8fb7171c55685030faf10ec88447d58d5e1a9a3e0c2d10f091ede1a68a7e8f6331b4375479f845243923cec7a30e5d1e6e2e3846c8f2b20cc42a87858eee07023bfc87921fa4b0239dc87b21fe1cea1eec3dd0efb0fd447386768eef07e492982a68c1f437c30784008eab228c456882b0ea3215c986474f86260b023a3c66306361e8c17e81f50e5e15b4585473f915a21f439dc50108420ffa399c45308691c7e07682c08e2b0d340d2470386ce29fa37ec5f90c0211da37bc54b115a23221eec3dd0dcd1bd62e393068de3171c86c46e79d8e19ec73a46e385a248f235fc6230d651ab62db84768d5723a427f46a1897a124c23a469f895e43cc89e469386ce0692341c6651069184e1149288896b175c5cc8bfb22790f761ee85eb0be2398425a85331d8912d630984b51ce9190e2fc83ea8c6f21f431b44b594fe3a8c762834d0872198c75c8c230ae612d431b8e8710fa0b4488688570382078c152461394fe49f413785291d5e190c75186830c2618da341c54f0afe14044568e4d0052152a321c439181e39e473786430c8239f42e28c5b0c6d190e1a6854f0a02229c45188ad1122437c42b83ff21da10ec735843506ce12bc4ce8e7c8c830bf42f192b1056118f621d80d08c77171c03690ea8c6f496c1ff4635845218ce68182a48c33078c15343e985a20fa230bc8a925a1184e43c90fd23a1184643e854b80da1f322a4c54b0c9e1522307c2d7105622f48da8687247d17c61fa86768bdf01b43e443dd87ea17c41ee83f50bde19da2fbc2f30e6115c63d185708be317a433b45ef893e29fc937927d048a0ea41b486af070a1a9a2f5c67d1ce917a653f926f24fa091435792ee8bcb08a45bb45e38482348a2f0c5dd01311666168859386ae1724880458d893e19da2c5c5331d7915c62eb8b99116612748fe455d898a49ba273d26f0ced137e2db84de891b13149a143dd9cea0f7424644df88f611da25cc0ff236a05c41148096891b19f4611848c896f11ec21d91ce891b10e4331848d07960d841ad8ea105de03b425b43dd87ba13ec25c84db8cfa3a8a25cc4c5227a21941e5864d0bb912de18282c0891b10e43318227044a0afc137824109190f7633187a306ce1dac1128a7f07b912d607681a505820d841ad848d860a0bba21cc23704c2088a1eec7710bfa2e721e5c4c525250f264548502878f1ec458843c584121a821e1c1ad10d10efe03592de877b0a4c50f43bb8aba47ea1d1c1ab16a90e6e036911c873319cc5ca43978cea4b221cac3ed25290df61d48a0086eb0fb426f418789d2061a1b8c49726050dbe13381f286db039c5c3436b9a1a07da1acc00d12950d5633891dc813b167c04e42198dba49ea10bc21907be085a1a8c0270ae1093e002824e830303ac0c0432d9a1229f2194c0e9172d0bf6369912e85631b4c5d1429784d61ae2144c5f70dcd031e07480c6850f16ac14b42858cde4b8a0d1c3b903450a061a489fa84fb03b461242598b62498a119c6dd2429081633a9266834b1b748fb41918c161fe20c7c34502a1062e1c786030f29061e328865709d6105c20a86710a8d03561ad931481a7178c32285e0819b098c0fb40cb863607da063c6d7062a0b02052c3d707b2431a04ec3350e7902660d781b1013a19fc04c80a502be0594066843901a6031c31986370c1e283c0658a1b06e21e0c48188d3036206d40d7896f0d56244c50b40cb835e06c40668439013202940b2815f013a2484065875b0cd21a6c11240cb87b6195406540d3835e06c40af816512420f6c32a874d0e76032e5988792818f06bc0d880cd0872031c04c80a502be06cc0b289b50b3e06d44b787b5013a19fc0d280d307760e5c50280d50196286c3c189050fae139c3568a168197027406387b5013202940af8165035e06cc0d889b50b3e034c1dd80cd087203540c58847077e06d44b7867f034a032c45d88d3031e28340c881871351064603b8230831f032c33f81af0362063a06ac1af036224841ed86550bd2179c2f28a1b141a284455f86ed0f25034e0d781b1018e0264052815f036605944da859f036a25bc3da809d0cfe034c46c80d513520db4140818b0c7a17a42f38a1b141a063e34986bf142d062e483867f035e06940d886430f06032c50d40d5836206d40d7896f034a035432184e109ce283434b8a1681ab06bc0d8818a81a7031c04c80a502be06bc0d981b102ca26d419a81b512de1ed404e81a501aa26a4069818b8bd2179c50d869f1419034e0d881af013202940b281a5018e1ed40af81b512de06cc4da833501aa26a42cf809d0cfe034c50d81878d2a231c50b40d586da0a0458040d3818e0264052815f035e06cc0d88165136a) (ReplayFast.packedGroup 6 0x23409087b8811b00140498091071a0232090c05101de04840fa892c8f7316dc7308005159e1ee422d809700be08a40fc8e95037e20cc87f9306959f001406f84eb00b52b3616b852b12112ae616980fc9543233c5508ab90cda126415a8eb911b32dfc24c84770c42001446c42b5800a0ad45004abf85d23a4a55cc77d1d292ad633c8e9a9567215c47c48d98b9a142c46c83eb08b24c7a550c8cf0efa3984550849914e23b12550c8cf1d3216345384a9b8f9a29b698e88ad0a0529262c98e9d0bc61d548d1850302ba290a467c58d01ae001423b8a9b171518460768a4914da029430888cf0ce219ac8389067154203a40368f1d003a40f4912907a954335fc6c68a618b8e01b42408a4d1871233e076907101d229b430890671b16233c78e4a59974e1762484c0fd260a1762467c01d157a41f2308c0e906972ad443f40a5949229b407480ed014a21fc1a58aa10c2219c433589088c2303b40748f3101da2984847861100da2ea441990ad236a1aae1148a688c2303b46cf4429888233c21a5c0e9149229b4052887f069619c433588cf14b210a47898021088214a430883fe885335346ab8acd0b8e01b42948481244a10a43554a5981d219c452a88cf9e52365c3bf90488697233c1a58a55069603a452c8021157a3cf252ccd590a56171c56a8503005a228c6a5882b0bb207e44d54a558056155c37b434b81d20d2c79447378882149c39b434b86962afc84d477f888214a439bc77f07fd0d2e01585571b322f4c16b852b15724b0409d88a5114622b440387fd105622f43e680ff0bb246d4374815503f208a439b811d044a088c17982b306960352467c0e91ac600844678a55157a3b9252ac557004226c42958f9a919f008476e8f890aae04f42958501114a228c45688070ffa046407d818302aa233c9188f5090ff0ed432286490c8e2e2c0a6840508b5053606b80050299029653680e901da029443f86710cd62ad455089099b3e423c8288909215521fe05284af14da03a4076887f1542298452c908f1e6203b4856806d0a962ea444b8833133a46d452a90b094b303b46d08d9500da152c3e48897106626748da8da314ab08a44d2c367044921fe331933f134902962578a6d01d2198c52a887f0cd619b499f80a5159e00845598ad890ff12bc53680e915a219c455a8acd14b221fc7894a598aae29640c79048959b2b346ab8d4d1aa230e424085c700da21dc448846895a329542578a6d01d2198c99f89a5159e2b440108ad995763ca256ac5c700da0f22568cabf031e426a567cd55159b063c6cb4abd8b8e01b4529c52b079121fe01084410a5221fc2aa867d0e7e1f340368f2f14a63bba559c02115662af455fc13d15712af68258abb80da171c88b4ab98a560b5c9608cc501f92ace2ab8a5980421104294887e94ab12bc0748ab30ce22ad46b18a590a52295255ac9a50c5e067c1d580b5044d2ace331933f134a10e499a89ab156319f47aa418f8aae466a0a6c359031e0172052c0e9000a198c06b80b715621a74252855d011e0f5c1c491a5057e02940a64ab181ae00145798b8b0c9e194432a845b04f20d6402e834504952abe002824514fe49f41ad80b30ab92956010844110fe19f433c855714a9269606b89a495570b5c29980fd154f4afc200414d829a0162550c0210056354a54dc5ff012129b654a8a6c952f035c1da862501712a562668475092629da549c66b15171e8c94c912c94ef19ac1388439137d163624c858c94e314ac23b85b70a06228c3fe882b0973001416b84b894db1334273cb7f09cd29a6138822294c303b433e86791ea6294c7ca43b581ae436c05c83b5033d297e2948a5a94bb09145794a5ba27a11d42db847b192d296633e86791e9a294c7b94a5784e2436a52aced51dce294e1898a7c94a300ac45492c0949b48bc43b49b18b8e26c427f4a49925a1fdc0a8c31323a502368d1808d02a1021e8d1808702a317fc23b414d829a05442d8805c947f1bcc3b54a3b8b42151251bc241267528ce322864f0b05157604780930c12468a174c3dd05d215723fac62124d10ba62f892eb184629fc1bf87f505d128c643d889523e128ae43d90ff144f48741ff4a238cf63b1a2aec3dd0efa17c451189750ab921962ba84368abb198c2ae8e750cf63b1c2b985170a36219414382b124d1288e3be858b14463ae43ed8eae944715742f84a1f83fa351250dc481171d0a7e14c829f012528663318361058a0ebc1134a17a27a11d430f88c4941f39e42938e729413023c6648096940b44348da477d8efa24b2500c1b1036a023a4fdc17102d927c601587c893cf171454e49cd870e26a61bf82248feb0d843fa43c7834e0f1a4cfc7750ead26160e1868b117f22fc417497581da0bb24a5c6630f3924b62f58ea2924743dc2804921875e013a489c67d1d5124465d790d8921b4814154490980da1204483c441239d241644b841f08d523ee75d85271d9523be75385271d4123b611288ed234a129c04b48ed844a469404b84f5011d23a63fd826b087207dc11388e7874e0bba46cc49308ea13bc0488b890125235e287856508ee127444548d38a6639922c5c5290b15228633188a0918f231c4698a0702be2a8a469c16515b5231e51f8b2f02b22a6a45cc455086d227e3af889e916f1a9c04b8385257922862b192cf0a2d))) (q (ReplayFast.packedGroup 6 0x3b0a5dec66b011a37aa211c4230a012eee6f78adb1b812ede03287c894e319f45388671059e2d7c3aa8803092623642958b7181fe140c280815d085a2a6a46ccd1711b23fa2538c67d16be1d442498a711d2923661968ec487ab0f545c8458da60e14142ab8f12856b018c3e4412384d6032a046c26b0ff6088c0f9829504a9021e04686750ce219b424c82b50b1a026c09188d9010d2dbe0b7882110a9163620e858c952f056c3e648858a662212504ca97227923f689e8257095e1bfa210c67d1fb902362108123011a23f45b649cd970e01a40c284af0f8a434c89e881d045216dc112834d02dd02360918421011a282447e867d01da3ea224ec23d044612743d791a5161e0a4447180ed000a2b6c06b80b3227a175c1b483d7139a086c0e94a09847a001424e87af234a025c23d834d141214cc9054a0991fa15c633e8fe8811b048c210808d11fa28242b8867d004e03b45b88f4a8ae319f42b88a09883a112c5048a688ae3023447e8b950cc6009c29982d316de3d5c2a1867911be3d6c37585710eea3d7247ec0ed01d6198c474826b11fa0f4c1f081f70ae20c825d9c2cf038643bc152408d811a28240768679176e2eca504c41d089628242668271011202ea5dbc0ed0cc623a447e85711a5902360768005140223a4111841d04e202345d9c67d1eb22dcc7d64bafa4de22cc1228a7f24fa1884357849d25de17725d1c0e91e212e5e23d9210910b0b4c4424b95800a127c93788b7848a29fc93e86af116d2e461688b10971311ec25c4b718a6601a424991f30f8e20cc23d880109712dbe1688b7088431084076812382462dba5c3c06915292dce1678b7189262c425b2c2cf03812c7601680211ad52a860168aa0952b434c30986fe884319cc20e8421152a112a560c4390ce60014474826b036606d432d8ac115692c46419885526151086339867d0cf22d942108c671639108633e812316de03ac5b88b111732175c89e84af084226fc43e4b71988623a47794b1191fa3ea41678b1091fb23a413587fb07a623f2588c49310aa0aa41ab8fec884319f4013847b07fa461c21d842116212dbe33e8fdd19fe23a224ec005093a11dc2ff809696cf1e8c1b44a7199860cb47dc4747899a4cbc138913d0eca1ae2249c02724fd048e09180e9092619e453886730cea40045b6905f20ba0b4c3a3852b0b264182538c6790cfa048c074841d16ce19c43368499056a28240138b6f14e22c725b7cfe924fe2dba440d05d09cf19ac82d412396ce1264338867502463b845388f3c82472d9c33a8671093219e45b8867d08ee13ec20e8a09004e16dc2ab85051102229407784e7024629c47aa4b719f3a29c485f4881800a2d9c33a841d093228240138b7f095e11dc2db8505114a2204217843b082a1bf427d86210bb92dbe8168b6b1f352db633e8fb896cf124c5b34b6b859e1e525b4c2d721a52d9e33e8b65998623a47dc4b5f90aa20cc98648e991d209ac5aac1f7067207ca567cacf22790a6e14d8ab49683446c4274b158cea4172273c4e71fd212bc03480b1830a02c2585ccc31f722c5482f49bf804e150a249cb41137e297c249867316162c5c5a1c0e914be14a433e8679099a39d47638e870e8e0b4c2c98ec89683297c2498673168213347624b418a52009c599c0690a862cc68f988ad08f61ab49834b2f81ae023a58bc4cd1c9926fe58b841d092619f44df85270aae29dc478847b25e213343fb8b15125926fe339866f1d8a3fa413b8207099a1a844df4b2d85ea3fa258bc493165a11ec58b4b2d8cf219f42ab867311e2149c85f8d17162a3fa2595c54311592c765588b151f39124e20e8493161714a40138b0a962f11dc2db8557004e01a48df4b1591d209ac184c30903ed2c460028069030a1f1c3e287c3101245040588119015a35b409d80c100b502c63f6880701611a7e34f842e9617150c39f40b181622edc08e4b078ada0ac2575c13b01f92b6e64d832c95b334441968fe695a3443442b930a94ef149c52d44939412124c225858d099a29da2c6c58d14112b3e9978271157f2e4405f4ab583e607dc19c821c954300ac7784a498a663da2504d2c5089526167b8866d1f3122fe02d8059087607e459547b984d6089a3cfc10f21f11df60df88bf0d111d462948755260e16dc23b847b080221f42fbd10d0ea1112e0468ea28243229487c880701cb058408e408d8c2202340908087089617da046c77d1542198c0438499011a039455f8571156903963be8aa1010e126472c8d3d0c223a6416b80211cfe127417684fb0a5615245248a9a811b1df45508087093239643088e9905ae127c74b849d08f6001474e8775130a08a411288e3234a0da41ec8a08810f001423a808d09de039444483d9010d1cee17991d282432a84090844b0c2217de73085f71d72175c61186630fee235c15886f90a2517de7438ec9059e0d5c4e7879f1259112e23d86110ce2398474a8e87125a2e0c2948421089504860908aa10c22398423a8477011a06d4277873b0c9e00142fb8229012e469411245f788ea3a1c23b808d036a13bc39d86630fee2ddc75c88d70e8217da39dc62107d6173475c4121954219c43088e6102423a5432784fb08ea11dc310808d000a1cec1148097010e178c2ee473b9d0e14a4167873b1066070a090c611154219c423b847509f6) (q (ReplayFast.packedGroup 6 0x12041df8905005600b48ee8bd901d645fa8eec529084946363d1876aa24b121c553caa721e9368e6d1867d010e3f4a6d1cc871ab117c633f85f09ab335646d14e438fd220ca6d1c0870cfe19f40468fd2869710741a54bb3a65e09c41a6822304522eca6acc0870cfa3f4c67988e8920b473c3e6890498db019c8f946359066215431a81c290d714a42fb886a984b1b8433b446b8a4e10920a8c027005a00ac5ec40b18f9a21f444b848108d6107c1fe4087816201a40328087224902c605880ed02a231b488e8d5918da00ac0168027016203ac0a88c250cea368a6acc0b10f92215463680eb02a235643398675162a3c4c16982a705ea36666438fb89ab331b40a880b10f92215407580871ee23b846cc867102e63e6c16988fd0552398465bc34d265d31b663680b101da03ac65b8027005a00ac7214cb7996e19cc3378c6d016203b404387cd10fa37f4815918d205932de63680b101da05447b24c6d98da009c016802b016203ac5ec4c6d80061ff46368673196e35640588c6d0ce632dc0758f3d02e623f46efcec515b615c265bc0b10f9221540758151010e373c65b8e3098db02c4075815118da009c016802b1b45331616982a898db000c3fe815118da33143358f9b1ab314cc6ac4cc587ea05440438cc50ced31b605887c910aa03ac0a880871b8a31b46ef8cb785a60a9c17a8cb6a34703a479851a19ec603a476f518d890e492a47ec1850f8e072c40f834d02d6089c2db88fc88433ae456d8420816302c48c68c87084146360a880b11f1d461e8c38f930cde42ca8c3c6730cd63e428b2d0ad0ce63e3a897d1650101446e81180e91e65415679880e920413dce09d8f72a0a740ac335902c968719ac7184aa1954219ac33690549543414c33890b282a32a8407580ed02a22d0c7824c538f922e425a1caa101d6054488d8027005a2f62550c1510162461c5508c53016205448c38065168644bc3e48833231a03a47ff83e30cda408a8c6cf110cda0f8c7994aa1804e00b455080e91f4e2b6c7424b43a30e314c0588b4322f52a860138e4b15b62a828c3c0b12236009c016917f9d722b6c7ee511b98a6019416787c91621314e04380b102a238940758dce82a302c40158151223645ec629517d9fbe2b6c75d517ba2fa19c4336917f01da40b48bd902aa2ff45f4336914d22f642aa8bed05101da40028bdc2d722bd45a6317819ea23705440158c5322360b3c8b486710cda457c85d516d845a434a8b4c88122bf08b403290d298a70544629515d9c1219c4718514da15a19c48284f738876017a5a1c0b1010e3dcc7124151805605445a1912f8a662bda88dcb9100ca27c2038c53301fe01c42004b43a25e021c0a8802b223603b416b89cd0cfa2d0a88dc0870162054401582d7139a446a897c1510056021c16889cd224b36f456d867d1bd5446e6dd8adb0cfa37a25fdcebd15b63f820a8c151005602c45fd911b01da3dce85680b10cd63dcc855511ba05a19ac8158f73890e3b661168dc780ca49425fdc151059e019452dc9f116210546058808702a203b47124151820206dc0438dfd1c620b3c5fd8b108247048c33a86711dc9048e76c86731e2902c60a880b114b603a40918c490cea3b82624c0e91e251a7e6e286751b8d048e52d80e90162054427d8123010e3c4c3388c49218e1a7c79e4c49836e3122612c027005a3092058c0b122360544043802b0cfa32dc58a852b1ee51a7e2958af6816306dc88d802b0aae0544043867d189201943e687c3110622b4960869f0a56107c7f480b111b1296e27d812314b5447680086751ec9296e043867d14b5446e0438151223319ac3388673011a2db287bc529084a43ce3e6873e82a313ec0a850ef8a4e4b020a8c12302a143267458adb1f592bde03282d715ed390e7748adb1c85431e013802d1daa03a45ec4ed59daa3a1a74ec48700ca47ca5a1cde115b636d258bcdfd01d2373a52dccab1f52321c13587fb03ee023463a865887c708b48da415182a2431c33c867d07c619ac2948a5b00ca1cfc3e68027162e2d0c66a43e38a52297c39f80650f9a009c21683e31d39431e0a88f958a5200ac7b9d2c1115a3da603287cc9dab2b6c7d441518cf219f40438dfd1c6605446f54e9d899a3b0a74bc7fd109910962168425259939fe1698173148505ee0bd8383071a08926d1ced515b638fa6ccce090cea37726acc2d321e9355e7328adb1eb1354e013802d1cc22b6c7aa4d4d9b622b6c6ea4d4b85321b22538c26b24e1048e53881231a9626164c2866f0cea416a6a5ca710246021c662867d196e19e46648d0919aa149c0328d0d004e2d0a686d1f30f9a11ec456922308ed342679d866f1dc133261508b9b820203ba091c0870cfa048c65b48f19cc219d474a4123998a19e44788cc91736155c68486751f3a048c7704d098cf2417c0918f1299932ac433a8b6c9737331458a873b17352c5658a8f9a91e319e433e84871992019466a852711e210b48f94cd59fd2048c85f4cc98cfa3324293840111e221f42ab8bd9085a018c3e64cc9a4da3cf2662c6730cd602345584cb79bba37ac643c26b044607240f94c6d8ce63772629c1b7010e312633e8e091bd619b40464c47a1de0aa2621c52b258130967758adb1c892fee33e8493177a01944f88bd99de62b6c7264bc18f4609ac5d04ad995b2) (ReplayFast.packedGroup 6 0x2941d1926d084702948bd43a3814a02c404389850c1a12c439b84290906108c1d140a5813a029430790c69ab33bf40758ffe95433c1c075911a8c1f0294058860f01d22a846ac866d1e252a8605880a50c1e03a404e841d0a52377c34f840109063b8c5508b169bbf02c40528ed50c1d356605880a50c1e03a479d4aa19bbe2af234fc87921fa1bd2307c09d010e1a7c6ac860f0cda493c787469f813a021c80b8529013a48448294123813a414c04e808724464062052c0b10d3e496c091927b01da2a8437080a4a4f70274307866d2001183e04e860f2005496e34f8123005602c492d80ed23f62e26299806d15ee1f1c00191f31712389292dc123005602c404e90530a6601b457b87c7000647cc6fe8b89900220ac5c44d599ab219c433690329ab3400c33590048d3f2954091460f8cda40aa091cbbd010e0274058901722fe1b8430740b1813a021c20e80b124b603b40748d5923423b742e3806d024611bc23684b309021214308869e8247223444990df21fa30e409192778a56140a6acc0b124b63564936c0ed1f1d35666ac85c70aae01b492d80b1083a14148cd88a709662244308846d090a3772933c48124c714cc8f9525b816245ee04e8f64962712048a540b1813a2c4c05890c7a18e41560769054a18f02749254f099e1203ac8124c439e0203ac80a40b1962602c43388c4301d2431c8bd5253890a434492c846ca18f027479e90c7157945ee5898c431dab03a49294c43816219c404e80871885366603684b3137e4c62621d0171b3240b2589c0b10ce20fd476a8c4324b60296076802b013a10748bd90ad1c4a0b5c58980a4a4b7310c76a80ed010e423a621ced5016219c452a860f8056021c20e909b0a56310c57b860ea4af0eac0cf4ed5994a02c43389257005601b43e48833013a46d4114822304ae2c2c33e8ed4a4af0274816524f9dfa03ac7ff8d99957a10b4215919a816302c46cc8c49013a02c46cc90009e1f3c3c0748ffc9bbf009c0524d999b32377c07680e914c23cc26efc481013a377c925d05523fb03ac7824ddf813a18ec013802d1da936660438ca519ab03a47944ca5813a021c80b4b1389662e1a214c557162502c633f80b124962db2058c429005601b4058460f915a26fc3074bbd813a021c84780ed202d183e3088e1c885300ac33f80870cfa329407684291776183c65e88e91f692eee67788e91fa1183e29392c10c1e228a214c0ed010e1074917908f0852019403480a5177a2eea652c67d013a021c65388e91f49300e14c924e93e30d9411344218cc647f204ec421013a27c44c24bd984e232924f8c9f10cea19fc33e842116e3319c4748f5493e319f4210809d1b323dc2210c9f108422dc45ec866d18052f665b889f1013a3c4c075905096e31d54210809d010e2dc4295850317b219b42e3909897b3171c8244b719bbe108666a8b9116e227c421049cf84520d344e7442189262f64075842096e3335429582d116be1d544018b70a4a7021c7944bd98cfa2f62928c8c9084e11ba66accd524a219c42b8525199aa02745b64cd5a4a219c40ed89f10cf2335479e5251813a19fc0db924b998623a26efc09d1101329611380bf069a3292440c88114b719c433690ba93e327c41688ddf00da296a88cc34d0bd74cbc2f54ddf93e2021c5c8867d09263f4c56d8eae93e327c488c4b0b89661bfa4f8cb0b16be27c40358dde961702745855119810e027491748e991d20232585c6790cfa19c45859118a45f426c33890489f0f3e1c337867321413e1e7c3866b1f113e6e7cd866f1a1203ac8554f9b9a1203ac7c744b1896219bc3358f9aa42b482c3398f2d01d6424a905cf8301d63b728fbd16501d6471e77086731e7946667c2867321353d0e8fd80eb1dc73cec3358f3c9aa73ca4075908e835706a40d580f8965b3f9c3358fe8920b05bc2db8512887f46642ae44298a5243ca211c66b0cde18346ee818f24fa12cc13882e88747063c25784b31b4a38bc52b8ec282a3461c07581510cde19ac7724151a30e03ac43586731e85027621183a3120a10fc337866b02a23e3c7cd80eb0a6602747704151887e19ac21183a3120a10a416791fb01d6054479e806d0f922dac5968634887f108c1d18905087e12c4299809d180742ac0758f3a90d73e440758ee2813b01b4169802b0a9627c400188df10aa1ff437586e9054e0aa407f80fd05f20d5c04e91c7051112c690a8f98887f108c1d1890510d610a629982cf172217dc401887b112a237c07f80fd08520ffc20086eb0dd206a421f87b3066a47dc0a288111026300c969828909622672435c2cf23f603ac0a8806d0f922dac31a8fe705ea3cea1eac53307a9056e07f815b0551108e4828087000a45fc306853305a617dc5c8887d100610a41ff80fd087604ec6cb805b21ea124c70e80d71d5d0e8e905886b084619bc1d18d531579108e435866b0cde482c29484231f3521ae905886b244714a4908c425157921ae9058529120a48547cc8423a4221d54211886aa42b19cc85d52118bee2d7c98787c8a4172414043917f0746183684c866f1f090e8e16985290bee1d544358b5f10fa237c9a593070a0210f440184010dd218342f383a301f947ee855866b215947de03689f0a3bb00ac56a517fa13219ac84d514b80da171c8a58da38a4e4742482cda300da)))) (q (q (ReplayFast.packedGroup 6 0x23a2308ccff07950cce21d8aac81c7038c03689110a4e4d3c199861110c619bc043933b00523d3c5938e54955f2abc9a1534f9222149c30880e31b462b5445180290ffa20ac86f840108f6120c25c8deaa69300a456a491181c601b44884a0f94562d7a488c3330c22218c33580e3010e24447e58e79141e2c9a488c5c7010e00a43e387c521fa2244488907c941f0ccc30888630cd613ec08080871f961ef4507533f869a29fc6ea533b810e265c7bc5325890610028d9c5fd0bb5370629389968c23370429480e30c224d0c25791b28c23038c2948dc115aa008c431866f09f604040438da31146437c200848301de18447084dc181c601b499d932510c619ac3378dc101c54cee99285290046265a992c52910c619ac0718087264a2b6c753532580462b526e0cadb23ae120c1748dc096df2dbc155446790f643fc233528f94562daa526ca4d0801218e4319325268612bc94780e291f70b4c9814863a67619cc199886309f6149c47d8087210604043de51b38b8e46cc6d153198b8e4c6299dd3250666038c4318101266600a43de9335984e23a473b53338b8e01b4991c7cd263322b444b89119192153c488530f8b8e46cc983530381fa042415352c980d6008c53bc7cd115a225c2e38bb4932f1f3478748c58af20e7626788aa8667008c07182b38a522b52071c0e3036e218c1598f870a4e19bc043906926860ccc2688eb08667038c0db886305663e1c293866f010e4b2483442b3856619bc27d810111890ace04386730cde218c8418a770566218c043866f0ce64c0c84140e381c6218c1998ed5073a3e1c72e8527164d0e7607183331daa218c4cb839d164d2ce62948b26932f3ac433585291d663c3c16b880521ea0ba46dc46af85a22b421e1c2d721e90cce07192c90666218c1cec52722fd0dee80d866b20310cce76a80e28567133475240e3810e4c3c83380871ef213ec1fa932310c64c6433585490a52184433190c714ee0b5c6ac933f106623742ec91b50dd61ba4114837b0f660ccc1128223056e0acc35780e3164a2a7c59c8997073a0f0a991d323010e402c27d8087264a19ac5d793331bb2396c0328adb1a1a00a47a75333810e35645c8907ca64b218c98c53238a4e218c0439319263f19ac83e5319810e41ea987c0872596419a985cf7d0ea2403a981c52725b54bee6ac8b90a5db01946dc517b810e3a7c56d8fc290c72984080886325da45ec978c7bd1d5d45ee431917aa5a708b496952eda5da4bbe29492c8a5db008c431808720ce4b8e0359224a5a70194897c48702e644bc20047018e021daa431ced510c545be243806323e5218e431852902024b6c2c68c871259218e080916f25a61b84294808725b618442c68e5b10c644946db52df805247ca969c1010a52021c2c692d30ce64b6c75352d38202163433f83f50ad24b4a96dc02300d206143e391f3103e11ec23b84750b6e12bc0b79147a28e1bfa969c92d259714a46ef52c997463c3a963c16f069a1eba95fc3f50cfe438a95ec08720154ac624091d6a54b02343de8e6a814b31dc0528e6aa533035c048529585d236d2946cc5707963d82944c023175949ee0348e80a4db021c01180291d022b6c7d14b2789a24d0a14dcafb09a209dc53e89ab24b60a6c593525b95f6134413b8a7d13562c9c02a8434a49f05bc08982aaa48312048d0523b903e05ba911c673010e321c7e5521184ae1fba8ebc423155a223421d91d6a34301ac926517b810e419a8bac01d1a8945ae0c29174918b13141e5913d08ea22ac21a83e50c9a196c462916b225a16128b2c4c50796197c65092c6a23b131c5129292a1c713141e584750caa197c0d881b5161e12b2863c08720f93c3e456887d144d33561508cd4945714a45154efd854203ba76bc4cd1cb53b562628a5e9bbf008c5994d5990f643fc684c40109be140a66ac4fb1735329657d827714fa134459180be989319fc5dec3f501192e8e0118542811b0014474923b01192b3e3de8c0f07952b060b18504917323a426283e524662bd243fc10110fe1634496487f8cfe0fd42b447bd89a24cbc57d8271017e0eac999479b810e1dfe7bc8c6707951cde0438fc715b63a8a2c6c4cd159d15a604388e9011a197c5608ce88853153c8df434b8dfa4d220c7c5691171048e37e92cf0a89029696584c70f7902766ac80ed1745021e04e818f014a19d404381b718924472043c18f024603b40748f31024603a40c780a50cde3cec5308087031e3354091c18f013a492c052866f02462984652418f814a19d40c7834b085203b48284429813a0d2c05283a3836e44721a5c18f014a19bc1a583a301da42aa1d1c09d014a19bc815834b869601b41d180ed0902063c01580a5036e498c8b243a38696120401580a50ce6027403691f30a6640b21a5cbbd031f02940db834b130a0d2c08080a50cea06dc043841d209201b42e3858d031e229c87e84af09662244478846d090a382443f91c31b050d2e2ab802b014a06dc043834b0a5226c4306434b8746155c08080a50ce6021c3bf8737085212042438d971c3a0d2c11e87af1d5e26941a68069030a45cc84f47378aae490484d460f80da171c87143a3814a19cc33781b7013a021c88e83a32055108e036879a874740b458990168163468407580ed1dad02961d180a50162108c0748d088747) (q (ReplayFast.packedGroup 6 0x3cc1138119069a153c482487f910e27dc43f83f522ca0294306487f93ee221c0a680ed014a2b6c43f8e631cba395c606866b172a26a49498d5711a636c40bd84c309760b4c0b9834b148521fe56d887f0a661b844ba802301da0294080935b024e3d84034818505a64c7454f850b154521fe01180a515b603b40808f8700d206149ad89a925b623f43e180f701e6201c43f81191396153c12c843693ef221c04389f70cde19cc84190690a664b6c9ae49f7814a021c7ba8c5f1ef60cb43358e5b024e3df2443cc87110d27960e48222910f27dc4f2473d8e7a221c22449f78cfe0fd445c808c93cb321c4f248fb90ae23ea4f2c67f014a021c62f88e88be3286c8c3437b9a0a0f2c849414d86f62794071814d020217c407180a51ea619bc7ef8481234205324f7ca1b23e6120c71349e5990e029407189cd98ca1fc21bdc14d014a038c1fa837b014a038c643886398ca0f2c7c1437b9ea63f4433790e2829b038c0438fc501c6021c0528c871eed049e29992da814b053401489cd01c6029409380ed171105364e680e3014a0dec09380ed036e0b5c299806d14de218c56d8de9029a1cdc6b548638dc203b443149cd824e01b407180a506f62734076810113ca00a450d91fa93cb273407681b717f619fc8be49cd81da2b3a484c2d70a6629ba39bc13d0e6e470a467c6e1223a218e1748dba824f049c07180a506f603b4431908e81670014112822311da0d6c32786510aba035c05989ee90c703b4225d11d1d710ed623d8069000a218a1bdc02300d21f244198127076a0dec9ac822923690ed609380a501da038c1bd924123f50dee05280ed01c627348474127814a03b45c340a5836e0dec22588cf1892029401482d70a66049c57b806d13ca44746fc814d121235e20a6c6e1036e0fd400280d713ee11ec04982450ced029662488cf1766112c1bd81b70202198c00280a500da0b5c2998127003a29bc4f28ca51bc2359406b89f708f62e2c04886450c9e17fc30283b5029a10c42894a6f89062a9a4fbc53305ae00145558a6f027627da4f2c6e12529049e2998af70a660b5c00287c90f9a000c8f9883310fa1ff423d85d907fe03f425c81f9087604ec09e8d32814b3124467837b0dc206dc5d9897508960b5c2998127223a029457b9294824f3a0c7d28ca706590296080911d014a304c9ad9293098612ec1a58a9f021e04440818b25166a049c4f24c4988960dec0118ba300d221f462480030ffa1f24419800505ae14cc57b85d923e60ffc07e81f903fa11ec21d813b097234ce02f8d329893008c03480030ffa1f2441987c3174621f40c288cf08960dec00282d70a6617641ff80fd03f210ec09d813d10fe017c6b248cf88960dec37081b7010e0b5c299917b15ee31246fb806900da3a048038adb119e3e8c6bb890983fa04f4484517b889649b2624c533010e2bdc8f987c9000637dc23d88330ffa12e25d9c0e308964082431c093012e03040b880ad08ca05aa3e0d10d10ae1f02225c37b10c6112a59bc50f0a122cda5ccc6e1036e25d45c8880305a244741748bef07aa14cc949843b01fe130c25d843702ba0d2c2878b3690c7218c5c8880302021ef416886e1036e14cc87a82e91b7917c63de8e72889717c41bd81b710c62e6401482f518a62de4032806d045229a42254b9990c62e4440186af10fa0b440db808726ba14cc87a840108f62e648bd806d18a64c0c426882b097238425ccc08708c62e542258adb1bc92e1e0718acf810e41c22f8c37b0dc206dc2f84863804615a60348c5286f715a41bd802910c62b3c8298e87223a4d5480b4acf8ad24af2431c569257a2b3c829437b82020fd443181b70ad20dec864866b254a19ac0db88b901490dee4318569004601a40c287c90f8620cc4e68b8706f64d6411481bf03f221fc7d6866b1f552e1e4e688630ad206dc9208c491f49218e2b481b7010e3e8c8078ca310c52b3e9209017139b01a401189cd25b603dc47e45698ad22b3c31a806900da04043de8bbd1d5d18d617a80290f9218d2567c2f5005218d43e4806d00d201940db844b05ea2eca46bc0870cc6338c8408e1120fe2e642eb88d708f6144c28e84008897021c74f844b1b6d18d616786348e6f200407e4569959e2e6c2b4873702022e1c3de8e770cd639e25c3cacf173615a439b81b715b64cd43358c2b0fe12c9e761866b1d892b3e5cd85690e6e0b3c5678b27170d4d7e2408a30970f04043de8e7100da12045188b10964f2b3c5c349a9a5d60b9c99489a8959f04045cd85690e6e2b3c5938568a6b706bc0cd826706d52ef64f583ca964f19fc5934b878cfe06dc5de480f88f6203a39bc06900461f241678b6b139a434c5c38635045212bc17c873726b301a401187c7103e06141128223069a095c0b786ff08ca4682908c257015521fe0fa81f305e6484239bc8ab0ae63f622b4c73710fe01b404380230f9215a45b5935a8ad319fc0db83f50ad1431e1a681ca8ad3021c2b48fc690ff4d6443f935d0cd6431a9aec0871f922b6c752487f836e4d6443f917aa6b73f2c3358fc8a6b3008c04382cf26b227347e1535980d2008c9abc7c916d54c7e98f907aa6ab01b450d5353898a22aa8bec7bd1ce6307c4744bfb97f619ac8be5351a122447475d534f80461f2299dcc8907952c9e0db88b8922322e45dd48638cd6) (ReplayFast.packedGroup 6 0x344261926504b307d412c81368697042405980eb0cfe01c445c8c33079506261a58400821302cc03881890a660b4c892810906f603ac1ee80e310ae337c15482f3069a08943d781c903ea379a1eecc871fa10dee6438eee831302cc0848673190e3f5a084c0b30cfe01c4084818901c617dc7a88c6311d1062633f8bba821319fc0758eef187a23a2059c67f07ea042487181090ce606dc059867f07ea062429982d3224a0dec012801f07ba038c225c85703d6337a1eec0051c363ab46ca823d15e6035c4768609161d0dee08481b70ce6062429982d30166423c0ad8a9a831301c490a852901c64d0c2688eb3024f00942a14109854202cc0938025021244740c486e10a660b4c176912507ba233c3a88db08313112c3a8879a8213049c01280b30cfe0fd4612908f14562d7c0848e5c824f049c0598bbd0f921f340718b5f029b31941e54127854202cc0778071024e14cc169814d02b6482c1ea843b0cf6034484a415b9456038c42a880502b505360388c53132e482a093c0b3211e283c8cc410980e22ce490a40e38a523c3a059c1db0cfe01c433183f501d602cc29982d3224a038c28482f305ee438c0758dcb1e5e08f42b9873504461ac445540e3816603ac03880e3004a07ac0f28cdf109a20ac5b287bd1c7d038e059853301d601c4071911d021201a45cc8e3e8213000c86f84ba81c70a8405986e105da0b4c299912501d613ec038920b1b96314c03487bd07b902ce27d867f00e20fd405981b721c64852059c0b3004a03ac07140b381d602cc03480e3a5e2447472640b381d61f245af8ee0814b30c41e5407181660294339866f00e2038c043810911f618dc036853309024b7c0a680ed24da47ca084c0a50cde01c4043907b0166120403680a500e20424911888724c5042605980a50ce601c404382f506f641f2059c07101c6021c83881270052021c07180710166029433788fb0ce618dc2998e9d01da401c6fb92db093a3a02059c0a50cde01c4043907b024e0bd415080710202021c07780b30a660b4c66f912510aa213443d88bd0dd61dd433d88d720cd02ce080812705ea00a4052867300e2021c83588750b1a3a9a052c071010e02947bc4071831201c405980ed014a04247a582e998ae1fc2084c189024e22dc03880b301da029403688d30dc214cc16982ed14de23640118d4d05d22b6c7ab933f021123660c4812700da02cc2a5931d10fa0ffc21d8b37086d234e0c488b700e20294431c1dd0cd631bc3f88f5883bb31ac4748f568313218c01488b700e202cc07680a5000a06247b3854b0cd621f4524840107fe11ec241843b03ba375a0c4c2f5005222dc0528189096122de45b80a500e219fc5b848b78be2218e05280b301da01c4014928d05ea06243cdc79b2331062629982d319be213c42a8807100621ec3e480ff07fe055421d9219023901c603888630ce619bc0c483c5990e3fba0c4c0b310c601c4093818905a614cc337806d14de2b64002809b004606143e3931d1002207c0b780fd069a04ec09e82250f5e08d46f683c51a6d062633780ed190e3eaa038c0710052218c052818905ea12c466f85ef10a9062605980ed0cde218c815413f85ea349a038c02910c619cc33780a5116e0bd40388f87223a21d476540718a660b4c66f884f10aa2134403880310f61f2445e80ff01fa06ac20083ff00e21bac2fa813f087613743d9848b086e22642a7886d0312047245bc8630ce619bc05980ed20664064299911d25b63a22431c863024e12048d088b70ce6236245bc8b710c6049c4439354916f218c0938481016603b48d0867321924d544698adb1d0d218e2f881010166076c43182f50a1219bc05283f521c6466243ac069030a4b6c3e388fd101203cc08b450981da14cc1698cdf10aa213443d88bd08020ffc375843b0d0210d421b92b50a1215cc1918b4c90c719cc33780b301da0fd443190e32035218e29980b3005219bc0768101000a0fd487187bd1d0601a40c2916f0f8e47cc6fc881f08f608f43d78097069a05c40b445f180524d52059ccc901650dee2998cdf10ea4832059c14d0052029407180050166218c036854b0be24d5443e85331f2210041ff847b090610ec6ed81dd916e10d2059c14d00520294071800507ea19bc0ee9187204614cc1bd846300da27bc8f9823d0f5e11ec0598097069a3aec0b8818503950dee071935125b642420eec14d00524d5433980e306f60fd433985490a6607740718eb9223a423a0eec14d0052040404d8ba3030a01a443e87c707fe202421d8435086e12bc2a78bff0dfe047412b81dd13ca2a1a482c2f5240d23ee80680ed20e518de80780ed20e90426154885510ae200c3e4863701fa14240818109153e2c8c59248d39f52221e299920d10fa201447d487f8a660b4c904920c897747cc1a5c3ff08f610ec23b850f086d049e043887f069619cc093866f1fde3f247ea8533223a4b6c73b4127869621fc0a68101024e12ec95f92f0897719cc07680871f9639bc7e18fa30a66127416991251bc9049e1a5867310fe05340768023024e4afc7d28fd700d2061416985330f8a449498e881d258e379a093c34b0ce621fc0438fcb024e3f0a1a5c87f029a029404386631e9e3d4462a911d2526395425784c30976008c96d8069030a1bfc1a587c50f8623f412b881d100e))) (q (ReplayFast.packedGroup 6 0x3bc74e822f19ee4ab470f480f8cf64072357c23d03b1184650b88aa87ab0f541e584b7144a009460643d5816214a4052934309a20f5472e414d8b9611b2058c80f0c22203c01b80b1029a423c9aa80051fba1abc652801b1d7105364078f8e8163203c308814d101e468c058486d80d600945c740b1829a203c6a980b110d719ec857414d901e053443583cb096e28940118c1e896f13145de8435096e11d2435c005006e21b4357801d10d521b6014886ba11e12045c7806b02123ae20c5c70d03161c22360c70d0e121e242a246af99fe3f744318d9e829b0404407814d1f0612044358b8f0d5e1b0400e925b1ac121ae03581091cbd218e8de92710412111c0fa81d7051a0ebc97582ee901f00dc2fa880e902b0f4c1f08320901f203c075803700123ca4409c5090a2219a2408c48100da47c2407c4c3101e03ac01b80090f7a19a428886cf0a12426c6798eaf0a664ab40118e9d1c39203e7c28f9d090201b433d8b8f1eaa008c6528e60821f05bc08782aa8f6b4ab411e8a00821304243de437b8e1e1c1c1a18b5282eb05d41bd479b97463bc23aac01b0a850dee1bd8a1c8d833b7c0148f528d5f3b7c0118e5e8c6f02c48134259806e002433486d105761b6c8e98fe51fc2172c2998a4c819709640658175143a18bc932460d825a474a2fac0090cd214449a9459f801219a2284c48100da4582261c037001212ee36a8668893b00dc1e2c00922cd02c624080b081674ab470040b180da4584046c57f0ae603ba038c02522dd00de038808d01d2021c01b8f1c811b00dc043900b006e021c04680eb01624c7c059907105a614cc0388b110eaa200c9838da301fe05740af8122816303ac05883c5006e021c2fb875110fa30e483343c5806e2b3a058c087006e0cc416980eb016214a4892849d078a384224ec087006e3de2198cf790ce641f2059c087006e023407580b30662118c294807107ea127433786732106152416983c51c2605ec0b980651486048c0e78d02893b021c01b808d01d602cc198852907ea3dec3358baf05da15249858dd902f639fa198c529066112361698f7c866300dc04383310cde19cc834908305a629bc1e28e12866300dc0438f7b1eea19ac7be82d314de07746ec40b39eee19bc83940b1810e00dc7bb867320ea14cc1699125078a383a052c5c700da1204526408d806e01c40438f1c806f023401b806d00d22ef40584037811a03a4059848d0a5212742468529011a03a405280b300e2414c16b803682eb287412c80b5019505162bf8afa816303a405981091d05023605280b300e202340588ee30a660b5c1ee80378976038c5158997100a443446e80ff01fa43d48da86e902ea0cc401b827f0b3e051446188108163023405880ed016601c4036806500d2130c2948509223a393c5d78dae8a1301c405980ed098639247958aaf1b95130e88d8289175e373225dc0a50bb211fe88680e2811b02349588ed500e23ca2046c0b101da01c461f83cb016202cc038828926aa0294038867f01da06dc1fa87bd1c9600940468ef0816302cc03891fd01dd029623f80b300e2029407480b10a5212ec3379343095e3b549879018897701c4059847f014a03a40588529268612bc25d930f1ec112ee03880b308fe02940748ed5016302c43378aa0814b11fc0598071097614a4052866f268612bc261930f1e55130e03880b308fe3b5425d40a580e202cc23f84bb0a524d0c257930f00e2029225dc0b10cde3c1c076911a88ff11fc07480b3091a14a424ed2b12686131480b448d816601c41ee447f816601c48e3853307ba4ac42468f2887bb415492543d580d200944cb42899e0203b479341898cc615fc39840a5814a3b720adc5290fb50546257930e8167056c2998151059e062433f80b300da01c41ea8ad1172210ec44b887d11be200c973843508021bac37480fd01fe12bc23f859f066a05140ba899d0d8220420adc071031219fc0a882cf07b905463318009031249e433f80b300e2054429982d302b629bc0ee8dc501d6376a0eec00514fe09141444151831219ac331800924f219fc059806d00e2054429489972686218c26880251cc906261fa8189036e30940ee8189059e01c41eecad101c63d0a0eec189016601b49af8b5e831302cc03881890a660b4c53781dd02b621ac1e28e2701d637421e2c005047a1ebc144c34d05522154401887b01fe203c20041dd85a614cc036848110fe4834526887d02be4a020c4c0710512054429480e3268613440c4812703ba19cc1e24289816601c495891f683570c1c43741238a660b4c1548855109a200c43d92e7117a43d407e80ff07fe100437481770b3a13741ee40b3824602cc07185f71daa18320adca2b11ba038c42b88050a5201c4169923f0dd2056c2c98a9b01fa03fc15483350b3e057c14493071202228c40990df25ca05120c4ce630ce63b2a091c0b3093a0a8403883f509761b8429982d31f3606dc3578b9107aa0bb443e88df100610ec0c484010dd206ac87a80fd01fe10dc09180ef09ba17d424587b50b3e233c0958899153e063443644bb816601c47a1449d80e2354a1eec335028a122c44d881486f70dec0654259863615fc12c80d086970d34155410989a209c457d812b017d02ce084867f07ea438c0848ed5016604241a5867f12224cea1bdc31b0afe) (q (ReplayFast.packedGroup 6 0x1b841698cdf0a920bb442a8b25100643fc09480ff260e056454f46198c322d92405c559101643fc47646ef80d218361ab890483bb077433d82850dde3e720eeca0f0c1a1bbc0588f570a520a8401b800903ba3d648ce8f5d06ae172496888a71146207486f91051baa091453f88e306d21e3c63c86a883bb02c47ab852905a6038c0ee880521ea375256cc0092601144638787090dfa1442567c55905f21f1c8df880910a604740b291f88c1b1bbc142928f0c1a3b54567460d8a520a842e393071146437c1ff843b0c1a10da567cc630fe12b06004919c955f149c3e08f0e955745c488247678f0e1c3a377c6ef054200dc1fa876713d92a9e004886d047e27fc1e983db044a23841b447678796131487183d307b644f411f82250ece0da23f7c1850fdd046e00e813d02352a863ae86a88ddf2a841428aa7054202c437790a30cf63f52553c52915420a1415080b1006e001455386ef0b8e27bc9838483115a215c555923d058e076411e8e2e955702c485e46ef806e0fd4004800510da08fc37789fe954f14a401b800513de120c553886d047e28045f44aa7816200dc00287b51bd91bbe33486550cbe076450084a90dde1aa2551c5db01310abe1e983db055d2a8654b80b1113212bc9879098953b006c9994a9b80ce1f224ffc00513fd2a5e11f90e4950f0b3c1538a6f90ae038a4ffc86d047e0f6c1f089fe949301b40348eac946319542ee4a27830a05ba142ccc9050927de11f81d893eb120c5c749ef8b8e46b421149e580da17d2482c029120926a600e920f0f8e46fc4cbc81d10a6493a2fac5f52685248e24183f8922b171499149118a4e289a142c91501a210ec50e84af12220a1401b80090cd21b4c36590b1098a0b3c568889710fa26741ff8533212524564888285016200dc0048f33078a3ce49938f3505a20d5c8768855109a214441588f5038608a448a86bd1e4d24562e5806d14621d5c23d87730d512446507828491f722c42b045998a4e1662442cad11159204e16785290b250a16058803700123bf4068843b050a19a436986cb10260d5c47d8037110a34144368f9291f722148594813806e3e5c687886d21690a1677e80d1087628742578037001219a436986cb098a02c440988fb06ae172429493070b26229c16382d3103a2244882899d1c3e0a147c448fb806e4c3c7c68cfd10d9204e294881325a2164c4538891133a0b4c8504813a14a204c862486d800a08fc94343338666204a40ac01b1ae5204e29391091b4517861e9865507b60da42f047bd8b8e3f6a31bc2d30b2517d62e284af235d14462d585448987409c0748f36896f3bc40748fa681973cbc074901c816300dc05885f5019602c401b80090d7a0f2c26280e9113232a2058c0b10196144407684b71f4a203c26180b08a2300dc00488130161096616b8a9c8163144425b8259006e00240588fd10cf6448484a40b18a2212dc12c80b101c6443400480370cd21b5c36882bd044a08a48da8fd70be319ec8534511896e096406590151f4a226407184d1024e3a0a12cc51101d201b49588481021217c412c886d1c95144695880cb1f4e19ec31b44b7819619fc01b881523a61fc4074812d0a12329a065c8fb001200dc0658aff01d602c416787bd0bea19a456885110daa1b3c43e8811086e12dc21d83ff0a6619ec7eb48fb806e032c075867f102912de8548f2f1d6a0d5c0118069121905d62948d08819702c416780cb02ea447456880e3079612dc99d8025183d05d6065891102ea02c41678ad11022425433d8fd0902321f444b881082eb032c15080ef01620b3c01b80090afe0344284843b22ce05d484b83570552213445e871913ea424a0bac0b1059e14a407181c70b26215c30c8fda81970a8401b8175054223ec07780cb0c1a1fc42848cee902b474c4ad82bb1029244607185f7016123ee94780b082eb002435e817511f517c62f892411ce520568e9826b0fe2205439491950d6924061ab91f891fb131c45548fb898a22ac306c60d102923b65609180911301a4011818511121f1a40ac7f1102a474a474c5c906ae23760348023030a48ec3e348d399f223a2059ccb5016521c67d780e91df10f56291851f10e102c60588ed507a92226404811c8faf44e48b38f6a8c031804302888887ab02c41ea87d72562234c46e48e9a55a388246ec0370a5221d46f38c85255921d601b800500ca21d246cc559237d235e2ac892323f1234e67987f0919f0da404c48639942218a461cfeb22ce3fb23ebc0b10a5202943eb47d99eb61b2c7ac47d787aa318c3f88f5087ab0f5495f87d683271e840c987d912292266294934290eb44945ac912e8d7b13141e588ab0cd2285c326865b0d7921be2578a1c8faf21bc1ea80b10a52029443a88990a5219ec79480e9203a407c06887d725a122e60349230913321d429480a5006e19ec0048887910e03a48b3901c910f459c79748758a524d0c05284fb0542038c077812710ea226496888a30cf6437c44388b78c7a0ffa44cc4d11d6d21d629480a510e9221e2688eb490eb038c42b88050a5200dc004867b10ea0b4c66f82a901fe07ac54b487f8a4e45ba029c2c700a607b243ac66911c21b4c853486f87aa02c42f8886f0a4e00a408084fb006e03bc74e867b001219a436b824f047a3882437c029020213ec01b80090a52) (ReplayFast.packedGroup 6 0x2401b80cf0ac23d3c27d919d1efa474c17981288ac319f429481770ac2171c0528ad5260e009400f88a3115a20ac86f885708024c3423d84831ef6396c6ae8a5d1bb115863d08529016605dc66d8cd71eea0b3c56888ad10fa4c1c280840107fe16fc2dc84dd0b1e212c458867b0ac11e860bb8a5f0ea20de476b4639805a22a224ec2eb03ad0bfe89e87610d650826134820905fe07c419b81d6888f033c01b8ac086df1dcc11486a885ff46f46508209088e08d41b740b3893a02cc2938639019e00dc00486790cd21b3485f41218056155c17c8acf0242059c0b18b4123f10486015855702421412059ccd50165039643690a2816718e496088ad01ca00ac0678037001219e48b387d722723da405940e581ca18e401592c1115a26fc3e682ff001200dc06791670cf227ac89c832d1d190bfe31c92c1115a26fc072802b258222b43e68009006e033c8b3867913d619a417f86cd065a3b3a072c0e50c721a0633c849d019e00dc004867d22723eba072c6390056155c2808a51114a201c34088d705f20392340c49d0c7229440348557005626c4080867d164518e60048037019e33540bb9139201517ce7a78c83255a379225cc67b20d9127624e80ce891716843984273863209cc0fb42af8b8a0aba21ecf5b1fe23264436439f9fce121c6f5436f86de0bba17fd0ef0f8222b215dc52725f50abe62d920c84b714a4016932d1661033e15d8903019d05f62128ad4819f05f406782bb006e096c7ae8c9d055e14a47f98875255a37ca100c87d115a34220bec17d019e0aec100817d05170b3c2948ad10e7d096e33e817c840319f47d8417d819e05dc01b82bb02fa3e04157908719da14a443a92ad1c3105f606782bb02ee404c0be8fcf16d621ec87f81750c224c1a0bec0cf057605dc80982cf006e002433d908d0e322b4484588ad10fa368c0ba906e819f05f40678899057608042e48037000a14a498388ad0cfa10947b48de10f6a3d2a100c5c9006e00240db82010a524c1c45188ad0cf219f421287fd1056437c7b4887108021c6423d84b8840304042ab802b25c222b42a589bf0cfa3e942c68e6a82fb0aec48140cf8576240c4098a6b11322c444f283570b9214a49838593114a229c45188ad05960b3440e88f521be215c4df91050eb20aac1cf83570b92449c3d9867907fe100417f8425088210f42f9885f10ba242c42d8ad502fa227441e8849121e033c245820104b61e8434386810c720a2c4334a6b8cfa22624f2c3570b9227942ab8a6b0a0a22b401581010a9626fc01b80090e322c8e7ec858d1cf52c4658885270c6d2c4644c88130cfa0aec01b8f59192a14a415792ad1fde21d46f74ae38cf64042481d1d30ff609ac4818226941f29f44d58c7519cd1966961865893cb0be45714903874e0da235fc4710d7e177244cc2bb11310abe436823f055d22662e49307114e20742948177006e001480583571026164c8828f79058e1abc708484381d20a84626828510da3b9a405c6d713d91e0e671907b10da3de215dc0370012448415d46118b92171c83742bb8c2200dc15d475d8a52343215dc00923a60aec334471b8b9241ba308c52902ee03a415086110e3619ec3ae8f23019600b456a475d8a5205dc014867d15aa41b238dc6110a5205dc150871b10e23f348ee8fd88e3705dc38d80e90eb91c6e2948177006e00242ac8501115a19e433482bd17464cbc7374611806e002452f84af0cd20af411382570c221c6c99780e90f060de4728478382ee19f437f8ea88e3719ec30843798a520de2308c037001219a415e80e90542184423d84770b6e4c1c456871b10e22e8c9978e7a8e3703a452f84fb006e002433482bd044e1ac41fa86d10a920aec29481770b0e1c6c3aec6791dd91c6e2ac8b4b0e362e7a0bbc4fb02ed18462948b83080221e487e86110ab24b4477d4611a5a23fe21e1c28515b23d1a1bcc02516650ba60328d0c849f00a440587c882ef00dc004817701d21af40bb80e9001200dc89c824f0cd21b4415e822504520ba4071910d113212bc11382570a521bfc0848379236a3acc4f28ed086f339a44f28e5c85d3038c88682e9236a056c79642e982b63b72127c009006e05dc07486bd006e05dc1748009047e093c33442e9962202c4071810902b62c8a0bbc1dd02ee0ba430884c505d30424174806902b6329c07187cd004a1fc47d242e982b63a0a0bbc529141e077401b83f5001246742a489ff01c620140bb911d0ebe08c403487cd05d200947d68f4b07863782174c9ff05d20de487a82d719661fc21bccbeb0fe108c67458e57078636d20bbc009006e4674071910d100a0bb43a685290cd202c40ad8f6120360b5c2ec91b521ea03fc13f822906f205dc118822510861d744818783167512e67d68f4b09723782592cb251d15283e0ee80b1141e14a40588037001201b41999033233a17d481b4b259cae12e46da4b2397463ac2588c0e90162056c7954af38a4e17d254bc01f1a75118627c8460941f32bc1e59018850b40d40748f4483bb0a140ee49cd804623b603587c883bb23b40ee8fdd0bcb474c13582f30bca088a476c0370162077447689cd006e02c40ee88ed152e42aa288c7870a210a160ee828510d51d7e1228a7f1166127c3af86a891db32247ef886d1ea5077650781dc82530a84077852907ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b40fd42e981ca419c7e3908100da18320bbc0e502ee0394293906726923f1a0bbd06b1f963a9c0368cb712090396072817725de447461187f082ef4b2c0bb4273869a1ee20bbc17701ca04041508a0f0fed05de072817725de09cc88e83f10166002c730800f002635146de8529003a0ba2184c4c5086909ce1e1910d10ae096a07dc80101f505de072812902ee09cc03480651cb636dc11e90e484e703940bb827300461d72139c12907e202cc27d8e5b04e6343495788ee84e70074005800f1a7d05de072812907e20a8415d817700d201947538db7264e09ac3fd86a10872089c36486b5254e2d9a0bbc0e5025205dc9ab425b84d6089c111834d04520aac41481be82ef0fc40598023003a002c69f800d0b1e36da094c26919360c2413940e581ca04a40bb911d0866447412d83f101663fac2ac82f9159e222400e8e55069e002a12dd11d04b610ce0348e7484b744741f880b31fd6156417c8acf111200740058d39001a163c6d941779f8e04a6072816120fe058468e83ca81cb04a412d83530252096c88e817701ca13ec26f8446869f003c69c425b82ee04a41f8911d13da459c36584330a4e131412d4177825203940bb911d09f60d3c0348e6106a6137e33784c6869f00a43ae417787e2040427d86bc825304a407283311ef2149c3378ddf0b7224b2094c0e502523d3c1f885f300ca05dc8b38fce82ef02cc2e483571352165c6b4412987e2459c072908119c63de4956835702ee3842072c0e502520d3c1a9c4c50f4611d489686b909e61a3c94b434f9f8e04a4072834f0e8e0bd4331892d20fa1e8c0348889120a153c1a68a3f056104a6072812906a5131e262913d08ea17ec26386be825313ec09484c5227a096c23a84df0bf61afc33584c78bba13cc3d4929a86a7131c33583531f9e23a473785b984e2133411186b7226211d21a9c3f105ea02cc840835702ee0d4c15545998b6e2372072c58b01c9163e29482cf0b7243d22c5c3f122cd0d4e17a802906a6384441a8d8a81cb03942b0c3f10e31039626381b70576447407284df8576430427d88e90b15131e15d907c888f39544748f5c88673fdc4748e78849f19e47ad4167a37e137c8e741618ab200a41278acf10aa47e40b08167221d0f5686a911e86a707f4427884d106e20ac0f68613223d0d3e29383e910ae0802174cf691e1d0586014918102c22b3a164c029266503966ef80e51da10a1606b8de483f700a417a8905027e1bdc1a68353069e0b242a9914500da1f2441c8ad503da07ec31d847d07a9043e087854a827f00a409f405385ea00a48b3800705d205dc5db834d1072215411382a704ae014a139c9ab04d209cc680425b89f644f423a8a170b6e11ec21985030876324c4514231830a24c2072c35725a20394456885705560bd472a85991cf105de03289048253131c50b88fc81cb0d5c2e4806922d5033e1548ab30ead032e3c386a8816704a406580e50166033c0bb80370a5202940be80090cf2221a0bed00701d23c62094c009006e033c89c80cf14be03940be8037078626fc33c800922ce04a20bec0cf006e002489c817701ca402a094c4cd1d19032e0678037001244e401b80b301ca032c00287b5025205f4294869f0802120c58b417d994e21b480c40cb8252032c00480372272033a065c23101ca14a4065817d2031032e27d80ef0a52033c0728d2b04b6032c7b08ad5004e0a1472b40cb84b613ec0778529019e039401b8009019615542808b83114622b423d87fd105626fc2b08e830906467459240cb801200dc067916709f603bc29480e50166032c2e38ad5260e009c4518e8d1056158212dc0e50d0108c60728177000a401c80685c70a524c1c03688a71146207486f840108f6120c6fb8a7f048a0d344fd8096825300dc0678009227200dc09480e5154e40aa094c129019e00dc00491390a52096c0728d59078620cc7b2902b006e033c3af84fb01de14a40728561088e08c22b0cd2b193609a42a8822306ca08a411c81bf05de07e418381f0878722b443e8174846320144df8230850b326c2b0425b819e00dc004916704b6033c29480e5016600dc6ac88330cf2269411480e9108646d41e1425b81ca02cc12d86790509096e06780370ebe19e407280b310e23804032825a887b00947234209a60a43d2094c177016614a4067812901d2269476d8f1f15b208a41008a051e4104a60bb80e50a52033c01b84fb07ea3d7c80682010ebe20146fb90f5058e0b5c288900e81cb14a4094820901ca21d405280cf02ee00dc004800522ce234c33c82e98f6a3832072c1290412002401b80cf22ce16fc072852902f9039601b867919f20392104c005001200dc067812922ce082429488750bca1ed433c8e328413163c2f28679000a00dc09480cf0f6a002421e91670bca14a471b82e9004e008476682091b59163e0678a5f006e0a8409492b50b1e27fa21ec0cf006e179400491670cf2001401b81290f6a17940db843d04b6019471b8c0510d9179609485bf0a5221d401b8177000a1ed470845bf825200dc0bb81b70f05163e11f87870d45144636685108ac309a432c412982520a2c2b08529019e00dc00486790e7e459c4df8f5b18e20cb473341298ac2163c0948177059e2b4445693070b8e17947e145b99002200c41888552619163e3a8812982ee) (q (ReplayFast.packedGroup 6 0x6bc005800d016e2fbc4fd850d14c6303c0148c0a94c700940118c3293f72fbc1f083db07ca0f4c62a8c0d18622f9401287d7830a05cc0e547cfa36a14cc3e742ff947e0fc417f800a8a1b06d40d991cf000610ec4158bb900c10bfe50b8a3f08e20fd432f865525520f6c1f2800d04aa1a7434b89ed0c9a19541e982ff0d66177436a87ac8247285c51f83f107ea197c32a92a907b60f94005800d04aa1a7433483f50cbe19549548a17147e0fc4005850d07a60f6c1f283e1001a2f9412a869d005e196c32681b1024644e419486dd0dae31cc6568c650bba31c42c281730b92156453a412387ea197c32a92a9142e28fc1f8800b0a1a06d40d78c8b181a003460b83d307b60f941f08be504aa1a744fd822908f6048c2db84710a2306d40d8817301021f9c3f2881f0f8a05ac04f80a712f1048e62b83e107b60b9c33f83f507a602641a6836909be14446328c6f0242048a286c3f50cbe195495483db07ca285c51f83f10016003412a869d036a06bc645822908f614342388099069a087c5f7866903e607dc0fc82f3057206fc41988310fd2214c15590cf17d514361f8913d0a1a1f5c334450d87b60f941f8800b001a095411483e105ce44f44f585b707e2002c00683f50c9a195428685dd0a2206d40d98a6300c229040fa843b11560bcc1fe854f10f243f42828ca916f23412286d13d07e2002c006866913d60f840d783d303661b542868133064207d4531c1f9037e2fe441987e9219d1f5e32691390dba1f5a1eac01f07a9285e50b8a3e94bb2fe45bd8c2294a306d40d781b3239e000c415911f037e303c6198041008606144b04a3f87ea279632f865513c9285e1f891e5142d21ce3698872944f0d9c5f04a1787ea197c32a92a907ea00648a147298e521eb2507c01b004a2f2a502c037001527fe5eb844119c527ee1fa865f0caa118c4f2d28b094d26c62db834d0131241e0108906917f06d40d988be935343fc44a8bb4932f1b5c16049218da248aa487c4510435242e328845e8f831b7407683ab0f8123f613181f3053a1ada477c6b5099e1eb2474c5a70b5a145a0e2c1c503921c3a473c5a10c060faa46bc3b1026a0672469c54523c6151a461c35d17251c6e461871b20c9230e2e385cb20f122c633781d482ff19d40ea4085871a0214412865102fd209604288248c17182c3cb48a98b8e05aa452c1f30639227611a820f03a91ffe3f287fe87331b441708398856b009415a48998a7a1da2445c33711cd221e2958ccd21e921d619b89a5124244d2438c78726421dac31185f90bb518de295863684eb09d4961486d8212002a433c069144d217e98d850281cb09bc072485d90ba171c2e4904e90bb41642e5904690b7440c35a4849802e467a3dec7bd1fca172c7e847bd8b921ef2421c6dd01da14623a2c6fd0e8920f6076857710730c5409c47d78fae034a414c233269a0692409c559221e04723fdc7fb1f6e14ac7de47fb8a6614a47f047d78bba1f4e2fd84748f830ec416247b3847608923d0c0b722d202ea38fc6dd0e3d1e7e36b82c4832306443058a7f02fd1e0e1b083670f590e661cc82c280971f740fe928300951da6367851885270ebc14982ee8ebf133c658475d827a03f23abc2b116c20bf23a7c6cf0a7e145a3a2c5a111151bd6033848308d91afe3a285b3026a04cc1d8831e8d7b23248a484228d3f18841f54695a312105c2d091ca8d1f1ea439746818932105a32cc5c911b917ce8a08a6283db0b1c11182c104ae0bcc0f645e58a4e0802288c66b0a2116fe0318e10877b13dc1de458f87e22bfa2a8c3f12271139e337886c89bf0fcc57f44478ce2139a20fc6d50e9d0d5600887d285931b3c1aa4261801a43720bcc1ad02f104a633d8e16824309840b3805314aa048475780690a522942090ca55024204a484e426180a619f40b38a551fa5059e0b383f10166002c009805304c200ac08082c9083e10ce034875c883f014c7ca8dbc82cf0984029802b0aae0404164843300d222240b382f3083e480c0fb44338ea23982164c2a102c1098613083f100a619f4059800b00263e546f5426180a619f43a88f5483f72f04164416194fa26ac2a88129074e339a088c6b9256a1ad2072c26105dd014e0728053022207ec0b0434fa3661daa196c6910d690ba6366866b12b50b2613591d303e6484c5d04161a5de044456d8c1b0fe20446174811106ae01b41f782c902c20cb40118ba3159e2b5444b8ff90a4e183c7fa93011fe10cb617482c902220d3499786e682c304441ab802902c2152c56a88970a4e183c86190bf260242f2164c2e905921c4c088835707de230c958833316590ba619682e900d2008c567909c865b0ba447483ef09f601a47e9909f05ea2414369866911120d342a787a305620bf43b8876b067a17f4379874b0c8e176a174c2e9069a4cbc75742e99fa60bd40bbca6f0555014e029817703f709cc088405380a641fc0b08fc682ef039483341158f0e1da2029c053174622b407286f520cd014e02980e5022a04441a6835702ee1b4c13587a304421ad43b58695174105de9978eaa822b33641968e9e80a703940bb81fb05d204547ba8fc30ce6014a08ac92d196e04462e3806d02221bdc3e289970f8d04462e3806d022205bc40e8851114e0aac08a88c8822304443cf41fb81ca419c6708ce51f8e) (ReplayFast.packedGroup 6 0x594525849d8376178220cc1fd21ad03d60b28031054203d4004808702c7459c2f040f581ea058a17fc3e1036a0f940d98b1882c705940b180310542178456181bb835e06cc17f831b0262021c8b3416582c600c420e82a10cb619340d781b30b021c9c09b82ff05e626d404381bb02ca19e46964165893a0a842f08cdf10aa213487f882b02ca16dc04c826b0cd207cc111876303f208a435a92b50831127633c8d0a83770a84018841d0e4e26d42f0808705fe06ec04c86690ec60a5a20cca47269631c20ddc2a1006210740d981af0cb619342c08137136a021c179872715ae058c32a85b70bb611d420c834d044e08940f78123093a29043948c5903762f3a20cc1b503620f6c155841910aa08ac2ae90ff0246059465f441987c20f6c1f283d30556215441090ff02ca44145fb41658a0a140c2aa852b1a59058e0b282a10bc200c420e8163136a197c32d8031083a116c15085e102c60f840da81af07ca06cc098831b08321994339821500c227ec00581b503660184019806f0031106615085e10b1606bc0d982a10bc2058c098831b0c9a19542ed8099069a06cc0d781330a9e04c41798031083219f44cc90f88e4f196c32683e1035e0f4c0d98581063e04da0b1c031010e2b02018ccff02c600c405982a10bc22d746614163835e06cc098897b07e225740188cff05420f840d783db036626d436581330e4e178447082e718be0b3c0b1851d0a521c343388cb8936b196c32681af036648e24bdc9b505e625ea4dac1af036604c24bdc95d19fe06bc0d98ac919b2193432a85db0b8e293c04c495d806233fc0d781b3026204cc2a7816505e60fbc15085e112ba02642db850511c222b442b82a7059e319a4b9c2cf18b12576179834d0556215487f85010a52330a424c5c7197905961508b5d0bc1058e0d781b3026204cc179854f19a104b600d91be81eb06bc0d98131161a04ca018ccff036a06c401882cf05a631bc67480f502e62c3c60040f585a60b3c63786550cb6151c15080f5025a16dc2e38cf7098a44f2096c1b1035e28440da897b0c9a1954539850313d6176c4568a250f9a027c61540f587b60f8417586550cb6151c32681b5035e06c41f281b30a5203d4665895f136a005c47f832b0cea212448781d9025a271c2ed8471144a270c0518c2a825b06cc0d881af136a171c0b289bd09fa33dc10f89c5228604b40fb403185420f6c1f082eb0caa196c2a381b5035e06c41f281b3148614a42958ccb19d20d545ee89e9137625cc503803d0062257410e88ff148a05940b1890c948b19340d88655148a27ac2ed8471245246fa4f4c64d036a06bc0d88655036603cc0b989cb1802056411585db13d1290e0d781b114862a7c0ac815722012b3e0da81b1018605cc4b945e18c9a178220cc1af036604c4099831b0afe1062551c64d0caa2a8a559c48324c52a9e0d781b3142d2a6601292e294eb1b4c93c4a6f827a2f4a535cc0b219a2f12531c679196929763ef87c2947f19ec68e4a3d85ea0bec65a4a17862a04c24fdc9ff1985278e26a86b693b7193432a83d3013220a42ed49d5836a06bc26880b8935b0f841ed83e507a631124cccc850b8e322224ec3e107b60014074849c931b06d40d892f691a306d40d788d11359261e0038668917f14cc61547778cfa32e234bc3e107ca45e217fc65b0c9a06bc0d983ef00120fcc0988133063616020ddc1bb07e20fb44f241bb837606bc8f281b5191608a423d8a5c837706d40d78c8b024611ec07581bb193e32a46098729003618ec65341bb87c20f6c17380eb036a06bc645812304520bfc3948697183e0b3c524801b0f9206ea34bc1b5035e322c07582290d2d1ca61ed83e515b91a5e4f5864d0caa176c34b8b5b18351a5e2e382cf036a06cc4f490d300622662286c01b0c7506ee42a88330eee06ea17fc2290e523052091c22908f606d40d7865f0caa0fd49548a3f024602cc17f850d01d603a45ea8c65195207744f18cdd191611040108bad183d143611482ff07ea196c1f0865f07ca0f4c2868213117e0c744c38bc91862315c34b8c5505ea289422e8c5f0882266a4c3c3e507c2084c0da83db05ce27ec5e38c33130e30dc4ed89d5059e00fc4c649fb87c20f6c17383e107a60c740d781b113f62f345e582cf05ea00a48698a9902aa28f24fdc3e107ca084c09e8c8d13ab06c40d981fd223e26dc4ea883310f64d1a4f1c0b3191232a40ee89e2917f0f941f08213016606c40d980ed17aa31946448c3f027a07f488f9157136e20cc0aa8ba88a1b02cc11481b5035e06c40d98c8b117e03b45ea8c65183e30fc00e813d174601a40c2887d0a1a434a45fc1b5035e322c1148697117e2f1c6058c370e53006c39448bf836a06bc6458229036206cc45f8c69179a2ea400e88330f9a473c86991f3037e21f49a380f50082257a45fc3e1035e06c41ed81b30eaa2f1400e82e7027a0b3c86989cb02aa26ea3aac0230e5301a416790d28d2f0f840d781b107b606cc5e48c31181a0b9c09e8755030a272c43e850da68e26d217fc0b3000a06d40d781b300b6016445f843b18ca03ac61882ff19164a2460642ff87c20f9410a4123947e0fc41fa865f0caa4aa4114847b0c9a06bc1ed83e507a606cc50b812305fe026410f850d0262450c00682550d3a1a5c35a86690ec61ca2286c34d036a))) (q (ReplayFast.packedGroup 6 0x10601783e1036a06bc1e981b305420bd418e89d71506263c083803f15de10c44cd403b80ce236a01cc2f9193100d636d8367058900ce1b3823280630d9c997402f806203a40d781b3142e00d401792ff006200cc21d832905fd00d60178033087600c419482ff179500be01981b5036600bc0208039007600d40dd8962808300cc01883290c9a06d40d781b10caa06cc02581430082010c0a0895f12c221040ac8157190605cc4b6896508822fa41b38c7d0456177a0a1c03307ca00c419483e1005e050c10981ff009631540b98be902aa03c44f590d682ab00cc0ff8031065219340da81af036219540d989c902b2055c4ef89d906ce17742ef88410456320c2208c7c828700c4194804b005e00cc0da81b1161e2fa40b981bb03fd012e0178033087600c407481af0366012c42080d10266153c0a081bb03fe055401f8143139107fe0da81b1036625c401f89b6837700c4194875282ab012c4208141035e06cc01880e90266153c019843b01a200bc19483e1036a0f940a1821b1301050e0aa81590cf646fc6854141806600c432681b5035e06c432a81b30082010c4af896102b2055c4b68c8f12c9012e33e804a825b2974024403383fe00c40748329035e06cc019812d108204cc2a7814102862fbc60f8c0f2462007c45691bf25c216dc61783670131050e09683ef006600c407482b900150506019803101362fbc074812d154e0ca44fd81ff003606bc0d9803101d204c40998aa7108219340da81b10caa030c0b9896f12be25dc0018141028610c43ee87e312f2012403d807d09ae09fc23d84750bb602644be8783055a179c4bf8acf06e60f1a096c1bb009500ce0dd8033009704b4025442980de196c32f80150c7d012e0188329158d00ce0da81b1161e01bc0ff803101d20ca40d781b307de2a9c099800b002a00cc2188a67085232646168ccf18e2007c034804a885306cc0d7803101d204cc03783ef001600cc2188a67002a153c42081b503622c3c0ff8329085219ec63e44298852319462a8c0d0a52140400f8b2a885310a41018529003601a4644804b8096000a214c3ff10fa21e487e8501191222e460f41ff837610a40ff8ad7001a00542a78bd1179e210427f8bd4885306ec01880e9065210a46418aa7137510a601880e90c9a0f840da81af07b619541f281b307de2104099854f08520ae45f7849d09560d54007850d013208942ee825517264c04178450d80620ca43268655069a0d9c2ee850d191232fc5fa8025239e11ec241847719dd14360188329036a06c428685c922e646fc04f802512fa05cc5f4450d99a613fe29492cc895700c41948bd5141e46fc2db85c9144e026215cc1af036600c40748131026621041f781b50cbe195453380b7086200cc5128aa30572087c4bd8669081e12a224ec1b3035e00c407481330a9e21040da8c1f178a0d5460a8203259910a601880e922a907fe01880e9036a06c40488a01048a1dec00541bb806226f4096c03101d22a9a018c031025a0fc40dd8ca303fe03ac04385e10cf2459c65a41ff806206ec65181af036619e433e8cb5150a31da0e4c4af095506ee09684c5037502be057861300f506ee01881bb179a04b45128c13003606d40d8847513d611ec0e48c9f04562fac06180030fc605cc03e41c980622104654812d227a27ac2db81bb179a2894609801b035e06cc2868429026506ee0dd81c921c906ee01881bb193e14344e341bb825a072411180310cb619340da81af03660d540088ca32286016407585e10cfa31dc0dd81ef0b010726018812d07e206d40d981ff18ae003c650914300b203ac28681c90bc2327c1aa91670e4d07fe09683f10062196c1ed865507ca06dc0ff831b04aa127464f801109c619b48a180eb0bc246742a3449d825a00c40db81ff08ea11dc6348229036a06bc0d9850d02661274218884100c232a40fc85290c96080224ec1b3035e1434099854f0b6e00c46518729195226d4294849d09fe18e463b4729836606bc0998131025a0f841ed83d30bae15dc1b48999063d143601880eb016632a218dc1b50362003404841ff82461ca464f412d806206d40d88ca703fe2fac6208c1300d604b4651802709660c6c048847b1a250c6e5f5800d002a2f344cf8c9e825b00c46538c41182601ac0ff8beb035e06cc1f7884119520c6c099800b0a9e00345e685c702590c6e01888411952310460981b503fe2fac65381b3131a02cc23d8c9f06aa14345e641ff8062329c32681b5035e06c432a806703fe03ac65485db02e6171c04c897d142a0d344e1809f1882304a0ffc1ff0c9a19542ed81af0366269a0ffc031194e06d40d781b303fe31dc64581331826153c18d88411952171c46488a7112209ac46884af0de10c6e0d981af006207fc63b8131063626820ffc03103b607fa503c52923e527ee97a8be893d305cc5f849c798ee07fe0ff8c4a938b32340fe8c6693871f1c40f9104937b0ca456249bb8cf633aa4d3c133006221042bb89a194c6328a4cfc65b0cbe10744cf45818b0204da4cfc45d134d266611381ef14811b0e16790f480631b0c018884119c51b0e01880eb035e06cc09985770d852646013920492f706d40d8899114ca26840398b0892bb193432a91430bbd1b0e33c8d1c8a070b3c40c4165892e1b0a07ac34d133d00c607a82a10062) (q (ReplayFast.packedGroup 6 0x9ac5054103820e03168a388dc80f301e41e34073836206cc4e081b5036627840398968810302f40d880c5020601943e2881d188209cc241808103fe05cc931892511c230aa0ffc48303fd09ce0328107183605cc0b4c18502d226c41dd408180ca000c3f18f6910fa07fc6068c1b21a210040b98c27117e020411480ca83ff041c0d781b1030a06ee0b98a0c80f306d40d781b100f22834039898880f306d40d781b100f201dc4b740cb8cd6032a081c273018a041c05e81b5036231040dd8b0f17e62f8c5f7854b11ba225c43e85c717ea0fcc36c92790cd200dc08141bb97f202f46208273018a07fc61181b50362025418d8107017a00bc1f083e507a623742db809906ce06ec10f821d114907fe0da81b1012a091418d82291882041c0d781b3077a01a40c281ff00060d9c4158309093a318c5e48481027a274224ec069020e12743aa8bcc893b00bc88f8a51090232121dec02f183630346138bc500da12045284273818a02f40da81b1069a27ac001882b188209cc0ff8be3181e02545878229063612720ffc09913d6000c41587cd10fa225c32686550bb61b640da81b103fe2fe44c68095048a08a418d830924aa259a184cbdb18d6447c64841ff820e026432686550bb61b6432d83e1036a06c45878bf317d2089c12b867b161630145f885730f462d5c0e6c74b0e59040e92a8bfc818b310408380231836041c0118029181e00745e28ca1181a00ac60c80bd07b60f940d9831b17c6120c06282e904aa309c11689e102060f1a062cca1181a242461540bd820e19340da81af0362195418481cd017a03140ff85df01320ef44c68095048a07ec10f80b709fe143600e8023178913fe32686550bbe041c27f850d00d206141fd87c30dba146c42188070a9e147408c91f314de12042e58d288a1b306c2e58c2e89ff041c46e8c1b184e01b424090ea877b041c0da81af180e2fcc2e588dd17c6322c5f480290a96225c97c899c83ff07fc062810708ee16dc0e688dd258a2f8a0ffc309017a031408384770b6e13fc36e80ed039a06d40d88095161e07fc0fd88dd077a1434015801d17a228945e2450d845227ac8698003058e20ac16181bf043e07e461a8bc5223e07cc60740c580ca0312255c5cb21d5031618481cd017a12ac62080c482f32ec42a640c5820e03142418c1b00461f5a062c64d0caa177c06281b307f6306c61781790b9627e21fdc10707f633bc2c08d0e87f7041c46e86590b8e33f20bcc1071836307c35e810b0c75031632686550bbe041c0da81af0366210c28e850d177e33f460d818511ba2e8c01181cb13a226242e185bd10fa03141fd859d02f1143632686550bbe210c28e8107035e06cc28685cb159627e408190ea8b03172c46e450d820e30bc01191f289574b1425544ff8c9a19542ee84768957041c0378bef039a11dc23a85b711ba131460c802b13851276606911f178902f60e684ab17da1274032810719a619340da81af0caa32f42ef85cb0132012c6458c7d00521f343e28897103a11bc236816d095e01e405e821f132512ae66981cd0c9a06d40d781b10caa025424e8cbd0bbe172c04c804b043e02da24ec4770b6e28e40254429830a30521e3c1b5035e06c45488a0300ea260a1decc0d179228944cf8c5e86e7320444641cd8c9a19541a680990bbe073423a87b918fa13143bb41cd8c9a19541a6809906120d4c07685df0dba0fcc1f083e508ea08943dc84c50016073410a8a4106e600621ddc023030a49221b9c9ff08510d4e04c864d146106ee0da81b1012a06ec0fd821f0d2d0cb62f987c4865328e460a430987a60f6c1b4864d0caa02642ef822704ae11d42578107036a06bc18486ff1826322c5128c2886130f4c1ed83690c9a195404c85df044e095c4f5830904d6041c12b8475095e28e430681070dfe303a184c10708ea12bc37f8a39185d0bfe01387c885731b3c4f641ff836a06c40ff41fb801a07ec18d427f8d9a197c32a866916ba19ac253421b800e2802102c3ed229d07fe04881fb824628020ddc1b503622c3a0acc65b07c21d2c0ac802f07c205041e9831d07de252c8b34159947e32320aac1b503620f6c1f2866d045609520a0c6db07de44d402089a5077a0d9c32d83e12272454c0a08155231a0ac4379874a82ab00bc9a989da828300bc32d864d07a610c489688290b09012e0178c1511ba30ea020c04122a60fbc0208437008600bc1f083d300960c8439581fb04d60cb4111404ba3a60102021c02f0cb619348b38042808306d40d9804b00c22f5c01783e107a605640a083db07ca05540208c4482b30fbc017864d07c219541e986db06ce269404c88e502b20c941a987a30bb61dac349869b077505661b380990c9a195401983090bb501060258cab005e0f841e9831d138a32340da81af05ea0104541898f01462bb20aacc411845050e11f88b0828306d40d9804b00c20fbc62081410016050c33a820503aa11ec1148bd7184606d40d88b0f16f62fe20a1c04b198600dc05881d5047e34420a0c04b07de310401783e107b60f941e9843511c24ad462280171986323461180290cb6195400b854d036a06c458781b300c205045fc8d17018604f4299896a828306d40d88b0f17862f74031926308f6121c9598bda820f00bc4d6404b87c206d41f281b315f2086a021c4df0b09) (ReplayFast.packedGroup 6 0x28048f2816680e700f41f08675007e1b5c33883db05e20b0418981b5036601cc1aa8bf900eb00f41f0867507ca08541ed86550cda19c43cb81b11a2e34446908bd70eea27140b98a2880e700f433a83db07c200fc36b867105e20b041898bde80a700f433a8671007e041c32683e1036a06c41ed86550bbe1774115815501da0bc420f91430022103c23a84c5191a19f45f889e917a204f4039403f807a196c01f867100a602f407980750a1e1d5c4814075817a014c1f2865f007a00fc33686c90cb60f84338874b036a06cc03a801100b225743d1894b03de1ad2079c0bd07ca197c01e803f0cda1b24338802f0cb6193432a85e10bb644b4062c757098a160a05ec3db0caa00f401f866d0ce21e5c1e9809910e60da203ac03d007e19d41ed86710cb6193432a83d300ea1d5c1b485df02aa089203ac053007a00fc1f0867507ca087432f866d0d9209ac35a81f12196089a029c02f07c20f4c18e803d007e196c338874b07b6252c467803f007a196c1f086710e96198c01783d3063a1cc43268655129617742b98bde807f00f41f6864d07b619541e981630daa27b48b385df119d00f601f8075007a127c0298a25015727ac5fc8081184501e6335822e807b00f401f86550cbe01d425681fb0246014c512804b13d611ec8e787c3100e47cc500800500f210ec01f8a25007a041c09e80bd030a02ac45f40bd8876041c90c81188157147401f8a2500ea080c3b48471086901e603a847b13d600fc01e81230cbe195425681fb00a6289402591f30a3a1f0c4038a01000a041c5e292630a5206140b48bdd17aa03cc36781190a9e145a03bc13d2386200407c405399c627ac083802b00ea00f423d91cf007a1f2442a87c5103a01d423d89ff23e61474029852919fd014e32f865b08b6014c01f8075007a048c083802f0c9a01dc2c486d50a3216dc2388a671846340c4334077820e09f428b911519561b5469089011a39014e0da81b3000a016a01fc9eb00a600f401f807508f601e4931405380ea00f409186550cbe12a410d805304fe345a029c0530caa197c03a84a9094e29fc01e81230436196c32683db07a6177c1b4807702f2210a03bc65500a6197c03a84a9007a048c10d84a7176201da045c5c5155101e608381b5035e00a400e804b19162f2a03bc03f00ea11ec03b810680a7197c32a8075094e12a493e825714fe00fc01e847b020e0f6c1e9805306d21b4436e807799ee2f74682801d0c75014e0838c4106ce1b643668c2b1966341467b8b0b00a5012e2868106807f01d401e86550cbe07ec254403d807e00f40348076807f041c0da81af0052008c63e8c8b182900f601e84af007e16dc04c834d00ea193432f86550f92215402584a9197a129c4f288490b96086c65f8cd30db209fc93c86691996316434c868d21da21cc3c18c9e809700f425783e7007d00f632a865f00ea00f4254803f0b6e284c60a803d01022fb201ec04b197a28e43e188070f8a4504001882b00ea041c0da81b10366305437f818504ae02b4111822901162c3c62c81bf03f200f402c8bce807b07e4083911f007a31f44138116809701d423d8d1e807f01d423d810700f22fb401f8c15009632f44f28a67140212bc0068bcf003a27ac05e404b865200fe03c8bed036a06c45878c5900f22fb406280ab140208a401f8cbf00d2041c011809b0096434c1a682c7013206942eb8c9f06ae334a055c07917da01d404d808b01550316083802300ea11ec65e806b21d501e603c8cb90caa197c03a806f0952289460a8065010305cc0b44079807e32fc03c8225069a31040254079820e00ac32a865f00ea01bc2548065095a08a434e8079193e08fc62c80810572332a040c2d121a501e632a865f00ea01bc256869d225500fe03a81070cbe195401f806f095201e45128cb90056155c03291be80f301d432a865f007e01bc254808108e201e460a847b0452018c2884079807e019403c80ab9a06012a03cc6550cbe01d401f806f0952041c5128103197100fe03a8bed007e27945008bed020e02ac03c8185182a00fc65e806d00ea11ec0da81af001a02e45e784af003a02f687484688157195401f84fb0c9a176a03cc4fb00f100fe01f8bec80f306c40d78a150366274c32d86550a8a2c0a01fc03f00f2020604c834d009500fe03c8099069a0fc427d8107005e196c32681b5035e197c0d98a251972160c2ab89af13fa2b4c0828b5121f2327c15b8835179e117401f8b7c80f301d4238807914ce305203cc07508e227ac0838023237e153c2ab88ab197101d603a86ad010201e460a8075020e11d425780c480f34b1403ac08100ea01de6208c1480e706d40d881b300e626e403b895e80eb01d405e8367013216dc083808100ea32f405e8141018a12cc65c40758102310460a81ff17da041c0d781b1030a06ec0838081017a01e46208c15030a008c65e81ff17da019c32681b5035e19542428cc70f861fb40b48075122e02ac0568257095e11944c585db0d6e1b64348866882d3041c01187c7103e05a203cc08103fe2fb403c8081020e310421441ff8102327c08383e1036a06bc0d881b3012a059c009800d18824ca44b98bcf182a04f40c289ca82cf06d40d880908207155c01591be810302f4040810708ee11d462085b70bae12bc0818c1f02ce304c0a091351832)))) (q (q (ReplayFast.packedGroup 6 0x189493244e78db6139a2f0c1830a9e04e227ec42f09fa11ba2efc0050baf15cc2e1c51b0b7b145c455932b0c4217e496781068b3b1b542b9883a8b230b3c8128529200908be1bf822e8b13188427481068b0b08d495381028aab0a3c1ef83d102fd1506313827282f30e9c0ec81d7067205e2245c5ab091514462d582b08a1b0a9c74b875c89ff120c8ac44e786ce131e16184b50589131636a85190a2e17342b28106896b0cdc113822518ea013a256c665044a088c0ec9273051e0f2a254c4351156113c2bd8106893b017c02c84f908b503e633180f90a3511c633182ad0e01119603287c688bf08641248842825f04bc41e43db87720f6a22ec29d0672040a0c9c7a30d6902a630e80a9032510c61b1877107660b12214c451086910561b483a9044510463c8838f2541103e33886cf23d909de29d841508221944327843104ee103a142c2f71a4d09de29d8411082a10c4257884311fe194432786450cc619b428c845f01d6021c23b858909aa09dc2148fc31f923d3c7d182cf15a24cbc138889724ae00ec14280b68853402c78e8f79059e419c036813e84ef29f413b872b1741105620a8413000a198c28c44118a26145433191da881f106c540841288170e9c0bc43fb801218bc3138132805f00bc49043eb868e040a1f2c62503410cbe30d832e87c304941edc631033d0f4e2788106815713d405543cb86fe0ea408143c7946a19b4998811702c90ef60ca80b5044e444c1b443bb9dfe155478143999dda3be42aa8ef0872f18ac0988586872b19f483b437d8982041a1bbc4a308350dd633e8f2286d7235c0d04355859e406a1a9c2cf05ae40b2194d0030906406218ec67d0e350c6e1ec83df05d50c260b983ba80e704cc09c85ad00e50836312862b0431082e105820d02050bbe313841709d209ca15cc5170fea146a15bc4eb09ee44b2149c2c5058245dc1bf810284ff198c0c0857501f100be017839881cb00bc0724273805e1a52126c02f11cd092e0178292849300bc3a24247805e21d2117c02f111508ae01787f0843700bc2734213805e4ab2101c02f096907fe017864083f700bc1e541f5805e092a0f8c02f0a81035601780d483df00bc12341cd805e16420ddc02f049906d601792dc836700bc98a41b1805e2d220d7c02f072d05fe0178d0082f300bc67a4169805e0e520b3c02f06f9058e017837482bf00bc9514159805e4a4a0aac02f06d5054e017929c809f00bc0274141805e1f42091c02f0f7d045e01787ba822700bc8d8410d805e1c5a083c02f07d5040e01782ee81f300bc45586212656145c450864281e71be42d582810e960c2c09a40c58b8a0dda05ec3150f3d02ae04480e68133092414e817e810300bc2fc85450ae64cac34f88aa80eb03a441c40738676054a029c45110c9012e7218c5080830fb401fc6710e3100e633a8858805f00bc51c8038807b00448a14039805e00f40d881b5045602aa017c03f007200f4020801502ce11ec62087f3020e00e401f8ba3112e00bc67c8ceb008712cc8e0402f820e008c01c80690f9221540b48ba3112e193401f865b005e162433c8cd90c7611b466e85b702be08648fc8ca2808301d401f8041188219e46028081185901066718039807a00e400b801507a600bc01f83e100960c8432683db0caa01041b480990bbe089c1129345098a28d2020c03d002e06cc0da835507da0f841f280410816087402181f5017a014a01cc3db00960f4c01c809906d206cc01e81b506aa00bc01f83e106420f9403991df007a19d41f6865f07ca07540a1821f0d9219a43b186b480e706cc01e81b506aa0f841f2821d07b6012c1e9809906d200bc01f832116ba07d40ac403987a600bc01f83e100960c840d9803d036a0d541f6864d03620f6c32a83e5018a177c2ed86d916ba19a41758675043a07d405e8cab007228844eb80f115c100e60838a3d0071014e0298072818b0314326802f0cb600fc2eb858526a503161e9803f0c9a1eb426286b3007a197c1f28a350d91012e01e83ed009619d4334804b007a005c1f686db0dba0d4c15e800a809706cc01e81b506aa00fc017865b0c9a0f841f2804b0b0a03cc10980c5017a014e029810681e706cc01e81b506aa0f941358ab4818b1934017865b0b0a06cc01e81b506aa0f841f283d3064a084c03980bd938a2f5a039c107035e06cc382405380a6044c086915680a7041c0d781b313ba0414544404b8dba00f41f683e107b6012c20382f0809700f436e80ed036606d41aa803f07da00bc1f081af07a61c7c17983251916256c05e800b0822145c2a78bef005e041c4448a6a807f00f432d83e107b600fc36b804b00e603b4029857304321d3c06282f1034a1d940e640c5a27600f2029c03f009601cc029803d07da197c8b3866d1515014e029865f18821fe2029c5d700a501ce025803d07da00bc32d864d0cbe01cc8b387a316ba19b4062929a80eb31045f740738096193432a85db00a700f41f683db0caa459c43986710cda1e5a025c03d07da00fc890803d0cb60f84338874b0cda19d401f86d7005e19340da81b300a602641a68073000a03b415b87310b0627548e98355098e012c03a8a01045203cc3e4883301f20fec60640f9807a19c48da8d1681e70fec0368c1a80eb01d40794073817a01ca079c3fb17c502f601e83ed002a) (q (ReplayFast.packedGroup 6 0x18ce04382a50ce241f401b86331e7a03ac167914d15a24c62319c06d054a19c4150802905ea0d4c86987c904522154319476d8eee0b443b682a50cda1dec84c888502151dee152866d010e07ec83d476d854a19b43b5877705a242ac0758f3b027e01b4034876d21311dde52d82a48ed708ac3b5460b8722182a3b6c2a50cda021c83d911d1d851dae0438fc70ece1dac3bb876d054a3f742b9832715f601b46b68e750036314a3bbc2cf001200147f58fdd01d63bcc03682f91a4e21b401186e68edb0a943388fe88ed71d9c2fb93188ecf07ec7e947658ae60c9a2f9c1850be51d5e1678c4716c906f6427882d05524c240de474b94b249da3a4c4850c750f9e3e686ff115a12bc1f392768e73153c8cd4501a32649da0aec0c12421042e2e3927681ff0b5c2ec8833100643fc2959277159a03fc280810b02ba1f22391c6630e451c9641888531066200c29586f790be03fa21fc005087d17be06b8705057f0eac05b42a5854a0d3401b8087207a198c0048005044a089c12b81fb045621b48248fb91d2a01ac01286f7200203a478985ef0f860afc179874a8def00dc3929051000a0024043903d10da3a541158fb9004a07ec824806b054a0d5c37b90608e4723143d1834f14f51bde3918d270dee0bcc17b854f05fa417a392c037000a0024043903d10da3a541158fb9004a07ec824806b054a0d34113825704fe3c4c17a874b0f8517be11482c7039e434c7b842a5806e021c81e87251e261ce482880ed20021c8c1158fb900520bd4152885503f617bc8244739806e021c81e81fb20921c9478985c72632208c43381091d291c9601b8087207a03ac074905120021c8c154885703f64c64824472385a60b3c82e86731ee11c1e20a82248d831734083464b8c960b1234cc62719810a4614682910ab91a5611385e30365061e0c391228d0321c40654047803a011a32dc6d50e6113fe03384fe8b0b08ec2c2460d8026183230dc06d0c3507fe21c81fe89e713cc479405b8022016a13dc52b04f506a603681a8829b01b40a644318db610c2207c53f081d0f861d883e08133005c04c462b84ba216a312c0150d01187e007889c8bbf0d6c3d945b3801e218a205c339081516b636a85de8b1317ec2c4427f81d609fa2c8c5fd113d02f607480bc8ab71b3436045578436002a279c0170cea138c39c86a8808f04f40234399800a02fc05c84f30732497a27cc271017d13d639a872f14661a5431585a5020d13ce27c9260891b08b488f4445890a019c2e290ea843b0fdc2f691ef088907de10e8217067207da20fc67b1b510eee27686b887730b5c2c843b789d21ada156c2ad201e0b5c7af43a9a022155c813439989ea105a1b2c39906ca3f342ab8fe286cb15642ad8fc485f70bdc17d83ba855b0b3c246424b91f6212a11cc625164104561d4804e81971b343c3865b0cd61c1c1a180cb070e08e408183650ed6089c1db804e81971b343c380cb26020fc41f9824b022a18c4156876f170a176a156c24b01964c041f883f3022a0ee433587870d461b34383865b0686107a08ac1150bf6456a125c6cd0cd61e1c38380cb0d4613cc98083ef07e6187c004865b068616cc2d6824b0ed60ecc39287490641092e1bf83a7055a092c22e88a48b671e1c3668139026616cc34c876b0d8e08ba34cc72524d5187e2d2861f022a1c8c40b461f8bf6187c08345ad8d9a19ac3c38707260216b41f983ef0b0e169499c8723022916b634c85ac8b5f16bc22d45ada6020fcc1f880cb0b5a17ec2ed45ad8cd61e1c35186cd0e0e196c1a185ac8e931b1c3aa46998cd61e1c36687070cb60d0c32387a50e6a1d222d6c11526420eb420fc37f0d310cae3d882a882d32dd4876405b88b20cac2d6805a82c7054c247849502d2058c89e4371883e0c4c1b8473f87de448227ec7cd1106225c27e873e8eab0b6c16f81028ea700348aa474f892e19b40b285a9083515060028541086d1d2e03487ee8e8b21ec87f89108e571b5428d47298b922aac968436f8cb20dbc13dc27b236907be08181ef041e074a0b3c66f14fe059c93e472789064aaa38bc365020502ae1388223015602ea1d0c64907411c1606b87a08e0308943b6860717391bee3c38d248de70fcc25d46bd890a3142356c6ad1e2a14a479a46ad8a5614cc788469f834204da269c353118d0666269819904f202fa34dc67d20790e5e1f9800907de0e5a151c94112920a8c4a246998d8e040a1d0c4c9253502a61d080a88d2f0dc416046958c92195c2c1468da1ea1bac40288de8cbf123c083465b8d9a19ac3b346218c42189405f41158d9a04521b8c64b046507c61b881f1097e28d2325c37f22ee0334325453b8ade14ec08346598a560b5c3e5465589024384236446f80ca270a12cc52b04b1043e1ab806d0b9611bc4498897103e214c087464d81224d04049464ba5d6040a27cc4eb09f202e2321c2f31111190633187310df60b02300c6510c01145625f8474885f1104010842f08de153c2db83ff0a3a145231fc8090231159e0758567029204d2023ca5d008d06a60d481a7115118e624c8476899f03a436b8135145a1cc21bec4cf06f9187625784288c37171c44a90ff24a1184e8dc855c840f33ec10381028c1b1ed43328a048bcf14a481e430980c60c2205ac6250bce177406980b50fa517ce17c88128bcf) (ReplayFast.packedGroup 6 0x848bf803701f209fc2a78ee300da12c40fe80370cc6000c866882b05e60bd40e08b8120a5028613f8ee28043157c1888881006e0084051931f223a1a0c59381590c5e12bc0b981df00061f0c3f187ed015e028437f81c883bf028c98f8311110214c40e4cee304fe168a051c0a3005a009c31f8b2c8147028c3058b26814719f4010855f006e1994005800d0c5e1f1c0018173103e1f8c0e484af227a11d42db847b02d6028c03e41c98abe12c40108665006e2cb43e187ed000620ac3f187c710a6002c006862f02e602bc05086ff04b63b8a050c2570142431c1134021862221f4440863903da2cb401091fb03924c7c220852907fd072656d81df164d008656d8b270042157c188887d110622040e481df263d072601b86630882241c1ff847b0a3a11d40e4851683db18e401084b103fa157c25880370cc6000c3e1882b106e06fc5b281c1045207b4829455f80d2157a325c00d228514c6011802b0a61077e188888103be168e07191fa83bf008401b827f01f23b8c2a781de86230c44593911d263e168c188863f95b62c9a188c857221a12c42a18023004a3b8c596825b8622096c82946399b4e19ac6d2462f968638ba188c3110199182e56d85a38cfa2cb22afcb2715b64474596867d263d008600d80210a632c9c88e931e8a1f14a42e38c968a1700dc33185018f8a1f34448887d24a9138632582c0896f0cfc1e5444f84820892208c089244110162d1858287cf19ac38786a90a3a31e21c5c487045a012c979420b841607ca1a9c67323910436110810d05850c4e88186c8854b3de4337907a8533088c88986910532352c350825485270c4c066c0cd006e198c14992eb058106764618b8d02bb0c04081414f8db60b143b782c307160cdc08140ff806e442c3128b7f0dfa16a4046c4cb020d021e01b910b0932142c23b4037810e00dc152867502b900de0a7808d054a19c433a803703f62c547708f8500da03ac0748f8f1eca171c1a9852b26320b4c28080ff104612bc5ec88f0829f053c04682a50cea06747b2434f889e158c21b419d811a067407682a50cea3e3a0cec19d03f606741a7801d011a0a9433a83539f0a04746b1434f811a0a943388675006e2c5455e8f8483bf0614034813d0c7e470a0cec2a50cea021c0aec08d1ef1053e0468087029e0a9433a8f78829f04240a78037054a19c40468b14829f33240ef815d05a604040ce82a50ce219d44ba808d0cda198c036814f0a1e033c7cf834f069a0aa4730934f10a90d3e463860b0edd033e1ab87750b96033a0a7c1df00da332411582d30202067415286710cea25d421b8327089e12240a788471a4d077e15286710cea07ec0468f891cba0b4c034822b027e3d420aec08d006e261207fc0690036150c536408d810e0a94338815d20fa023480580e91e3a03b483880ff0a560b5c336907b04563f1c01481fd22be2b54202906700d2077c1f342178b8e14ac13d86590d0e27ba0aec005001221b410b815d054a19b43388411069e13ec33a897501d6067404682a50ce219b41ee8e87206240b4815835309c111e6012806914ed057610b81fb000a0024436822b011a0a94338866d069e13ec1ee8e87202e0d4c7d4902b005201ac0c2915f0f8637f486987ed0bc608a4111815d0ab90d3e10b81fb0456023415286712042405c7d485312059085e0fd82a523fe19b407480ed042e44d41b392970e461d7c1a792ba842f0a943368671082219d41158479042e0014004886d01d20674076808d096e157c7ee90ab07ba3ae48588d9f0eea06140fe8a8c896f08ac002800910da07ec23c80e9091212dc3178abd213d18be31784b68c6701b4738462f88f203a40fd8005001221b411584890c5e1f34034806d1d5d18be2e485f3915a49da244c489004a17be0118ef2896f0014004886d03f603a4152867121363b149648f3c869f198c89a83670d620d3c3b84479854a114421a84af064e153c002800910da07ec11584790abe03b484782d701da02342f78e73096e008c0358a948bdf03b404683dd1d7222240f386fe8abf03b41528671215911e61528451086a12bc193854f03f611e415286712336426a23cc52b05ae46ac2af88a303f21ff457584788abf17645d391aa8a6314ac2e38ad503ca1d2a297c5a706b106765ff819d0c5e22aa270c1850eea2a92244d1751c99102620490290b964052204c5c70b92407a046c22b011906f601185f28313198c2bf88c50312051439a82810f561a7a08ec451155902363b58633011a0fa442a884f100e0bd401482d1037a04740368d26880b021c7518d8b1c224cbc13885ee823b00a4152808700120014833886d1d5e01a40c28ba9023a365c2a78326837b18cc04683e910aa00a4080927f03f6021c2c68ea2811b18cc16882a1054a19c433a8037010e0bb431c8725011a10dc193843b080a102410b876d03fa007c2818b6515ce2b940de8ae905ee20cc29785310fbe314c2af8bb7009201b445a84e1113612223b6cd9f01d63552046c63905421c94046867b1e7e03ac8574725810e3c7407590708c7318cc39291ab0a9e18e2392c8a3115a20ac42b8b6503c6439a31cc63305a21db415280870e4a49dc0858b6507c616dc0fe877720ce18e47084777854a10dc193840508ee365a319c2a50ce23fa404382a50ce241f431981fb2135))) (q (ReplayFast.packedGroup 6 0x2ad4881862b07ee2bd20b0c9ab02c229f41348307062e05fa3d6c2d70e6d1e9636c85bc852f12bc14b479f912e1bd234bc35f0415129600d806b26450f4e25283d2821b1a5c334830d060209ac1e0810d02b91e561be88fc8efb0b444e687948df312bc57a43d386fa0f4a35dc2f90046349a31cc6bb0ef9188e1f9863888071cac01b8668869f145c13ec6f9056109de1bd857304fa03b4091c37b0ae61b5453c85170a6e188c934411386f615cc36a834f086e4cac455868b0246100c13b81128c47188c34543d5845a0f5213ec6d70e4209f23cbc01f08311906074864081b70d6c06d479185a2149c880478b8a520aba3c4c2cf054d1e1621c8a371432040a051c0a30de519062bf83150c821cfa0c4c57f01a20624158830b231d11ae293846a8f0707940f588188f03435c3bdc1e31a4d1dde00f9224841b15dc106476d8146137a123c247006914fe336853e8ed70044193845105de10d229fc4a30a7d0dee1bd82c880871204021475f869a08a411047558aea1d2a123c2470d8b002489c465986ce137c01b86d90b7a2284414826f08621b1409142478db60d9c12382c28467137c1b38233105116f62ba818101d616f22c4c02511d915e624191f28a7f09145508a7e8827147406542fd8262480409a419d97ce0672139c3ef264d061e0088451086e061c2bc8272819b033439f426781aa0d841334219801e00ba106c21904fa0c5441e82fd04190b2632c82c9069e1624455437b8ae615bc2b186710a7e0dec20981068e971b3c07585bd128d0ae607686dd05711a5e36e86968e8b15cc274474183fa0bd440c47338ce6084a395c6d50bad16e605085b88a7314e426247258b9e226222cc10706fa1cca22bc45908ad1c863d182b10b561a2a283c50714751bfe167890c86eb0bd41ba46bf8b4a1d0435f46fd9a961ad2360d3170f8d0dae1b581328d4f1b5428c82490e551a4605980b103ba408a067c2d1019d0836106926889e708fc279468b8e5a2d8439a45cd8afe04e2262c6d5098a174428c4513802a025a25fc3570551044e2758112811b12fc04644e98dba03b42e144738b9a09dc239411788ea045c23b44bd88ea11dc25e849a88071b542748a790a2600dc20185408d0f1f040cf46838dba03b4263465f8a6e126a32ec80b20ed196629f86cf0a25143616982f50a1913c6278845a8c0f0d5c3ab444d8026450a207c1070dfa13121bdc6710d9e0dec30385fd081d104e226841309d2448a22bc457020d18fe24a865e8c731b3c5d8462f847e23ca0d1c1a309e918b633d8f488c530b141bf82c08c1719ec79b45a390d63f7224dc5d10d81124624d8491020d15ee3f588ac8a8f07f40e043d3886a22ac2bd83d283e3125c3a7933108362cfc0f885468abf120434545319e42149c78d446b88d643ca26cc4d90f010fae14a83ea89fb003c0ea44b187de4aba238d2c5142613342fd80bf032e1772119c6db06c608cc0d283b308e2490a15cc27f0aea46dc26f89ed0571117633286630e4109b63c587890ced097e12f826d009e0f2c112442f80d236ca205c6b50d6e0fde31687ac86230c4433e8128862337c433c8de481b7040c0d980da824b049405b40db81b61e82086c0370cc60d6c086429b88161a9a14cc03701f10a4e01b866305860b144148337079a0bc2133c35b04bb1974081425b85321ad2050c4cd014107b639d90e683bf0b44010419d8eaa06720e4c025005a36da0acc62902b1057608188fd04c607cc22e88ee82b34a7c45541559bd619ec71940cd862a0622023c0211c5e19b470480471c4a149c0ac8e1103f61f6c70e404782b23844023815d1bfa06dc01b827f1b9e0724719867b1bd6033414d82f31b7a055407c41c982b23844051c037014505660ae8dfd0cfa19e40ac8dea82bb008402381df05a20aa40ae834d03924cbc6de41df808e0084168884d1056070c1148855044607b40e4927e82bb011c01082d105520d340ef88330f92089c0ae8e1d00d607b61388dbc82bb38bc3368e09008e008401b82bb1c4a080c0ae41df8042011c87382d10382078c3c28dea8393011c717866d1c1200841688027004600947088dcf1bd609fc71287450f2905761ab8e3482b30a4c71941558a9e2222051c57301f1028613882230d221ada023c6650cc638bc93c8ddc804300dc33281590c5e008441a86388043220404a8b27008e4c7c013802122fe01ac3e6887d112e220c2598037088210bc27e91fa808f05643178095164e00dc023801b03bd011e0ac862f01462cb40aa826704ba011c8298a3702ba0332023c1590c5e12c4440802122fe0254593806b0f9a07b431c81c901c60b3c8fd8047014107b60ac862f006e1a0a051c1590c5e00dc05181df8d0618e20e4c1590c5e00848bf8095164e01ac44080370d06491431c4159804245fc44084830392056498f41c9804245fc04a83bf164d0566010917f1102120c04a8b2700d605648fd827f249a3b8a0acc02122fe2204057c4830a1d02560578adb1659011e00e847b21a61cdc03b822907ee05c402380c1012902be010917f1102199401b80af003e18e441a862f090600b498f80291dc609fc28791fa815f00848bf8881006e199433180af0c7220d4317848300ce1f348f988970a3a14a48fd85190b6e1bd2057c67d263e028e010917f1102028c15991fa8147) (q (ReplayFast.packedGroup 6 0x12e33e804a857708dc081407f8b8e3662025c04b00fe3ae2025c07f009604a401284e7211e23b4419907120421d4c20c8b6480ff012c094807f05763abc26d875309ce3b0c193801f1a890c9e50f806d0c76435c743848105a23a545ae8ec4857701fc02581290e063abc751875300da3a1c6a2801f18a62b542098ec480ff012c094802500d201fc15d83ef09ce0c9c5948069004a1f1c3e6889721fa1f2442a84290c1e2d7c800442987de416c2828da300424672193c4e70f922d7c80b42bb80d200943e6889720ce139c805907b18a619ec307907d20fe010481e42b595aa147420d847b0c7501fe025807f035b14fc102407f8252012c03f812908f201a401287c721fa000c86f904905d2244484d407f804a419c0d68015094601fa0d6c069004a1f2483387c721fa000c86f88550e06091453f903d069a402c6d182a920fa0b1c36682ba80ff192c271404b864e3ae419382b5035a04a43da907121563894012908f090a012c6cf822d0f92000c41987e325e601fc0fc88c0864f0ad40d68129064e10a46de81290f6a1124761822d090a108c44687e3105601fc0df80c103f2218450f444982523aba214ce9f1b6e3a942428423111a1f8c8684327856a06b409487b5004a1f3444b852d064e112470e8b5d0de212bc2148e311bfa189469a4449804a1f2442a83ed08921d245ae8505a05642ec37183e9217a3cec0c49166889300945ae9099045a434c84d82d1202d0c9e01287cd112e1b6c1938e1d0de212bc214836705860b1c3cb8d34864f1b6c01287c721fa11242e3874906ce1414161854f058e0c9c3cb8da48893009484c822d0892434a296c2b50252384401290670e9241ea26cd24305850ad615a81ad09ca21aa20cc1fd1b3d0ad60d682b503b613940aa42b5835a0ad42728a22856b06b433681290f6a009415a88550832139426c852d0fa6157c56a851d22520de437182d10f2e36a22afc0250f8e43f4085902c8a5b19b447244d989ca19b44728b5d09b11396369820489b30ad442a880f0be21b8c84e44198f6a00943e390fd0cda0fb420c87d30216459c3d840498876012220cc2b510aa459c8369139200e1b8c878906b069a1b343404329804a29da0d6c1ad20a206b474a81ad02521ed4012903d14ee412216ac67b20c507860728220839319ec75a41ad83920fbc09481ad004a07846dd8ead12123af416a92d326023aea16ac9091d7a147416a80cb1d76434492c86f485ab16ec2e089091d7a120c60e8c210e9a147429680cb1d76434411687e50fd21f8c41788cb111a070c344855f00760b5426c41e1804a04a419484191b6a36e416785c7260e228c456882b10ae078220cc0af004a3a0c167852921ea2004401883110aa07860e081e1054d0ca609483291b7214a405286c2865302bc1f781290a524b4c75883290b6e4c0475983b985ae221a194c1290a524b4c75886db05d23acc16b868d0ee60d9c3b741ad8652139c71281290f6a000c3f186f721a204a437b87cd112e1bd409486f7090647cc28e91cf00061f8c2e085bb02e6242403e81ad09ca0ee4065858b20450ee62ca8d07077222ec38884188def162c80a46c3808e23921aac7cd0f3d0ca609487b503921b0409487b50f8e43f400187fd0f9221542e387db065237e429482cf0ded0ca62e3800321be1ff429484011d3a0ca457b82e906aa43d2194c6c306511f6e2e381291c3a04a43da80030ffa14a487a8449858e0d9c5c94419883211223e9c0cb0c97147456a41c98252192c01281c91d3e02bc750464b82521ed400187e30ffa192c3e98e0f20ca4344484848320e641d420991f28fa716dc2e385291c1a2bdc96990f520d641a4167932106ce401a325c7b50c961ee616787808f6b01b403492ec8c97192c01281c91d3e3a842418aa88c97192c8038df72012120c2948c6c8c97192c3e390fd00061f8c98386db1c1e419448490d106ce41d434090728f670bd4444477f8cfa3dda315c67d20e1012e116804b091917a633e90088b6b0ff4200843b0a3a16d22a0c0370a8102ae26680ab258904a633e877f0cfa04a22c5c7c710020b3c86990f5045a147429990ab019642b228ac06500d236f21fbc01f004a34f21f3c029004a39121bcc67b217d04a60fd812885771e1c1f340ff8932145407f41298e8e0aec2a883f70252162c1bc907d0cee17a4751900b1b1601a4312c2d10f2d17a601b803c8b1715441f8858b233a41f431587b507ab005424c81170c4904a615d855107ee192c094803706f21ee401e8e1120f60f546c5437996ba40f41bc8ea282530aec2a883f10b16467409442bb87ee17a43a383f1260241f42a8864b0fa619b481e82bb0f66009474047d7803e34fa3e9c58b0f8319ec83f462b857649ec05985e50f9a007c31547b98f721f0415d82d1207e3a3c702802522bd1f067fd87c120191ee670a8ea72106410417bc52900e104a63dc87b10fa60b44094822d22be2de401282f71d511f4e6fb8e81004a0ab48af47c18f820aec29380711d0115462a887d1806e139a3e0ce15057637da3dfc0291e191eee00f8d7e8f671f342f287b28f7319ec84247b58cf6410a3d9c7cd0402104c83e47b18cf64222325c06500d236da315c0250c9634fa1fbc1fb20e20c5e2c780370405013e0278226860f0da4110426987da44420bfc26b04ea) (ReplayFast.packedGroup 6 0x13641bd8fe889b301ac26c42e98dce01ac08486d91eaa3ea47f584dd0f4a3bcc011810d05d23f9a26ec06b1fd2136616886bb099f1e9477944b7806e1bca256c83502a91236257899c88e701ac319446786fa1aca0c0c4dd030110c62cd873c882f019c5594045803a011207cc0ed01f1045e08b8416829f10c40a7429187b20a421ccc03707310256322809481031b5404041f18cda07c221fc0370f090e4629b853a83230e440c8439d8cfa1f021b7c5f90a0d033632080cc86a71254239432f87e62d3a149c3f306a50a162758698800f001c256427d806e2862126c28f096d08762ff91a4803306dc00c41a78a560dba0c0c595043905fe0d3832e82470c5426741098456048c0848e751fda01ac7d4818100a635b400d817e830301ac7d48ef3004605fe3e388531eaa0dec7f4835721d9048e08481230aea03ac2de88ab086e1d2c36a84af087606041ce8437078205fc02b836a83033ea47aa8e751f723fa403584ff1bd61d4c629801b1ad9048e115810907e63ea47aa8e751f723bcc035802318a63fa43678bb10cd2142c7f3410d81621402084c46307e603b436e80e702123ee42de812306f619a4041834d0525042673a806b0dba03b42de8ef30106008c1a685010b3a37ac53f8fe681cf1b7407683f30e56043204ac5fd049a210a041cef31cea16047f6404d87de21b42688ba504e21adc05d822309ee013404180e6806b1b6c26c4019806a04a400c867d0919006604a83e90cfa006436c83f3012a04a403687c9000620cc3fe82cf050a09f4075843f030215d42eb85cf0ba6462c28e90f50a8e042221fc2cf04fa03ac14280030ffa0fcc83f8b3d0a3a43d470888350f2e362a13ec6d9050a04fc78e8f3f04fa175a00cc095003241c416783ef00da1f341428c53215e42b436993270cd242ac408914c8777035c21f40958776119c33d8094808b04f402243bb88ce03b401b800900320eea233c67d09ce402c00c902107e6002c2d6842888c3052427841099b5220d471940198cfa006401a867b021200dc004916720fd025601b800922ce40ba00cc67d012a00d400c8269003e2d142cc8d8a812b139401a8019012a09a45a284610b323842230ca9b16bd006633e8619207a00d41f7800b0c32139404a84610ad60062230c3ef00161d4c704806708c2119a30cc095078a13922b5c27109a2088c04180ba89cb19f401a8129091b419c193827109a244da052c63d2139025604a826909ce15ac01480a509ce02546fe801522aa09da052c61900ce1f244198d7d091a10a4272902a812b139c8008277006a139c2b58129202e192c1f7863503fa14a433d813d205e2b343698669014a0252325c02900ce120c96f851d0a4e40b40658749205518d66fe88351af915ae33e803509ce15ac134900b168a166613884d123fe166230cc129202d15ae27386191e0a00d41f7800b08c309c457d84d1174a15ac05d804d08c11866273900a8be317c407680e91e3517c680480eb1dfd0a2662180e90511170e033859c8b83007c2ddc06713e90f161f483c48b3b1f3444b848323ea1bd20b4c2d102d116661b680ba8b17007c0148d508abf178c38b86948a7f19f4833452d84522da2288c67d15c5119e31a8f1287d307ac0f2850287cb007c6a143c58a520b3c3dc84671066215430c42778cfa402a01ac035046619f413b427d806e0f1213bc129006a09dc13e8eb9006e00140598ea31d2a0ad400f876b1a8909f6094803504ee0d3c13e43bb8cf6138a1a7c02511da2d7a13ec035006e09f483888e5204109f601a812904ee01b401285c704fa236401a80370012459c83f88e5205d09f603680250f9a22b401b810b04fa03a44728f1c84fb00dc560902c84ef19f413b8eaf006e0024012806922ce2b0462985f084ef3abc01b8009004a01a43e18807202e09dc0c288e522ce41948c0906c84ef00dc472817c846700dc26f404b806e1b1201ac67d006a012c094823309b607f400f82771d5e01b43e4883316ca3a1a13bc67b04ee3b1a039c6d9030215d42e9851706d601cc99b83cf07c908ce01a8d45006a012c36c81db1d46020437341c18eda08ca01ac0350096070433e806904fa07f401287c910662d9213ec67b0db20fcc6c58da90ae619a428b827d0e41070633e8069004a0704025834f03fa0eec3e488330db20fcc80585d9205a2bfc1bd80210a0240021ddc0690f2e0b1c349434f806a35f401a804b0252362c20f827791ca1b6413b8573069e0eea0e0c035009604a4034802503821f244198d9703fa2d920e0c069004a1f244198d9703fa07041638693202d0eee36c85730b3a144428b42b18b561cb2079c7a30776064a01ac035009619f436c867b01e60ac41f480818eca02021f4c02500d21f1c42986d907e63c743d983e90f46459c2a789f320f90ac683f8f3f0f660a1e2a785c281e719ec07987a520fd03ce1f991670aee2cf407982b0806b19f401a427f869a166201ac04b006a09fc36c83f322220204214427f8096076c1b3827f0e8a20a421885cf01f109fe13f88e4806b04a4025900b0d2600d417986d90a5a3c74444854f0a2e0a1c15887c08a5b08343e0408194f215cc0c780810a2d141633d8f3e81f3239445080f90ade1162271d167215d112607289f1020510a633d902e883311ec8c144138cf6417a193c67b2139))))) (q (q (q (ReplayFast.packedGroup 6 0x120c93190b8831b014c2d140a785e6060c036818d014e2eac94882e90a9e1c74291851f08fa04e4627824a83db07d41e986a8837b014c07c885d045640040de81ed1cb211e47a641ed837a4c6442b80e720c106f6036805320b23a4c7ff8fb7004a19ec82b80811e2228742579116810301b417a808082ef1424408857f0f3503e607c805307de07b40de820f22ce1c8c1a683ef22ce063c462845904da21cc11c8f650166048477085cd05e605da107cf71037b0a1c0de801903da171c07c818f00a60fbc1078e6b22ce1e8c391834d11ba3ba42bf850908ba3eaa107c28703da02cc0de80190b8e03e40c7805307de04848b388c508b21c8c328826d069a21cc3c88239041e17341798a86841f0fbc8b38ef7264e2a4c1078ef4850f06f400c81ed01f23e8400c8e6d0b8e063c02983ef22ce231422c80370e4609b41a68873047223747758a1d0b9a12bc17988d50de1083e25787390a1106f607c805307de06f20f6c05303da3e3a0ded167037a1c8a0f6c0f9031e014c1f7801922ce23143d1872308b20d3413688730b6e06f41078e7311ba3bc42bf850908ba3f7a0ded17704d61a5a07cc1bd01f207b405985c707de08ac556843b029e12b20f6d0011ee200647dc81ab04ea070498c910d10ae0a1c0f6905c850f0fbc3668669088e0f042f181f925e638220dec0531f1e014c00c81bd04563f8a0dec0530456478207cc287037a0a6407c93191d0e2e8c78240f9824202cc2e3806d07de03e477285271b4620d44518dc521be4c9207cc0b307de006407c8aaf1de503e600c8ef723a609ac1e0883505e62d540fc8dd3064203e424187a7112a0a5c2344299850e014c810806d00a63e3c79890ad00320b4414d82991fc50a6e35d8eb885331df475f41bd850e014c82885c72632215c7b88f13200206f400c919121ce1cec7df41bd9d3206f4831428780da0fbc3668bb1050e0a6c14c85c71d0e4c64556843b0caa2e8c783429980da014c14c8f02853701b414d85c702422ab421d86551e750a6e03680531e620a660298eb92156008c50d428787de2ec41319319155a114c789828717463a6a143d1e70ab20c4c37c919a84c7014c828420f9f6e00647b74053809a014a105c17300ed081e16d82c083e7003c11e80d70c2506fe00986ae833b40bc33d8fa882bb083c27e41598a661eb20a7c48321c21bd2089c2e10e2901ce95c819b07621cd2029c1fb00a6044c1f78073064d044e029810d84563f4a084c1fb202d03e64198855037e1d7c15540e7859e12fa058c213014700dc00540838cf6430a040c18506ae172c5b740538146014c51180830eda020404184df0cea0fbc36c92790212014a041c08301da1cac040808300a602c433d80e70cea417a073c6dd12b502c6041808100d6014c012867b07de1b7493c810d2179020e051808300a601ac01287cd112e19ec28291b7095e267486140958cf642f2041c3ef012a1b54040808301620e8c33440b181020254041806b00a600943e6889707de1b5493c8669006e19d453c85b7120a0d343d7846d20b612147044095810602040298429012a19d4209409580d624141a68095047e089204ac67b217a0094035813f058e19ec482834d0f5e1f143f281db044a089c114823b01ca055491b86bd1b51020e05180f900a60204012806b0cf624141a687af044a08fc5c78481090638da040c08100a600643b680e681030204076872b029e014c04080830572141436e80ed012a0bcc162834d0b02430a04ac0ed0dba0a1c444408180a6025408980811d0e01ac012857305921b3c1f78bb120020434815408182b239840ac83ef012a1b3c0898bb100a615cc16487551d2a393476182f50162140c0408a1e82b3044c04a857305921b3c02983ef176201ac012834f1ee204347cc41138226053e511805282270fbc04a86cf1762014c1bd810980d6009433d90bd021a417a04ac0a3012a03e62148052812b014c0ed86e7012a039e33d8f9c812b0de4168806b004a1e02041c67b00a7014c08484e90ac603b40418095033a1c943ca409587de01e4076872b0dba1384274856324d60c041868159012a0f6416f9233034a0e14385853d08cd0256395815c8107042402986dd01da1384180830d09d215bc2b182b90e560fbc07391390106081c33b809507b20d745a3878d029e173c07c8112812b1b7407684e106020c34274856302060bc443486c704c60694260837d03e60254447829a81cf0424073805282274cf408941c18206098c105410980a603b439581090f4a014c08486590381042602982b90532014c36e83ef05f204248998fb885f30e4402986dd07de042493c82f88723118c23942f980a61b740868fe6853317bc73a414181da1b742e14113886e10d42b1837c8107137c8ff803705320e440a040738daa100a029c22b07de01cc02982f9010615cc53a8e770226142473642f980a639ac73e80830ae61b542de8e41115612bc08740838dce014e051808300e63ea47f580530046133a029c8ed10aa0ff47dc80531de60be466f8b571fd10ff603586d907de043493c8fe681073ea403980830046006c1fe44d98cea1daa1fec3ef1de635b4075859685d3346c1fe408380d61f3444b8fed133a0d5c25791b7010501ce084876d05d21b9a029c0eb00a601ca174c2e902123d547d48feb1f72) (q (ReplayFast.packedGroup 6 0x1ca1c2cf8503f60e1201ac36700690f4e3d483a0878f19b400a84a314fe091420d85130d5218141c1879287830fcc36a86690782131432b848f09790f0629b840d09790e8e1f986cf080d0e46264913c8713014c1c2cf7906fb08ac558424f8cfa093a13fc45f04fe1a0a1bdc6d113d90dde3e8913886971e8c36c834b0a310dce259803a869f459c6d4434b90e6180c210432d80c645b2194c9bf0bc90c86259899c8633172c882431380d6314a0f8c6cf03e21da2186d07901664112183c90b232d0b261649074855701a430b41c186ae172497081c1055504b600d812c838307040b7412d80c604b2180c37d09510be600a866d06ed04b6061812c85e735ec0598d7485e319b426f42e980d2370216fc03707a90b2605990408573171c1dc42a783f6015a14dc1fb20910a6682381211ffd069e2db81a6852f225487f8037000a108c2e38418850f14c47864285884e2aea0a8c037000a0aa488088550a3a22540a8425184a23d8a13ac08f07121572136c0d7001a0162135c3f1264d098e2ee86490996498212ec5cb0dea09568e6910484a304847c1424b803e0ad2124c01f264507de00d81f682db00ac2a540f781ee05b211cc3f32389088611b8222841f1de43804207a68a095411383d106d107de031832c83e3092428d41ed8c421a1c05f40758a9e01d20e0c2f30bc106f61ab85c9220906be00281f1078d06760ce8a7e8357039412e41a9892212f20ced26f093e49f445982450b221f520c7c305040d063635086a70a72126a0c1c5b708dd058618282db0e3d0246060809082a3485c236412782a2049c090816100d6013476341618032058400f89152185058623182a100ae36a20a8c67b024d053e02686e6824f049c0a78121009a2a7473a414f88c60a8402b8d6d024f048423182a100ae09ac1e091d303ee0bcc98c829510ae0d2c110412180a604347c7411d803623b2086c053021a013408e8eb900d604840ed86250b460104856412180a641440268eb900d6043400c90b1023a007c0ed87cd0c4a168c44b90ad04e642ac240814c821b014c7ee810d08c60a8402b826b0782474c55a831907b2440c14a8193060d0436029812100d608ac086412180a6168c08e84630542015c029816104d60f048e98ab505e60a54110834d055621546978eb8823b118c150805700a6367a086c04d1ce5031603580671b69029e1f78a74814b009493140a380ce1714241814f24360312040c06b00ce36ea02bc0570022014c08680a3030d015e0408057202d020602b8081014a029c08683ef22ce014c0ee8835213e047470e410d80ae0c9c086411d8a520d5c39440a780ae4122051c3ef01450296086808100ae4124052811d0a4e3c3c09380a7009a397208ec0a500ae4662052c05701020434824803707de20d402687b5014a149c1688f0f0f061f32052c0810242015c79480210f6a38747578487004a19ec05291ce821b015c086408180a6423c02bc081023a015a040c0532042015c3b5866d0ce2114421a91ff086e06bc2578541174a0fd402983ef106a08ac0c181770b463ae40a8808083073d4c7f08fdf1bd20b441168373007505de00c8f8e82a33e3c168914c814f014c1f78597014e1a4207cc5fb0bfe4a62053c21b0b2d015e02680a7001e015c07c817702a206a4163818307de4c9c33785c7205a149c393914b0f9637f423d877304a21aa20c1c66f0b6606720bbc0f900ae029c0a88177096240ac589902c82ef29c40ce415180ae400207cc18d00af029c00780f902ee060c0c781a9037a0fbc53a82c70242014c0ee800f155a4c6442b84bf054e0544179814300ae46ec0938e52831f029c00780f902ee060c0d583ef14ea4c6442b9061097e0b1c0d4418382ee03e405381bd03da060c23c8a611d85060e0bb80a701f206f40f6812100a607740c785c700da2ab498c84531046215c0e0815106ae05bc155818305e6173477941ed9d2a11e40c785c700da2ab498c84531046215c0e08fc106ae12fc433816d1dd6287425780f7252107063698b570f462a2c142868a837b03e405381ab001e0fbc02981dd001506ae2098fb882ef029c029826301f206ac0bb8eb9001e0fbc0d482c714ea06f4040c0532162020425f8f3110aa287444a848c837b014c7f287bd06ae12fc42a8821112a219c4ce886f1de105de0298eb902ee0094029806d143642aa0bbc0531fbe014c0bb41ab80a603e42d141a98cde27da07cca71014f029c07c818d1d0e01b41948fa881f303e40de80a7031a014c204806d20622ab498c843b08aa3a1c32a8ba320562bcc0a7902d0cd63c140d5827503821e3c0f68dfc831b014c81040a7837a03e4036805303ba08ac0c685c70242029c0d48357155a4c6421d882310ae05bc155818305e61734770805303ba01b42e3882302de060c17985cd02420fbc3c886550f9a07ac77a93271ded06a6090806d26321f340a880251d91054677d81511439029e07c81bd0456063410786e706ae04842e3805303ba01b420e8aad263210ec41188570a8606a40b780a70555083e07c822b01063fb20c6c06d031a083c2e583570472287406884af08764364446889321be207c42983ff02da03dc25f423986ae01b402982391ce62414725423980a61604798420f80a6077403683ef1d823f940128127102220d485a8e2d264e) (ReplayFast.packedGroup 6 0x12482883ed0cea138a024c02f2042414401783ed0cea19a436f862b081a013404083e51d7238946cf813f0006349c0618f310fba078c02480d0866b0cac154877310aa2e5c94243318952003c00343198a560b4c08942e1a0ea10346d04123a01210346bd40a5805e06dc029867b0cfa029419782d309ee048c21b831904260a943d7921f069a4822091c4f7036e19ec33e832f02460b82197c05307e6422419884ba85c30c6433e802f0cf6029416982e1003e07ac66f8855109a200c43d88bd0a6633c455c84010dd20cd423e8430863319f427e42e18cfa014c81e84171c210b761ab831885b301b4255416582ca40f2137c01f1219091e23186f3064d0786029867d08c60c9c81e80d98cea1bca046d10b0a6e0d4c24c808d2622197c06c864c82bb00bc81890211afa057481641cfa2ce104a0dfc06702b9069600f858b095a05146cd416f9a6a38943bb8e08829b00bc80540a580a6402a04ccdfb1c0637fc5798df4805f00bc01ac6db0bbe0d9c01a803705860b640e781e0806b1b6c3348009048d00ce2e3816e805f00cc33986d10cd2261c004802e8067029401a814d0cde19ec01981db04de02640df83ef034a448429486e72186132c15541bf8cfa41c429485028133029401a81670066053413787b503b6026416e8d8320ba21741fe40a5814a118c1f8867d00660c9c36b9121006e004c263834d03f618ac70884550a521ca20c9c52b055502960fd832e806b064c01a82e1037e00cc3da83b3014a14a41fc90991c3a01c475743f987de11e489084e107f111e60ed86e715320252052d0ab1d72423c856848101490ece33e81db20e224b48338a9920f50b860c982e1006b00d410942e1837e064c16e81b7065e0b8433a898511e2412424f8e0885c30fbc3b5912108250b7633e803303b60b820dfc1930066003c0df83f50a92034c33e84790a5202cc026800b0e3625420dfc04d065d064e019801305ba06fc3da854b0a520ecc25681928767140c2fa83b28a07076c23685031259152e1f290ab211e499c85641bf865e0fbc0ed80330cfa004c16e82e10f6a152c1fb885d20c206fc82d84451c11152e33d8675002e448426582b5064d0cbe33e903d073a0fb489f42e1a0e20fbc828913f0b450b76019826f8cfa11e402690670e3641f41708d8a829b19bc11f800f065e076416e814d06c209bc58f40998cde08fc3178039182202649164291a5a2388a0dfcd8107fa412a01ac037001e08f451b87af037e157411182d901ba0f2a009c013047a177c109803704fa088c0df82910069150e33d867d2085150601680291e49098e01680251d5502d650992c508e217ec05a82628a7b00b46a7453b8cf619f432e41658cde005c0b24539804a0aaa28cc02d24b913a601687be895300b43dd43b39b5613a471a436f803e105a197c2d9246d0b8603683fc8377007c0148d54834b076c254415d8b8a0ff20a6c66f02b900ce01981238cea1422089c51908c900d616c8102806703b436e83f3022633ec1b380330d260b8416c9279006a0ecc081823503c1044e08980ed07e6165a089c67d0246069429c8053022613dc341845f069a16dc23780ab08d9044e03280530906044c9188897029a4202089c0531b26363c089825c834b048c19780531c0a35fc8209045003e0b8423281a5103e0d3488283190b6e117c81c412380a640f4197805306de06ec833868308be0d342db812308dd06ee197836f00ca14cc02985790247353c091839c82bb040c0dd815c8a730cbc1b7c0531c21048e2bb8122865f004c19742b186de0ac42a645318a661baa28fc7e9220d0c1e379851e82cb125c3a78165060e106a085d0090216401a291c5c524ed147e43987a30bf20dbc15885448a37125c0a94519900243d2289c05307e612ec808450980a60fcc25d839c8a0f014c3798f2283df01ac0338dc283a7009400f8d48837f06fc11e8a370cc6074c471822305820ce40f791a686db06cc081819506d913be0f3894486db02fc05b84ef06d9141607287ab0992300c35a45038556115227fc527055513f6029903c89ef014c29f44e9803e15e2003c23f0286001c2ab43e5804a0f92272c1fb208d13862408483008d137633d81fb2099064e84c909b1c3a21fc75740f3832603cc6a544298cea0fb48b38428899f108c93a91d08997009400f8d468993039435c44c5829a233425f44c180a60e7225ec0e50dfa088a21ec02d005210f225cc719064d12b6012801f1a8112a689085a2893f00943a4446d804a11b2248c67d09710c068ff8301259e47620fbcdab1c6a430c43781f6891b07ec49644798cfa013483844738cf63b4a1cac67b072911b601687d688d319ec48944678cfa3de222ec1db0cf6093c7bf4459809a101a22ac67d2101114e2228e30886f19d41094327864e07ec1ce44358cf619f484642df83f6423a14cc0530531094602982508163004c05840ff81fe0b7a093c1b7024d04360db810c831f1b2c0c740f9801a03e2210c0530d21061e0298186883308ac7a9440d88c6015a0eec05303b903d622f86830b6e03d2203c3891cc1100e368867112b50e261c48f8f06fb0df41158f5487ff14a415543858ce21daa1bbc3ed06ed0df61be8f79070a11e40948f84870b0df41c28f7887fb48c42f94385870a3e7c2e2806b07ab0094991407397fe))) (q (ReplayFast.packedGroup 6 0x844f6418988be126c07681890e860c1432d41ed85c209c450984cd014a07b405d8afd048606a41818566834f4cc424b81a684870d3c13382430366089a1a7c22301aa08921a1c03700122a3c99742af8ec61d843ad82ae82bb2694691822502ba163a19acfc9045a3792198cfab045a3782094c02f02510cbe1af871686370c2c17e42d185a20932025c04b09cd0c662a485870ff60d944a742ed85da08ac006826d00b2101c41280190ff624fc48d80f1124d0c5618a801901450c56017801908b1074e026802503f6074c02b80291ca603342394297a1e20a5c42a424da65e273c534421f80da494a01cc21f00720934479430782be054c114847b1b8d0bae0178f6d00324112172c02f1ef2006484041138a52044a171c6791f5d0b86138932f0e8e13345098471157d0abe1138ab7227902c6113913d092e02c2152c719024d0a0e01380231dd909ce1ec82950ab909561f7803e83d30abc73e81e925c5091e25f8df28473039c7fc420f81ce35ca0fbce7b003635c20f4c8151cf90786032842e8313159420741598146006423181e10cfa056427d85c701a607dc10781eb03ca07a40c480bd0166059c21e82711275083e159903c83ef118c00c84fb01a6171c33e81e103ee00a40f581e503d202f404a41f78b8e01b481e83551c2102f605e8315018e2c6c1268af0831300942748e8f062a09c458d415988c6028c00c81f7031205620b0c6f302c210fa0c4c67d005207ac2f8820f01a61c6c28c8f1b031220d2107c3f3041a059a0acc67d041e41c433e846300da0fcc076820d0de6142c010883502b1083e0f0903c83ef19f405181e108c601b400c903d03ee00a4315820d012907de23181f70e360d5470741f78f9a21f444b80ed0dae1bcc0a09255008d078603680410cfa41f416b879703c2362a0f3c3430e6107861f68269006e44820c4c3151289059e41a853c82b302540ac8d8a82ab00bc7bc414387062cba065c279057d02fe37980370781028e0178466812b19f478e4049899a2822017c02f03f60122045c1b3017d012601780490ce615841ce402f805e022c1f780490ce612e2017c02f0116015c04a816707de050c0298049005e076c13980cb02aa168c00b80a30825050e02493010ce61c6404140cb847e19cc0a181d9245a0a7417283d1051e1bec1b48b1e812b032c045802f00ae014c1f78189009219cc0ed867b083e055404a85a3233a007c22290c28313022c25880488117022c065c7330091022e29f8189009219cc04586cd03c21e1c0658307073907860f0808b009219cc284839d076629a413880f283c3062434d408b831219f481e8e1109060124339850908aa022c83841cf890e371a0dfc3cf0a09069612a842283130124339816f87da1c641ce416584220b8a091c527024501c630f800f0446089492383cb03b10126038814d0091057601b8203082905361098037089901c602481fb00e103160128a9680e3031427d867d00e241f4024867d005e08fc112834d000e003c0b280c3201501c633e907d009201c4062413fa5a215ec88340718a5619f40ed8e1120f604fc81e8a5f00e21334246413f8cfa00bc80582d30a56054c0af847b045204fa07bc3570b920aac03487c7121a207c07b413fa20e1ffc87a40c5818a18aa085c2830a61031633e867b009206dc197867d036e076c1238e1103c20a94053853300e21232061c53305a60cd2058c6b1041d029e055800f013102962e88390813308e42c640498092026433e906707de02c204cc0492136012404c867b005e19f48338057034a405c18c8e1c8133029484780498132183402440998092030c2948099014e048c71840a7814e026602480c30a52076c08583ef024602640628a7502a9031602480c30a52042c091802f081a0fd405280c48247019c4914099805e042c02480c30a520fd4052809905a62c4c091823f1a060cd2091ce39009a2bcc0358dbe818b38bc036816e8133026402680c4821701240618529014a19f40178e1100ce120c2bc840103d621f443c885721fa337c08540c3809219f4052802f018638a483a85c105c1030e33e867b005e14cc061840d02460b4c026808107ca04fc3e684171b9a21f445b8e2a824737ec1b78122818714cc33e8e0f2012120c2008417089621f2024c049086e4174024802f014a030c21b869b02ce14ac206900120b6062416989e720c1030e21b90508093029402490ad20ba0fb433a80c322ce0de2061c0170cea19f401781db018608fc317815d028649cc18d851d2312243c83e40c3805e029c20690c11b4e42ec00f8452814f19f483e40498cf600bc024852b018606fc0a681cf15aa1034053801f1b09053611f866f005e005c102862f24e60bac0a692e8837f030c024852b005e05740e7840d1c1241840df8d82839f0cc456a415d89e6053623d89ee8187030c024852b005e05340ae869b081a06261f781cf0826360c0c4850d1e25057633d802f03b60fb433a916702ba10341a78155217a007c3a4415d87da19d48b3839c829b030c02482d30a5600bc0a6840d02ba148c4f388ad1b4a38bc033923082bb0b4c33d8e351b560134033801f0a1a3b246938f4103ce07da0a6c67d20f60b4c29589e708a9030e05280c3005e40040178428818719f4017814d081a01b40ae4049814a00bc81082d30cf6) (q (ReplayFast.packedGroup 6 0xd6448e810525aa067c497409387e608ac1f683ef0cca052c2ad831880e702240a3807281130354110855e80e7010c004826d06b202242aa855f061628bc049404f808601cc02780b7265e10e41978147015202245838092816f09c406b90db077a02da056c3d701aa444a04bca69265e09041a2409386b20fb41f782b708b5022606b822b001209b41ac809325ae04d40448371063d024e0cb83fb0171013e021804f07de144402783f107de1244027835f00e600241f78093004a01ac2c4867d0cf61f343e380ad10aa4234456881f0381024e02783ef08d1024688982270756040a044c009028e0ce409a404f8112013c1e783cd0a0a238a044c04f048a238a02ed1011ff5013e0278223012201cc021800d00ba02242be856d0342024c0a382410205024e115800907da0fbc24e813106160852044c0090cce02241b581330c8e18c4345408987e20d7c1f980d3080e199c0a381490502040c8b1868b0e620e341c083e109a5017604880730012199c006805d0126040a02ec0730122017404480df009e0d7c02183f3045600241f6866707de19941f8800d070e0e3c129818b0e1e1b2435f85af11a619144f1405d84560fb41f7800d012e040c10a884500b2118402e40978012199c00680938616051c092868f034204c2048c35f00860fcc1f686670cca00341ec83df01ba024404981f5052a017496c82e7055e4ada049c0730126002432381490ada0daa049c00d01ba024c1f683ef09e209cc02e409181ba0f64027835f07da19941f8800d01220a5414e8093011e182460486a3076e129a048c00d01ba01740398059029208dc1f683ef0229013e03983ed07de003402780dd051a0a3c02c805d08c2024a027c09106be101c1f9822b07e2040c120844f01a60dfc04b835f009d04562788092812301cc0048147063501ce03983ef012901ce33e800d00e6024409280f90086045419b833b0672017c0a183f307da199c1f786650b521c3415690710bce24fa0a1c00d008603e408a833b0672016406f805f07da0fbc22d4115824a0fcc33383ef03460452092c3ed07de0d1c1a48743093904561ef83cf07e6199c1f787310d1e28cc2c185a70b4206d40e6833f055a24f44958105123103e61f9866707de02a41d887310d1e160c202852e81530d1c1a4826c812319ec1f7867d20fd01ce02183f300e60244115832307de161c1f880d3009e25144a982fb06ea0fcc1f783a91e1502461af809101aa1c12048c35f01ae0fcc33383f104f206643d380b724ae1dc407c85da80e70244054835f00e502a61f9866707de035c38280b706e20f6c27a40738086024408a866700e60fbc1f883f301a61c4c07e822722260da41d6872f0e6a16942c18627063a24ec498894512b2253417a80a8822b0fc41f980d3081224ec07e84ee8123010c11580d506be024206ac00d036609040a182248123024412080e48123089438383d906fe101c1f883f301a602442048097842a031a048c3f107e6034c02782cf1281013e1f983ef07e20c72021c22b0086013c04b8091022a035c1b887a10012199c12f80d50585045633e8c7507de0fcc1af83f10e36034c0cd83251262045415083ef07e2056478c411585420fbc1f8818502b23a7a07ec2272226088c1d382ba8123025c3338009058a18a400683610121025e027804307e60fb41f783f1079e025c1c882db06820cdc1af819b0a92034c33e871b1262247c4a28951020a0a1a04bc3df00860fc41f980090cce0fbc16082c3060a0ce419e83af080e0d7c0698097015a031c33e8610818f250449a81b9127102b61f983ef0729025e1f7835f07e6199c332824503160e541f683ef0a860fcc1f6854907e2034c1f7867d0e3614a44a8404f8012199c027834f06060e44160404f8012199c04b82c505860c3c0278224812f00341b0835b0123040c06e82370ab9010e1f8822b07da0fbc0068379022a101c73a806901220d3c02180971f6a3f0c01380030ffa19e47ec80c7058e435c29480fd03f23dcc329409786f204541158e75001a02441a7804307da0fbc2e380971b323eca04bc0430b8e01a411583ef001a01fc056847b09023f242948125048a025a092c383043a46a44a840ad8b8e14a4526404387e608ac1f683ef0cca0fc40068fb71f8a3f44259802700d236643e687bd112e0d741b191c10086040c23d8fdf053e07d435240919cea01a41a683f307de0fc47798283030a04947e28fd1096605b40e587c3112e05c43f691c1015a11ec048412587e20d347798fd30b8e237208ac379057e0f4408a812501ae0034139411586f20afc06b80090cce0034160827307be0f641f683ef04da098413285b1022a436c275845a84cb035c006855c824b09b413280d7024a1c1215fc0090cce0afc16083af875e0ec619d833904d90ebe1d3800d0cc2040c1c08b2e857f035c1bf839107960afc081439186820cfc13643798cce00242634371875e0ec405b4023804600a473a436f8dba03b4036850086cf014c1b38e7506e21fda1b3c05309b50d56033835486bf00bc00c840686a73ecc0268e6c868b032c1b442af8b5215120d8c341068a075a088c6570c9218fc0a9403982be08ec33a89ed055e2d740a98b05091e4a6c08881b100722ada1a7c3cf01d20c0c0a3813523d604c2133c23b0b0a12f2121c6e10da2) (ReplayFast.packedGroup 6 0x3fa43ec8b5d07360da4257819509f102a607d80eb020a02c4115805d018e057c11a811102c6001400380fb006e099c1e781b101521a7c09b86310741031e0598fb8816303ec07582e0815300dc00280df2469017633e803280b700cc115801d0cfa3ea2019c0b3045603ec075801d00b63fec65d8fb3005e0bac7b685c906ae039c31b82cf00ba215442882c90a421494410889511ea1d64054903900da162426280330de20e9426b817e815302cc01b867b0ac2410a02dc22b01f603ac00e80a9035e031c0178fa302be054c114823d08f6379488383070fce207c42981bd1f9e0b840a984950222057c11a823b005e001473a841106a2016c08385d525fa02c4081834d02ca331403940c781f603ac05481af0456007401b8005020a031c7d182e101fe045c5af83351bca11ec28f40c781f603ac0548105018e0094034809b003a03ec0758129035e00dc002811701fe11ec07e87c50fca03548068df7045a441a06ac02501ed031e00e80fb01d602a406382e11d01031e07d80eb015203542e480c681ab04a41708eaa818f03ec07580a906ae00dc16780e70b26215428e8821221644141708db6815308ac06a80c701523dd47e9817d1d3e0064167906f097e213441586ab038502a606380d5003a00dc004806d0b8e02a408f84071ebe0c549978f81069a18dc14b8f7d0e323dfa08fc01d04ee001401b83e9056902a6115801d1e9e3e8c0548e6f196e0542063c0d5045601a41be8135026604c47e4811f018e0ae46f2413584563f4c0be8019004a03dc837413380d2085c08f8131806e001401282b4823f171c115801d1f4602a47f4815116ba0d5c7e740d58456007401b8005005e3f4c7d180071f92035442a811f03b20b1c68182a8823f00bc114823d1bca12148839259084504561f4891481f7007407d822b1de603bc01b867b0a0d03ee115867d1de503b62e28a5281d3001404c401d823e007407480ed006e0024890811501f6182a08ac115023e006400e80e9001200dc890862c81f7045407d82bd044a08a4368811f003a03a400480372242172413d867b1e8d047e074801d04563bca08ac0e9003a08ac08a802f1de504161708406803b047c082801d01da00dc0fd853a824b01e40ce411f803a08ac0768fdc820b08ac076801d020a00bc01b804b0686084c3de8e75061237a2082c01d045603b40828fd3083201b407d83430da20af40118fe10a5a0892082c029003a03b401b8009224203ec1a186d1057a29242038225045219ec5b490b681fb421c76c8e18803b007436880fb806e167a00ec01d016603f408280fb05a90416059801d01fa00dc004852b224200a42a18ad509b903f600e80b304563ee200ec22b006e001407e8fe9020a3f9c08f8f55024a3f4c15a8a55003a3f1c26c8d6c824b08ac7f481051fce047c7aa852b01fe054c0af85511bd611ec114813f1fd9047e295822b05ae085c7e980ff1bd608241f1410584563fa40768005035e001c0828fd31eaa0ae46f541158686101a07ec0fd005200dc0048005009644841a182b50cf642a485381931d69041638183c681fb03f401b8009224207ec33e87b081fb03fc0178029045603a401b80090a5644840fd858d080e2bdc18840fb806e002489040f996da07ec7d940f1883a2a741a940df845e12d206ec22b01be07ec06e802f0ce63fa43378fc71fce3f740788fed0aa23ea41e182d310ae0ca488c82a881e3149c01b86630b924b443ba9127115a0d341ab84251ed2131c3d78dfc81bf00bc3378fe703f63f1c06f80dd0ce63fa40538e75004e01a43ba802f0a661f34931916f11f211ec6f5823d023d037e18b802f1fd9037633a81fb005e022206ac89521fe183c2678fb2818f03540638fe881ab128c33682f907da1bb412286a8818f1b840d683c6817300bc0bb40b79ace248c69840ad874639d433c84b300d6009c17884df1fd60d2c2db911681530b3c7d140938cf23faa048c13d01f6470a047c0650415017602e903a81132db47d9407383f601ca042c05300e715c47e5405f8cda1bcc02ccfeb03f647a2027c5290ca5010e41a8665042601cc1eb83cf00be013c02183f3045600241f880d30f7a0da49978227010a051c48f82fd00b20cdc4a040859cea3bcc0cd823080b3013c02f83f107e608ac3de80d300e6010c006813b00b203c44944059858e0f5c38383cf06d20fc41f9822b0f7a034c3338665010a064402c8957068e0ce4384895505461b947d6407388720fcc115804f00be0fc43de80d3001a01cc12080ad044a101c1c1837f011e24a44a080c700a203c448f40738206039411380fd01220eb449884c90d6a13b456f822b00120fbc1f88e7509aa061431381391de5017e02f85e30872112202fc089001a024c044814700e6101c0548339067a0cdc006805f07e60fb433280b70a9216a42ad40b7801a016406f804f00860fcc11583ed0cce199438687fb05da24fc49981b9126d02a60a383cf001204d409883970341024e333830b024a1e72044c5e3009e199c044843908920cec1a483410f3a024a044c5e30112112400680dd0aaa0162044c04f07e608ac77980731cea199c1f7800d079e066c0c280890a9e161c09287a30c861cba044c3f307de07fc1b2892e80e7013c1f9822b07de02241e7839101520ec40398ef301f2161c1b289430126)))) (q (q (ReplayFast.packedGroup 6 0x1400382cf05ea00a403f805306ae1bbc37f874116ee19ec03280510452384403f8053006e089437983bb1d51001611580a9000e01fc011809f005600dc00280091ab600ec26f8f5c8077101c003810106ae00ec7e980491426060c6ea403b86ae101c003810f0b9612bc2378a571ba9002604f80091fa6001c0b68897008a08cc10d805b00e239d46f5806d000e00ac3e2881d02da225c0b982dd000e00ac3e287e51fe6121401d807d095e030413880ba80e30c842598ff3007637ca02dc06d000e00ac3e2881d228200dc11e81f31cea06141da83be808b001c0b68897005600dc10d8d6f042634c424283731b8e1aac73a4009813e35b4004800700563ee404383071bd50026003802b006e00240388229047a073c6f5400984363f9a002c0a900fe027c022800907463fa401b800500b601a40368e75011a3f4a02dc2d3000e04f40158037000a470c3e2890d00ee1cdc404889102ae147408c910b0836109c8a88fd28013027c1d18fe905a6001c01b8009011e19e425d8df0808b02a403f8023013e011402d807b0882021403681e1014e3f4a042c085000e00dc0028ba9103621540fc81d7058e137c1234085800e00dc0028065011e2d8c40d405b80b601ee04f80370de6093a022c0a9000e01fc011809f005600dc0028f4d18fe31ec03d8de3047a0764163808503aa03040fc80450fc21f7c42987c3097e01b47e083171fa50216002827480f702a4003807f013e00ac01b800500ca023c0b987c5058e0b4c16582cd01221f940ec81d7010a147411481f90d9e07146e3807b10361c341c785ed0192110c1f5853507262c0445740a9845600747d4409f845602760298fc6804708ac03f8053003a008c7d182e3012f12dc03f402380fe025c7e9806d059e001c01b8009049a008c3348c530d9e021204bc2cf000e03a40118e7500d21f2486988550452039c0ae8fec80ff001c080801d01dd01460298037001212ec6c8400781f603ac003805100fe00bc04b809d013e40ec09084e4812f01fc017800701f603ac00e80971ec607743bf4097800e02a404f85f103f6025c00e80fb01d6001c03f800900ae0a246bd806d0f2e19ec16b84c3264e3c22054c1dd00fe001c07d80eb0c55025e03f802f00a2001c07d80eb003a025c04f903b03f60a6204bc01d084201fc00380fb01d617a400e842100fe00bc028800701f603ac04f8f7700320b3c3c1830d01ce0d5c42a87570dfe2edc0fe80691c1e362475080d7012d027e33e807e811308ac7ee40518456001c07d80eb1fba014407d80eb011200bc08283e9013d014607d80eb000e0144044802f020a027c07f81290cfa41e470780e710a6119204fc0fb01d60144003801d0bd10226028800701f603ac044807f005e1dfa044c051000e08ac07d80eb003a02247e28fa71fa6027c58e80271cea4cbc53480a9069a0e043de89a306d22154065882101ae44146f440a9800e08ac00e80fb01d63e9c9978a6916ba0d3411481691fd1027e03680070456007407d80eb1f4e1f1c42980e71fca2d746298fe88113001c07d80eb0112423c028800701f603ac036801920e242c4016808a8113001c1ee4051800e03ec075803700fe02e40288187143a12bc0fd8145000e03ec075802f003a09441f28a490f8a1f1c4488853011240540739096811304344ce902880ff03ec003822b01d63f72028c0fb01d6001c019c22b0b45001e00e800700a208ac7d4400780a208ac03f8f55006610dc003405b806e084a003c01d000e016c02b805104563f4c115805101f600cc01b8005056a171c036800723fe0c0498c8b3f1046022473a80e1094a34c40b9816b02f6027c4be408995f61344095839880ff001c0fd800700a208ac7e981272632215c2e3801d00ae03ec01b8009028a459c73a84a5041d014600381fb0066001c00e805700a2022400e807f1af90226028801d202d0146028806d00a2001c07d803300d2019400e8057006e001402683011b7218042504051803a001c02b802f0112116400c8d9700a2427a045c3570dfd022600e800700ae00cc18a805d2632215c03f80e71b5501fe01b800504950176017845880b707ec00340338066001c07d81fb01d602cc00e802f08b2006402b885d00b63ff4179806d0491016e00e8057016600bc22c801900b601b46c0904f03fa181a02dc01d00ae0064059805b13524c8c42a801f01ce361a02dc0191b02413c028c2cf06ae09ba019c22b000e02cc00e81fb054e3f4c0788d66800f02cc115805d011200dc00480fb00ba00740038033045601447e9861b1066215403f8e75265e29a41148381236a3fa45ae871906d20f3c0ca808b095e0e6c11c8fae80ab01040394051806e001402e801d000e03ec07582e1022e11ec019822b035e39d401380ff00a237841988dc680a308ac003805d01f600cc07582e116e639d2003c05d045602a47e98033000e01fc73a4007816200dc1098005000e017411580a91fa6171c036805b016603ec997834d00a23eec6f191d5034901465348235265e0d341389113006e00243348213000a001c00e8151058e075c0bc805106d21d8c91386b480a309c4889932f006e00141e780cb032a0db402a805101160bbc09b40b180ba08ac0548fd300b600cc05980fb003a00dc00484071e9a186c138932f10aa19a4889834d198a) (q (ReplayFast.packedGroup 6 0x118c00180190cfa014c1f9820d06de00a4031854104ba3722011c00300a6028a004c0070006076c029892d0a1216e4997853f069a01b4029802f0cfa3de416787830dfd001e001867d005e014c1c48025005601ac00482a10a12001c81e87810a16077a003c67d005e014c1d182ad000e435a004c0030cfa19ec029907f005601ac001809b06be009433e80530daa00f4021809508aa1424004903d0282142c2c08e110f6e41ea004c00301360d7c22a8463005e0e2433e8205001210fc2c0834d0045010e001805304ed00f6001809b00a604bc13b402b8136000c029802b007a09dc193812f012900f6001809b06be014c22a8003005e0e240128069011500ae00180530a7e000c029827f04ee000c04d835f00a61bbc22a40278a7e000a009c5290be9003e008803c801341ec8338e1105ca172c10f40078ef609da002d0f71b1a1e2c6c94003845600147ee800700063f4c2e38009233610ac4d94009885a0a12003c0031fa63f1c004800702b63ee2003c01b000e00240018fd30b8e3f1c1f7804d1cea003c3388385054a19a436884a51ac9003e2e38fe9155a129422882b91a61001e00384591f8d001e7e3800700133f74002c09d001e014c1f980031fa6001403886d50cd200247f480210c4612041df8e750bd629a4138838101e606fc1b44009801e3ea41f9805300e21b5433480091cea29a41688ab103a2002a004c00f1f520fcc02980710daa00140018fd3004e01ac0288fe724f22ac40018fd300120b4473a4005800a2db2007c6dd000a014c0018fd300e223ac5b6820d1de600ac02d8deb0026058421f804b0cee008c7f68245069a29a42c08e74800b014c00183a31fd2001436e8071041a23ac77986751562000c7e9806d00562da40b68229112e29a41bb8e7506423fb2002c00f0daa03647d4820507463fa40018fd315623f9c1688005019e3fb2007c05300e1000e115800300a601cc115806f16da01bc00180530456010c2db80610dba1a0c4f6834d01ba01e473a8027001e3fa4038846f00be37aa007c22b00c2000c36e89ed01ba01e473a806f0cf20c5c7f6800f00ee124c03a8ff080f302ac01a81ec80ef08ac001804300c21a0c1a685b700de0c5c7f6800f1cea04bc46e84931dea01d647b80f480c308ac7d4800300de08ac18b8fed00a601847f486cf052627b47aa80710b72017c0738e750a2a2642030c00304560c5c7f6800f00c21dd47f3406185a614cc001822b062e3fb41ab832a808701bc33c822b00060c5c7f6800f08be11dc030804308f63fa47f88faf0eea14cc169810a80e702fc038406f813e000e0018088800b00140564063800a059a030c00503e1017e002818c80b300143a94055800a09a2028c0050a01010e00286a6808300144cb403d800a450a01cc0052309002e002800a802b0014160400f800608ac7ee8623000a003c11582031fda017c02980150cc601c405281a90d4e1594327865711d216dc28b848b0b560ac463a8799007211d4358822722260da40c481aa807311ec34e85b5044a21dc1a688f50eb10056029822b13da1b54038400f8456017c07c4003845607ec002800f09ce3fb401c835b06c20d3400a800307ea13ec1f8807122420b8473a803d0cfe19dc1e9818f034210fc07281e104b61e6402082ff11ee17243ac40418b9223744ca80751dd900f600284fb05c239d400783f100e244842738fed002a0104001803d1f92172409280791bca0ee47f4403d804e13fc0104039801e001426386d700b1000e00780f903f6000a00bc67106f5000e00284e71fda0054020801b0006379403885c907720152001c0150082006c27d83f105c239d401e8679000627b489086d11be23fa416b81a7065a3fc2001c6710cda01cc0f08003105637ac1f18fe6802b003c00383f100e20374890400f801e3ea2003c005036e001c00b9154801f00540db800f047e146c112800701f20d34061807104d63fa2007c00500a2010c00a82a109f6018c00b915502be08a40a984950cea084c08880171bca0b8413380391cea10444f681b116f635a400782110dbe01841e9845680c7010c00a81b7000e3f1a028c01508f611d40a980f9256a4acc037839e8087001400a804300a203e2021c4fb05c239d400a804300de01dc7f4846b00c637aa03bc3f1255d01be0a68015802a010627d8104802b13ec0fd82e11cea1d4400a81e100ee00f462980411fd10056037801501f101de27d82a105c239d40fd807716e63eca00ac015045637aa00ac1fb045613ec1708e75007a126400a81170ce215a47f4404184560104038403d800a00f41a84077851614a410081fb0bee3e8a038d1e91fd5016e00285c280a30fc43424049899607da023c4dd0a8501162468eae808719f4049403b81320b8201bc35f04c5003e0078164806b00140214023800a4c4a00ec52b0f59006e0028b448013009c18940079f7201342038e75000e00240fd8fd300360aca004c7671cea002400e80230a5200d40f44023800a08645898fe8803b0014004801d04323fa403583ef02462bcc6f98047227100760578d30801301ac23180570a5202da003c005080e0fbc41f4005803a001427d8b9b000d0016002807f0012014c00e80970a21002601b807f000a00bc02980090de61172004c0050cfa001400c807f00a6002404b84348013) (ReplayFast.packedGroup 6 0x172400181db091200bc2038001002e48bc6d38d151e7a346431d8ad500da26cc0fe881b0aa6060200bc02f080e14ac12c8ad50a723ac2009c0271b563d0400e90c0801b19ec0ed804901061b9c0c990be800b00240fd8003000a001c004895b000600bc02684071492008c000914d1d72423c85882d7004a172c3cb91170c3a367a002c00703b6012a000c0170036001c0018023004200040168025000a003433d801f009a074c0098ebe803f000c0168005004a00a4066801f000e0134725401f800600b400280010046004c0e9400d800600840168005004a00a4006801f1c9203340e4401f80060084016801e804300340108051000a00c40198037019a00d400180230b76000c33d8e3d002601340f74033806e03340194037a66600cc01a8037058e00e40208361060a036c01a87b50f9a22b4294921d009d00de0018023006e1724360804d0f6900de0898e22806700d4001867b1c42019401e4031800a001c01a908f000e000c33d83ef0b7638ac0269121010213845c7402780da01a475b40218042001c6cf402180420144002815b001a000c0118d9d1a8212b41ff402180a2007e02680048037005c00181db008a001c001802f00a2001402681fb054e101c6bc801f1af5005e001802f00a2001422c800303b6011400d801700a2007c00d80510212001200fc00303b601140028003003240c4026801300d63a1a00dc00300a200140ed801b029e000c00d801700a2001400f80690079006e00680030046005c0288005003e1cfc007801b00d21e5c3e682c7115a0104182843f00860ba40108529140e121c148401b802e0034028800500061cfc00f801b1066151c1638041009a0c1421f80431d5d006e001800d00a2001400f87c900da0134757401780a200140fd80070006076c00b80452041005e0038051000a005c00d80cd004e20cc0188803001e0b5c299875d1e6100c600390931e6a01b45d44027800e000c00d8051000a005c00781fd07de151c163804d22420104182843f0bb238a4762838b0041006e0038032802f001c00181db0b46001c001800f0032014400283ef003e4c9c855908f2162120416c400f80a200ec002400d83f60026028800580a6000c13b80070062000c002802f004600241c48c5d18c204147ba8f810b8a01546ae801f0c762b544d98abb0bda135c290861521f50026006800900620014001802700b641ec10b907c801b00141f6866d000619ec890907e8013001400d8009002e0032004c003000a003c004400d800600340ed848d000a00dc00d84770b6e00c42df8a5320f900de0018005001a008c23d84970932017401b80fc80bb000c00681db125a00c40028499000600942df805b20fa1724529402b8cf6000a002c0070056000c1ce800700ba000c030802700be01b42e3800524fa095c031874d01a61b0401a8053003e07ac0f2853d017a35da031c2e50005001600182e500c2009c001805d0b8e01b402f874d0d82007c01a800480c3000c02f805d001a0184294812903b6018c155892c80c710cc7554061800600d4236405f80ba017c7088061004e120c287802680c3000c029800d04ee076c030892d05ee090a030c0070006003401781050a5208048868f69004a07942ec8ec480bf001c838405d8d36000a029c22b008b000c028804505ca014c02f85f710fa22b402e8045000618dc028906700a205d434d805b20f9017e0038003008a18aa02ec00700a60144022805d059e0184035824d1d410176029800300be228c456882b10ae01745b2405f854201440228003005e017c156806100ce018c2e293070a46410400d8e1480c70a840288045000600bc15680530032422c030806b05a23aaa030c05300061e0c3c0405f8006014402282e50b8a017c001804500a2014c81e83e9059e1b04126806b1259017e001804500b719c40b7405380a201140aa8002808b000c022805b005e101c0298b390241016e001802f008a014c1e2812080a7017c150805303f6015c33d80611b360b3c02d406180c2034421d805f00a60b3c2948a2b038e215402e406180be0a840fd80571e520b3c3a08d9680bf0a8402981fb00ae19ec0178d5f080e3e2c57d814501c6153c76e880d05ea046a02ec1e30f11016e23f854680a707ec003908e808b001c001802f008a048416f404580a60a6c0fd8003064e00bc1508f8500ae0b3c6cb81fd0e823ca40688145003610ec022812d1c39014e001805d00320a8420680531b560b3c036879680a7000c036811500b9014633e800280971b5c2d14043800619ec2e3833323ae0d542708e3b12b500f63e69319064d00ee02e80028063001c015c62b0005008e018835e801b001c1704009800e04a429e80b508d9001e001867d000e0024021932f14d20e041f9803d0cd200bc029802300560064013807900760284055800d040d010e02983671d0100f600480030cfa19ec33186dd0a2500ae01180030cfa19ec029802b20fe29a411484630012000c33e805304ee40f41068055074606ec021907c80570fcc3348a69045209c4011802b004200f4025927d09c21f3a025c00307e619a40108463001219f4029900d041a3c7c014804380da2da201ec4c1000500ae01183f30cd24cbc1a68a69045209c40018019001219f40298481201609f4015836f0816079431c402b8046))) (q (ReplayFast.packedGroup 3 0xfbc001802300022174008805907ee002c2a780130dae448421f830503ce0052009c003000a00042094011800e00240fd800300460004002885d001a19ec02687b50022033402383d51d350046003800903f6000c0118001000a217433d804d00223a6c70583091e2d0046003800903f601343da800d000a000c017800107ce1f143f2802310ba0f2420383ef2242004435680131d220c247034013801207ec02687b514ee0032008c6e1088e48bc868915c801b001c002800120a1002e4d991bf00d23a42002c00907de0014008800a800b000c0178009009a101c201800503f61074011800d0dae033439f82050026) (q (ReplayFast.packedGroup 2 0xfb4006803f000e003c0018005001607ec02b8d7b03fa405481285d91066013408e8e848017000c0fd800500ae003c00c804d0022014c0628013002a01ac002800b01da40b200ac0051d0d004e12a800c8023000c0fd81db008a001480b400d800a014c015902e801740c4002c007001a00240fd804d000a) (ReplayFast.packedGroup 0 0xc0ed8045000e00140009000800f002400181db008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40932 : (runProg 6 (evenMask 217) (s40932,get4 s40932 0) p40932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6663 := (m.poolC false [51, 57] [63] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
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
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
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
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h13 h50 h51 h52 h57 h67 h69 h74 h77 h85 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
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
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s40932 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R (R Z7691 u52 52) u116 116),(R u1 Z8 1)⟩,⟨(R Z1013 u52 52),Z5056,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6090,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2385 112),Z6990,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3644,(R (R Z7786 u52 52) u116 116),(R Z272 u2 2)⟩,⟨(R u32 Z1215 32),Z5192,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1930,Z6412,Z1930,Z1930⟩,⟨Z2748,Z7119,Z2748,Z2748⟩⟩,⟨⟨Z512,Z3876,Z512,Z512⟩,⟨Z1388,Z5414,Z1388,Z1388⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6632 u52 52) u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2990,Z7345,Z2990,Z2990⟩⟩,⟨⟨(R Z723 u74 74),Z4768,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1547 96),Z5782,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2236,Z6840,Z2236,Z2236⟩,⟨Z3181,Z7538,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3447,(R (R Z7712 u52 52) u116 116),(R u1 Z92 1)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5076,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u51 Z1773 51),Z6143,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2429 112),Z7014,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z308,Z3684,Z7809,Z308⟩,⟨Z1254,Z5241,Z1254,Z1254⟩,⟨Z1968,Z6496,Z1968,Z1968⟩,⟨(R Z2781 u117 117),Z7138,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z541,Z4124,Z541,Z541⟩,⟨Z1409,Z5583,Z1409,Z1409⟩,⟨(R u10 Z2140 10),(R (R Z6670 u52 52) u116 116),(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨Z3029,Z7367,Z3029,Z3029⟩⟩,⟨⟨(R Z774 u77 77),Z4859,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u32 Z1580 32),Z5844,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2269 112),Z6866,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3236 u55 55),Z7578,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z160,Z3528,Z7738,Z160⟩,⟨(R u85 Z1129 85),Z5117,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1822,Z6268,Z1822,Z1822⟩,⟨(R u48 Z2468 48),Z7055,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z353,Z3761,(R (R Z7841 u52 52) u116 116),Z353⟩,⟨(R Z1304 u81 81),Z5267,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u119 Z2009 119),Z6544,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7157,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R u10 Z579 10),Z4452,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u96 Z1451 96),Z5652,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2176,Z6740,Z2176,Z2176⟩,⟨Z3081,(R (R Z7387 u52 52) u116 116),Z3081,Z3081⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4912,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1631 32),Z5951,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u13 Z2310 13),Z6898,(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3317,Z7596,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3579,(R (R Z7758 u52 52) u116 116),(R Z192 u67 67)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5146,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R Z1870 u116 116),Z6367,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2487 112),(R (R Z7089 u52 52) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z401,Z3854,Z401,Z401⟩,⟨Z1342,Z5340,Z1342,Z1342⟩,⟨(R u48 Z2045 48),(R (R Z6577 u52 52) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2946,(R (R Z7314 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u13 Z632 13),Z4734,(R u13 Z632 13),(R u13 Z632 13)⟩,⟨(R u85 Z1503 85),Z5715,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2214,Z6799,Z2214,Z2214⟩,⟨Z3143,Z7514,Z3143,Z3143⟩⟩,⟨⟨Z944,Z4957,Z944,Z944⟩,⟨(R u96 Z1653 96),Z6026,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2346 u77 77),Z6960,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3355,Z7615,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3427,Z7698,(R u65 Z32 65)⟩,⟨Z1018,Z5062,Z1018,Z1018⟩,⟨Z1752,Z6100,Z1752,Z1752⟩,⟨(R u112 Z2389 112),(R (R Z6995 u52 52) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z289,Z3658,Z7794,Z289⟩,⟨(R u32 Z1221 32),Z5202,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1946,Z6422,Z1946,Z1946⟩,⟨(R (R Z2757 u50 50) u53 53),Z7123,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z520,Z3880,Z520,Z520⟩,⟨Z1395,Z5464,Z1395,Z1395⟩,⟨Z2113,Z6644,Z2113,Z2113⟩,⟨Z2994,Z7350,Z2994,Z2994⟩⟩,⟨⟨(R u13 Z737 13),Z4775,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u96 Z1557 96),Z5799,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2240,Z6849,Z2240,Z2240⟩,⟨Z3190,Z7543,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3467,Z7717,(R u1 Z102 1)⟩,⟨Z1095,Z5086,Z1095,Z1095⟩,⟨Z1783,Z6152,Z1783,Z1783⟩,⟨(R u112 Z2433 112),Z7019,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z320,Z3703,Z7817,Z320⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5248,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1972,Z6506,Z1972,Z1972⟩,⟨(R Z2785 u117 117),Z7143,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z550,Z4172,Z550,Z550⟩,⟨(R u32 Z1419 32),Z5596,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u10 Z2145 10),Z6686,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3038,(R (R Z7371 u52 52) u116 116),Z3038,Z3038⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4871,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1600 96),Z5859,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2279 112),(R (R Z6872 u52 52) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u119 Z3254 119),(R (R Z7582 u52 52) u116 116),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3540,(R (R Z7742 u52 52) u116 116),(R Z164 u2 2)⟩,⟨Z1134,Z5127,Z1134,Z1134⟩,⟨(R Z1843 u52 52),Z6282,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2474 112),Z7060,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z365,Z3813,Z365,Z365⟩,⟨Z1309,Z5275,Z1309,Z1309⟩,⟨(R u119 Z2017 119),Z6552,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2892 u116 116),(R (R Z7162 u52 52) u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z600,Z4536,Z600,Z600⟩,⟨(R u96 Z1458 96),Z5679,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2186 u74 74),Z6747,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3103 u116 116),Z7397,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z922,Z4921,Z922,Z922⟩,⟨(R u32 Z1640 32),Z5974,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u13 Z2314 13),Z6923,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3325,Z7600,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z3615,Z7771,(R u13 (R u1 Z205 1) 13)⟩,⟨(R u85 Z1186 85),Z5152,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z1893 u33 33),(R (R Z6380 u52 52) u116 116),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z7094,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z5346,Z1355,Z1355⟩,⟨(R u112 Z2058 112),Z6590,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7321,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u13 (R Z639 u9 9) 13),Z4742,(R u13 (R Z639 u9 9) 13),(R u13 (R Z639 u9 9) 13)⟩,⟨(R Z1515 u77 77),Z5727,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2223,Z6809,Z2223,Z2223⟩,⟨(R Z3152 u117 117),Z7519,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u51 Z955 51),Z4986,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u96 Z1657 96),Z6050,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2351 48),Z6964,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3378,(R (R Z7620 u52 52) u116 116),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3433,Z7703,(R u65 Z65 65)⟩,⟨Z1029,Z5066,Z1029,Z1029⟩,⟨Z1758,Z6120,Z1758,Z1758⟩,⟨(R u48 Z2404 48),(R (R Z7003 u52 52) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3665,Z7798,(R Z295 u69 69)⟩,⟨(R u96 Z1235 96),Z5213,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1953,Z6430,Z1953,Z1953⟩,⟨Z2773,Z7129,Z2773,Z2773⟩⟩,⟨⟨Z530,Z3884,Z530,Z530⟩,⟨Z1400,Z5499,Z1400,Z1400⟩,⟨Z2125,(R (R Z6654 u52 52) u116 116),Z2125,Z2125⟩,⟨Z2998,Z7355,Z2998,Z2998⟩⟩,⟨⟨Z743,Z4803,Z743,Z743⟩,⟨(R u96 Z1561 96),Z5809,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2248 48),Z6854,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3206,Z7547,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z146,Z3493,(R (R Z7722 u52 52) u116 116),Z146⟩,⟨(R Z1119 u21 21),Z5097,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1796,Z6238,Z1796,Z1796⟩,⟨(R u112 Z2437 112),(R (R Z7024 u52 52) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z326,Z3716,(R (R Z7822 u52 52) u116 116),Z326⟩,⟨Z1284,Z5259,Z1284,Z1284⟩,⟨Z1988,Z6516,Z1988,Z1988⟩,⟨(R u119 Z2833 119),Z7147,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z559 u67 67),Z4236,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1430 32),Z5618,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u10 Z2155 10),Z6718,(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨(R Z3049 u115 115),(R (R Z7377 u52 52) u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4900,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1604 96),Z5866,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2286 112),Z6887,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7587,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z184,Z3557,(R (R Z7748 u52 52) u116 116),Z184⟩,⟨Z1140,Z5138,Z1140,Z1140⟩,⟨Z1848,Z6288,Z1848,Z1848⟩,⟨(R u112 Z2478 112),Z7066,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z377,Z3828,Z377,Z377⟩,⟨Z1316,Z5293,Z1316,Z1316⟩,⟨(R u119 Z2022 119),Z6564,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2928 113),Z7171,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z614 u74 74),Z4656,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u13 Z1476 13),Z5693,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨Z2193,Z6771,Z2193,Z2193⟩,⟨Z3109,Z7493,Z3109,Z3109⟩⟩,⟨⟨Z928,Z4928,Z928,Z928⟩,⟨(R u96 Z1645 96),Z5994,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2332,Z6927,Z2332,Z2332⟩,⟨Z3331,Z7605,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z256,Z3619,(R (R Z7776 u52 52) u116 116),Z256⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5167,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1899,Z6394,Z1899,Z1899⟩,⟨(R u113 Z2556 113),Z7099,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u10 Z471 10),Z3866,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1359 u74 74),Z5358,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2067 112),Z6604,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2982,Z7325,Z2982,Z2982⟩⟩,⟨⟨Z671,Z4752,Z671,Z671⟩,⟨(R u32 Z1523 32),Z5744,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2228,Z6816,Z2228,Z2228⟩,⟨(R Z3157 u117 117),(R (R Z7525 u52 52) u116 116),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5007,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6066,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2361 48),Z6969,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3392,Z7625,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3439,Z7707,(R Z87 u74 74)⟩,⟨(R Z1039 u116 116),Z5070,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1762,Z6134,Z1762,Z1762⟩,⟨(R u48 Z2408 48),Z7008,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z299,Z3672,(R (R Z7803 u52 52) u116 116),Z299⟩,⟨(R u96 Z1242 96),Z5235,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1957,Z6442,Z1957,Z1957⟩,⟨Z2777,Z7134,Z2777,Z2777⟩⟩,⟨⟨(R Z534 u9 9),Z4072,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1404,Z5511,Z1404,Z1404⟩,⟨Z2134,(R (R Z6663 u52 52) u116 116),Z2134,Z2134⟩,⟨Z3009,Z7362,Z3009,Z3009⟩⟩,⟨⟨Z770,Z4833,Z770,Z770⟩,⟨(R u32 Z1575 32),Z5815,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2255 48),Z6860,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3211,(R (R Z7552 u52 52) u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z150,Z3505,Z7733,Z150⟩,⟨(R u85 Z1125 85),Z5105,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6252,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2460 48),Z7030,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3756,Z7831,(R (R Z348 u67 67) u69 69)⟩,⟨Z1293,Z5263,Z1293,Z1293⟩,⟨(R Z2002 u55 55),Z6534,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z7152 u52 52) u116 116),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z564 u67 67),Z4352,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1444 96),Z5634,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2165,Z6735,Z2165,Z2165⟩,⟨(R Z3074 u52 52),Z7382,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z894,Z4906,Z894,Z894⟩,⟨(R u96 Z1608 96),Z5872,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u13 Z2302 13),Z6893,(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7591 u52 52) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3572,Z7753,(R Z188 u67 67)⟩,⟨(R Z1173 u55 55),Z5142,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1859,Z6362,Z1859,Z1859⟩,⟨(R u112 Z2482 112),Z7085,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z383,Z3832,Z383,Z383⟩,⟨Z1335,Z5305,Z1335,Z1335⟩,⟨(R u48 Z2038 48),Z6570,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2936 113),Z7310,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u13 Z622 13),Z4708,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R Z1488 u21 21),Z5704,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2205,Z6776,Z2205,Z2205⟩,⟨(R (R Z3131 u53 53) u57 57),Z7498,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z934 u81 81),Z4941,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1649 96),(R (R Z6008 u52 52) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2342,Z6950,Z2342,Z2342⟩,⟨Z3339,Z7610,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z267,Z3637,Z7781,Z267⟩,⟨(R u119 Z1194 119),Z5184,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6408,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7104,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z3872,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨Z1376,Z5375,Z1376,Z1376⟩,⟨(R u112 Z2074 112),Z6622,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2986,Z7330,Z2986,Z2986⟩⟩,⟨⟨(R u13 Z680 13),Z4760,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u32 Z1533 32),Z5752,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2232,Z6831,Z2232,Z2232⟩,⟨Z3165,(R (R Z7533 u52 52) u116 116),Z3165,Z3165⟩⟩,⟨⟨Z989,Z5024,Z989,Z989⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6078 u52 52) u116 116),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z6984,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3397,Z7632,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3418,Z7692,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R Z1014 u52 52),Z5058,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1749,Z6092,Z1749,Z1749⟩,⟨(R u112 Z2386 112),Z6991,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z285,Z3651,Z7788,Z285⟩,⟨(R u32 Z1216 32),Z5196,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1931,Z6414,Z1931,Z1931⟩,⟨Z2749,Z7120,Z2749,Z2749⟩⟩,⟨⟨Z517,Z3877,Z517,Z517⟩,⟨Z1389,Z5417,Z1389,Z1389⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6636,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2991,Z7346,Z2991,Z2991⟩⟩,⟨⟨Z724,Z4769,Z724,Z724⟩,⟨(R u96 Z1548 96),Z5785,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2237,(R (R Z6842 u52 52) u116 116),Z2237,Z2237⟩,⟨Z3182,Z7539,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3449,Z7713,(R u1 Z99 1)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5077,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1774,(R (R Z6146 u52 52) u116 116),Z1774,Z1774⟩,⟨(R u112 Z2430 112),Z7015,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z309,Z3697,Z7810,Z309⟩,⟨Z1255,Z5242,Z1255,Z1255⟩,⟨Z1969,Z6498,Z1969,Z1969⟩,⟨(R Z2782 u117 117),(R (R Z7139 u52 52) u116 116),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z542,Z4148,Z542,Z542⟩,⟨Z1410,Z5589,Z1410,Z1410⟩,⟨Z2141,(R (R Z6672 u52 52) u116 116),Z2141,Z2141⟩,⟨Z3031,Z7368,Z3031,Z3031⟩⟩,⟨⟨Z775,Z4861,Z775,Z775⟩,⟨(R u32 Z1581 32),Z5845,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2273 112),Z6868,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u119 Z3248 119),Z7579,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z161,Z3531,Z7739,Z161⟩,⟨(R u85 Z1130 85),Z5120,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1827,(R (R Z6270 u52 52) u116 116),Z1827,Z1827⟩,⟨(R u48 Z2471 48),Z7057,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z354,Z3762,(R (R Z7842 u52 52) u116 116),Z354⟩,⟨(R Z1305 u81 81),Z5270,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2014,(R (R Z6546 u52 52) u116 116),Z2014,Z2014⟩,⟨(R Z2866 u52 52),(R (R Z7158 u52 52) u116 116),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R u10 Z580 10),Z4492,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨(R u96 Z1452 96),Z5658,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2179,Z6741,Z2179,Z2179⟩,⟨Z3088,Z7389,Z3088,Z3088⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4913,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1632 32),Z5954,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u13 Z2311 13),Z6899,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3319,Z7597,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3589,Z7766,(R u1 Z195 1)⟩,⟨(R u119 Z1181 119),Z5147,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1871,Z6370,Z1871,Z1871⟩,⟨(R u113 Z2508 113),Z7090,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z403,Z3858,Z403,Z403⟩,⟨Z1348,Z5342,Z1348,Z1348⟩,⟨(R u48 Z2047 48),(R (R Z6578 u52 52) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2958,Z7315,Z2958,Z2958⟩⟩,⟨⟨(R u13 Z633 13),Z4735,(R u13 Z633 13),(R u13 Z633 13)⟩,⟨Z1505,Z5716,Z1505,Z1505⟩,⟨Z2217,(R (R Z6800 u52 52) u116 116),Z2217,Z2217⟩,⟨Z3144,Z7515,Z3144,Z3144⟩⟩,⟨⟨(R u51 Z945 51),Z4981,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u96 Z1654 96),Z6030,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2347 u77 77),Z6961,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3372,Z7616,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3428,(R (R Z7699 u52 52) u116 116),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z1021,Z5063,Z1021,Z1021⟩,⟨Z1754,Z6106,Z1754,Z1754⟩,⟨(R u112 Z2390 112),Z6999,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z292,Z3660,Z7795,Z292⟩,⟨Z1224,Z5203,Z1224,Z1224⟩,⟨Z1948,Z6424,Z1948,Z1948⟩,⟨(R (R Z2759 u50 50) u53 53),Z7125,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z521,Z3881,Z521,Z521⟩,⟨Z1396,Z5476,Z1396,Z1396⟩,⟨Z2116,Z6646,Z2116,Z2116⟩,⟨Z2995,Z7351,Z2995,Z2995⟩⟩,⟨⟨(R u13 Z738 13),Z4779,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u96 Z1558 96),Z5800,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2241,(R (R Z6850 u52 52) u116 116),Z2241,Z2241⟩,⟨Z3192,Z7544,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3488,(R (R Z7718 u52 52) u116 116),(R u1 Z103 1)⟩,⟨Z1112,Z5091,Z1112,Z1112⟩,⟨(R u51 Z1784 51),Z6158,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2434 112),Z7020,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z321,Z3704,(R (R Z7818 u52 52) u116 116),Z321⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5253,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1974,(R (R Z6510 u52 52) u116 116),Z1974,Z1974⟩,⟨(R u119 Z2821 119),Z7144,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z551,Z4204,Z551,Z551⟩,⟨(R u32 Z1420 32),Z5597,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u10 Z2146 10),Z6688,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3044,Z7372,Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4875,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1601 96),Z5862,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2280 112),(R (R Z6873 u52 52) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u119 Z3255 119),Z7583,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3546,Z7745,(R Z165 u2 2)⟩,⟨Z1137,Z5128,Z1137,Z1137⟩,⟨(R Z1844 u52 52),Z6284,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2475 112),Z7061,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z372,Z3816,Z372,Z372⟩,⟨(R u10 Z1310 10),Z5280,(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨Z2018,Z6558,Z2018,Z2018⟩,⟨(R u113 Z2921 113),Z7164,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z611,Z4620,Z611,Z611⟩,⟨Z1463,Z5687,Z1463,Z1463⟩,⟨(R Z2187 u74 74),Z6766,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3104 u116 116),Z7490,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z923,Z4924,Z923,Z923⟩,⟨(R u32 Z1642 32),Z5978,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u13 Z2315 13),Z6924,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3326,Z7602,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3616,Z7773,(R u1 Z207 1)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5154,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6382,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2553 113),Z7096,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3862,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1356 u74 74),Z5353,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u112 Z2061 112),Z6594,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7322,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z4744,(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,⟨(R u32 Z1520 32),Z5733,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2224,Z6811,Z2224,Z2224⟩,⟨(R Z3153 u117 117),Z7520,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u51 Z956 51),Z4992,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u96 Z1658 96),Z6058,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2352 48),(R (R Z6965 u52 52) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3380,(R (R Z7621 u52 52) u116 116),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3434,Z7704,(R u65 Z67 65)⟩,⟨Z1036,Z5067,Z1036,Z1036⟩,⟨Z1759,Z6126,Z1759,Z1759⟩,⟨(R u48 Z2405 48),Z7004,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3666,Z7800,(R Z296 u69 69)⟩,⟨(R u96 Z1236 96),Z5217,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1954,Z6432,Z1954,Z1954⟩,⟨Z2774,Z7130,Z2774,Z2774⟩⟩,⟨⟨Z531,Z3885,Z531,Z531⟩,⟨Z1401,Z5501,Z1401,Z1401⟩,⟨Z2130,(R (R Z6656 u52 52) u116 116),Z2130,Z2130⟩,⟨Z2999,(R (R Z7356 u52 52) u116 116),Z2999,Z2999⟩⟩,⟨⟨Z749,Z4808,Z749,Z749⟩,⟨Z1572,Z5811,Z1572,Z1572⟩,⟨(R u48 Z2249 48),Z6855,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3207,Z7549,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z147,Z3495,Z7724,Z147⟩,⟨Z1121,Z5100,Z1121,Z1121⟩,⟨(R Z1812 u115 115),Z6242,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2456 48),(R (R Z7025 u52 52) u116 116),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z336,Z3719,Z7824,Z336⟩,⟨Z1286,Z5260,Z1286,Z1286⟩,⟨Z1990,Z6522,Z1990,Z1990⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7149,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z560 u67 67),Z4288,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1431 32),Z5624,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u10 Z2156 10),Z6720,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R Z3050 u115 115),Z7378,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4903,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1605 96),Z5868,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2287 112),Z6888,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7588,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3559,Z7749,Z185⟩,⟨Z1141,Z5139,Z1141,Z1141⟩,⟨Z1851,Z6290,Z1851,Z1851⟩,⟨(R u112 Z2479 112),Z7067,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z378,Z3829,Z378,Z378⟩,⟨(R u10 Z1317 10),Z5298,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u119 Z2023 119),Z6566,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2930 113),Z7172,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z617 u74 74),Z4676,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u13 Z1478 13),Z5697,(R u13 Z1478 13),(R u13 Z1478 13)⟩,⟨Z2202,Z6772,Z2202,Z2202⟩,⟨Z3115,Z7494,Z3115,Z3115⟩⟩,⟨⟨(R Z930 u81 81),Z4932,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1646 96),Z5998,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2333,Z6929,Z2333,Z2333⟩,⟨Z3333,(R (R Z7606 u52 52) u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z261,Z3620,Z7777,Z261⟩,⟨Z1191,Z5173,Z1191,Z1191⟩,⟨(R Z1919 u69 69),Z6398,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2557 113),Z7100,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u10 Z472 10),Z3868,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1360,Z5362,Z1360,Z1360⟩,⟨(R u112 Z2070 112),(R (R Z6606 u52 52) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2983,(R (R Z7326 u52 52) u116 116),Z2983,Z2983⟩⟩,⟨⟨(R u13 (R u10 Z676 10) 13),Z4755,(R u13 (R u10 Z676 10) 13),(R u13 (R u10 Z676 10) 13)⟩,⟨(R u32 Z1530 32),Z5745,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2229,Z6817,Z2229,Z2229⟩,⟨Z3158,Z7529,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5014,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6070,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2362 48),Z6970,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3393,Z7626,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3443,Z7709,(R u1 Z89 1)⟩,⟨(R Z1040 u116 116),Z5071,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1763,Z6138,Z1763,Z1763⟩,⟨(R u48 Z2410 48),Z7009,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z300,Z3675,(R (R Z7805 u52 52) u116 116),Z300⟩,⟨(R u96 Z1244 96),Z5236,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1958,Z6444,Z1958,Z1958⟩,⟨Z2778,Z7135,Z2778,Z2778⟩⟩,⟨⟨(R Z536 u9 9),Z4096,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1406,Z5527,Z1406,Z1406⟩,⟨Z2135,(R (R Z6664 u52 52) u116 116),Z2135,Z2135⟩,⟨(R u51 Z3017 51),Z7363,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R Z771 u77 77),Z4839,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u32 Z1576 32),Z5816,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2259 48),Z6861,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3233 u55 55),(R (R Z7554 u52 52) u116 116),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨Z151,Z3510,Z7734,Z151⟩,⟨(R u85 Z1126 85),Z5110,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1818,Z6254,Z1818,Z1818⟩,⟨(R u48 Z2461 48),Z7034,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3758,(R (R Z7834 u52 52) u116 116),(R (R Z349 u67 67) u69 69)⟩,⟨Z1296,Z5264,Z1296,Z1296⟩,⟨Z2004,Z6535,Z2004,Z2004⟩,⟨Z2840,Z7153,Z2840,Z2840⟩⟩,⟨⟨Z565,Z4404,Z565,Z565⟩,⟨(R u96 Z1445 96),Z5636,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2167,Z6737,Z2167,Z2167⟩,⟨Z3075,(R (R Z7383 u52 52) u116 116),Z3075,Z3075⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4908,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1627 32),Z5879,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u13 Z2304 13),Z6894,(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7592,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3575,(R (R Z7754 u52 52) u116 116),(R Z189 u67 67)⟩,⟨(R (R Z1174 u21 21) u55 55),Z5143,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R Z1865 u116 116),Z6364,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2483 112),Z7086,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z385,Z3842,Z385,Z385⟩,⟨Z1337,Z5306,Z1337,Z1337⟩,⟨(R u48 Z2039 48),Z6571,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2937 113),Z7311,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u13 Z626 13),Z4720,(R u13 Z626 13),(R u13 Z626 13)⟩,⟨(R u85 Z1497 85),Z5706,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2209,Z6793,Z2209,Z2209⟩,⟨Z3132,Z7499,Z3132,Z3132⟩⟩,⟨⟨Z936,Z4942,Z936,Z936⟩,⟨(R u96 Z1650 96),Z6010,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2343 u77 77),Z6952,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3341,Z7611,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3639,(R (R Z7782 u52 52) u116 116),(R Z268 u2 2)⟩,⟨(R u32 Z1203 32),Z5185,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1924,Z6409,Z1924,Z1924⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7105,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z3873,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨Z1380,Z5389,Z1380,Z1380⟩,⟨Z2083,Z6624,Z2083,Z2083⟩,⟨Z2987,Z7331,Z2987,Z2987⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4761,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1534 32),Z5760,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2233,Z6832,Z2233,Z2233⟩,⟨Z3167,Z7534,Z3167,Z3167⟩⟩,⟨⟨Z990,Z5028,Z990,Z990⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z6080 u52 52) u116 116),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2376 112),Z6985,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3399,Z7688,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3420,Z7694,(R u65 Z21 65)⟩,⟨(R Z1015 u52 52),Z5059,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1750,Z6094,Z1750,Z1750⟩,⟨(R u112 Z2387 112),Z6992,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z287,Z3654,Z7789,Z287⟩,⟨(R u32 Z1218 32),Z5198,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1934,Z6418,Z1934,Z1934⟩,⟨Z2750,Z7121,Z2750,Z2750⟩⟩,⟨⟨Z518,Z3878,Z518,Z518⟩,⟨Z1390,Z5453,Z1390,Z1390⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6642,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2992,(R (R Z7347 u52 52) u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u13 Z735 13),Z4773,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u96 Z1549 96),Z5788,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2238,Z6846,Z2238,Z2238⟩,⟨Z3184,(R (R Z7540 u52 52) u116 116),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,Z7715,(R u1 Z100 1)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5078,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u51 Z1775 51),(R (R Z6148 u52 52) u116 116),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2431 112),(R (R Z7016 u52 52) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z310,Z3699,Z7811,Z310⟩,⟨(R (R Z1275 u9 9) u17 17),Z5245,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1970,Z6500,Z1970,Z1970⟩,⟨(R Z2783 u117 117),Z7140,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z544,Z4156,Z544,Z544⟩,⟨Z1411,Z5591,Z1411,Z1411⟩,⟨(R u10 Z2143 10),Z6680,(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z3032,Z7369,Z3032,Z3032⟩⟩,⟨⟨Z777,Z4862,Z777,Z777⟩,⟨(R u32 Z1582 32),Z5849,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2274 112),(R (R Z6869 u52 52) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u119 Z3251 119),Z7580,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3533,Z7740,(R Z162 u2 2)⟩,⟨(R u85 Z1131 85),Z5122,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z1839 u52 52),(R (R Z6272 u52 52) u116 116),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2472 112),Z7058,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z356,Z3763,Z7847,Z356⟩,⟨(R Z1306 u81 81),Z5271,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u119 Z2015 119),(R (R Z6548 u52 52) u116 116),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2869 119),(R (R Z7160 u52 52) u116 116),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z590,Z4496,Z590,Z590⟩,⟨(R u96 Z1456 96),Z5661,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2184 u74 74),(R (R Z6742 u52 52) u116 116),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3094,Z7390,Z3094,Z3094⟩⟩,⟨⟨Z920,Z4915,Z920,Z920⟩,⟨(R u32 Z1633 32),Z5958,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2312,Z6918,Z2312,Z2312⟩,⟨Z3321,Z7598,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z3613,Z7769,(R u13 (R u1 Z199 1) 13)⟩,⟨(R u119 Z1184 119),Z5148,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1873,Z6374,Z1873,Z1873⟩,⟨(R u113 Z2509 113),Z7092,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z404,Z3859,Z404,Z404⟩,⟨Z1351,Z5343,Z1351,Z1351⟩,⟨(R u48 Z2048 48),(R (R Z6579 u52 52) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2959,Z7317,Z2959,Z2959⟩⟩,⟨⟨(R u13 Z634 13),Z4740,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u85 Z1507 85),Z5720,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2218,Z6807,Z2218,Z2218⟩,⟨Z3147,(R (R Z7516 u52 52) u116 116),Z3147,Z3147⟩⟩,⟨⟨(R u51 Z946 51),Z4984,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u96 Z1655 96),Z6046,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2349 48),Z6962,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3375,Z7617,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3430,Z7700,(R u65 Z62 65)⟩,⟨Z1023,Z5064,Z1023,Z1023⟩,⟨Z1755,Z6114,Z1755,Z1755⟩,⟨(R u48 Z2402 48),Z7001,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z293,Z3661,Z7796,Z293⟩,⟨(R u96 Z1229 96),Z5206,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1950,(R (R Z6426 u52 52) u116 116),Z1950,Z1950⟩,⟨Z2771,Z7126,Z2771,Z2771⟩⟩,⟨⟨Z522,Z3882,Z522,Z522⟩,⟨Z1397,Z5478,Z1397,Z1397⟩,⟨Z2121,Z6648,Z2121,Z2121⟩,⟨Z2996,Z7353,Z2996,Z2996⟩⟩,⟨⟨(R u13 Z739 13),Z4786,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u96 Z1559 96),Z5801,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2243 48),Z6851,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3193,Z7545,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,(R (R Z7720 u52 52) u116 116),(R u1 Z104 1)⟩,⟨Z1114,Z5092,Z1114,Z1114⟩,⟨(R u51 Z1785 51),Z6162,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2435 112),Z7021,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z322,Z3706,(R (R Z7820 u52 52) u116 116),Z322⟩,⟨Z1281,Z5257,Z1281,Z1281⟩,⟨Z1976,(R (R Z6512 u52 52) u116 116),Z1976,Z1976⟩,⟨(R u119 Z2822 119),Z7145,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z554,Z4212,Z554,Z554⟩,⟨(R u32 Z1425 32),Z5601,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u10 Z2151 10),Z6702,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R Z3046 u115 115),Z7374,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4878,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1602 96),Z5864,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2281 112),Z6876,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3260,Z7585,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z180,Z3553,Z7746,Z180⟩,⟨Z1138,Z5133,Z1138,Z1138⟩,⟨Z1845,Z6286,Z1845,Z1845⟩,⟨(R u112 Z2476 112),(R (R Z7062 u52 52) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z374,Z3823,Z374,Z374⟩,⟨(R u10 Z1313 10),Z5284,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R u119 Z2019 119),Z6560,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2924 113),Z7165,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z612 u74 74),Z4632,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1466,Z5689,Z1466,Z1466⟩,⟨(R Z2188 u74 74),Z6769,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3105,Z7491,Z3105,Z3105⟩⟩,⟨⟨Z926,Z4926,Z926,Z926⟩,⟨(R u96 Z1643 96),Z5986,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2326,Z6925,Z2326,Z2326⟩,⟨Z3327,Z7603,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z3617,Z7774,(R u13 (R u1 Z212 1) 13)⟩,⟨(R u85 Z1188 85),Z5160,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6384,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2554 113),Z7097,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3863,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1357 u74 74),Z5355,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u112 Z2064 112),Z6598,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2978,Z7323,Z2978,Z2978⟩⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z4746,(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨(R u32 Z1521 32),Z5738,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2225,(R (R Z6812 u52 52) u116 116),Z2225,Z2225⟩,⟨(R Z3155 u117 117),Z7522,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z957 u17 17),Z5001,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6062,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2359 48),Z6966,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3384,(R (R Z7622 u52 52) u116 116),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3436,Z7705,(R u65 Z68 65)⟩,⟨(R Z1037 u116 116),Z5068,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1760,Z6130,Z1760,Z1760⟩,⟨(R u48 Z2406 48),Z7006,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R Z297 u69 69),Z3668,Z7801,(R Z297 u69 69)⟩,⟨(R u96 Z1238 96),Z5224,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1955,Z6438,Z1955,Z1955⟩,⟨Z2775,(R (R Z7131 u52 52) u116 116),Z2775,Z2775⟩⟩,⟨⟨Z532,Z3886,Z532,Z532⟩,⟨Z1402,Z5505,Z1402,Z1402⟩,⟨Z2131,(R (R Z6661 u52 52) u116 116),Z2131,Z2131⟩,⟨(R u51 Z3004 51),Z7359,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z767,Z4821,Z767,Z767⟩,⟨(R u32 Z1573 32),Z5813,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2253 48),Z6856,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3208,Z7550,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z148,Z3496,Z7725,Z148⟩,⟨(R u85 Z1122 85),Z5101,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6244,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2457 48),(R (R Z7026 u52 52) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z346,Z3721,Z7826,Z346⟩,⟨Z1290,Z5261,Z1290,Z1290⟩,⟨Z1992,Z6526,Z1992,Z1992⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z7150,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z562 u67 67),Z4296,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1432 32),Z5632,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2157,(R (R Z6725 u52 52) u116 116),Z2157,Z2157⟩,⟨(R Z3051 u115 115),Z7380,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4904,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1606 96),Z5870,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2292,Z6890,Z2292,Z2292⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7589,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z186,Z3560,Z7751,Z186⟩,⟨Z1147,Z5140,Z1147,Z1147⟩,⟨Z1853,Z6350,Z1853,Z1853⟩,⟨(R u112 Z2480 112),Z7082,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z379,Z3830,Z379,Z379⟩,⟨(R u10 Z1324 10),Z5303,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2025,Z6568,Z2025,Z2025⟩,⟨(R u113 Z2933 113),Z7307,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u13 Z620 13),Z4700,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨(R u13 Z1482 13),Z5700,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨Z2203,(R (R Z6773 u52 52) u116 116),Z2203,Z2203⟩,⟨Z3121,(R (R Z7495 u52 52) u116 116),Z3121,Z3121⟩⟩,⟨⟨(R Z932 u81 81),Z4939,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1647 96),Z6002,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2335,Z6946,Z2335,Z2335⟩,⟨Z3335,Z7607,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z262,Z3632,Z7779,Z262⟩,⟨(R u119 Z1192 119),Z5178,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6400,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u113 Z2558 113),(R (R Z7101 u52 52) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u10 Z475 10),Z3869,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1374,Z5363,Z1374,Z1374⟩,⟨(R u112 Z2071 112),(R (R Z6608 u52 52) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2984,Z7327,Z2984,Z2984⟩⟩,⟨⟨(R u13 (R u10 Z677 10) 13),Z4757,(R u13 (R u10 Z677 10) 13),(R u13 (R u10 Z677 10) 13)⟩,⟨(R u32 Z1531 32),Z5746,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2230,Z6829,Z2230,Z2230⟩,⟨Z3163,Z7531,Z3163,Z3163⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5015,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1712,Z6074,Z1712,Z1712⟩,⟨(R u48 Z2363 48),Z6982,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3394,Z7630,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3445,Z7710,(R u1 Z90 1)⟩,⟨(R Z1041 u116 116),Z5072,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1765,Z6141,Z1765,Z1765⟩,⟨(R u48 Z2411 48),(R (R Z7010 u52 52) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z302,Z3677,(R (R Z7806 u52 52) u116 116),Z302⟩,⟨(R u96 Z1245 96),Z5237,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1959,Z6446,Z1959,Z1959⟩,⟨Z2779,Z7136,Z2779,Z2779⟩⟩,⟨⟨(R Z538 u9 9),Z4100,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1407,Z5537,Z1407,Z1407⟩,⟨Z2136,(R (R Z6666 u52 52) u116 116),Z2136,Z2136⟩,⟨(R u51 Z3019 51),(R (R Z7364 u52 52) u116 116),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R Z772 u77 77),Z4848,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u32 Z1578 32),Z5834,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2260 48),Z6862,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3234,(R (R Z7555 u52 52) u116 116),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z158,Z3512,(R (R Z7735 u52 52) u116 116),Z158⟩,⟨(R u85 Z1127 85),Z5115,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1819,Z6262,Z1819,Z1819⟩,⟨(R u48 Z2462 48),Z7036,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z351 u67 67),Z3759,(R (R Z7835 u52 52) u116 116),(R Z351 u67 67)⟩,⟨Z1299,Z5265,Z1299,Z1299⟩,⟨(R u119 Z2006 119),Z6538,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z2861 u52 52) u55 55),Z7155,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨(R u10 Z567 10),Z4424,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u96 Z1446 96),Z5644,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2168,Z6738,Z2168,Z2168⟩,⟨(R Z3077 u52 52),(R (R Z7385 u52 52) u116 116),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4910,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1628 32),Z5883,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u13 Z2305 13),(R (R Z6895 u52 52) u116 116),(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7594,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3577,(R (R Z7756 u52 52) u116 116),(R Z190 u67 67)⟩,⟨(R u85 Z1175 85),Z5144,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1866,Z6365,Z1866,Z1866⟩,⟨(R u112 Z2484 112),Z7087,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z391,Z3848,Z391,Z391⟩,⟨Z1338,Z5309,Z1338,Z1338⟩,⟨(R u48 Z2041 48),Z6574,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2939 113),Z7312,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u13 Z627 13),Z4732,(R u13 Z627 13),(R u13 Z627 13)⟩,⟨Z1499,Z5707,Z1499,Z1499⟩,⟨Z2212,Z6797,Z2212,Z2212⟩,⟨Z3138,Z7500,Z3138,Z3138⟩⟩,⟨⟨Z941,Z4946,Z941,Z941⟩,⟨(R u96 Z1651 96),Z6018,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2344 u77 77),(R (R Z6953 u52 52) u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3351,(R (R Z7612 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3641,(R (R Z7784 u52 52) u116 116),(R Z269 u2 2)⟩,⟨(R u32 Z1209 32),Z5186,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1925,Z6410,Z1925,Z1925⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7106,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z3874,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨Z1381,Z5408,Z1381,Z1381⟩,⟨Z2084,Z6626,Z2084,Z2084⟩,⟨Z2988,Z7343,Z2988,Z2988⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4763,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1535 32),Z5774,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2234,(R (R Z6833 u52 52) u116 116),Z2234,Z2234⟩,⟨Z3179,Z7536,Z3179,Z3179⟩⟩,⟨⟨Z992,Z5042,Z992,Z992⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6082,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2377 112),(R (R Z6986 u52 52) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3412,Z7689,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3424,Z7697,(R u65 Z23 65)⟩,⟨Z1016,Z5060,Z1016,Z1016⟩,⟨Z1751,Z6098,Z1751,Z1751⟩,⟨(R u112 Z2388 112),Z6993,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z288,Z3656,Z7790,Z288⟩,⟨(R u32 Z1219 32),Z5201,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1943,Z6420,Z1943,Z1943⟩,⟨Z2754,(R (R Z7122 u52 52) u116 116),Z2754,Z2754⟩⟩,⟨⟨Z519,Z3879,Z519,Z519⟩,⟨Z1394,Z5459,Z1394,Z1394⟩,⟨Z2110,Z6643,Z2110,Z2110⟩,⟨Z2993,Z7348,Z2993,Z2993⟩⟩,⟨⟨(R u13 Z736 13),Z4774,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u96 Z1556 96),Z5797,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2239,Z6847,Z2239,Z2239⟩,⟨Z3189,Z7541,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3465,Z7716,(R u1 Z101 1)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5083,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u51 Z1782 51),Z6150,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2432 112),Z7017,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z318,Z3701,Z7815,Z318⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5247,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1971,Z6502,Z1971,Z1971⟩,⟨(R Z2784 u117 117),Z7142,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z548,Z4164,Z548,Z548⟩,⟨Z1412,Z5594,Z1412,Z1412⟩,⟨Z2144,Z6684,Z2144,Z2144⟩,⟨Z3035,Z7370,Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4863,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1599 96),Z5852,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2275 112),(R (R Z6871 u52 52) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u119 Z3252 119),Z7581,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3534,Z7741,(R Z163 u2 2)⟩,⟨Z1133,Z5126,Z1133,Z1133⟩,⟨(R Z1841 u52 52),Z6274,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u112 Z2473 112),Z7059,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z359,Z3764,Z359,Z359⟩,⟨Z1307,Z5272,Z1307,Z1307⟩,⟨Z2016,Z6550,Z2016,Z2016⟩,⟨(R u119 Z2870 119),(R (R Z7161 u52 52) u116 116),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z599,Z4512,Z599,Z599⟩,⟨(R u96 Z1457 96),Z5671,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2185 u74 74),Z6746,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3101,Z7395,Z3101,Z3101⟩⟩,⟨⟨Z921,Z4916,Z921,Z921⟩,⟨(R u32 Z1636 32),Z5966,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u13 Z2313 13),Z6922,(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3323,(R (R Z7599 u52 52) u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3614,(R (R Z7770 u52 52) u116 116),(R u1 Z201 1)⟩,⟨(R u85 Z1185 85),Z5151,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1880,(R (R Z6378 u52 52) u116 116),Z1880,Z1880⟩,⟨(R u113 Z2518 113),Z7093,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z405,Z3860,Z405,Z405⟩,⟨(R Z1354 u74 74),Z5345,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u48 Z2050 48),(R (R Z6580 u52 52) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2962,Z7318,Z2962,Z2962⟩⟩,⟨⟨(R u13 Z638 13),Z4741,(R u13 Z638 13),(R u13 Z638 13)⟩,⟨(R u85 Z1510 85),Z5723,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2219,Z6808,Z2219,Z2219⟩,⟨Z3150,Z7517,Z3150,Z3150⟩⟩,⟨⟨(R u51 Z954 51),Z4985,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u96 Z1656 96),Z6048,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2350 48),Z6963,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3376,(R (R Z7618 u52 52) u116 116),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3432,Z7702,(R u65 Z64 65)⟩,⟨Z1027,Z5065,Z1027,Z1027⟩,⟨Z1757,Z6118,Z1757,Z1757⟩,⟨(R u48 Z2403 48),Z7002,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3663,(R (R Z7797 u52 52) u116 116),(R Z294 u69 69)⟩,⟨(R u96 Z1232 96),Z5211,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1951,(R (R Z6428 u52 52) u116 116),Z1951,Z1951⟩,⟨Z2772,Z7128,Z2772,Z2772⟩⟩,⟨⟨Z529,Z3883,Z529,Z529⟩,⟨Z1398,Z5480,Z1398,Z1398⟩,⟨Z2122,Z6650,Z2122,Z2122⟩,⟨Z2997,Z7354,Z2997,Z2997⟩⟩,⟨⟨(R u13 Z740 13),Z4787,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u96 Z1560 96),Z5807,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2247 48),Z6853,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3202,(R (R Z7546 u52 52) u116 116),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z141,Z3491,(R (R Z7721 u52 52) u116 116),Z141⟩,⟨(R Z1116 u21 21),Z5093,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1787 u33 33),Z6166,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2436 112),(R (R Z7022 u52 52) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z323,Z3715,(R (R Z7821 u52 52) u116 116),Z323⟩,⟨Z1283,Z5258,Z1283,Z1283⟩,⟨Z1977,Z6514,Z1977,Z1977⟩,⟨(R u119 Z2823 119),(R (R Z7146 u52 52) u116 116),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z557,Z4232,Z557,Z557⟩,⟨(R u32 Z1426 32),Z5603,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u10 Z2152 10),Z6712,(R u10 Z2152 10),(R u10 Z2152 10)⟩,⟨(R Z3047 u115 115),Z7375,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4889,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1603 96),Z5865,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2285 112),Z6885,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3264,Z7586,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z181,Z3555,Z7747,Z181⟩,⟨Z1139,Z5137,Z1139,Z1139⟩,⟨Z1846,Z6287,Z1846,Z1846⟩,⟨(R u112 Z2477 112),Z7063,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z375,Z3827,Z375,Z375⟩,⟨(R u10 Z1315 10),Z5287,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u119 Z2020 119),Z6562,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2927 113),Z7170,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z613 u74 74),Z4652,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u13 Z1472 13),Z5692,(R u13 Z1472 13),(R u13 Z1472 13)⟩,⟨Z2189,Z6770,Z2189,Z2189⟩,⟨Z3108,Z7492,Z3108,Z3108⟩⟩,⟨⟨Z927,Z4927,Z927,Z927⟩,⟨(R u96 Z1644 96),Z5990,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2327,(R (R Z6926 u52 52) u116 116),Z2327,Z2327⟩,⟨Z3328,Z7604,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z247,Z3618,Z7775,Z247⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5164,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6390,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2555 113),Z7098,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z3864,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R Z1358 u74 74),Z5357,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u112 Z2065 112),Z6602,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2979,Z7324,Z2979,Z2979⟩⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z4751,(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,⟨(R u32 Z1522 32),Z5743,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2226,Z6813,Z2226,Z2226⟩,⟨(R Z3156 u117 117),Z7524,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z967,Z5002,Z967,Z967⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6064,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2360 48),Z6968,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3385,Z7624,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3437,(R (R Z7706 u52 52) u116 116),(R u65 Z71 65)⟩,⟨(R Z1038 u116 116),Z5069,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1761,Z6132,Z1761,Z1761⟩,⟨(R u48 Z2407 48),Z7007,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R Z298 u69 69),Z3670,Z7802,(R Z298 u69 69)⟩,⟨(R u96 Z1241 96),Z5230,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1956,Z6440,Z1956,Z1956⟩,⟨Z2776,Z7132,Z2776,Z2776⟩⟩,⟨⟨(R Z533 u9 9),Z3984,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1403,Z5508,Z1403,Z1403⟩,⟨Z2133,(R (R Z6662 u52 52) u116 116),Z2133,Z2133⟩,⟨Z3006,Z7360,Z3006,Z3006⟩⟩,⟨⟨Z768,Z4831,Z768,Z768⟩,⟨(R u32 Z1574 32),Z5814,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2254 48),(R (R Z6857 u52 52) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3210,Z7551,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z149,Z3500,Z7726,Z149⟩,⟨(R u85 Z1124 85),Z5104,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6250,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2458 48),Z7029,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3724,Z7830,(R (R Z347 u67 67) u69 69)⟩,⟨Z1292,Z5262,Z1292,Z1292⟩,⟨Z1999,Z6528,Z1999,Z1999⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7151,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z563 u67 67),Z4344,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1440 96),Z5633,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2164,Z6726,Z2164,Z2164⟩,⟨Z3052,Z7381,Z3052,Z3052⟩⟩,⟨⟨Z883,Z4905,Z883,Z883⟩,⟨(R u96 Z1607 96),Z5871,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2295,Z6892,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7590,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z187,Z3561,Z7752,Z187⟩,⟨Z1148,Z5141,Z1148,Z1148⟩,⟨Z1857,Z6358,Z1857,Z1857⟩,⟨(R u112 Z2481 112),Z7084,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z380,Z3831,Z380,Z380⟩,⟨(R u10 Z1327 10),Z5304,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u48 Z2032 48),Z6569,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2934 113),Z7309,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u13 Z621 13),Z4704,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u13 Z1485 13),Z5701,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨Z2204,Z6774,Z2204,Z2204⟩,⟨(R (R Z3130 u53 53) u57 57),Z7496,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z933 u81 81),Z4940,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1648 96),(R (R Z6006 u52 52) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2338,Z6948,Z2338,Z2338⟩,⟨Z3337,Z7609,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z263,Z3635,Z7780,Z263⟩,⟨(R u119 Z1193 119),Z5183,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6406,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R Z2574 u116 116),Z7102,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u10 Z478 10),Z3871,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1375,Z5368,Z1375,Z1375⟩,⟨(R u112 Z2073 112),Z6618,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2985,Z7329,Z2985,Z2985⟩⟩,⟨⟨(R u13 (R u10 Z678 10) 13),Z4758,(R u13 (R u10 Z678 10) 13),(R u13 (R u10 Z678 10) 13)⟩,⟨(R u32 Z1532 32),Z5749,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2231,Z6830,Z2231,Z2231⟩,⟨Z3164,Z7532,Z3164,Z3164⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5016,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1723,Z6076,Z1723,Z1723⟩,⟨(R u48 Z2364 48),Z6983,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3395,Z7631,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3446,Z7711,(R u1 Z91 1)⟩,⟨(R u85 Z1070 85),Z5075,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u51 Z1771 51),Z6142,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2428 112),Z7013,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z305,Z3680,(R (R Z7807 u52 52) u116 116),Z305⟩,⟨(R u96 Z1247 96),Z5240,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1960,Z6494,Z1960,Z1960⟩,⟨Z2780,Z7137,Z2780,Z2780⟩⟩,⟨⟨Z539,Z4104,Z539,Z539⟩,⟨Z1408,Z5561,Z1408,Z1408⟩,⟨Z2138,(R (R Z6668 u52 52) u116 116),Z2138,Z2138⟩,⟨Z3026,Z7365,Z3026,Z3026⟩⟩,⟨⟨(R Z773 u77 77),Z4854,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1579 32),Z5842,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2261 48),(R (R Z6863 u52 52) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3235 u55 55),(R (R Z7556 u52 52) u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z159,Z3515,Z7736,Z159⟩,⟨(R u85 Z1128 85),Z5116,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1820,Z6266,Z1820,Z1820⟩,⟨(R u48 Z2466 48),Z7054,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3760,(R (R Z7840 u52 52) u116 116),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1302 u81 81),Z5266,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2007,Z6542,Z2007,Z2007⟩,⟨(R Z2864 u55 55),Z7156,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u10 Z569 10),Z4444,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u96 Z1450 96),Z5649,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2170,Z6739,Z2170,Z2170⟩,⟨(R Z3078 u52 52),(R (R Z7386 u52 52) u116 116),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4911,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1629 32),Z5923,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u13 Z2308 13),Z6896,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7595,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3578,(R (R Z7757 u52 52) u116 116),(R Z191 u67 67)⟩,⟨(R u85 Z1177 85),Z5145,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1869 u116 116),Z6366,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2485 112),Z7088,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z392,Z3849,Z392,Z392⟩,⟨Z1340,Z5312,Z1340,Z1340⟩,⟨(R u48 Z2044 48),Z6576,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2942,Z7313,Z2942,Z2942⟩⟩,⟨⟨(R u13 Z628 13),Z4733,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u85 Z1501 85),Z5712,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2213,Z6798,Z2213,Z2213⟩,⟨Z3141,Z7513,Z3141,Z3141⟩⟩,⟨⟨(R u51 Z943 51),Z4947,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1652 96),Z6022,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2345 u77 77),Z6956,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3352,Z7613,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3642,(R (R Z7785 u52 52) u116 116),(R Z270 u2 2)⟩,⟨(R u32 Z1212 32),Z5189,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1929,Z6411,Z1929,Z1929⟩,⟨Z2734,Z7118,Z2734,Z2734⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z3875,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z1385,Z5410,Z1385,Z1385⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6630 u52 52) u116 116),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2989,Z7344,Z2989,Z2989⟩⟩,⟨⟨(R Z721 u77 77),Z4767,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1546 96),Z5781,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2235,Z6839,Z2235,Z2235⟩,⟨Z3180,Z7537,Z3180,Z3180⟩⟩,⟨⟨Z1010,Z5053,Z1010,Z1010⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6084,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2378 112),Z6989,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3415,Z7690,Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40932 ok40932)
