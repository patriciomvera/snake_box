import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38032 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3211631) (lf 10334978070) (lf 2113540)) (node (lf 101716168335525) (lf 9150359758868735950864) (lf 101716168335525) (lf 101716168335525)) (node (lf 1053962173398212746) (lf 9371765743541136310324) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13577380161132323012656) (lf 1108000967859552338) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 112711552868493) (lf 819744752580083736) (lf 738675004639838234) (lf 112711552868493)) (node (lf 1378133375436881971) (lf 7895981166252251250712) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 185823505580115) (lf 141296371138568) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827377979483) (lf 8781397851398063046664) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10182981059645553156100) (lf 954857689941966892) (lf 8781596025174830497828) (lf 10182981059645553156100)) (node (lf 67624193450011) (lf 7822131141761518780444) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885001) (lf 90170758299668) (lf 16711885001) (lf 16711885001)) (node (lf 3252619) (lf 9396125708) (lf 3252619) (lf 3252619))) (node (node (lf 990895282853224588) (lf 1135019267223158860) (lf 137453047332946) (lf 990895282853224588)) (node (lf 1564833) (lf 7600842271570151194654) (lf 1564833) (lf 1564833)) (node (lf 1056861) (lf 909818394999078950) (lf 1056861) (lf 1056861)) (node (lf 3506477) (lf 108856348950548) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 1125990074983677974) (lf 13355786375)) (node (lf 97318390243469) (lf 8043744265628499492880) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197556295) (lf 9372026953419035902006) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528305913909) (lf 6124949611188743929864) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113809185431687) (lf 837759151358033948) (lf 130852219371546) (lf 113809185431687)) (node (lf 103366442524836) (lf 7379508360984463310872) (lf 103366442524836) (lf 103366442524836)) (node (lf 102762974726248130400632852) (lf 1125988426656464904) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372081034555501134010) (lf 1071931485487251464) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 101165808427144) (lf 1080959579020197934) (lf 115459861659686) (lf 101165808427144)) (node (lf 8389107771) (lf 6862972507520915324956) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439179) (lf 134151224066068) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244301) (lf 78068681179150) (lf 3244301) (lf 3244301))) (node (node (lf 104464343359642) (lf 1135024764781297750) (lf 1107994367903711282) (lf 104464343359642)) (node (lf 1671368) (lf 8043618172535514284062) (lf 1671368) (lf 1671368)) (node (lf 1990819) (lf 14093533217) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 1071946878649925652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061028098951421956) (lf 3539325) (lf 16375513110) (lf 9740061028098951421956)) (node (lf 105015105872015) (lf 6346391613663047041048) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532717199) (lf 9298239979323086733370) (lf 131405532717199) (lf 131405532717199)) (node (lf 69827109511255) (lf 945830694041583624) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 26939175854089) (lf 837759151492251678) (lf 9002758795676143108132) (lf 26939175854089)) (node (lf 65424633159703) (lf 8043618169236979400728) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 141296640294924) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153060609606975708) (lf 9224479997138087886856) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 102815008792731) (lf 837769597188259894) (lf 1071947978162143270) (lf 102815008792731)) (node (lf 16980091037) (lf 8043618171436002656284) (lf 16980091037) (lf 16980091037)) (node (lf 6241869901) (lf 141301337702422) (lf 6241869901) (lf 6241869901)) (node (lf 3227927) (lf 91268994875406) (lf 3227927) (lf 3227927))) (node (node (lf 24741763391493) (lf 6862873421732043227152) (lf 8781560015069509140550) (lf 24741763391493)) (node (lf 117661570228358) (lf 9372080983420424912926) (lf 117661570228358) (lf 117661570228358)) (node (lf 16846250187) (lf 111061479538738) (lf 16846250187) (lf 16846250187)) (node (lf 3539273) (lf 14093533204) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10403029131) (lf 900809545336029200) (lf 1126008766681628694) (lf 10403029131)) (node (lf 3288702993) (lf 6641584554839210524696) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 9372026971011221946454) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371592886) (lf 84671522357256) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 7674638256168252850316) (lf 900812295390167080) (lf 1098968476816916516) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 7896161310237346398232) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 1157533965415399438) (lf 5973401685) (lf 5973401685)) (node (lf 1153061709118619838) (lf 1107962482066112524) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 15944730714125) (lf 981886984287633466) (lf 115462009143366) (lf 15944730714125)) (node (lf 17114325179) (lf 9150566931048665137180) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 1098966830100152346) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 1071934784022134798) (lf 3473693) (lf 3473693))) (node (node (lf 100617059377319) (lf 9150287701274697891856) (lf 9076870052035007725642) (lf 100617059377319)) (node (lf 14027399305) (lf 7600977387255553949740) (lf 14027399305) (lf 14027399305)) (node (lf 1648386740299874350) (lf 1071965573770756166) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3342675) (lf 1098987168514752532) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1107970178647539734) (lf 1204363)) (node (lf 12416524455) (lf 7527055287578597376016) (lf 12416524455) (lf 12416524455)) (node (lf 12249052440094493458444) (lf 9150548929844295155764) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1153054011731607728) (lf 141303753916524) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 918828891648401546) (lf 954852741401444376) (lf 9224110711864247484442) (lf 918828891648401546)) (node (lf 1482805) (lf 6862972505321892069400) (lf 1482805) (lf 1482805)) (node (lf 120410819158163) (lf 88519813251080) (lf 120410819158163) (lf 120410819158163)) (node (lf 1702428837122097210) (lf 9127215112) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 47832447049751) (lf 1116987276527599660) (lf 1098968476817391652) (lf 47832447049751)) (node (lf 138001394393243) (lf 9150296715071022415900) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 141298384551956) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 137448349712396) (lf 3318163) (lf 3318163))) (node (node (lf 52228882915351) (lf 1080977171206242382) (lf 16778215532) (lf 52228882915351)) (node (lf 1548449) (lf 6862999530218191224862) (lf 1548449) (lf 1548449)) (node (lf 1810649) (lf 1157559255793827878) (lf 1810649) (lf 1810649)) (node (lf 3162419) (lf 135247849242644) (lf 3162419) (lf 3162419)))) (node (node (node (lf 891803995215036551) (lf 3539321) (lf 945847186716147734) (lf 891803995215036551)) (node (lf 96768634421388) (lf 6198808653873847435288) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232104501263) (lf 8043681238323460374586) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104664576213) (lf 9076428662987640897544) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 96217938911367) (lf 954852741669879836) (lf 891797393312727066) (lf 96217938911367)) (node (lf 134153036538020) (lf 7379517368183718068248) (lf 134153036538020) (lf 134153036538020)) (node (lf 14832804051) (lf 141296639574028) (lf 14832804051) (lf 14832804051)) (node (lf 9372076526007534436538) (lf 7453376393276635529224) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 972878685320454280) (lf 819754099167117364) (lf 135251071254566) (lf 972878685320454280)) (node (lf 4094009373) (lf 6862999529118679597084) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139035) (lf 137449758998548) (lf 138003542139035) (lf 138003542139035)) (node (lf 3375377) (lf 693632409685639182) (lf 3375377) (lf 3375377))) (node (node (lf 270367) (lf 1135026963804553306) (lf 1107996566926999602) (lf 270367)) (node (lf 47834058006599) (lf 9371783745845017919518) (lf 47834058006599) (lf 47834058006599)) (node (lf 958501) (lf 2105452) (lf 958501) (lf 958501)) (node (lf 3473729) (lf 11140382740) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110510650499207) (lf 3473791) (lf 111055640870934) (lf 110510650499207)) (node (lf 855780697969049742) (lf 6862900447727854010392) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1071971074416656526) (lf 8855365009061525962828) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1684415537923154006) (lf 1125974681820758024) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 82209907356971112272592904) (lf 954852741804097566) (lf 108862657576996) (lf 82209907356971112272592904)) (node (lf 104465954168998) (lf 8043681219631762702360) (lf 104465954168998) (lf 104465954168998)) (node (lf 103366625961301253300994070) (lf 88520215658510) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2089087) (lf 8781289767206029213708) (lf 2089087) (lf 2089087))) (node (node (lf 102814874558603) (lf 954863187500105782) (lf 9224443984833743274022) (lf 102814874558603)) (node (lf 4228341807) (lf 9371783744745506291740) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 141303619682326) (lf 8389369941) (lf 8389369941)) (node (lf 3408153) (lf 8781397854696597929998) (lf 3408153) (lf 3408153))) (node (node (lf 3557072901) (lf 8043465042451602014224) (lf 1107994367904022598) (lf 3557072901)) (node (lf 1477229061658451976) (lf 8043618178033072422952) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 7584194605) (lf 134151224066098) (lf 7584194605) (lf 7584194605)) (node (lf 3293515) (lf 16509747220) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13624369291) (lf 963859940119330832) (lf 1126010965704917014) (lf 13624369291)) (node (lf 7583703057) (lf 7527028270378879615000) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 9372063014101892137072) (lf 14027448465) (lf 14027448465)) (node (lf 66528440393785) (lf 7305649318299359805448) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14094123155) (lf 963862690173468712) (lf 891802893421166628) (lf 14094123155)) (node (lf 12416639157) (lf 9372026936926361485336) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 88520216379406) (lf 8120901717) (lf 8120901717)) (node (lf 1056895) (lf 738667308058443788) (lf 1056895) (lf 1056895))) (node (node (lf 51129237069837) (lf 1144016570873266234) (lf 135253218738246) (lf 51129237069837)) (node (lf 12819226783) (lf 9372080982320913285148) (lf 12819226783) (lf 12819226783)) (node (lf 6376087631) (lf 17248321572) (lf 6376087631) (lf 6376087631)) (node (lf 3473695) (lf 909805197302775822) (lf 3473695) (lf 3473695))) (node (node (lf 819750800968704162) (lf 6862900443329807499280) (lf 9076897078030818508882) (lf 819750800968704162)) (node (lf 1486237360290627659) (lf 9372026947921477763116) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 140203907735727) (lf 1107994370789785670) (lf 140203907735727) (lf 140203907735727)) (node (lf 3424599) (lf 111057922768916) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 872488965) (lf 3506545) (lf 90163309215766) (lf 872488965)) (node (lf 11342749833) (lf 7896026197850478526480) (lf 11342749833) (lf 11342749833)) (node (lf 14832738507) (lf 8043618185729653817398) (lf 14832738507) (lf 14832738507)) (node (lf 16846348531) (lf 1108019659557224564) (lf 16846348531) (lf 16846348531))) (node (node (lf 25840603766799) (lf 1116982327987077144) (lf 8781397861293667696666) (lf 25840603766799)) (node (lf 29140480991253) (lf 7822203197156533583896) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089990970954121427) (lf 909815644542287880) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204713140443) (lf 9127690248) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1252047979033116695) (lf 819750800632234030) (lf 9076870031144286797860) (lf 1252047979033116695)) (node (lf 1126004373065261210) (lf 7379454319987958022172) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 52232909905947) (lf 10804936724) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 9076707888363561631756) (lf 3449251) (lf 3449251))) (node (node (lf 34636696838159) (lf 963886879429279828) (lf 135256305746036) (lf 34636696838159)) (node (lf 2105529) (lf 7600878300367170224158) (lf 2105529) (lf 2105529)) (node (lf 1777873) (lf 1318962) (lf 1777873) (lf 1777873)) (node (lf 3309875) (lf 10334978068) (lf 3309875) (lf 3309875)))) (node (node (node (lf 40133315338245) (lf 3277179) (lf 1107976775717404694) (lf 40133315338245)) (node (lf 1433647) (lf 7379400274593406222360) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 9298086856935755857978) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905641074869) (lf 78074452492296) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 6420178585566483398790) (lf 1116982328255512604) (lf 1125984577425653786) (lf 6420178585566483398790)) (node (lf 31339772796951) (lf 7896026202248525037592) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443482325) (lf 9395511308) (lf 16443482325) (lf 16443482325)) (node (lf 68727732019261) (lf 7748542312855034740744) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 50031738724379) (lf 927840490224205876) (lf 1098969576328544294) (lf 50031738724379)) (node (lf 12685107373) (lf 7896026204447548293148) (lf 12685107373) (lf 12685107373)) (node (lf 138003407790235) (lf 141298384551958) (lf 138003407790235) (lf 138003407790235)) (node (lf 3490065) (lf 891790796242731022) (lf 3490065) (lf 3490065))) (node (node (lf 1319071) (lf 1144046257687216240) (lf 1108000964973576242) (lf 1319071)) (node (lf 179226167328839) (lf 8043708244528061857822) (lf 179226167328839) (lf 179226167328839)) (node (lf 16711753897) (lf 16375881844) (lf 16711753897) (lf 16711753897)) (node (lf 3162439) (lf 91266713174036) (lf 3162439) (lf 3162439)))) (node (node (node (lf 110512261177481) (lf 734172510832263184) (lf 134148203626518) (lf 110512261177481)) (node (lf 8781505959783715618958) (lf 7822131139562495524888) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465229) (lf 9372081008709192351820) (lf 5436465229) (lf 5436465229)) (node (lf 140204444672183) (lf 74770146312200) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 79724190736521) (lf 1116982328389730334) (lf 130852890460196) (lf 79724190736521)) (node (lf 1107989974287311014) (lf 9371846792941266337816) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415303) (lf 725164211931660302) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457138711704186634616894) (lf 747674506507747340) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120409073901723) (lf 1116992774085738550) (lf 13556596786) (lf 120409073901723)) (node (lf 4228309023) (lf 9298077833243826683932) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 747686059164614682) (lf 8389369885) (lf 8389369885)) (node (lf 3522841) (lf 9530343438) (lf 3522841) (lf 3522841))) (node (node (lf 98967322140834) (lf 6420169578360718196752) (lf 9076897071433748742214) (lf 98967322140834)) (node (lf 13490512009) (lf 9298059825442386935848) (lf 13490512009) (lf 13490512009)) (node (lf 68726792233005) (lf 141303753916466) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490125) (lf 115454224252948) (lf 3490125) (lf 3490125)))) (node (node (node (lf 42334217707533) (lf 1134996725959720976) (lf 134148204101654) (lf 42334217707533)) (node (lf 16174686383) (lf 8043537104443686584344) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 10805583892) (lf 16174948553) (lf 16174948553)) (node (lf 16712130805) (lf 8781388844198808289288) (lf 16712130805) (lf 16712130805))) (node (node (lf 29138736029701) (lf 1144006675268616232) (lf 9224263839749136498724) (lf 29138736029701)) (node (lf 12416622761) (lf 6346391615862070296604) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 1098966829294845966) (lf 8120901657) (lf 8120901657)) (node (lf 2105599) (lf 738667311950757900) (lf 2105599) (lf 2105599))) (node (node (lf 85837127663781805736280076) (lf 1080973872671359048) (lf 130855440597066) (lf 85837127663781805736280076)) (node (lf 516153) (lf 8043537107742221467678) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 1107975679092113444) (lf 8523604055) (lf 8523604055)) (node (lf 3260711) (lf 1098956382189486094) (lf 3260711) (lf 3260711))) (node (node (lf 1384489) (lf 8043492064049366286352) (lf 1108019656671527020) (lf 1384489)) (node (lf 120410416455883) (lf 7600896323561772761134) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773255855) (lf 945866983227408458) (lf 140203773255855) (lf 140203773255855)) (node (lf 3318163) (lf 1098993765584617492) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 2483134469) (lf 3309943) (lf 90167201529878) (lf 2483134469)) (node (lf 1417261) (lf 7896125277042280857616) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 9371900852629469298742) (lf 14832738445) (lf 14832738445)) (node (lf 2007157) (lf 1126035157578367094) (lf 2007157) (lf 2007157))) (node (node (lf 1216014783430656015) (lf 756694358065217564) (lf 108861986488346) (lf 1216014783430656015)) (node (lf 93089501971846011145191444) (lf 9297942723055982067736) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1089990970954113170) (lf 141296371859464) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140204578660539) (lf 137448081276936) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 48929945329673) (lf 927837191689322542) (lf 9224480012531250675748) (lf 48929945329673)) (node (lf 1548349) (lf 8043555121041219354652) (lf 1548349) (lf 1548349)) (node (lf 50033349713947) (lf 115459526115348) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 1107962482066817036) (lf 3383707) (lf 3383707))) (node (node (lf 86441664369572614550765582) (lf 1144030864524427348) (lf 945864778902454322) (lf 86441664369572614550765582)) (node (lf 9445588753034933305504) (lf 7527109338470707314718) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1712289) (lf 17248600134) (lf 1712289) (lf 1712289)) (node (lf 3359031) (lf 891802890870751252) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 13556596758) (lf 22541666230281)) (node (lf 91277957943850287122137102) (lf 8043483061248158040088) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858267791) (lf 8855419042361449857082) (lf 114912858267791) (lf 114912858267791)) (node (lf 1117027414004367540) (lf 9126969352) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 7600842271574581174406) (lf 774708756708950046) (lf 7305658340891777351716) (lf 7600842271574581174406)) (node (lf 30239992635415) (lf 9371765728147973521432) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 909815644810723340) (lf 48934106488855) (lf 48934106488855)) (node (lf 114852675792889672121417788) (lf 1098953083654602760) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1270064576834273307) (lf 1080962877555081268) (lf 9224263840848648126502) (lf 1270064576834273307)) (node (lf 12685058205) (lf 7527109337371195686940) (lf 12685058205) (lf 12685058205)) (node (lf 1126020867820175514) (lf 10804936726) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3277077) (lf 84671925010446) (lf 3277077) (lf 3277077))) (node (node (lf 1351843) (lf 5756068777307456864272) (lf 1108016358136594482) (lf 1351843)) (node (lf 118211393151111) (lf 9150566932148176764958) (lf 118211393151111) (lf 118211393151111)) (node (lf 16644636840) (lf 16510099574) (lf 16644636840) (lf 16644636840)) (node (lf 3293511) (lf 1125991174495322132) (lf 3293511) (lf 3293511)))) (node (node (node (lf 900812294115631238) (lf 783715955024183312) (lf 108858899480598) (lf 900812294115631238)) (node (lf 3288719401) (lf 9150296712871999160344) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 9372062995410194464846) (lf 7583965261) (lf 7583965261)) (node (lf 140204310192311) (lf 1071931485487022088) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 114910844559503) (lf 783718705078321192) (lf 891802890870865956) (lf 114910844559503)) (node (lf 3825655833) (lf 8043708241229526974488) (lf 3825655833) (lf 3825655833)) (node (lf 135254427492562) (lf 10805690382) (lf 135254427492562) (lf 135254427492562)) (node (lf 140204578889919) (lf 909804095509004300) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8043618172539944263818) (lf 918836589504331834) (lf 16375513138) (lf 8043618172539944263818)) (node (lf 8523341855) (lf 8043744272225569259548) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 909815645750247450) (lf 14832853149) (lf 14832853149)) (node (lf 3326235) (lf 137448483930126) (lf 3326235) (lf 3326235))) (node (node (lf 1324087980348211239) (lf 7526974222785304559632) (lf 9076743951245441122378) (lf 1324087980348211239)) (node (lf 1712329) (lf 7527055302971760164908) (lf 1712329) (lf 1712329)) (node (lf 62129856700463) (lf 945864784204152902) (lf 62129856700463) (lf 62129856700463)) (node (lf 3195219) (lf 135247849472020) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9887797121271134789636) (lf 756694357796782104) (lf 1126030756914511894) (lf 9887797121271134789636)) (node (lf 11879653521) (lf 9371702677753190219800) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 1157502079175065608) (lf 1728595) (lf 1728595)) (node (lf 16712114361) (lf 91268592222216) (lf 16712114361) (lf 16712114361))) (node (node (lf 46732801187861) (lf 837764099630121004) (lf 9002920925262728740900) (lf 46732801187861)) (node (lf 16711622825) (lf 6862900449926877265948) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 17247158292) (lf 14564384921) (lf 14564384921)) (node (lf 3162371) (lf 91268860657676) (lf 3162371) (lf 3162371))) (node (node (lf 121508719730843) (lf 963882481382768716) (lf 14093746258) (lf 121508719730843)) (node (lf 96718788214909369626001440) (lf 8043555122140730982430) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 11141390374) (lf 8523603999) (lf 8523603999)) (node (lf 3457321) (lf 90162369576980) (lf 3457321) (lf 3457321))) (node (node (lf 31338833174537) (lf 6715389541134645952528) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410416439435) (lf 9371783754641110941742) (lf 120410416439435) (lf 120410416439435)) (node (lf 1144046262788145326) (lf 1107996569813041226) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3473761) (lf 1108016358136594452) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 1138823) (lf 3285391) (lf 84665750994966) (lf 1138823)) (node (lf 92919941079177) (lf 9371720687753653223440) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 7896044232040197341236) (lf 1679437) (lf 1679437)) (node (lf 13577380161132188794928) (lf 1157560358258262098) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 112711552966797) (lf 837759151089598488) (lf 7453223280784909303834) (lf 112711552966797)) (node (lf 168228903354419) (lf 8043555118842196099096) (lf 168228903354419) (lf 168228903354419)) (node (lf 185823505596499) (lf 738678858701897736) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827377979451) (lf 9002758780282980319240) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 30238650343447) (lf 963864889196724268) (lf 9002956954059747770404) (lf 30238650343447)) (node (lf 67623924949019) (lf 7895918118056491204636) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564270233) (lf 90168610816020) (lf 14564270233) (lf 14564270233)) (node (lf 3260675) (lf 130851279847436) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 1144026466477916236) (lf 15972810860) (lf 1302559)) (node (lf 2105535) (lf 8043564129339985739806) (lf 2105535) (lf 2105535)) (node (lf 1056857) (lf 945847192018108454) (lf 1056857) (lf 1056857)) (node (lf 3359023) (lf 111055640641556) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11140382742) (lf 11208351879)) (node (lf 103915460010125) (lf 9372026932528314974224) (lf 103915460010125) (lf 103915460010125)) (node (lf 43435743043599) (lf 9298276005921082507318) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389566517) (lf 76974940848136) (lf 8389566517) (lf 8389566517))) (node (node (lf 96217938927759) (lf 900809546141335580) (lf 134150754304026) (lf 96217938927759)) (node (lf 1098981675520925860) (lf 7600869289869380583448) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12544308438262711230484) (lf 725157614727577612) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 9372081034555501002938) (lf 1098953083654127624) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 118757994471560) (lf 1116988376039227438) (lf 11140956198) (lf 118757994471560)) (node (lf 4094074925) (lf 7527055294175667142684) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139091) (lf 141303619682324) (lf 138003542139091) (lf 138003542139091)) (node (lf 3162383) (lf 891790796242714638) (lf 3162383) (lf 3162383))) (node (node (lf 855771900802187406) (lf 1144031964036055126) (lf 1126008766681628722) (lf 855771900802187406)) (node (lf 1736904) (lf 8855274911780210950174) (lf 1736904) (lf 1736904)) (node (lf 16242262178) (lf 14094180434) (lf 16242262178) (lf 16242262178)) (node (lf 3375425) (lf 1098968476816801812) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205143287027277828) (lf 3359103) (lf 16509747222) (lf 9740205143287027277828)) (node (lf 131404458746023) (lf 6420178589958019465240) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532684431) (lf 9372026955618059157562) (lf 131405532684431) (lf 131405532684431)) (node (lf 69827109511223) (lf 1071931485487005704) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 44531361898505) (lf 900809546275553310) (lf 9076545771971115532324) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 7600959361861928157208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641372183) (lf 1098966829160628236) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445872513900345000124) (lf 639588114242846732) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 120407194837147) (lf 900819991971561526) (lf 1098969576329019430) (lf 120407194837147)) (node (lf 9298010295745849426076) (lf 8855274910680699322396) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369947) (lf 10805411862) (lf 8389369947) (lf 8389369947)) (node (lf 3277079) (lf 747675606824828942) (lf 3277079) (lf 3277079))) (node (node (lf 29139809902597) (lf 7526956208386795044880) (lf 9002920943954426413126) (lf 29139809902597)) (node (lf 1646665) (lf 7379508369780556333096) (lf 1646665) (lf 1646665)) (node (lf 137454927306954) (lf 115459526115378) (lf 137454927306954) (lf 137454927306954)) (node (lf 3195211) (lf 884756) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13624254603) (lf 918823943845543952) (lf 945866977925742614) (lf 13624254603)) (node (lf 7583703085) (lf 6715371531134182948888) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 9372081014206750490710) (lf 14027448525) (lf 14027448525)) (node (lf 1144050111280234678) (lf 6125057697579801018376) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7674638256168252850312) (lf 918826693899681832) (lf 1125990074983792676) (lf 7674638256168252850312)) (node (lf 3825541145) (lf 8043744270026546003992) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 909815644944941070) (lf 5973401673) (lf 5973401673)) (node (lf 1153061709118554302) (lf 84671790792716) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 33537051025429) (lf 1080966176089964602) (lf 13288439878) (lf 33537051025429)) (node (lf 12819292335) (lf 9298140883638609985564) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 1107974029354909722) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 891790798793261070) (lf 3490077) (lf 3490077))) (node (node (lf 96218610196615) (lf 9371648630159615164432) (lf 9224480033421971603530) (lf 96218610196615)) (node (lf 14564270217) (lf 9371909854331165917228) (lf 14564270217) (lf 14564270217)) (node (lf 140203907735787) (lf 1157555959406379078) (lf 140203907735787) (lf 140203907735787)) (node (lf 3391829) (lf 1107994367903711252) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 1125984577425457174) (lf 1335435)) (node (lf 11342766217) (lf 7895990169053459496976) (lf 11342766217) (lf 11342766217)) (node (lf 12249124504285802504204) (lf 9298122882434240004148) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16577896691) (lf 137449758998636) (lf 16577896691) (lf 16577896691))) (node (node (lf 918828892453707914) (lf 963859940656201752) (lf 91269800181786) (lf 918828892453707914)) (node (lf 33538661834789) (lf 7379481339386699038744) (lf 33538661834789) (lf 33538661834789)) (node (lf 133604958691475) (lf 141296371384328) (lf 133604958691475) (lf 133604958691475)) (node (lf 1702429936633724986) (lf 108860778528776) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1252030385236410391) (lf 1135001675037114412) (lf 1107975676206350372) (lf 1252030385236410391)) (node (lf 138001528610971) (lf 9297870667660967264284) (lf 138001528610971) (lf 138001528610971)) (node (lf 51133398278171) (lf 270356) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326211) (lf 1098955282677383180) (lf 3326211) (lf 3326211))) (node (node (lf 34636696870927) (lf 1117005968225271886) (lf 134156391448686) (lf 34636696870927)) (node (lf 2105533) (lf 7896017198347805163550) (lf 2105533) (lf 2105533)) (node (lf 1810641) (lf 1157560355305472038) (lf 1810641) (lf 1810641)) (node (lf 3195187) (lf 137447140933652) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1122313) (lf 3187075) (lf 91266713174038) (lf 1122313)) (node (lf 103365905588364) (lf 6346382606463792283672) (lf 103365905588364) (lf 103365905588364)) (node (lf 61028197523471) (lf 9298077849736501100602) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576181) (lf 639585915219591176) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 113810124955783) (lf 963859940924637212) (lf 945840589646479386) (lf 113810124955783)) (node (lf 1098981675520925860) (lf 7527091320773662916632) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134705007206611) (lf 738678858970333196) (lf 134705007206611) (lf 134705007206611)) (node (lf 2072701) (lf 891787500258377736) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 837768497676632116) (lf 137450094542886) (lf 1269787)) (node (lf 8389107757) (lf 7896017197248293535772) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 88521021014038) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408145) (lf 747675606019391502) (lf 3408145) (lf 3408145))) (node (node (lf 270365) (lf 1144034163059310682) (lf 1126010965704917042) (lf 270365)) (node (lf 1468220762757857351) (lf 8043681222930297585694) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16712081609) (lf 15973228654) (lf 16712081609) (lf 16712081609)) (node (lf 3506497) (lf 91262820859924) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110512261111943) (lf 3506559) (lf 115454224252950) (lf 110512261111943)) (node (lf 1071961176731410598) (lf 7379409281792660979736) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1071971074416623758) (lf 9298086866831360507980) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1684412239320891446) (lf 738665108095549448) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 82209907429036952849072140) (lf 963859941058854942) (lf 111061680865316) (lf 82209907429036952849072140)) (node (lf 1107989974287311014) (lf 8855337958876459368472) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 103367511432038939215151126) (lf 141296773791758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827243729007) (lf 9002650696090946486284) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 120407060603019) (lf 963870386754863158) (lf 9076897053841562697766) (lf 120407060603019)) (node (lf 4228341791) (lf 8043681221830785957916) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 135250735710230) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 9529868302) (lf 3424537) (lf 3424537))) (node (node (lf 99517413531813) (lf 5829873768000938803216) (lf 1126008766681940038) (lf 99517413531813)) (node (lf 14027399367) (lf 7822320299542938452008) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930637) (lf 141303619682354) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342667) (lf 16778215444) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1155085) (lf 981874338628845584) (lf 115455969345558) (lf 1155085)) (node (lf 11879702701) (lf 7600815246673852039192) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 9372081028500401651824) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955258445950812216) (lf 7453223270889304653832) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944596496389) (lf 981877088682983464) (lf 8781541981979301953572) (lf 15944596496389)) (node (lf 12416639145) (lf 9372062965723380514840) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 141296774512654) (lf 5973385241) (lf 5973385241)) (node (lf 1056893) (lf 7305649320498383061004) (lf 1056893) (lf 1056893))) (node (node (lf 85835946946058649289785356) (lf 927851485340483656) (lf 137452242026566) (lf 85835946946058649289785356)) (node (lf 17114325167) (lf 6862945487022662680606) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 90170758414372) (lf 8523604059) (lf 8523604059)) (node (lf 3490079) (lf 8781559984283183562766) (lf 3490079) (lf 3490079))) (node (node (lf 783718705347707014) (lf 7526983229984559317008) (lf 9224480037820018114642) (lf 783718705347707014)) (node (lf 181424653697099) (lf 9372080991117006307372) (lf 181424653697099) (lf 181424653697099)) (node (lf 132507191861423) (lf 1157560357452955718) (lf 132507191861423) (lf 132507191861423)) (node (lf 3539287) (lf 1071967769371164692) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1409359877) (lf 3539313) (lf 891802890870751254) (lf 1409359877)) (node (lf 11879653513) (lf 9371765723749927010320) (lf 11879653513) (lf 11879653513)) (node (lf 13758980237) (lf 9371864823832450269238) (lf 13758980237) (lf 13758980237)) (node (lf 16577880275) (lf 1157560360539963508) (lf 16577880275) (lf 16577880275))) (node (node (lf 43432789811215) (lf 1134996726496591896) (lf 9076545766473557393434) (lf 43432789811215)) (node (lf 64324987412517) (lf 7895990173451506008088) (lf 64324987412517) (lf 64324987412517)) (node (lf 981902380739747986) (lf 945844441561317384) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204713140411) (lf 130851011411976) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1253401) (lf 837765199141748782) (lf 9224443983734231646244) (lf 1253401)) (node (lf 1126004373065261210) (lf 8043537106642709839900) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 52232909840411) (lf 108862456250388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 945832894810177548) (lf 3482023) (lf 3482023))) (node (node (lf 52228882882575) (lf 981901277938794580) (lf 137455329034356) (lf 52228882882575)) (node (lf 1450145) (lf 7896026205547059920926) (lf 1450145) (lf 1450145)) (node (lf 2105561) (lf 2105394) (lf 2105561) (lf 2105561)) (node (lf 3326259) (lf 747687700647411732) (lf 3326259) (lf 3326259)))) (node (node (node (lf 22541666164741) (lf 3342715) (lf 1125991174495322134) (lf 22541666164741)) (node (lf 34637770711055) (lf 7526974227183351070744) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967755) (lf 9371873833230728282170) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104664330421) (lf 74768267247624) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7600770206283894702214) (lf 1134996726765027356) (lf 945840591391571994) (lf 7600770206283894702214)) (node (lf 65424767508531) (lf 8043600154838469885976) (lf 65424767508531) (lf 65424767508531)) (node (lf 1098999269854716114) (lf 10805673996) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727329366109) (lf 909801898767892488) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 50031738740763) (lf 954862087988478004) (lf 7748524314949199642662) (lf 50031738740763)) (node (lf 12685107357) (lf 8043600157037493141532) (lf 12685107357) (lf 12685107357)) (node (lf 1126020867820241098) (lf 270358) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3522833) (lf 909805195020648462) (lf 3522833) (lf 3522833))) (node (node (lf 1319069) (lf 1135043456478969976) (lf 130849266565170) (lf 1319069)) (node (lf 118211393167559) (lf 8043735266125826129950) (lf 118211393167559) (lf 118211393167559)) (node (lf 16644964552) (lf 16375619700) (lf 16644964552) (lf 16644964552)) (node (lf 3211591) (lf 1071947978161569812) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110512261243017) (lf 734173610343907344) (lf 135247849472022) (lf 110512261243017)) (node (lf 1071961176664227982) (lf 7895918115857467949080) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465225) (lf 9150548944137946316878) (lf 5436465225) (lf 5436465225)) (node (lf 136905775308983) (lf 891787497707847688) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 97316511015053) (lf 1134996726899245086) (lf 134151425392676) (lf 97316511015053)) (node (lf 135252682399910) (lf 7600977376260437671960) (lf 135252682399910) (lf 135252682399910)) (node (lf 135804116164807) (lf 747686058359308302) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138711704186097745982) (lf 9395404812) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6862900449933387776138) (lf 1135007172595253302) (lf 14093533234) (lf 6862900449933387776138)) (node (lf 8523341879) (lf 8043708243428550230044) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 10805788698) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 130851414065166) (lf 3244315) (lf 3244315))) (node (node (lf 98967590576290) (lf 6641530507245635469328) (lf 9224471024023693590598) (lf 98967590576290)) (node (lf 14027399367) (lf 7896134297435675148328) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 141304022384690) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 7248166932) (lf 3359055) (lf 3359055)))) (node (node (node (lf 42334217805837) (lf 1144003925214478352) (lf 135247849947158) (lf 42334217805837)) (node (lf 11879686313) (lf 8855193843688383250456) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 137449759055994) (lf 14027399313) (lf 14027399313)) (node (lf 16712130777) (lf 9002749773083725561864) (lf 16712130777) (lf 16712130777))) (node (node (lf 46730922074117) (lf 783720904101576748) (lf 7748542328248197529636) (lf 46730922074117)) (node (lf 12416622745) (lf 6420178592157042720796) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 1107974028549603342) (lf 14564384981) (lf 14564384981)) (node (lf 2105597) (lf 9002749775282748817420) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663781805736230924) (lf 1117002669690388552) (lf 134153975529546) (lf 85837127663781805736230924)) (node (lf 516145) (lf 6862963501421172195358) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 1125990077601628196) (lf 6376054815) (lf 6376054815)) (node (lf 3309863) (lf 1107963581578444814) (lf 3309863) (lf 3309863))) (node (node (lf 26940786663461) (lf 7527028265980833103888) (lf 1126034055449444460) (lf 26940786663461)) (node (lf 129206509478091) (lf 8043618181331607306286) (lf 129206509478091) (lf 129206509478091)) (node (lf 1144046262788374734) (lf 1071967772794011722) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3375457) (lf 130849266565140) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 2483200005) (lf 3342711) (lf 1071946878649925654) (lf 2483200005)) (node (lf 59926403915789) (lf 9150503874056812068880) (lf 59926403915789) (lf 59926403915789)) (node (lf 990906280989769868) (lf 8855401025763917086774) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8389599349) (lf 1157562559697469558) (lf 8389599349) (lf 8389599349))) (node (node (lf 9961593105864873607183) (lf 774708756574732316) (lf 111061009776666) (lf 9961593105864873607183)) (node (lf 93091568025198314593222676) (lf 9371729699350954491928) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 1071945231127920648) (lf 1744981) (lf 1744981)) (node (lf 138005018534075) (lf 891787497708077064) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 84628054252200188107210772) (lf 954858789453594670) (lf 11140481062) (lf 84628054252200188107210772)) (node (lf 4094124085) (lf 9297933718055750565916) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694811) (lf 10805411860) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178761) (lf 1125976880844734476) (lf 3178761) (lf 3178761))) (node (node (lf 105014032031887) (lf 981902377450422358) (lf 108858899480626) (lf 105014032031887)) (node (lf 14295867593) (lf 7600896314765679738910) (lf 14295867593) (lf 14295867593)) (node (lf 1153042465383121056) (lf 13556596769) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3522871) (lf 909817289648668692) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 14093533206) (lf 40133852274697)) (node (lf 97318524477583) (lf 9297861658262689251352) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 9150566947541339553850) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135041812513849524) (lf 74770146295816) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7600842271574514024582) (lf 783715955963707422) (lf 7748380198661611896868) (lf 7600842271574514024582)) (node (lf 65424633258023) (lf 7379535382582227583000) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232641470535) (lf 945844441829752844) (lf 52232641470535) (lf 52232641470535)) (node (lf 114852675792886373586534460) (lf 1107960283043561480) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1270064576834289691) (lf 1116991674574110772) (lf 8781559997477323096102) (lf 1270064576834289691)) (node (lf 16980091061) (lf 7600896313666168111132) (lf 16980091061) (lf 16980091061)) (node (lf 1126020317460381850) (lf 17247387670) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293461) (lf 90169483231246) (lf 3293461) (lf 3293461))) (node (node (lf 1368227) (lf 5829855753602429288464) (lf 1108019656671526962) (lf 1368227)) (node (lf 117661570236615) (lf 9298140884738121613342) (lf 117661570236615) (lf 117661570236615)) (node (lf 136355549610152) (lf 17248993398) (lf 136355549610152) (lf 136355549610152)) (node (lf 3342663) (lf 409620) (lf 3342663) (lf 3342663)))) (node (node (node (lf 900812294652502150) (lf 810737552788455440) (lf 1071965570347876374) (lf 900812294652502150)) (node (lf 3288719377) (lf 9297870665461944008728) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 9372081009808703979598) (lf 5436448785) (lf 5436448785)) (node (lf 1144050661371822294) (lf 1098953083653898248) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 114908697043081) (lf 810740302842593320) (lf 909817289648783396) (lf 114908697043081)) (node (lf 8120639543) (lf 9150512885654113337368) (lf 8120639543) (lf 8120639543)) (node (lf 135254427492550) (lf 17248141326) (lf 135254427492550) (lf 135254427492550)) (node (lf 140204578824383) (lf 1098955282677137420) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8043618171440365453450) (lf 927843788759089210) (lf 16509747250) (lf 8043618171440365453450)) (node (lf 12819325111) (lf 9298122869240100470812) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 945844442769276954) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 891790796242960398) (lf 3375389) (lf 3375389))) (node (node (lf 161631296618535) (lf 7600761199080276983824) (lf 1071967769371443274) (lf 161631296618535)) (node (lf 1777865) (lf 6862999537914772619308) (lf 1777865) (lf 1777865)) (node (lf 69826438094895) (lf 1157540566243360838) (lf 69826438094895) (lf 69826438094895)) (node (lf 3227987) (lf 909835981346619412) (lf 3227987) (lf 3227987)))) (node (node (node (lf 95118293049483) (lf 774708756306296856) (lf 1108019656671526934) (lf 95118293049483)) (node (lf 16174686377) (lf 7379472332187444281368) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 725157614459142152) (lf 50033618231379) (lf 50033618231379)) (node (lf 16711884985) (lf 747672308289945608) (lf 16711884985) (lf 16711884985))) (node (node (lf 46732801122309) (lf 900814494413422636) (lf 9076707901557701165092) (lf 46732801122309)) (node (lf 16711622809) (lf 7379409283991684235292) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 88521021014036) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 9395650572) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084556) (lf 981896879892283468) (lf 130855977467986) (lf 990879889489084556)) (node (lf 1564861) (lf 6715398556030482104350) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 17248337958) (lf 778329) (lf 778329)) (node (lf 3506473) (lf 91262015422484) (lf 3506473) (lf 3506473))) (node (node (lf 10920724719606218145800) (lf 7527046280379342618640) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 981897982156300426) (lf 9372026949020989390894) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1144045712696787118) (lf 141301337915474) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3490145) (lf 1108019656671526932) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 1204359) (lf 3309935) (lf 891797393312530454) (lf 1204359)) (node (lf 11342766245) (lf 6715398548333900709904) (lf 11342766245) (lf 11342766245)) (node (lf 51132458688525) (lf 8043618184630142189620) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194321) (lf 1157562557281550418) (lf 16175194321) (lf 16175194321))) (node (node (lf 774704907479523466) (lf 900809545872900120) (lf 7748371185964799000602) (lf 774704907479523466)) (node (lf 168229171789875) (lf 6641611576436974796824) (lf 168229171789875) (lf 168229171789875)) (node (lf 120410953392339) (lf 9127075848) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727731871803) (lf 9076545756577952743432) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 47830836387863) (lf 981879287706239020) (lf 9076743930354720194596) (lf 47830836387863)) (node (lf 94905178124558541550665754) (lf 8043492070646436053020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711884953) (lf 141298250317844) (lf 16711884953) (lf 16711884953)) (node (lf 3285391) (lf 134149814779916) (lf 3285391) (lf 3285391))) (node (node (lf 17044242358287) (lf 963883580894396494) (lf 16375513196) (lf 17044242358287)) (node (lf 1548473) (lf 8855220868584682405918) (lf 1548473) (lf 1548473)) (node (lf 729121) (lf 1071947981584711718) (lf 729121) (lf 729121)) (node (lf 3457327) (lf 7247937556) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355835527) (lf 3473785) (lf 91262820859926) (lf 13355835527)) (node (lf 846773498580074636) (lf 9372080975723843518480) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197556239) (lf 9372062982216054931510) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727329169461) (lf 630578717978099720) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113810124972175) (lf 918823944650850332) (lf 135250265948186) (lf 113810124972175)) (node (lf 134153036562613) (lf 7896017195049270280216) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564368595) (lf 88520081440780) (lf 14564368595) (lf 14564368595)) (node (lf 9372081034554964132026) (lf 1107960283043086344) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 118759605141657) (lf 1135002774548742190) (lf 130853024677926) (lf 118759605141657)) (node (lf 4094074909) (lf 7600842270470639566876) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139083) (lf 135250735710228) (lf 138003542139083) (lf 138003542139083)) (node (lf 3211535) (lf 909805195020632078) (lf 3211535) (lf 3211535))) (node (node (lf 104464343359630) (lf 1080983768276009050) (lf 945866977925742642) (lf 104464343359630)) (node (lf 1736908) (lf 9150422816960100646942) (lf 1736908) (lf 1736908)) (node (lf 958573) (lf 884769) (lf 958573) (lf 958573)) (node (lf 3408193) (lf 1107975676205760532) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205152083657170948) (lf 3383707) (lf 16778215446) (lf 9740205152083657170948)) (node (lf 131403384938639) (lf 6641539518842936737816) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071971074416656582) (lf 9372026963314640552008) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 66528440148023) (lf 1098953083653881864) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 44533509398537) (lf 918823944785068062) (lf 9224119724561060380708) (lf 44533509398537)) (node (lf 135802102669479) (lf 7822320290746845429784) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427317907479) (lf 1107974028415385612) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153060609606779068) (lf 6051171644292049518604) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 102814874558611) (lf 918834390481076278) (lf 9003083055948826001446) (lf 102814874558611)) (node (lf 1564735) (lf 9150422815860589019164) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 17247862806) (lf 6241869853) (lf 6241869853)) (node (lf 3293463) (lf 7305658328797149446158) (lf 3293463) (lf 3293463))) (node (node (lf 3557105701) (lf 7600743184681767469072) (lf 1071965570348187718) (lf 3557105701)) (node (lf 48933166964745) (lf 7379517376979811090472) (lf 48933166964745) (lf 48933166964745)) (node (lf 8389533805) (lf 17247862834) (lf 8389533805) (lf 8389533805)) (node (lf 3244363) (lf 15972810772) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10403045515) (lf 927831143100301328) (lf 111057922768918) (lf 10403045515)) (node (lf 3288670225) (lf 6862945483724127797272) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 9372026973210245202010) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 90169080578056) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252833928) (lf 927833893154439208) (lf 7453376408669798318116) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 9150548914451132366872) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 1157536164438687758) (lf 8120901719) (lf 8120901719)) (node (lf 1153061708850118846) (lf 6125057699778824273932) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 51129237069845) (lf 1116994973108994106) (lf 130855172161606) (lf 51129237069845)) (node (lf 12819292319) (lf 9371927859933582409756) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 1157562553523453978) (lf 16980353181) (lf 16980353181)) (node (lf 3359007) (lf 8781541969884674048014) (lf 3359007) (lf 3359007))) (node (node (lf 100616656707719) (lf 6346391609265000529936) (lf 1071972167417954386) (lf 100616656707719)) (node (lf 1663051) (lf 9298140892434703007788) (lf 1663051) (lf 1663051)) (node (lf 132507192090799) (lf 1098987171535028294) (lf 132507192090799) (lf 132507192090799)) (node (lf 3424597) (lf 1126008766681628692) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 747687700647411734) (lf 1335443)) (node (lf 11879653541) (lf 8855220860888101011472) (lf 11879653541) (lf 11879653541)) (node (lf 14027432139) (lf 9372026952319524274228) (lf 14027432139) (lf 14027432139)) (node (lf 16846332147) (lf 141304022384748) (lf 16846332147) (lf 16846332147))) (node (node (lf 918828892453732493) (lf 981874339165716504) (lf 747682203894595610) (lf 918828892453732493)) (node (lf 33538661834773) (lf 7527055291976643887128) (lf 33538661834773) (lf 33538661834773)) (node (lf 133605361377491) (lf 891801246032773128) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204713140467) (lf 111059801817096) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1252047977422454807) (lf 1144008874291871788) (lf 1125990074984267812) (lf 1252047977422454807)) (node (lf 104466222637210) (lf 9371657643955939688476) (lf 104466222637210) (lf 104466222637210)) (node (lf 51133398212635) (lf 1318932) (lf 51133398212635) (lf 51133398212635)) (node (lf 3350935) (lf 1107962482066341900) (lf 3350935) (lf 3350935))) (node (node (lf 52228882915343) (lf 1135020366734786638) (lf 135255903092846) (lf 52228882915343)) (node (lf 1515697) (lf 8043591150937750011934) (lf 1515697) (lf 1515697)) (node (lf 2105565) (lf 1125991177113255974) (lf 2105565) (lf 2105565)) (node (lf 3227955) (lf 738675003700232212) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13745036271621) (lf 3219847) (lf 1071947978161569814) (lf 13745036271621)) (node (lf 103365704188044) (lf 6420169582758764707864) (lf 103365704188044) (lf 103365704188044)) (node (lf 100949364644900102929465358) (lf 8043708259921224646714) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028053) (lf 639585915353808904) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 113811198697607) (lf 981874339434151964) (lf 1098962979258777626) (lf 113811198697607)) (node (lf 1499191) (lf 7600878297068635340824) (lf 1499191) (lf 1499191)) (node (lf 16443416787) (lf 1157515273583230988) (lf 16443416787) (lf 16443416787)) (node (lf 68727732084845) (lf 8781541966586139164680) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 32437673631771) (lf 900818892459933748) (lf 891803990382493734) (lf 32437673631771)) (node (lf 8389107741) (lf 8043591149838238384156) (lf 8389107741) (lf 8389107741)) (node (lf 120410684874907) (lf 141298250317846) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440913) (lf 9529638926) (lf 3440913) (lf 3440913))) (node (node (lf 270361) (lf 1117024659922944112) (lf 115455969345586) (lf 270361)) (node (lf 179225630408775) (lf 7600977379558972555294) (lf 179225630408775) (lf 179225630408775)) (node (lf 16712081577) (lf 17248927854) (lf 16712081577) (lf 16712081577)) (node (lf 3522881) (lf 891803990382395412) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92919001391241) (lf 3539327) (lf 7248166934) (lf 92919001391241)) (node (lf 1071953480082833550) (lf 7526983234382605828120) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1071970524325265550) (lf 9298113888429124780108) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1684415537855774774) (lf 747672307484508168) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 82209907429036952849072136) (lf 981874339568369694) (lf 115459727441956) (lf 82209907429036952849072136)) (node (lf 135252682408119) (lf 9150485864056349065240) (lf 135252682408119) (lf 135252682408119)) (node (lf 119311441748167) (lf 88520215674894) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975227999) (lf 76967290503180) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 120409073885339) (lf 981884785264377910) (lf 9224480013630762303526) (lf 120409073885339)) (node (lf 8523341883) (lf 7600977378459460927516) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 141303753916438) (lf 8389369933) (lf 8389369933)) (node (lf 3473689) (lf 108861181181966) (lf 3473689) (lf 3473689))) (node (node (lf 810742502202319010) (lf 6198808649475800924176) (lf 9003083073541012045894) (lf 810742502202319010)) (node (lf 14564270279) (lf 7896107275837910876200) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930605) (lf 135247849472033) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391821) (lf 108856349179924) (lf 3391821) (lf 3391821)))) (node (node (node (lf 24740957921293) (lf 1080953530431176720) (lf 1108000964973576214) (lf 24740957921293)) (node (lf 11879702697) (lf 7822176175558769311768) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 9372081032898448162936) (lf 16174948557) (lf 16174948557)) (node (lf 13872528070710259286072) (lf 7748371176069194350600) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 29139004497941) (lf 1080956280485314600) (lf 9002902910864219226148) (lf 29139004497941)) (node (lf 12416639129) (lf 9372080980121890029592) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 1071945231530573838) (lf 8120901705) (lf 8120901705)) (node (lf 1056889) (lf 7453223273088327909388) (lf 1056889) (lf 1056889))) (node (node (lf 85837127537679366701088780) (lf 963880282359513160) (lf 115462277578826) (lf 85837127537679366701088780)) (node (lf 17114325151) (lf 7379454321087469649950) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 891802896977936420) (lf 6376087583) (lf 6376087583)) (node (lf 3211559) (lf 945833994321805326) (lf 3211559) (lf 3211559))) (node (node (lf 819747502366670982) (lf 7600770206279531741200) (lf 1099009158747635820) (lf 819747502366670982)) (node (lf 181425459003467) (lf 7600878309163263246382) (lf 181425459003467) (lf 181425459003467)) (node (lf 140203773485263) (lf 1126008769299300422) (lf 140203773485263) (lf 140203773485263)) (node (lf 3359067) (lf 1126010965704917012) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 2483101701) (lf 3211639) (lf 909817289648668694) (lf 2483101701)) (node (lf 12416524425) (lf 8043618164838932889616) (lf 12416524425) (lf 12416524425)) (node (lf 121509793849485) (lf 7896134305132256542774) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846315731) (lf 1126034058066739316) (lf 16846315731) (lf 16846315731))) (node (node (lf 43433863553039) (lf 1144003925751349272) (lf 9224119719063502241818) (lf 43433863553039)) (node (lf 64324987412501) (lf 8043564126041450856472) (lf 64324987412501) (lf 64324987412501)) (node (lf 1089988771796639890) (lf 1157540562082611208) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139105067032763) (lf 134149546344456) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 13745439023113) (lf 900815593925050414) (lf 9076897052742051069988) (lf 13745439023113)) (node (lf 137451571470490) (lf 6862963500321660567580) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626341195803) (lf 141300532297748) (lf 67626341195803) (lf 67626341195803)) (node (lf 3514795) (lf 1071933684510982156) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550798358) (lf 1117009266760155220) (lf 137455463252086) (lf 86441664369572614550798358)) (node (lf 2105521) (lf 8043600158137004769310) (lf 2105521) (lf 2105521)) (node (lf 1777825) (lf 13288128545) (lf 1777825) (lf 1777825)) (node (lf 3391797) (lf 11006148628) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40133852209157) (lf 3375485) (lf 409622) (lf 40133852209157)) (node (lf 61026049777679) (lf 7600761203478323494936) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300559) (lf 8043735281518988918842) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135043461982863572) (lf 738665108095533064) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7600842263877932630150) (lf 1144003926019784732) (lf 91270471270436) (lf 7600842263877932630150)) (node (lf 65424767508503) (lf 9150404799263056248856) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 17248124940) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 8781559980984648679432) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1270046982769180699) (lf 963869287243235380) (lf 891803992932794406) (lf 1270046982769180699)) (node (lf 16980091067) (lf 9371765730346996776988) (lf 16980091067) (lf 16980091067)) (node (lf 990912328639266970) (lf 1318934) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178773) (lf 78072573509646) (lf 3178773) (lf 3178773))) (node (node (lf 1319065) (lf 1144050655733727352) (lf 134148204101682) (lf 1319065)) (node (lf 113812943986823) (lf 8043744273325080887326) (lf 113812943986823) (lf 113812943986823)) (node (lf 16644964520) (lf 17248977012) (lf 16644964520) (lf 16644964520)) (node (lf 3227975) (lf 1098969576328445972) (lf 3227975) (lf 3227975)))) (node (node (node (lf 756688309946753158) (lf 756694357259911184) (lf 137447141163030) (lf 756688309946753158)) (node (lf 1450033) (lf 8043492068447412797464) (lf 1450033) (lf 1450033)) (node (lf 7583965263) (lf 9371909873022863589454) (lf 7583965263) (lf 7583965263)) (node (lf 140204310421719) (lf 909801896485765128) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 114908697059469) (lf 1144003926154002462) (lf 135250937036836) (lf 114908697059469)) (node (lf 1515577) (lf 7822347312344609701912) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068102) (lf 1157516373229092878) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 115457138711701987074490430) (lf 76969169551372) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8043492070650799079562) (lf 1144014371850010678) (lf 884786) (lf 8043492070650799079562)) (node (lf 4228243487) (lf 8043735265026314502172) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 17248239642) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 134149948997646) (lf 3277083) (lf 3277083))) (node (node (lf 1368103) (lf 6715317483540607893520) (lf 9224480031222948347974) (lf 1368103)) (node (lf 14564270279) (lf 9372026945722454507560) (lf 14564270279) (lf 14564270279)) (node (lf 69826572574799) (lf 909835987185123398) (lf 69826572574799) (lf 69826572574799)) (node (lf 3457359) (lf 130849266090004) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9887797112474236461060) (lf 734172511369134104) (lf 137447141638166) (lf 9887797112474236461060)) (node (lf 11879686289) (lf 9150341748868272947224) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 725156514947497992) (lf 16174948497) (lf 16174948497)) (node (lf 16712130745) (lf 9076536749378697986056) (lf 16712130745) (lf 16712130745))) (node (node (lf 46732801155093) (lf 810742501865848876) (lf 909817291930681380) (lf 46732801155093)) (node (lf 16711622837) (lf 6641539521041959993372) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 1125988427059118094) (lf 14564384969) (lf 14564384969)) (node (lf 2105593) (lf 9076536751577721241612) (lf 2105593) (lf 2105593))) (node (node (lf 103914386186381) (lf 1135017068199903304) (lf 135253487173706) (lf 103914386186381)) (node (lf 499761) (lf 7527046288075924013086) (lf 499761) (lf 499761)) (node (lf 8523604047) (lf 1157562554194542628) (lf 8523604047) (lf 8523604047)) (node (lf 3326247) (lf 9003083042754686468110) (lf 3326247) (lf 3326247))) (node (node (lf 22542605918217) (lf 7895963147455695224848) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314784459) (lf 8855274920576303972398) (lf 129207314784459) (lf 129207314784459)) (node (lf 1144046262788374702) (lf 1157555959674814538) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3408225) (lf 134148204101652) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 9597689991) (lf 3375481) (lf 1098968476816801814) (lf 9597689991)) (node (lf 11068316686594672459788) (lf 9371864802941729341456) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1695823) (lf 9298122883533751631926) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 630578715964833800) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1216014783430770703) (lf 810737553593761820) (lf 115459056353306) (lf 1216014783430770703)) (node (lf 134702591025317) (lf 6715425574329711493144) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158293) (lf 1157559253780561928) (lf 64327135158293) (lf 64327135158293)) (node (lf 138004481663163) (lf 909801896485994504) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 84628054252200188107210760) (lf 963865988708352046) (lf 108862791794726) (lf 84628054252200188107210760)) (node (lf 4094124077) (lf 9371720694350722990108) (lf 4094124077) (lf 4094124077)) (node (lf 67626072629275) (lf 17247862804) (lf 67626072629275) (lf 67626072629275)) (node (lf 3211529) (lf 9076870017950147264524) (lf 3211529) (lf 3211529))) (node (node (lf 855771900802187406) (lf 1080981569252753494) (lf 1071965570347876402) (lf 855771900802187406)) (node (lf 14228750536) (lf 7822257243650597011486) (lf 14228750536) (lf 14228750536)) (node (lf 1990891) (lf 13557309514) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 945846087204503572) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 884758) (lf 40134926016521)) (node (lf 131403519221927) (lf 9371648634557661675544) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532717255) (lf 9298140900131284402234) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135043461982617780) (lf 891787497707831304) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1187857) (lf 810737553727979550) (lf 747687705345048612) (lf 1187857)) (node (lf 65424633258007) (lf 7600896311467144855576) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 1157540562351046668) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067245789) (lf 9003083039456151584776) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 87421711769747) (lf 1135006073083625524) (lf 945847188461338662) (lf 87421711769747)) (node (lf 12684992669) (lf 7822257242551085383708) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 141300532297750) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 738668407570071566) (lf 3162391) (lf 3162391))) (node (node (lf 1351717) (lf 6346364587667236257808) (lf 1126035154961088562) (lf 1351717)) (node (lf 113263121064070) (lf 9371927861033094037534) (lf 113263121064070) (lf 113263121064070)) (node (lf 16846282987) (lf 17249026170) (lf 16846282987) (lf 16846282987)) (node (lf 3424585) (lf 13288128532) (lf 3424585) (lf 3424585)))) (node (node (node (lf 900812294652559497) (lf 819744752043212816) (lf 1098987168514752534) (lf 900812294652559497)) (node (lf 7583703087) (lf 9371657641756916432920) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 9372026969911710318676) (lf 7583965257) (lf 7583965257)) (node (lf 1144050661371822262) (lf 1107960283042856968) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 114910844559497) (lf 819747502097350696) (lf 945846087204618276) (lf 114910844559497)) (node (lf 3825639465) (lf 9298086838244058185752) (lf 3825639465) (lf 3825639465)) (node (lf 135254360342726) (lf 88520215904270) (lf 135254360342726) (lf 135254360342726)) (node (lf 140204310388927) (lf 1107962482066096140) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8043618172539877081226) (lf 954865386523361338) (lf 16778215474) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 9371909845535072895004) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 88521021685786) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 909805195020877838) (lf 3391773) (lf 3391773))) (node (node (lf 161631833489447) (lf 7895909104260166680592) (lf 1098989367538319434) (lf 161631833489447)) (node (lf 14564270217) (lf 9371765739143089799212) (lf 14564270217) (lf 14564270217)) (node (lf 1648379043718479918) (lf 108862456561734) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3277139) (lf 108858899480596) (lf 3277139) (lf 3277139)))) (node (node (node (lf 112710479093899) (lf 783715955561054232) (lf 1126035154961088534) (lf 112710479093899)) (node (lf 16174686353) (lf 7527046284777389129752) (lf 16174686353) (lf 16174686353)) (node (lf 1522266157846528083) (lf 1157503178686709768) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9445854497302812229816) (lf 7305658325498614562824) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10182981046451145187332) (lf 918828892922937388) (lf 9224281854147646013476) (lf 10182981046451145187332)) (node (lf 1531963) (lf 7526983236581629083676) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 84671052595220) (lf 16711885013) (lf 16711885013)) (node (lf 3219847) (lf 108861046964236) (lf 3219847) (lf 3219847))) (node (node (lf 990895282853224602) (lf 1080976071694614604) (lf 134154512400466) (lf 990895282853224602)) (node (lf 1564857) (lf 6862972508620426952734) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 141298384650278) (lf 778321) (lf 778321)) (node (lf 3391789) (lf 180244) (lf 3391789) (lf 3391789))) (node (node (lf 10920724719606218129416) (lf 7600833256674315042832) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1053955576194228362) (lf 9372080992216517935150) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1974385) (lf 1071972170840522834) (lf 1974385) (lf 1974385)) (node (lf 3514795) (lf 1126034055449444372) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 1335431) (lf 3375473) (lf 909811792090447894) (lf 1335431)) (node (lf 11879653543) (lf 7379481334988652527632) (lf 11879653543) (lf 11879653543)) (node (lf 59928551710733) (lf 8043744285419708792884) (lf 59928551710733) (lf 59928551710733)) (node (lf 16174948529) (lf 141303619682412) (lf 16174948529) (lf 16174948529))) (node (node (lf 918820095555379338) (lf 927831143637172248) (lf 9002749782979330211866) (lf 918820095555379338)) (node (lf 168229171806259) (lf 6715398552731947221016) (lf 168229171806259) (lf 168229171806259)) (node (lf 118211795902611) (lf 10805641224) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827243499579) (lf 9224119709167897591816) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 47832447000599) (lf 1080958479508570156) (lf 9224317882944665042980) (lf 47832447000599)) (node (lf 11585104751533025091610) (lf 8855148809891132719132) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9150562459341049888920) (lf 91270269943828) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3293443) (lf 135249326424076) (lf 3293443) (lf 3293443))) (node (node (lf 34636696870935) (lf 981897979403911246) (lf 16509747308) (lf 34636696870935)) (node (lf 1548465) (lf 6715425577628246376478) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 1157555957258895398) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506479) (lf 134148203397140) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 891803990382395414) (lf 13356032135)) (node (lf 103365905588388) (lf 5829873772398985314328) (lf 103365905588388) (lf 103365905588388)) (node (lf 61029271330887) (lf 9372080996614564446262) (lf 61029271330887) (lf 61029271330887)) (node (lf 7852433461) (lf 630578721870413832) (lf 7852433461) (lf 7852433461))) (node (node (lf 113811198713999) (lf 927831143905607708) (lf 137449289236506) (lf 113811198713999)) (node (lf 134152768102564) (lf 6863008534118911098904) (lf 134152768102564) (lf 134152768102564)) (node (lf 134704738771155) (lf 76974471151628) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298289549712696230074) (lf 1125974681821003784) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 972878685320454280) (lf 1144009973803499566) (lf 134151559610406) (lf 972878685320454280)) (node (lf 8389107765) (lf 8043564128240474112028) (lf 8389107765) (lf 8389107765)) (node (lf 121510733373595) (lf 141303753916436) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 1071934784021889038) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 1117012565295038554) (lf 1071967769371164722) (lf 1318945)) (node (lf 1630279) (lf 9297996769550045495326) (lf 1630279) (lf 1630279)) (node (lf 892965) (lf 1319020) (lf 892965) (lf 892965)) (node (lf 3440961) (lf 1125990074983677972) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92918464454791) (lf 3441023) (lf 108856349179926) (lf 92918464454791)) (node (lf 131404458745999) (lf 6715326495137909162008) (lf 131404458745999) (lf 131404458745999)) (node (lf 936862535504150670) (lf 9372081006510169096264) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 69826975031351) (lf 1107960283042840584) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 82208726765350394861289480) (lf 927831144039825438) (lf 11006263332) (lf 82208726765350394861289480)) (node (lf 135802505322663) (lf 7896107267041817853976) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 1157562552583929868) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153060609204125884) (lf 78074720927756) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 120407060603027) (lf 927841589735833654) (lf 9076870032243798425638) (lf 120407060603027)) (node (lf 4228341815) (lf 9297996768450533867548) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 134151224066070) (lf 6241820749) (lf 6241820749)) (node (lf 3326231) (lf 7453232281387094294542) (lf 3326231) (lf 3326231))) (node (node (lf 2751766533) (lf 7895891089861657165840) (lf 1098987168515063878) (lf 2751766533)) (node (lf 12101460473106039095304) (lf 9371765736944066543656) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7584194637) (lf 130852689133618) (lf 7584194637) (lf 7584194637)) (node (lf 3260747) (lf 16375513108) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13624270987) (lf 954852740864573456) (lf 1107996566926999574) (lf 13624270987)) (node (lf 7583703081) (lf 7379454317788934766616) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 9372081016405773746266) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393817) (lf 738665109035188232) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14161240211) (lf 954855490918711336) (lf 7748524313849688014884) (lf 14161240211)) (node (lf 8120639513) (lf 9371909843336049639448) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 945844441963970574) (lf 5973401625) (lf 5973401625)) (node (lf 2105473) (lf 90169349013516) (lf 2105473) (lf 2105473))) (node (node (lf 33537051025421) (lf 1135009371618508858) (lf 134153707094086) (lf 33537051025421)) (node (lf 17114325175) (lf 9372026939125384740892) (lf 17114325175) (lf 17114325175)) (node (lf 6376087639) (lf 11007172644) (lf 6376087639) (lf 6376087639)) (node (lf 3440927) (lf 9076689875064563744782) (lf 3440927) (lf 3440927))) (node (node (lf 100617059360903) (lf 6715326490739862650896) (lf 9076870056433054236754) (lf 100617059360903)) (node (lf 50033081294923) (lf 9371927868729675431980) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203907735759) (lf 1157559257941311558) (lf 140203907735759) (lf 140203907735759)) (node (lf 3359063) (lf 945866977925742612) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 89070240874630) (lf 3482023) (lf 11006148630) (lf 89070240874630)) (node (lf 12416524453) (lf 7527091316375616405520) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 9372080995515052818484) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443662547) (lf 1108016361022341230) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 1080953530968047640) (lf 7305658335394219212826) (lf 1171471)) (node (lf 64325524299827) (lf 7600842268271616311320) (lf 64325524299827) (lf 64325524299827)) (node (lf 133605361344659) (lf 1157533965012746248) (lf 133605361344659) (lf 133605361344659)) (node (lf 140204713140459) (lf 115457848393736) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1252047979033067543) (lf 810743601377476654) (lf 9003083054849314373668) (lf 1252047979033067543)) (node (lf 137451705696443) (lf 6862945485923151052828) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626206978075) (lf 2105364) (lf 67626206978075) (lf 67626206978075)) (node (lf 3416479) (lf 891789699281633292) (lf 3416479) (lf 3416479))) (node (node (lf 52231030431771) (lf 1144027565989544014) (lf 137454926381166) (lf 52231030431771)) (node (lf 1515681) (lf 6863008537417445982238) (lf 1515681) (lf 1515681)) (node (lf 1810593) (lf 1157562554328760358) (lf 1810593) (lf 1810593)) (node (lf 3277107) (lf 747682203089190932) (lf 3277107) (lf 3277107)))) (node (node (node (lf 22541129293829) (lf 3244411) (lf 1098969576328445974) (lf 22541129293829)) (node (lf 846773498580074636) (lf 6862891440528599253016) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100949364644900102929432590) (lf 8855364999165921312826) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028021) (lf 6124958618387998687240) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 113811198828687) (lf 1080953531236483100) (lf 1107970178647736346) (lf 113811198828687)) (node (lf 31339772796967) (lf 7822239225953552613400) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443449557) (lf 1157516373094875148) (lf 16443449557) (lf 16443449557)) (node (lf 68727732019293) (lf 9224263824355973709832) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 50029859676187) (lf 918833290969448500) (lf 1071947978161668134) (lf 50029859676187)) (node (lf 12685107381) (lf 6863008536317934354460) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855771) (lf 91270269943830) (lf 138003407855771) (lf 138003407855771)) (node (lf 3457297) (lf 78068681195534) (lf 3457297) (lf 3457297))) (node (node (lf 270353) (lf 1135039058432458864) (lf 1098993765584617522) (lf 270353)) (node (lf 179226167279687) (lf 7896134291938117009438) (lf 179226167279687) (lf 179226167279687)) (node (lf 16174882985) (lf 16375513121) (lf 16174882985) (lf 16174882985)) (node (lf 3547567) (lf 945847186716147732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187435657) (lf 734170311808974864) (lf 130849266090006) (lf 110511187435657)) (node (lf 1071961176731410574) (lf 7600770210677578252312) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1712209) (lf 9372026965513663807564) (lf 1712209) (lf 1712209)) (node (lf 140204444672215) (lf 9126985736) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 82209907429036952849055752) (lf 1080953531370700830) (lf 11006738468) (lf 82209907429036952849055752)) (node (lf 135252279746726) (lf 9298059816646293913624) (lf 135252279746726) (lf 135252279746726)) (node (lf 135804250415315) (lf 141296773808142) (lf 135804250415315) (lf 135804250415315)) (node (lf 115457138711704186634747966) (lf 738667307118788620) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 120407194820755) (lf 1080963977066709046) (lf 13288128562) (lf 120407194820755)) (node (lf 4228309039) (lf 7822338307344378200092) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 137449758998550) (lf 6241755165) (lf 6241755165)) (node (lf 3490073) (lf 111060204470286) (lf 3490073) (lf 3490073))) (node (node (lf 94569275629730) (lf 6346382602065745772560) (lf 9076870049835984470086) (lf 94569275629730)) (node (lf 1646791) (lf 9150485872852442087464) (lf 1646791) (lf 1646791)) (node (lf 62129722466349) (lf 135250735710258) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457357) (lf 111055640870932) (lf 3457357) (lf 3457357)))) (node (node (node (lf 42333143965709) (lf 1116982327450206224) (lf 130849266565142) (lf 42333143965709)) (node (lf 11879702673) (lf 7895963151853741735960) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 88520216551438) (lf 14027432081) (lf 14027432081)) (node (lf 13872528070710125068344) (lf 738665112927502344) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 46731190542357) (lf 1116985077504344104) (lf 9076689887159191650340) (lf 46731190542357)) (node (lf 16711622839) (lf 6198817663272125448220) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 1157555955648282638) (lf 5973286937) (lf 5973286937)) (node (lf 1056881) (lf 7748371178268217606156) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736280084) (lf 981894680869027912) (lf 13556875338) (lf 85837127663781805736280084)) (node (lf 9371806279240076607646) (lf 7895963155152276619294) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376054863) (lf 945846092506480676) (lf 6376054863) (lf 6376054863)) (node (lf 3227943) (lf 1071934784022609934) (lf 3227943) (lf 3227943))) (node (node (lf 819750800901554310) (lf 7895918111459421437968) (lf 1126030756914511980) (lf 819750800901554310)) (node (lf 181425459019851) (lf 9371765740242601426990) (lf 181425459019851) (lf 181425459019851)) (node (lf 131407411798191) (lf 1157562556476244038) (lf 131407411798191) (lf 131407411798191)) (node (lf 3391835) (lf 115455969345556) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1409392645) (lf 3252619) (lf 945846087204503574) (lf 1409392645)) (node (lf 6789194545579406164104) (lf 7600977371862391160848) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432077) (lf 9150512902146787754038) (lf 14027432077) (lf 14027432077)) (node (lf 1126035163149394130) (lf 1157562559563251828) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 43433863667727) (lf 734173611149213724) (lf 10335174682) (lf 43433863667727)) (node (lf 64324987297813) (lf 9150368770466037219352) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089990970819895442) (lf 88519813726216) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204578791643) (lf 135249057988616) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 31337759285257) (lf 918829992434565166) (lf 9224471005331995918372) (lf 31337759285257)) (node (lf 137451705688218) (lf 7600833263271384809500) (lf 137451705688218) (lf 137451705688218)) (node (lf 67626072694859) (lf 111061479538708) (lf 67626072694859) (lf 67626072694859)) (node (lf 3547567) (lf 1098955282677858316) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550798350) (lf 1135023665269669972) (lf 909835981346619442) (lf 86441664369572614550798350)) (node (lf 2105505) (lf 7379535385880762466334) (lf 2105505) (lf 2105505)) (node (lf 2105553) (lf 13288874054) (lf 2105553) (lf 2105553)) (node (lf 3424565) (lf 90163309215764) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40134925950981) (lf 3391869) (lf 13288128534) (lf 40134925950981)) (node (lf 11142328850567662002190) (lf 7895909108658213191704) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 131405666967751) (lf 8043744288718243676218) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135043461982863540) (lf 747672307484491784) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7600842271574581174410) (lf 756694358199435294) (lf 747687701452734500) (lf 7600842271574581174410)) (node (lf 34638307680295) (lf 9297978751853001097240) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106587207) (lf 891801246301208588) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658288700) (lf 945830695786921992) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1270064574955225115) (lf 981883685752750132) (lf 9076689888258703278118) (lf 1270064574955225115)) (node (lf 12685058221) (lf 7379535384781250838556) (lf 12685058221) (lf 12685058221)) (node (lf 1126020867820241050) (lf 2105366) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3195157) (lf 1071934784021905422) (lf 3195157) (lf 3195157))) (node (node (lf 1319057) (lf 1144052854756982908) (lf 137447141638194) (lf 1319057)) (node (lf 118210990497927) (lf 8855419026968287068190) (lf 118210990497927) (lf 118210990497927)) (node (lf 16107765928) (lf 16509747233) (lf 16107765928) (lf 16107765928)) (node (lf 3260743) (lf 1107976775717404692) (lf 3260743) (lf 3260743)))) (node (node (node (lf 900803498022609030) (lf 774708755769425936) (lf 909835981346619414) (lf 900803498022609030)) (node (lf 3288719405) (lf 8855148807692109463576) (lf 3288719405) (lf 3288719405)) (node (lf 5436465169) (lf 9372026966613175435342) (lf 5436465169) (lf 5436465169)) (node (lf 135805995245751) (lf 74774038626312) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 114908697059465) (lf 774711505823563816) (lf 137449960325156) (lf 114908697059465)) (node (lf 3825655861) (lf 7896134288639582126104) (lf 3825655861) (lf 3825655861)) (node (lf 118761685926086) (lf 9529729038) (lf 118761685926086) (lf 118761685926086)) (node (lf 140204578889967) (lf 891789696731086860) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 8043618172539944263826) (lf 900822190994817082) (lf 15972810802) (lf 8043618172539944263826)) (node (lf 8523341871) (lf 9298113862040845713436) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 891801247240732698) (lf 16980353243) (lf 16980353243)) (node (lf 3293467) (lf 135249460641806) (lf 3293467) (lf 3293467))) (node (node (lf 30239724216359) (lf 6862891436130552741904) (lf 945866979670638666) (lf 30239724216359)) (node (lf 13490512009) (lf 9372080988917983051816) (lf 13490512009) (lf 13490512009)) (node (lf 69826572574767) (lf 1157536168196784198) (lf 69826572574767) (lf 69826572574767)) (node (lf 3162451) (lf 134148203626516) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9887797121270329483268) (lf 734173610880778264) (lf 1108016358136594454) (lf 9887797121270329483268)) (node (lf 16174686381) (lf 9297915701458217795608) (lf 16174686381) (lf 16174686381)) (node (lf 8855378520966094717072) (lf 630578723279699976) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16712114393) (lf 9224110701968642834440) (lf 16712114393) (lf 16712114393))) (node (node (lf 29139004465157) (lf 819749701120606252) (lf 8781559996377811468324) (lf 29139004465157)) (node (lf 12416524441) (lf 6715326497336932417564) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 1157562552718147598) (lf 16711885015) (lf 16711885015)) (node (lf 2105585) (lf 9224110704167666089996) (lf 2105585) (lf 2105585))) (node (node (lf 121506572230797) (lf 927853684363739212) (lf 137452510462026) (lf 121506572230797)) (node (lf 466993) (lf 7895981169550786134046) (lf 466993) (lf 466993)) (node (lf 6375989279) (lf 11140382753) (lf 6375989279) (lf 6375989279)) (node (lf 3424553) (lf 9076870019049658892302) (lf 3424553) (lf 3424553))) (node (node (lf 26940786663433) (lf 6420241635954756255760) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314800843) (lf 9297996778346138517550) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080995317913600174) (lf 1098989370558283850) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3440993) (lf 137447141638164) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 11208302727) (lf 3408249) (lf 1107975676205760534) (lf 11208302727)) (node (lf 90673421238059478307602444) (lf 7896134284241535614992) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523106831) (lf 9371909859828724056118) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727597867061) (lf 6051162634893771505672) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 87420906365063) (lf 819744752848519196) (lf 10335649818) (lf 87420906365063)) (node (lf 134702859460773) (lf 6862999526919656341528) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544200349672429731860) (lf 1107974028146950152) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9372081034555501134042) (lf 945830694041829384) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 84628054252200188107194376) (lf 981880387217866798) (lf 111061815083046) (lf 84628054252200188107194376)) (node (lf 4094124061) (lf 6715398554930970476572) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357895706) (lf 141303216979988) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293449) (lf 9529622542) (lf 3293449) (lf 3293449))) (node (node (lf 87971601793166) (lf 1117010366271782998) (lf 1098987168514752562) (lf 87971601793166)) (node (lf 14228750536) (lf 7896044219945569435678) (lf 14228750536) (lf 14228750536)) (node (lf 1925283) (lf 17248632906) (lf 1925283) (lf 1925283)) (node (lf 3391803) (lf 90167201529876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 15972810774) (lf 40134926082057)) (node (lf 131403519221903) (lf 6198817661073102192664) (lf 131403519221903) (lf 131403519221903)) (node (lf 113813078204559) (lf 9371927876426256826426) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 909801896485748744) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 819744752982736926) (lf 8781397866791225835556) (lf 9346855575561)) (node (lf 65425170161687) (lf 7896044216647034552344) (lf 65425170161687) (lf 65425170161687)) (node (lf 47834326425623) (lf 88520082161676) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067245757) (lf 9076897037348888281096) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 87421711769739) (lf 1144013272338382900) (lf 9076743931454231822374) (lf 87421711769739)) (node (lf 16980091053) (lf 7896044218846057807900) (lf 16980091053) (lf 16980091053)) (node (lf 6241869909) (lf 111061479538710) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 8781388847497343172622) (lf 3211543) (lf 3211543))) (node (node (lf 29140078370853) (lf 6420151563962208682000) (lf 909835983628353606) (lf 29140078370853)) (node (lf 117661167575174) (lf 9372026940224896368670) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040943819) (lf 108862456250418) (lf 16040943819) (lf 16040943819)) (node (lf 3457353) (lf 13556596756) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9597722763) (lf 837759150552727568) (lf 1107994367903711254) (lf 9597722763)) (node (lf 3288703017) (lf 6420223625954293252120) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 9372081013107238862932) (lf 5436416017) (lf 5436416017)) (node (lf 1117028513516011702) (lf 6125012661583527231496) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 7674566190327676371080) (lf 837761900606865448) (lf 90167201644580) (lf 7674566190327676371080)) (node (lf 3825639449) (lf 9371873814539030609944) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 891801246435426318) (lf 1777753) (lf 1777753)) (node (lf 1153061709118619886) (lf 9395421196) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1286173) (lf 963872585778118714) (lf 111063962566726) (lf 1286173)) (node (lf 12819325087) (lf 8855419025868775440412) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 1071945232335880218) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 78072573739022) (lf 3440925) (lf 3440925))) (node (node (lf 161631833538599) (lf 8043483056850111528976) (lf 1126010965705195594) (lf 161631833538599)) (node (lf 1646729) (lf 8043618180232095678508) (lf 1646729) (lf 1646729)) (node (lf 13503584177088541343790) (lf 141300532609094) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3293523) (lf 1071965570347876372) (lf 3293523) (lf 3293523)))) (node (node (node (lf 112710479126669) (lf 810737553325326360) (lf 90170288537626) (lf 112710479126669)) (node (lf 32439284441139) (lf 7600833261072361553944) (lf 32439284441139) (lf 32439284441139)) (node (lf 185823237144659) (lf 88519813005320) (lf 185823237144659) (lf 185823237144659)) (node (lf 2056315) (lf 747672312182259720) (lf 2056315) (lf 2056315))) (node (node (lf 10182981059645284720644) (lf 927836092177694764) (lf 945846088949710884) (lf 10182981059645284720644)) (node (lf 67624059232283) (lf 7600770212876601507868) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368537) (lf 141297579147284) (lf 14564368537) (lf 14564368537)) (node (lf 3227907) (lf 111060070252556) (lf 3227907) (lf 3227907))) (node (node (lf 8117414157133615939724) (lf 1117004868713644108) (lf 135254024044626) (lf 8117414157133615939724)) (node (lf 1564849) (lf 7379481342685233922078) (lf 1564849) (lf 1564849)) (node (lf 761945) (lf 891803996489564198) (lf 761945) (lf 761945)) (node (lf 3440941) (lf 3355623444) (lf 3440941) (lf 3440941))) (node (node (lf 97318121824421) (lf 7895981161854204739600) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053962173263995018) (lf 7896026217641687826484) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 111225898279995991998988336) (lf 1157559258746617938) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3539297) (lf 747682203089190934) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p38032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bf697e8ad0a6370f342235319876a003a98bc4650b5e0f3c98ac44708964c4e2df85f4a6230f3c223530f835e4af454492b92576160616b8580a61b06c404781a4a6170ae47db5309a5023b3a983c06101094c16308865a95d71ba43768aeaa563002404292b0a6071c5c3ff530180c23b4a97fc20504914bf637492f8a5f7078416452f995522a8414c8abaa5ef16c41d052f5810a4ab40dc8ecea5d706c4047802b25d648ae1be81a48e7f48ac39f52f38cda4bc63888820a5df05b4976c5870eba20e43fa52eb8362048224fc53f093d4a86950816a893f159c24f52e98736022214cc34705314b9e0f18248857f1bb414d87950e1e1e9440f8379057e19aa972c55f25c7158c1d252e18b5e17d296fc1b30ac6020c0bf449f89c211ec2c3849f25bb1fd496dc8390fc51fee38a87fb0b0d4b661ae92d914911c1628e8704a5b30d141b1836b148e297496bc6e90531441687784bf22091dfe1da8028843f1bcc37a86f714b6296452b85490656187427485cd0946087c3f288230efd4b5665692d381060e923e8c4df09ea140427d8a5314b2294417086210a9213123c0c54d0ba2087c20587810ffa1f42968c37924de4b3e3d192cd908a210a965c3f10a694b26416873ea58f1b9c37886f30dea297452d8a5906ae4b1619382e12587187c95b52c18362067a95fca8b012a2b0a95ac6430c8e2b92883d1070a3243f214cc31b05ae09fc1bc92b505312a6e54d809515bd4af6543809515594a060dc8205079e4a0295dca85012a2a8a95cca2d012a28d295bc29b06f24ad63ca88390f49131637684a30fc61c3c3fa881f0b0e13143354753902e1d4a959c2051da14ac6767800d03a54abe2d88a58a55b074c7674cad84e60cdc0e58cad19560e622c0c3250b0135d61bd82269ae735cc6ba8398a55306d4941859307314a9e30885a2a52f072c19b82a28b0309fc1a38581053107360e68013002a3e52933c37b06fe089a0e6d267030a04ac016802f011e004c01581b9252e4a9c1be819d1f5208040e682f3147d4a9e0c2812b011e4aac9568fa9254e4aa2956d2ab025606749548fa8a55706d409052a9840a28fa0cec1b103394a9e1c0808f033d2a2655e809515114a5e9338185025600c4016802f011e004c015929706fa0e3c0ce8fa9040228fc952cb6d2547140c091529f96d60bdc5245297830a04ac016802f011e00ac94f81cb252e04840cf8a3ea53f06e40e89267253d4a863b183790e2a1eaa94fc205253b004c7d4529b8ac21b1a5e8ca77250a2f4294cd1550b4a456294bc1b1036a28fa94acd931b220e62949c5a522454a466bc8d7b07312dfe5bf928514854a3e88b85a522194a367e185a51f8d4a2e2419207a40e1cfa944c40307d94a1e0098f9aa1eb169487a4d0f9a1a343c1cc5285836a140c0935283836a049a392c725105a1f0a940c029001d1db6903876ca4ff0fb493ec7c50fb548f625f923d075d1dbe04e876f24f7205c39346fd875a1ecc37e87c307d549e62698498a4ef21143ce474385821d0a93ac5bd0b4549ce338865ea4e31b5c33146d58dd215d436a526f8dd21b52936c8390eb949ae377860124d30de4406880f0f51499e0c2802d005e498c932c2b90e85498e0098fba8e0b04ec3aa87050f8e0fba417c817105d49861e783ba8e87042c3a187050ee2077292fc00307811f9e42287e6a4bb201c3e9c8450fa51e5e0318413010d16063ca87970e1e1c443d2875f06f216040b9525b83b2042c3b8925990061d0a92bc3970706053c0d052298c2648a2925d24b07591ee63f887b8a4ab005c384d1ff0002485c3a9470780021c24383470d8e1a1dd2929c7750762494638687baa49f20b4392524d8dee1bd42d985b5078607c41d681db24971ee43f88772a493126c1d252478f661bf43e183eea48b48241d852438b7a1bdc37885f2a48312f491fc3b1247b120c904c7b3240f20b43ec47c5902e1f123c7c6f30de248243c792070d4948be15d8286a45b0f3c1df478f8f1e4824916860d245d48ee20983a4a47335a42d38da8a46f0e541c580630826089c045522f9b9616946e2473590561cd28ffc161027137fe142923309011f7e3f887de9bcf0fc41d24c1d90061f723c7d22f246e1834308878f1bfd306e1e785b28f1f48e43c78e0703aa0e0c1c882cb1c261bdc37a86f30b2616cc1e784d51bce12f460d85c518391e3e91c81d507060e4416585090dee1bd43c787050ee247fa611c1f103b91e3e37a86f30f1e1f741418c23090148e615d8e130b4a382291bd209245b1bcc378922ca46b120c14392338fbe1fc43c85231846a077a917d2090de61bc430a922da40e1a82915c82d0f1548a637a86f107220e0c164865ca44f058400b8100984718843128c22a44703d469142818572488c14052258506488e3c586fd0eda0772910c2b91a99487e1498284a43b200c3c7521b87da486600087c5242f205c37f52158092038a909c0d1003a017c05a4c598c8a31623e4c7f10f91482637986f10b3a170490386a31b52163429a859d241248462d28db4a41f1084906c3ef24170ec48fd87c2a4131bd437984ad0c69481e1c583830619481602f801d001d480e02f800ea4031bd41ca83910b6616d41ef8216a3ff07748fec1f10b6947ee41687b29bff37fc2d28dfaa3f320b43b651f788420ec28fac1bb0491) (ReplayFast.packedGroup 6 0xfc42c080e70892298c29985eb0be20b3433f8a7314f218fc37786d082db21e467d8f8d19fe33f40e881cf250209ac19b8a71073215141b5835d06c605b453c8a6514c61d6c34381090e3229bc42184f50766136c31f86d0951309ac1154159827e0734018802d018206bc05e808f0026004400a8a89257e05645258a31012206440c9809315162b0c92d8ca9194e3294656837b25d532b613692cf195a0e6453d83310492078497c525b80260054983925b255a4bf292dca310026004400a81ff25fe4bec5508abb0b022aa2656d2cf195a29ea51ac35d25cd056695f8a89027e00b405e808f002600440158a3502b20dfc1c08383264e4ab492d928102ae0d749878003000a055292dca35017a4afc0ac92ad1512004c00880151d9e00ac0168031027e0a041b18231005e496c76a52b18f660eba956c37b260e072c1504159805600b4018813f151205641408231146a00540088013017a4afc0ff93071d9e00bc76a92fb24b7496c9594cc389f612ca140d2ad263507fe1398cc282b328d414492bf027e00bc05e808f0026004400a815907260e5413993071d9e07fc9408ed102ae0bf41408ed482b3330c9838ca9194a0e64197928102af05640048156a503119498e4cc383960cdc6824cbf997e16946614d2184da4c9c940800f03c6085a54dc611059928d695f8a89027e00b406081af011e004c0088015153600249888d2107020e0c1ae836302b24cac0498a3508ca379c1d2932925e9379e1c18381265d348698880150022004c05e8a89257e2a6c9588273001204fc01680c1035e023c97d8d21195232941cc833102b24cac9948093146a11946f34d21805a03040d780bd011e004c0088015010e11ac97f81592656024c9808a349a37346c2d28d20946b28d45518abd0b022ab2995ca27148e29242c08a44a5ff09cc009801506624bfc6825311805600540088013017a2a2495f8a9b256200340048005027e00c4016808f255a4c6c232931107020e0c996930f26554cb604780bd027e4afc5448a9b001200ac00a801100264ac40168031255a4c6c98883830702021c9968159265f1554915c3f124554cb605e8a9b0012023c09f92bf151200ac00a801100264ac40168031255a4c6c988835b24ce2a1c00982051f520ae47dd531188ca09cc0098011262232a4652839906624cae0ac931da652379e6f3922aa6231194139808725720564980c3f126214ae600983311a1d4ab604a809316fd2a6e54492bf027e073401680c10026004401592ad15360d74980815295370dfc99383830702023c54d800300c201a465392b9261e4cac0ab530f86b63b5454382b903de3b4254dc37f264e0e0c1c0808f02aa054c1b08a9b08ca4c6422385271bcf379c97ac4fb0b352a6e95c86e915354ab654492bf027e00b406080bd011e004c008801500564ab4980826d02a64bd419892811a094ab6047931d001601840348ca9255a329413983990662055c987932ba4564ca62a9855507494c3e767930f040a0b2298ec0bd02a64bd41988273263a34166828d0107314c962359319263f0fc4223531d811e4a0297ec36b06ba0d8c97e531b949e0244547530d8f4a0de2975c36b06ba0d8c99292fca4b70ae492d809315594b862ce865aa577042455652b9868a06bc95c92bb064a05ac3ae870f0f4a0de4170931ea59f09b4194816b0eb61d7438c870f10861e94124824f03c2174c2f88aa915a21ba493782b506f14afe0e680131f2148ae232931b0b352a1e5238091150d2a2601592aa8927124c24a86150a711e761f8841a8e8707bc10b413f811e06c4915813e873f1b440cfd2cf06f104fe97581b1006200b4017808f00564c341b283690e860e7c533887914be0254535819f027a04fc98c800f03d200a21cfc743261a0db41b4836506be0e0c1bf834525d606c4018802d0182030c0d7808f0026005401593270f3a067c09e813f02862a245688abb15162aa497e8ac90dd21a1c2b5839f257e166c26f92e1159a190c16d86d110861c643d1881d06f219ac18e8619252e29ea970c4fd09ee2b1424f8ac6a57f15ac37484671596175c36992bd90861c644038600873f157c2b1839e9513119498c8447089616fc970479d805a4bac9868369002a004c0d780c106be2a241b292bd06da2a6c3748299257600c495f802b06fe1d0c1c181b1011e00440cf813d027e1e7427a8501256a19847e4479d95364af499380bd011e16c43ce931d262e11ac3219308a64f06e40dd8216a62f198432e8613001e0edc26b53099f4a3b740e580888f3b166c0bb93088e874c341b6836906ca0d7c1c1834525d606c40e68031005a00bc06081af002600443a18a67145229e45328a6314be1ba418f809502d629ac3ad875d08ca1c64387879d0f4a0de416d82b114ea0c1428086870d06166c538855714ed1d0e986836d06ca0d7c1c1837b068a4bac0d88183039a00c401680c1035e023c0098011262e4c943a1819ea64b28c45688abb15521ba418f816b0eb61d7438c870f0f3a1e941bc82db05622b34182867f0d0e1a0c5648acf0c5e155c3615323857a2ac23a1c743054a16c4990c60b0cb91d0e016802f017a004c00882a1039608149838ed10e863b7298fc5b1263b2b6c04a8a96a62f4c341b6836906ca0d7c9758031005a03040d7808f0026004400a930f262e)) (q (ReplayFast.packedGroup 6 0x2ae455a8b111bce1904140ca4d02964c220f2c091035e023c140887d15262a5c54881090dda2a1c24f8a95162207923d2c093032606440d780bd011e28c4136932714ca1b9c37986f50f4a2a9c52d8adb15ba2b5452bc4e914ad2a9e24986f50de219845538ab115ce4ad46934aa78dea1bc40848ab9154e2ad2542caaf02122b823d2c38319521e9467f4a6584da4c9c19c81b307320dac1ae83630b622bac5428a5b15be2af45568adb0c860b6c5328ad509d22f2c56c85590b3611ac56985471533161c97987f6950b0ce40d9826d07320dac1ae83630b622bac54684650e02299452e8ab115ca2b9c55f8ae115c613a495a8bca94bb0424557849f156528c60c98091035e02f404782810e822a4c5328a9109c228c437386f30dea2a6454b8a578c3a15242c392dd094528c62328701152a127c37685b1152d087e19c81af017a023c10f8a310b1213d428084fb14a6296452886ed093e29545888bc3149b06cc0bf816d00c63482518c493148e21dc5268a4f14b6294c2d88a590c8a28c45238a5314b21914376846504da0ce40d983990e020dac52a8661093e2a145284a4d8926291c52686e70de21bd437b8a5d14b2295c2ba83530c86175495e926e949b124c523826d067206cc1cc834506d60d7452e8a490aea16c452c864314ca29442748a4d17962adc52a4bcb8dd214fc3438b6d8b0e2db43684bc382963482526c5750dd211ac2388a4d14ae151c2ea8b7f8b0e49bc5b6d2cd0fe52a1619c81b30abe05f40c0806107364c2210fc1af017a023c140821f0b2613d428084fb14a6296452886ed093e2a1452a41e583ca052c1fc816c96230ce40d9814702f92a160d99280843f11943a08a530b6229643768a6514a2127c52a87010706087c96a8a4094cb0ce40d9855f02fa29940c041e5a632003c0f2802894cb018415081cb25d128c637886611a4d1e960ff806125d11c060d98ab6873f00ac00a8013018603040168031027e056409081af011e1c040c88193012628c41cf84df0b2613d428084fb150a2a34249826d03661e945588ae515c20b5c376862105320afc55f831914c91e9613681b302122ad455786ed05c21e94310849f0732131455985471bce2aaa546cad709264aea1cfc26d264e2a3458884650b62296c24981b3073e2ac457286ed05322afc199835d07321bc43308ae70c86349a1cfc109156a1e941cf86f115721984553c6411a4d0e7e0d9839906d60d7455c8aa70c820e7c5598ab78ab2166a3d2c2e10dda0c641a08379156e1e9430f870f0f2a0a6a588c26d0366124c55682d716da16c456d86ed05322af419983990de62c4456e4b6d86d60d7456f92d715792a3613693271546296c542caa50212124c54e4a5b88ca0ecc26b84db0896184c2f785a2946302440d981af011e0a045428a3109be16242c984f50a0213ec5498a9715221bb41708621093e131454a854724562a32518c465012206440d7808f0b622a5c37682e10e822a4c52d8a310de62a64588c3272585296e2ac855f152a127c54847d186f24bcc3d3439f85c21bb41cf474188ca0ecc514844708961bc437b93128e0300ac00a8013018603040168031027e056409081af148a1f44118826d25b24bec52392af02b206cc09f802d018206bc00980150dda0b8414c8b1114920274199872707321c04379874114b60434193861f09ca0afa588c2e10dda06cc14c8a4906660e6437886f30dee297452d8a5706a6190c19385d514f3067c36a47d1948a21dc0d981af011e0a045bf8a7909be162427a850109f61f445298a5914a2296c37682e10c42127c1a084c514aa05f42a3814702964c945264a79948a4b1c51448439086211441a4a318366166a516d2df14990e7e18d8687073d28a623281b325ca166a090c1b30241124e1b192fa82db124c29a4159827e0734018802d005e03040d780130022056416a8a29145a299c5b68b1105e60bec0c88bc302da2f3a516c2d505e20bdc17c8aa1149628c453c8acc945305641c6837d05aa04fc0e6802d005e03040d7808f002600440158a2d179628fc43c8a29012206440498a5f14d632b4950832514c20ba417a8a630492093c08485f114de07b427a83b309b6000c0029316995b1bb43778a750b5629ca5e5c38f2545290e1c6837d23e928b60ac838d06fa0b5409f81cd005a030404780130022005417882eb05ee0be47c88a2d14863b3c1008248948702f40479307071a0e141be82490402089a516c1af150e28b4048834f144e29140b68a58945b290c5168a85152e29e60c8816d864a1bb4950416b812a024c5214159827e0734018802d005e030c0d78013002200ac0ac816b14ce2db458892830326137c27f850517962f3c2a586ed25dd05ae0ac813f039a00b401780c1035e02f40478013002200540159285147e21e451480910322064c0498a5f14d605b40b58ca91d9e32940e881cf25020cdc135815714cb0d741cc416b802a0044009802b250a28fc5148a6b02da119443c8061010e05ac5308a6507020e0c1ae836302ae298c2aa81090b3613d45374a65a60e0cdc1358061010e4ae40ab81530aaa0fc4073824f054a14cc2f785818c1a168a0b5ca290026004400a832502d61d6c38c884314f20d741b18a650b02298a53cd30704d601840438a6b1452004c00880152572055c53281530aaa) (q (ReplayFast.packedGroup 6 0x295e37b86f114ad29761ca839107160e0c00f92a894b737449108d8a94b31bdc37a85ba94af172c2e88be894a3187c91147958cde1e5441c881e949b0f7c1d04a4b8572020a523c7170e65290637886f318a21bdc62785c51b5128fe40f866e94271bdc37a82050b6920ae16582bb010520363ae88390e91202e389880c8fbb0e441c5861905551f3e33787bf87921c06412880f0f7d18f63de88231015102e0de82aa81071bd437b85b30de21bdc6108083182611643798c270b96153437a8c250dce0e441c5863d00d6102c3e687cf0e1e1c4c404883d0c060dd413182670d762f745e386190c3e30040e582aa8c7b1bc40418c130c7a00ac2cb8397072a03943808a128107020c3ee8e0707361bc437a86f30b2618d4305860f1c1237ec1e78ddf09aa12f460f47dd8de21bd461286f3184e18741cd8c1881071bc437b8c210de6309c2e68bdd0fba18f401586f5184a1b9c2c9858d072e0e441c5839b1832187427485490cde207c38787e3094604a455c80ef01051c0637886f718421bcc61385cb198201bc3808b348c7b1f74523863c8fbb1bc437a8c250b260e5c1c882e7149620aa31ec6f10dea309460c84e90de6309c30e86f7184229042e58c130b9a2f743738395071619bc41087110e5a0f7c3ee8c9d142609a431e8a3f0e8608ba51fc06b0102284c0d78a3e94970b941738bc700a62ae2523c6f10dee30843798c270736304c2e58a4187be326251fc461019d28d613484610c0528c619386ba81072cd40418180945b207c514c839106d20ae0948ab88fbb165c1cb8395010203923d2c7170ea11dd613386028e87072c2da4741a4da207a38dc593072e0e4409247018b1a0e5c1c58180898b0e2c1c1878f0621127e032815c87f3120c15fc0010fba200c38142998dee1bd437892e10be5087e415871a83ff0f0c1d041cd8eea49441d741a3879e0ef20acc0e700ca003a0a5c51709010526378859a827f4c9c3a1412184e6072c10b40c381860c8418e8b1a81872c541958b4681831bc498a40318706068a017c031005a00bc06080c3035e023c0098015005604fc0ac81b302420b541c8814b029228fc533809314d632b40e68a6d043e137c2c484f50a0229bc53a8109093e298c53882e914c218842628547245629a20a4c14b05aa06bc04782f105d60be40ff8a430e02024c14c8aa915862a8456681090dda2b1c97c87a5028a052456284e90c420afc1938acf0aca0fe20a4c55f07f105160a48145001d0fe61c282808533290c17c82eb05e20e4416a829907f228a45168a8515622a9457284e90c420afc1918a81071a0e141be8740945b13d452d4a2985f20bac178838d070a0df416a8aa3155a2b6c56a84e90c420afc191874114fd0fe60d984b502122a145568a9d156a13a431084c50dda14f42a38a5d24562aaa14cca4305f20bac178838d070a13ec5148a2d14b62ac45528ae50dda0a641fc8abe945b290c17c82eb05e20e341c28aa3155a2b6c376829907f22af2514c4fb0abe0bac1c881b302122ab43bfc4650b351c0604782f905d60bc41c6838506fa0b540d78a45148e29643768299253e1c0452884e90c420afc1918a410e83092410092d304491c060478a43071a0e141fcc55f036605f40a48145146a003a0ffc2eb0296023c0b58a87263607fc048810915162a4c27a874083ff052c0b5931b05d62a1c17c82f107220e1416a81af1496291452c86ed05324a7c0ff8a5109d2188415f8323148228a427a8a53093e131452a8547029a28b20ffc16b2636073623283910e01052e0d982f705da07340a58bc502122f3427c8122839b0bdc0d992a4829706cc951412182b204fc018802d005e030406181af017a023c0098015005607340908a3f14ce02440c881930126297c53581ff02961b9c37986f517a229d41fc8a5714d90fe637b8a73073629a42e58d1c82970ce443c81b3195a28c4536821f0b1213d45378109093e298c538836316220e6413583f90296003c0f3877e87f306cc0b6817f07f20fc40444a3188ca1c060d9855f25e907fe53081ff0dce1bcc37a8bd1258a29d20ffca6114ce11940d98cad03fe29b410f84df09ea14045378a750212127c170862114c629c426283630a92151c53b8a6906820fc41cc8449047a0b220ffca6709f607fa10fc46503664b8c2cd41ff94ce11940d9855f0b3507960308088839b05640d9813f006200b406080c3035e023c0098015005604840e68a4b110a02440c8819301262a2c561826d03ca0ce40ff8399043e0dac1ae836309be16245688abb1552042456384f309ee2b14566864317962b2458887010296003c3d2c3b903c600a2380c58906720a060d9817c83ff1bdc56586f3159e0e0c0ff8a7b0b9a347210fc33904da06cc1cc836b06ba0d8c5688abb1552087c56686430f4a2b142748bcb15920a0438047a58366157c2cd839f88c60e8210fc21f07450a0623183a4843f0ce431882a483cb09b40d98aa125fa07941cc86e70de61bd456792c5159907961998341159e1bac24992f8839b00ac00a80110026030c060802d006204fc0ac8121036607340d780bd011e0e7c19c821f0322064c04987a509be16242c984f50a0213ec0f2826d151a0e641b5835d06c619845428a3115622b9c55f92b517962b8c5888de7050128c61b583630cc22bac19c810914ba) (ReplayFast.packedGroup 6 0x1c6c57481ad136216341cb838b02fa04ac03081450f2a003c6218835028e0d2c38c8c650eca15b40ca47958de61bc437b8c6b0dea31a40248c0d0c3e0c9c02589b10dce01840a2800f1886051c63285430d0a1ada090c6f30de21bdc63586f518d20124606861f00622efc025871b15d20b9c278806b13621b9c1c88383020a040c6308083059a18fc32b866b103e1c3c3ae879b16ce1e54030800f01ce18dc090479b835a15440768a8c8f2b16341cb838b02f91de64078778809301243bec3910716284c150474b8dea1bc499047418dea1bcc256872f8c1e18d214dc061001d0876411874a80630e441c18031059a012c37886f713620e5c1c181a524061bc437b8383072e0684095863f0dea31a438d8ae905ce13c40d6806b0de631ac373829b01ce2d9c0908551065a18640b887410cd500c637886f70e362ba437a80310cba182c30981218de61bc437b8c6b0dea31a42c9858d07220e2c15284b3024100c6041803100961bc437b89b1043a003a389cb670aa203b4546880d0235109e3d38378843b1bc437a86f718d2164c1cb8383043a191463084d901ce0682018c39700be00c210ec6f10dee1c6c5748593084e039c6a684d90439109e1cb838303410a6e2c68397071604f40be40a98e1e28fa024c04b0de21bdc38d8ae913620e441c58d37009202a40078427054a1bdc37a86f30de2164c1c8838305360b2431a8083020e31842438a6909b1109e37b86f50de61bc460684270de61bc437b8c6b0dea31a430f8a4a884f18dc14dc6f70de2164c1c883830c16183c16884d9155108760838c60824331745288c0c81531bcc37886f718d616341c5838300be01840318cd50f1e0c4c29c8cf718861a1463240499a6e1bc437b871b15d20e5c1c88383011e06940248bbe813f1bdc37a8c1a809734dc37886f700961c6c5748047013e2efc01183910706012608182c90105011e37a86f70b2e0e5c1ca80e30092011c2dd404b8dee1bd414d80a9009616ca063c6f70de2165c06085f8815302a4056c6f70dea16ca054c29b043a1bc437b8a230dea31a438d8ae905ce13c40d686f318d61b9c2c6839707220e2c213808f004602b462b84570e5e2fec0548bbf0aee031c1b9826117d20484606861f01da19bc5b3881d02fa1c640958a76818f1bc437a86f718d21c6c57482e709e206b403586e707220e0c065872d0e261c441a880c68e5f1bc437a86f718d21c6c57482e709e206b403586e707220e0c12d80cb0e5a1c4c388834f018f2084041866d0c7e0b42056c4270046023c14d86f10dee1c6c5748a23043a1bd463482e709e206b403586f318d61b9c05580ad177e2fec1aa825b0e26032c063857d08b60454520819907361d9462e87190c3a207433747138de21bd437b8c6905ce13c40d686f318d61b9c1c8872d0e5e1c4438988210f5219bc1bc861f065630340908be8884f1bc437b871b15d2288c14d83b70b2e0e541c1879b084e4b9c060442785361bc437b8a230dea31a438d8ae909e206b403586f318d61b9c62b871517f617e404a825b19de3384065842708421cbc672871308261fe4520854d0b0d1c561ca838325cd0ede00280030dee1bc44d886f5072e0e0c01281a5177e0edc2d98c612632041462b8093199d0a6e37b86f50b69087637886f71446001400186f518d21c6c57482e709e206b44d886e70536087422d845708be290462b8c4526321df45ea8039023e32043a7801f0e291df637b86f11362000c00293190de631ac37a8c690b2e012c3cd839b015a104c62e84450c3a17d45328d2285371bc437a86f718d21c6c57482e709e206b4373825b04ca09845fd8bd517d2078c14d811f19021d3c01087158e2a33e44138aab0c7e19b210ec6f10dee288c00186f518d21c6c57482e709e201ac3798c6b072a0e44559802b007600e46228bd5156e085c14d8be90112087430e839b18b9087637986f10dee31ac19581bd0dea31a438d8ae905ce13c403586e70cde207c387877d04390a6e0158391072a1bc437b803917aa2adc10b81bd0dea31a417384f10de631ac3738ab50242303430f879505352ade37b86f1072e0e0c01181e3199606945fd8091177d2ad637986f10dee31ac2c6839707220e2c196832706422d9c6068c4302fa04840a0802303c62efc665809117f52ace0d6811f019e2abe3a588230e592aae37b86f10b260e441c184db05a22aa6630810701050ee628e8c64876f1bdc3788597072e0e541dc8021076e315c0718c45144600ec0498c7c954f0edc2d9479b8de21bdc2cb8395072e038c511845708b6315c5208413088d1c5e38b879a95470c4c6214799908a1e62550c6190c3e0a946064a97a5da05c254ac82715271ff43a74a9180ce008c0074a8d865a05ca518c61f1461292e6e58d8907220e0c6a482c914952a1e2c380cb14fe1fe2542c74b10461fda53fc7130e5d29ee2c9839707220e0c941801d034929de3b2819694eb201c539c8450ec929c6326878b102b20b440a4a6f8dea1bcc378860b0cb6197431b84b5055a0a24536c47f24660a0a535cd451b8a0e441c182cd1c120af40414a698dea1bc432e403180c200c2533c771243a0a0a52fc21103a1295e37b86f30de2295c52f8c6a94cb167431a41d183720742531c6f50de61bc4636864518c529862c3866f25e21fda52fc5cf17d5)))) (q (q (ReplayFast.packedGroup 6 0x2b23d3c0ad079e1bcc37883970722164c0948aed0e821e9a3e6c6f50de2196a3d3c59309ae1bd437887950c16196a3cac6f30de20e441c187948caf136c32b479b88ba13b43e74795859a195c61347818dee1bd42cb8447076a16ca3b2c3d10741195e37986f114c6195c63147638c1629bc24d86348ebb06b417384f102362a543374719907e1c4e3fe87628e23182c2d1470f87a2016a32bc1071a9904860908b65169204cc586412182422ea40978c3e8c2f0e6c31a46039aaa36f41818d928153290452b80a8881349a430143b987a20162090c131025a2ef2054c6f1072a0e2c660822b0097012c4f180731405012e0378071163901261e783a280631bdc378858d072e0e2c018804903022d9a024c0310de21bdc2cb8397072a0e441c583830092012c07292a914462ba430b8a4100de31e408a8ca8809702a401885970b1a04840d586f30de21bdc6358551065a00ac1dc8c5d0812012c0b88031072a0e2c039822b17d1185e2c680a90062165c20d412188362902025c6f30de21bdc6358551065a00ac1dc8c5d08121c6c57486f518d213c41738121009618640768c0d07220e2c152404b8eba1c3c40f86f10dee1c6c57486f518d213c4173804a824306ac090440981521bdc37885930b1a0e5c1c88383025606845df812d025e310c63285390d3a1d921dcc0a90de61bc437b8c6b065a154437a8c690dce164c2c6839707220e0c30e84e9077204ac0d08bbf025e319429c85350cfe11e435b883b0e221f9425080ef0e250ee637886f50dee31a43798c6b065a15442c9839707221c4c1dbc4e903560b9c0778121823e20340b740a98152048437b86f107723194296806900920edc37b86f11362164c1cb83910706003c00e8021034a135c5df8c61020a1c4a1dbc52d0dee1bc44d88593072e0e441c19257024a2efc5748103020a020c63082cd09ae195c2d183d107ea0e82054c1210dee1bc41dc8c6500d2012401889b10b2e0e5c1ca839107160e0c07292a914462ba4054800524ae2efc08181050106318416686570b460fdc1fa822b18ae02cc5208a57028b024c67540a98dee1bd42d986f70de202a462e84090dee1bc4090812b076e1bd4634839507060e2c1c8804925522ba417384f10772319429685310de631ac196855103561b9c08a816f0eba1c3c40f866f0cda186431f861681531bc437a86f718d20e541c1838b07224aa457482e709e21bcc63586e70c3a02a40a243b78de21bdc1ca838307160e4402492a915d2165c1cb803101ca288c09083b918ca14b403489b10b26003c1db84d70f0231840828bbe88131bc437b8597072a0e5c01880e5144631e4037839b14810ee609080690de21bdc4d88593072e0e0c1dc85690ada159c62b8bbf18c20694055843f09ae039c00743b98de61bc437b8c6b0772310c342840887730ee438c478187060e5c0d286f70dea1bc42c98a7b004a008c57484d70cb62aaa38cc38b07060c3a204c12102560f9437986f10dee31ac19685510dea31a437383910716147c3f68719106a2a8435b43b98a12012437986f10dee164c1cb83910706170434f86110c2a0b3426c808318c2041c389412180921bdc37986f1072e0e441c181a1177e0484632812f0e362ba40818083077235942e08a9b0d3d0ee637986f10dee31ac1c583830cfe1a1455141218de21bdc2c9839707221c4c20486f10dee0e0c024839703422efc37985930b1a04140818c61010604843c08c5d090a14dc26c85c10cae1a82090c6f10dee10241dc812118ba1e060778cfe88131bc437b8383072e06845df838b025a310c3c08c5d0e362ba407784090cfe0c4a3c0c6f10dee0e0c1cb81a1177e04b462183b90b260e443b2c1210e27049457441218de21bdc1c18049072e06845df89b10b2604140818c610106121409084d88d770cb42a886b7145a19aa204c6f30de21bdc635832d0aa21bd463486e70c3a13a435b883b0e221f9425143b987160e0c2e083128243195c2d14049806232d402486f10dee00c41c58395024208bc5f4821b1ad1012637886f70242012438788370de631ac19685510dea31a43738a310d761f74606412182420f7c090821114b1048637b86f100921c3c0a28c5d0eba102409086f10dee0e5c1c8859302522ba40768c0d0b2e0e5401880e51446311452c83b9039601b45f444098de21bdc2cb8395072e00c40728a230de631ac2a881ab151a01bc520839b188a1bc437b8597072a0e5c01880e51446164c1c88129190200ec57441458de21bdc3f186f318d6154437a8c690c3a13a425186f70de2164c1cb839101de05121dcc6f10dee165c1ca8397006203945118593072231e401d814582522ba2090ca130de21bdc2cb8395072e00c40728a2300921c3c3e6875d0de631ac1968551035616341cd8a4100de116c0b88caf081204ac3c783e5198e14e41dc40498de61bc437b8c6b065a06ac01886f518d2165c1cb83950e92207c0248c0d0e362ba427882e7023a046c01580ef01ca3174511803900762f546228121037a072c5f4806d04c20e6c520845b0f010486373839107160aac30c866e80931d2437886f70dea31a4024871b15d1012e373866e80930b840d584f101da046a018c6f30de21bdc63586f518d201ac38d8ae9035a13c41738049181a048438981210de21bdc0188bbf0096) (ReplayFast.packedGroup 6 0x1f3a1cbc545072d28d63778a34958b1bcc94d4ac385e24a5a072c1b701c9037e0db80de81c706dc07140e1836e03820bdc1b302f505fe0d9817e834b06c40d241a183620682304c6f70c11048e0da8122824b06d409241eb837607aa363c6f30d8d07b60dd81ec83df06ec0f741e9837607a2372c6f10dc919f637a867c839f06e40e741d38372074a371c6f10dc51b8637886e08dbf1bc436f46c58de61b12361c6f30d851b0637986c08eff06dc3bf477790461dda3d6c3790b0e4c0c3d64abf8b4e475a3d1c7a306f11ebe1bc87af0f592af6221802507812aee201924895730fbc55bd27d09052ad625e8517247d094e11a911c849b09341bf8252908b183c2d14783908a1e0a518c6150b45020e04186f50de228c2381c70300012aae05f8098955347ec3c54aa38dea1bc42c9839107060b2426b86609543146c2404a9b898e0ec2542c51b090529ee5c980931421020e37a86f114f631640414a7b8c82191c60b46ff8dfe0002537c39b092920c64018830946328c462a4a699bde29a470d4a6594de29946f14a779af608d46d64a6f884a10ac6eb4a69897a3812532c4231be9298e18186cb0a3630fa52ed24b03bd296e28b8a59a4320fba52bc5192481294603d8a4b8b8a00c251fc51d07dd28b60ef8a258e0e1dca506ca0d145a37aa506ca25141928c660a864318a528b66ed84c11a79289625e84c71a81288e25f8a02907720ec6988a5b057a35f2506ce03097e3532504c4c714051f363e686f70de230bc2eb8c3294070ec43d9c0010f6620b437d49e3905a4ac241dca5b05760b0469d482b9b760e541c1839107164a444159294906f131c15e8c14900320b44004821a4a6077a406ce130e82380a3f6c6870d0a01ea3f2c5d5141a024c5c247dd97be1a0c5f247cd8bb6176401847c19412285c04b89ea8f7f024c04a8b828f4f290437b86f3189217545f085cd18951c9e0c2809d0002485c3934751835603bc171811e80fb01f43a8479b807609840368ab28c5318a42d147758dde1dd23cac27501c11dfe23a827d01c51d3e1a086c48e67118c98f471b88d615542cd46018dde1802373c47301c1195e319855d0d85122e37982f50c5e19f20c0c1b30301121e19686b888bb13d43bf43b58b5616b402c439783560c7c098816e85cb139c082811a839b06ac194806d02e505f614982971f9904a617384f10b0e2a1408d40ad80c60fea054c4f9024901ee03d83970b2e16341ca838b015a017c032806702fe04a407285970b1a0e541c5822b083602a2094c3df024f106c1d040ad80f61e9c37986f1136e0e5c2c98391071602b4007801d0046049c57682a5149604a460782951a76045464541479a7a04546474145839a0772094c6f10de60e5c1c8807b0b2600740938aed0046027c37a8c6d07060b246138129020e318c26b922909b504a627882e7035a1b9c08d8d3b1a621d3c15d87fd104e19b2056c17d0f4e1bcc37886f518da0e5c2c98391071602b469183df02522bb40a38c5f0c4205120bec0050de61bc41cb85930b1a0e441c580ad07be04a4576814718be03bc5b4871b0301051e3d385930b1a12cc24584870f9a1e5203dc09f00f5030617281fc80f71e9c37986f1072e165c2c9858d072a0e441c583b501c6289403d812903022bb45b480c101da05161528c0e818332a464080bf199501ee37986f1072e0e0c03d81a5178101ee37986f100f601ac2cb8395072e0ed40718a250dea31b40188593072204a457680c1188e051401c8bd70cae332c68a80910126316c92684471a12284c91b4145876a1bc43798597072a0e5c0718a2500f6164c01886f518da01ac1c8812915da030462386f71902195c2da40c189e2118413481af0076033c1e4873300fb1ebc3e0407b81821bcc37889b700fa05145e0807b001d05161cb8383034901f637986f108ba311c2cb8395072e0ed40718a250f4e1bcc37883970b2616341c8838b025205f457680e7028e00ec25984d718ce325462f847b18c501ee37886f30b2e0e541cb83b501c62894018806300f601f42238beb18a2316c2e7814488bb03041da85930b2e1c6c37886f3072a0e5c0718a2507220e0c0948c8119963454576803908ba2f5c68f81a519f2031c5e0810325f6309a38dc7a70de61bc44db83970b2616341c8838b025205f45768061001e039c66182a518be03d460746578f4e1bcc378839107162da407780ed18be303c1cd82ab039602321dac3df0769117637986f10b2e174c215844b18b50ed637886f30e362bb4623802b0dee1bd42dd8211076a1bcc37886f518da0b9c3d380310dce0e441c582ab181e11743cd43b58de21bcc38d8aed07060e5c0d28bc1188e00ac1da8d2c88bb1bcc3788383072e06945e0829719f20ed637986f10dea31b4276803108ba1b9c2c982e7020a318c26d863f0f7e19b2060c0ad0dee165c32b83b501821bdc37a839507064b9c2da46578de61bc462d87e50cae1f7451286f7072e164c1c88383024e06945768bc1012631f467780390bf21c545eb47e58cae00c422a86f10de61f745128269035e1b9c1cb8383005606945e080930c0203343f1c8110e631ff439847dd872e165c1ca92148caf001400186f30de226dc01886f50b260e541c185d30bb22ff41288a5d03ce009c5768c27262e195a3e7c26908c2032a3d3c7a707be)) (q (ReplayFast.packedGroup 6 0x361a69bc09f0dee1bd42d983c30b6a07c40ea8d991a6e2dbc3f88dba97a712d4156814496df131c160814493eb2dbc5e9809313e9493615c8282a4970f0c1d646618dea1bc41c8838305921982924cc3d025a2d8a91bc02703d948ae0c18231017548a601885cb00f52fc6034852d07fd2e3e5cf8b8f020e29223e6c7cd17e1488e031841307f948861138084996b100c37b86f5013e16cc6cc87a7878648522c6c5970b1a0e541c5822b083632d420387a71b59485e35a87aca42b108c37e520b896a0eba8fac027077d475e02f822a952f06ac1948073152d0ee601083b89f23080c0e74ca983e232a26f3cde71b593cbe37b86f1072a0e0c1258249088217ca70dc1850139384e11a81da9c1300841df4e03924e17544904dfb94521eaa6faca350fc61f3a6f5cd8f1c360aec6e94bf587e214ca5f8cbf10dee1bc45fa8bf88d771a0435d4de79b7a1b2c6dd4bf58baa2fd26f1cdbb0d96284c4154ab78a2e2ada6efca2503b929de5328a7699c310942108ce09bb70e541c8838b0706366466d929114ef29dc9264dd7901621226e8c01f03d5372e2f886e486ef06bc3fa87f314fe08740668377023d37162a985389b27019c0074d8984e218226bec02703dd35ee126824f004e09b40f64d6586d206726a6c0531a930bdc9414d458c2a14bc07384968f671ecc1d64d41878616da69ec2ed059534ee13780e49a6319943254d2d88420faa693c6b714524c32691c35f061934860dc92749a3f14bc0738c429a3b06e42d14d09857a0a1a67fc2c11e5d33f6197830c826f1c0c3aa813699f314bc3544cf7834202ea675c33704d60e6265eccbd19760e62672c42f24ba1802667c2bb050531f62638c7c999708441ef805b03a20e8c663c2f3198313fc0924caf88da32b613b860899530a240e84c9d8d6a150c3d64c9989820b040884c95897a0eba647c55b0835322e23383bc990308140f5419f833e1b4a63ec2c116190a762fb827d0169083e107829d03a11e56237879498db13046364c79878612d41df4c6ba4321ecc6354c6d857a2c32635c42123ee31441f74c6987be315a633d21d0e05319630a8497092a13342914c638d521a7c19a86c698c30bbc33e4c5b98b6021a62fc43717a120e6211883898bb0fb420183a498b3185462c42d3892212d460742cf85a60df4167483990720eb262dc33d044d316600683a3074a125c1ed871a98af12b41d14c55895a0122629c2bb1ca1314628484b51885313e2db85b318970be433e45238a46166a624c00d0b45311e1e783a0988b12b41d24c438c2a1262069c0d3010930fe37d871d008530ce0098702985f10841f587c323f647da613c46d0c113096233860898430fbc60fd27d090108f61bf838d047a081c60cc2cd03d1305e38587e108fe126c609c70b0f76303e1d78c0d87860e8a600c5bd0b012ff62d290ec97d7081c0f5417782aa06cc0bb859a97d3127423f4ad18a322b425f2c2bf08fd2f76013922c97af0f7c1d14bd585ce1eb25e8c3cb07791a961e7839c8d471a942ce86a2979f2b9c3e54bc3884247dc3da87c517860faa59ac421097a2f0c59a4bcd802a1c1a5e5c2c103bd2f1e2d2901c956f2adc1f64bc58ed60de25e1c40316392f0697888469047208c1f54bbf8b4a43025dec3a3074213cc2ad859a975313dc33e4b938b4e42e25c2c47f16d30f0c5b3c49b07452d9600b87068c93192c32486e906a6278c3694ae186162b825a4c423166b482c1f54b1d87420e9458dc3c309360ebc588d20908fd2c3608a801315db043c92c870295d71c1c3c8828295d31f2c1f54ae780261c2a572c2eb05992b8e405860086170c241854ae18c1a16f435486a70db61afc1cc4adf850603d423f430b86160e6256ec81f14521ada20cc41907492b6e009870680ef02fc03b4ad9897a13048094ad587de12d420e83c095a714641de83bf083a12d4568c3ef24fa1ff2567c51924fe1ff2566c24503d52b2e19f86c69593127414a8a6c958f183435e86a6954702fc00886ff0e4201da546c5bd01f5278e3fd884a90730fac416c3c31047100c1d0481793c61bea07dc1b90b0103ce07d80f3101f0a0c39f810e90070f4401080568fff101c1f547fd8a32120a3fcc42307611fde0d592a08f37117c3cd47e58bb61f9235dc6eb0d7504a60d6812889270bac24943b78a960eda0b5c16b26351fc69148aa28ea313ac3a8475d8dda1d72172c1ad05c9121e37584868f4306ac546466f8dda19ba336c6ed0cd905c60d5817082df06ac0b74173835605ca368c6e90da11b4e37486d28d9f1ba436740c9835e0322335c6ed0cd5033e0d780ce819706bc065411f835a047a08dc1ad023504760d6811c8d6f1bac35b46b98dd61ae22ffc6ef0bfd1dae3fe876a8e171e8438547938f421e4a3acc7a10eb11d1e3d087468eaf1fc43ab47458fe21d1239dc7f10e751c7e3f8871e8fab203c3ea4785901e1e123f4c8230fd11ef641187bc8fdf20e43f7479f90721e7a3aac8030ea91ce640187388e43205c390471d905a1c722c3c7ff0b0d1fd63fc85868fe71fdc2c347ab8fea161a3d4c7f30b0d0de63d583788df31ea41bc40018df20002385c70b00011bee37d8000832b06a40ca41978352065a066c1af019906660d481988caf1bcc32b474f8de61d3a3cac1b70f291b9e0db86e6815306d405447cf835e) (q (ReplayFast.packedGroup 6 0x4a6e36b85f2a52f06dc0d88393070202dc0598023049548860db81b307120e4c9104a4f836206d45278107175d4a5625e84bf1a954a1625f82b924694a061e1927f83e216e2934c5950b1e12cc1ce525d836e06c492dc025087e02ca92bcce70a5a3342928c6710c6d491e00386130b45490e10e8426a47315e41ac8196a4530cb435b52118ce216e2900c71d0df51c5617882e903d902e62a98714816f02dc00180b89f2315640c043d787ae00841de4d3f93de040c4e3422d9b020b0469f422984520e1c1164f5d8846280a797c05b00aa13d4239809e9c2f09a423086009c1b0da42f486e4955f0b9c278811d155e0332703c2e70cd5381620983a09bdf13ec27983be8447088411180829bd70d9c32c86e48caf0cec32b4de780ce10fc1fe4de3878217dc2fc85bd10552b360118acc9bbf16fc22083fc9bb712fc23f4dd788e616da101c203003e32040e88f911ba707b41b182e9006136f66de8dd3084a10ac8cb4dd3a34e108c8ce4dd186da06722abc5570d89372e30f90509b7b3d847ad84211eb936ee10282f503a136d634c86e09b5b14046d4c4fd0745367e1b58dca9b331a8c354860d0d8d363e1b386e09b17027c6c3c4f51ae713cc1d14d6985522a9c1d14d55874a0ffc1d084fb0aa6119404f4c218a2e30826a8cdfb0d6d34de2b181809a4f157c0c04d1583a60bc40e747598eb21f2a683c023048a07ba677c1cf066e0742675c205039d338601383c099b7145c2414cd588c6112265ac11500892ae628b8ab898cb14ac6214c5984163742620c475186309f43044c2b89ea0c525fcc42507dd2fde20883cd013d2f9e1b281a4977b09cc198808296f308142dc4b6d836e06d400f8b6c96e735440b08d0696db080c02a4a1f897e48fa505c3890726089a4fac30f02a500ce0db8a1f036227bc04b8a0b15ae040c53d8115071e0e0416881e103ce27d41e08033007e1c2c3dd83af1a252b5e0db81b1036a2b5c4e3809314a52b8608883b10e8f1d1c3dd4aa789e6027a53bc6d70cb529ae29583fe94d30d7c0a881a094cb0ae46ef4a51867a0a02525c65318c12906279848509b116162bf85830b0a1a0c1a68d2694270d1c16b930c941b154403985d102e21c6435c483b85c2187c335482b86ce1964370480d867e1b123f6c50505f64a0a3bec50502491d2e2d187438bca18223a0c6090e371b142de86f78b021b1a315c62b0676168c2de86c48de70f6c2dc46f186d617ca2e3c5550ab6125a2cdc08b010e09d4071452384120b140f64031806233aa22ec03118b10e660188ae0871700c45de4177806205da1c1c03118c90c5e0188522861700c4185431580621c6a154c03108b90a9e0189280813f00c42cd408380620e6203dc31506f60c5a023c2a9070a0a9a018c0311b52011c3069210808f011c01885c10de61bc41c583830d3e1a84298830c806336a42d38047013e167437b86f1006217d47978a131ad100c62e3807b0062171404f80830b8e182c53546f58a12107420040838b8e01ec01880830b8a381a041c0830b8e01ec3568da88b8f36a404f8de70c1648422cbd2491775164e0978b46813f027c6d443f398ce0a1a14ccbf717f21a045f9409f813e0a621cac743044d0e466eb86008533165c02386f70de2168c0dd8f2f0bea36b204fc0830dee1bcc1ca838b0706027c3f682990b4606e4113830f11f2258c2e689668533020c04f82990d02292a14cc07b0106027c3f680470dee1bcc1c58383061e31042ea8c3107e6171c615409f8b4a1bd4378809f0cb6174c04180470de20e541c58de7006201ec14c882b0b9a06ec6f185a3044e0fd45f3409f8722294404185930d96203423c809f09a90e466da86f50de219741c1839105921bd4379877d0c6d165e02385bf1b59020e7068597013e37bc70686f70dea0e541c8838b070616cc1e185a71ae61d043a58e051ba61dcc04187b914d20eba3f8c41314991d2e37a86f70b6a07c45098d8f03ba0ab43a58dea8f9b15e41ac8b6c8f1f0d64369469d8d3a054a3c0cb03020628da3b1c0e70a5e05523b0caf116f204c45b94715890a14d2330c59f0b421a7c0a886a08c07034402b45978b4a385a262ca7f0ec10a669148a40818f0b9c278866d0c02202c4124047813e011a041c6f50de61d8a023c08303aa1bdc37a8395070616d42d981f10786011c118824b0e2a10746cc81db0ee61ee41d784b5053236a42d28a0d0e8236d2023c0c70cc248e40238083098a165c3c085d3088a180c3e647818dee1bc438a841d0bf236b238acd9f018e198491c80470dee1bd42d983c31b3236f46aa83ad0a3a491a330c08303aa1bdc3788597072a0e0c22382490bf219846ed41478c021f8c06640c781061c540a381d5018d1c5604181d50b2e111c9218d9914ee336a330cd9f19c22994677414781061e3c023c1b90106075402386f70dea164c1c883830b6a16cc10881f10786056494184d705921fc4506883b156205140a38d148107020c1c1839107160e54948458d88421bf2063c6f72401020e5099238808f367c37b86f5072a0e441c58383000634dc0418d991b524a4401185b514261e040238cdb03c6089c21180c70b1a32d404440838dee1bd40138083154e1982041c6f70dea2a9c37b86f50b6a34dc0138d8b07220e0c168802519aa367c37b86f10f02020c38a84250bf2) (ReplayFast.packedGroup 6 0xb2a589c6d70b8b17147054b0587260e041254ac38712163c3628a998d5e1b1a4efc599072617a43044743819204b41ca81b7036227c406281a703660e242cc858f0726277c12d826917062edc3a186090b5e174c2f585e917562ec40908d9908be15d436286d30c36278a4efc0c9025a0e540db81b113e20c7c2cb81a7084e0de410e87310fd62eac4ef85b11771292635b8bba93bf032409681b10b2e06dc4f881a7072a0c7c213821d06f21cc43f58bab0b5e2edc3d7884110520e242c789df0d8e28be30c866e93bf032418f812d018a06c40d9861b1776121c35b861f0b9a18645c68ac30ec11fae01d845f0fbb047c359c161019d0e560d886ef0dda2edc2d68bb88193165c0db81b1034e06cc1c4858f160a277c1a580c916c61b1c1ca862f0c5a2cb45aa831b05be03d42758c710d622c4c2d68b5f04d2109c10e811f007616c45a546b180720994921811e872b06cc0648b630b2e2d8417384f103662d84376858f07121b14363861903622c141a581b713be22b40d3859907263004337860910522d7c13487af063a0c6c58c839516591abe1c0868f0e224b72064c1b103662c141a581b713be165c2cc86ab064203245b082e709e21abc35186b104c2096c1348b19164e2d7c2f48cac8d6313c417386eb03660e3c0d383890f5e20a433786190c3e0a9459646af836606c406283811c161abc3708121036206cc58285790dd606dc4ef81a70d622d7c13484610f5e1eb441486b30cdd1ac60d881b3160a15e437581b713be069c2cc83930c12174c36988471096213497887af0cde096c3598b270ff617ac22b8b528d5f1bac0d981b713be03140d881a70b3218fc336881d10524b343d7826104b609a458c8b2716be32b42f485d30d9e0482064c6ab0b2e032435180c5036606dc4ef81b1160a143c650803b00722d2c2d88b128a1f143c28ac3df036e06d402b450f803a33d40c28d4e8533017401c8ca081931aac2ca838f0702032437286e10cfa16f430686a6819306c40d98b050b2e194459981031a6903160d983810cfe032437082990ca2193c062850f0b2e14540968b591666042469a451583622e545da81071a69143e0d8858f071219fc3628ba1187a30dc60881091a861ab43388d46818b19fc1c086e10c7e1b8c2c783890d8a06c40d381b50a1e146c28a86af0f32164c37580c5025e1f745c78b9f09ce1fcc3f484ca818b1bac0d881b7034e06cc57c89d7165e2cfc08182d906a2139c2658d430fd61f9c35887a50f461ea4062811c8d5f06c40d98a2e853303242c783890cfe1b140d881b305321abc517c13302621a1458546af8cfe0e04370863f0dc606dc0d988130d5e1f7409789d708c2115c5a185e716751abe3578798904b06dc0d889e904d22e8a409c1b103662e940978b448b2706c40d985928fbb06dc0d889e908c2115c5d185e717351e660d881b3036a28bc0978a488d5f14542878301834e0dda17fc7cf02c2046a14cc67f07020324370863f0dc6163c1c486c5036206cc14c830305fe0c04357879916c204b45dc47998b2e18fc0db81a703661bb417384f10cda207441288290f32202c3d787dd06ee204c09685770ae606244ef8b5316b20b0c12d85f10cb22c7a409c5d3036e06c44f88e1704b62edc2f48b828fbb174c0db81b10fba04b44f88e1708ae2edc2f38bb08fbb174c0db81b313be385c22b8b5f0bce2d4a357c58f071219fc36281b10366186c5b186af1b4d186e09685511775165e0d881b3036a29540968a3886ef1bb417384f115310a662e981b70362069c0d981b51742285461e8b41158230ec375855105ce13c43368825104e202c70b8c390bce30b42bb84570ff503262c783890cfe1b140db81b1034e06cc2cc81b502421ba42cb92ef1742285461e8b41158215e42a88bc50c360984134826504b61f7461c8bc9053232b42d685af0bd630ec6148c2d09e200ec22f80930fea0ddc53f81610191186e0d98b410b1e0e2433f86c5187a154419681b1174215e41ac81b5158206dc50a86e9034e4bd43d78829102630e430d8c3b0b5630a422f84ef0f59186e2c783890cfe1b1461e81b5158213c430d866e9027069c3d78813036e385c50a52f583622e842bc81b5158206dc50a86e9034e0b8c1738bc9187616b461c84610b621804614881109de1fea5e2c58f071219fc36281b1036604842cb92ef168230f41968ba10af20d640db8a150dd216641c985d30c1230e42eb826908c20a640da8ac1036e28540d88ba1034e0e4c1c0824b049e023c5e28c1103c22f2401c82e325e7033437cca7f0df12f1608182d9178a06622cbc1b103661a1c3418596a5df06c40d986810b27164c5d352eb8826488c1ff8de7054e0e82974c4bd17d14b9e6f7809e958f155456352e38ab20a02970c55914a14b7e17984ff25054b763708c010dc94b6602d80e2a5af12bc258809ea5ab0f0461583bca5a70efc23283c0a59f0cdc15052c7830a042a962c3ff08c61002961c555083504063818739243a040409882849c130f4470452bf884a296295ec22911f9362e2aa83a308d6362a95dc59d09314ae620983fa98c7170463152b5879a0e8a959c4630c2a171c30a8c43154e125a958c4a507454abe2df8400a55b1574954c56107494a961e785b6a54708142db41ff83fe0eb2950c1b70366021a94fc20503d9))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c2db4187836206dc4f481b315f20e241c980ef0c4a1e845c4806b045e06f40e58b6b00720b8c0fe4169836206cc57c83890b1e48a45d386c70c5a2e7407784a2825303243cc81b70362069c0d983890b1e04bc2b689d702d2048437481871686118409486c50d8e366430c85c10316204c316862f167a2ca429f84eb01ea1eac68b92db0a3212820c5c1b3019204bc0c3856d036205a409086e90b1e0e2409486c70c321e6417384f10cca06dc0d989d7168611840d385b30cde209c3fd85410a7e2ce41cd8b3c825306dc0d980c9025e275c0c38b4308c209a40d8816902421ba4094856d0f3203140d385930d46150c705818b10260b9c27887ad0ff61ad4413866e831706dc0d989d70a1e328401d8039166e16c4587418987221b4a0c3c1b1036605a409086e9025206dc064812f13ae22842b68799018a16641c981b50c12174c0b186d30b261a8c423884b109a150c70592f1030e204c2d685ab05322c3a0c3c1b70366275c0d382e709e219bc3fd86b508ae1ebc59d825b0bd62c820b4c129036e06cc064812f13ae22842b680c50b2a0e3c0d881a70b320e4c0b48b430c12277c2f385e302c62c8459d80b7030e164c12d809108ae33a467a86eb0dae3004679867d19e2204c3338669242d05a60d980c9025e22843cc80c50b2a0e3c1c0818902d2204c5618b2f0206353c36b848a82d3174c0db81b3025e275c23082690dde15b43cc81a709e205a40d988a10a86058c5a34189819204bc0d9812907021b94371863f0312204c0c58543168e1a3c0c3418b81921e640db81b3025e275c230856d060106261c086e5036e06cc09789d708c209a437788a10ada1e640d383890b1e2b0c30d8b2f167e040c16c8d4309ce19c43638d47193a164a0c3c1b311420e242c785430a7e2d1c59e86290d8d05a63fd88110c0104a60db81b3019204bc4eb88a10f3203140d8837306b2062c0c3835506a204845908b2f13be2b0c5a1881308c22abc01c802d0e0e2c3c3b981e103b22c146c686d7163103260d881b301922e840948c3902d20d641aa812113be2fca0b4c1b301922d040d88ba112c216641c98129187218240b19249065a15442e981b515820dc461d84f105ce0e540db8a15018a069c0b481210af21b4c425884d0ff61ebc22b825b185a17ac5f941698b320e4c30481b7142a06c45d081a713be179c5f98c2d04b615dc22b87ac82cf15e43c7416595ba19ba0b1c3890b1e1c6a094c1b501922b041b88c3b09e20b9c1ca81b3168206dc50a81b11742069c1c4858f072609a4230812924921b14363816902ca0c94194816302ce30145ef8ab300722f240e5822682d325840d88ba103660d64357812082cb062423082690f5a0de40b281690e622a4c3e78185023506261348188825309a427882e7065a04a40c4c18f031a06241bc873115260bfa094c32d0aa2118413484f105ce1eb42c3818b030e291c3e7816102510dc61ca80c912c206d456081b3168206dc50a81b1174203142ca838f034e0e242c7858306e20b8c16c82df1792304460285ad158630e409084610af215fc363867d0b62492431f8c290aa213bc3e6457f836a2b040d98b4103622e840d386190c6218bc61a92490a9613ac6a84395819225840d88ba1018a06cc1c4858f0dd21bac639812124921a3c37b43718192165c2c18371036a2b040d98b41036e28540d88ba1018a069c1c4858f07260de498684270e622a4c2bd8a290eee30a42bf8bc900721d4461a83950d8e49242d58551090e07f461c81bd08c217340678bdf00d608ba2bfc0c90b2e160c1b8857e8b2f25840d88ba103660d641a88121158630422c1c1b301922d040d88ba10712163c192832d180a1b34924457f836a2b040d98b41036e28540d383790af616c4614457b95261cc427787ea872b186431692490aa21ada1b8c1b7142a09941348bc90b5a30e2064c0c5036e06c40d381b30b2e0324096831f13e223341b8857b0b0615fc27584e709de13c45d98bb517562ee41ca861b02421ac435987af04ca09a45b885af176d1ace0d882e30b622dc2358c595071e06c442688410da218fc33e86190c5a292230dc595071e0e04327848ba5ba19f21cac1b1119a06cc1a3834d172a2b0c09043718362032409688cd036e27c418f8597018a0e3c0d381b307120dc45b8803904ca0b8c1ca812109162edc37784610c360d1c5ca8ac317721ac455980cf01da1cb45c692f10eee19bc060861908151ac61718265007206c40d98389072601ac03681610ec2047c117874d037a1de4060461b85c6099401c83790d621cc4359448b836e06c44f881a70b320e4c30485e713be2ec405b8b8308ae1efc1a48c6f25e50e562cb82e3036e06c409689f104ca00e418f81a70b320e4c374834d0d621ebc1bc8161109a1cc4067857d08c21b4c5db85d30c110dc60d880c9025a23340db89f10b2e03140d381b30712163c1ca874306e20b6417382df172a2ee45c685ad176e11845618121091618fc3298bb50ae21b4442587fb0c361b3631786c6891706c40d9812d119a2b0c09081b713e2118418f8595034e122c630861b17761a8c30c8e190d6e20f441f880b0ff61b3470b4ac38b2a0e0432892dd18c11d0e064812d0362233406281b30e860d241a3834d17062e5409081e113be2edc5618bbb160a2c4c58cc38f0702) (ReplayFast.packedGroup 6 0x33a0c3c211039d058e33885b2825319c42da41218b4a3572064cb110761031617384f10fa103060db81b1036603140648129026604c44e580c1160e09a42308163030e174c0c58121069a06220c5c1870ba6058c0d980c9025204cc0db81b10262272c0608b0708c21bbc44b81a70712163c0c68e1710221fec2a1853f16162c0436286c70d1e18a20c3c163036603240948133036e06c409889cb01822c1c23082690dde06d451380c50712163c0c386c71616150c190818b02421a8c1a68e0b0b962bf40c784eb09de2c041cd8afa831f06c40da81b3144e16540d387a90f5a4b3416c82e70da22bdc584863f18c1062e0d980c9025204cc0d8813103162bd42c783890d8e2c2c190854302c606dc4e580c1160e118413486ef036a289c06281a70b320e4c1c086e50dc6063430886a70f561fd42e08a2914fe1ae42e585cd15fa1d8420d822700d6072c067803915dd062e09481b1019204cc09881b30b1e0e243638b0b0642150c0b181b713960304583846104d21bbc0da8a27112e069c1c082df03161b9431f818d0fe61eb4978834710762bdc5618b08831b06cc0d881b5144e225c27384f11606186c584418b819204a409981b1036604c42c783890d8e2c2c0608b07018a1a8c2e2418782c606cc0648129026606dc0d8813113960304583846104d21bbc0da8a27112e03140d38619030e2c2c2a183210d6e20fc3fd84eb09ce13c45808b03161218c430d8af502420b7c2c241878c32058c0d980c9025204cc0db81b10262272c0608b0708c21bbc0da8a27034e061c317863316122c0417384f10a7e29820c3c58f07121b140b181b3019204a409981b7036204c44e580c1160e09a437781b5144e03140d3859907260e0457a831b05be061c0908d99069a17041bc87af0e62213436985d715e6093c04787cf00d6106c1158afd00e21d820c3c1b30362163c1c486c50c1a225c0b4c68f0b45058e0648129026606cc0d88131112e0e042b3856b0a2614442b48b0302422bfc0c781b3019204a409881330362225c1c4858f02c60c8418d8b0b15ea18ac3634163825203240998131036206cc2b581210ad22bfc2f88af30692174c0da8a27112e159c581861b16120b9c0db89cb01822c1c2308269034e49aa060c0c9025204c409981b1036616641c98609018215ac2b481210bce2bfa060c0c9025204cc098818702d206c40d988970b320e4c304816316160c842a186eb036e272c0da8a27018a069c3fd87f3107e1dec3de86b701822bec01d83c8818318640d881b3112e16641c9860902c62c2c0db89cb036a289c1c783890b5616bc5848aef0c3e00e413280c108162bd20c3c1b1036a06cc51384ef09e22bec2d58b0882d304a40d880c9026604c40d988970b320e4c304816316160c8437585d3036e272c0da8a27018a069c2be845708be2bfc57d81870bd616ac0908af316120d3412d82e7033d04a606480c5036e06c40d381b3071216642c783930f3204a457c89e9118207640b4881305ce062c2be846108ae2e8c5cd8609030e17ac3a085d302422df42c9835704b60cb40cf418b81921e640b4881309e20b9c0ec81b1036604a457c8545036e27a406281a70b320e4c0c581210ad61fec2c3884b148e1e940c686090ba61b4c1b987eb03f62e5c01c85af16d50636064879902d2204c27881a7036206cc0948af90a8a07640c581210ad61fec408882705ce06dc4f48ba30cde169451a418b81921e640b48813036206cc0948af90a8a069c1c0818b031a1b9431f8376831b0764064879902d2204c27881b1036604a457c8545034e062c2c387a5148e1fec41382e7118206dc4f4822f173607f44ef816316fa19bc2c9825b012a18743f580cb173a06345cb41fd836204a42e981d901921e640b4881309e206cc57c8545034e062c3fd881103f908be2e981d901921e640b4881309e206c40d9812915f215140d3818b0ff620440c381fd9746209430041fb8f4a291c3ee418f8dca1b8c32a818f0b82168a0c7c599088a134c6f8418b825206c406485691736061c4128567173e1e640b4881309e20b9c46081b713d206cc57c83890b32163c1c0818b0dca1b8c31f86550cda209c2bd8b97076611142e087110d8e1a9a0c5c129104a06c45d180c90f3205a440984f105ce06cc57c8545118206dc4f480c50ba6058c70b85931022202419687311452059424386190c3a187c2e585cd173a2e245cc818b0ec1061e2cc83930bce18220b4c1d9036204a446080c90366061c0c781690ace15ac5cf861b024107660d88129118203140d983890b1e1ba43758c7302422a645d3418f836204a446081b301921e6427584e709de2e745cf8b970c3604840c685ab104a06c45d18187036e27a41c983810b622dac01c82e3019e1cb43988777102207ec30081d50ba6175c1258b7c831b06c40db89e903662be4037839b1731061e0d881b713d2118422f8ba30b562e5a0b4c0c9036206cc0948af90a8a06dc4f48799034e1fec3d58587107e1dec93692db148e1e940b48ba30b5a16ac5b58b9704ca0b8c3f54169819206c40d9812915f215140db89e90f3203141c4858f0bfa09a40b486190d8e164c24385cb0b9a2e643b08187173a062c5c482df0fd60e6c5cb418b836206dc4f4838f0712062c03580cf00720aac0e58b6a83170e241c9822f0396)) (q (ReplayFast.packedGroup 6 0x1d46033843f004a1d42344c28510661a22548c1bb152130f661e8c9aa41316a48ac51b58f6e1eec90e8c238e1a333c611922ea12748241d74c9ba3f647e41d68c9b03b52e262e08b88960f17045834edba4b204cc0884a618dda2982522c4bd148a11fc3ec87e123f21e4c6118cce9c3349dc1834e0b8c960f0c33285b89c0f06ac7034c23851209fc6114e07835a03f2522c4bd148a48ba6f3c4f30cbd0906163824103dd378e0d481ad021535762368d5c9ba7145c2108a1e97770ae45dd4db583e216da6ccc3c3154936362dc8d5d84f6182259fc2bf167d35562df87109aa3182c9284d4f8c1619c431a46aba43a20c414286ab0d11353618191fe9a8f14648bb4a85897a2a126a1c7731c25350626083f8994314641f74c9fa40e11fa345c8330d153276633922e993707c46a047dd88061f72639c2eb059531c61b686e498df0af42608a6c98c300346004c3d8bfa177261dca25246130e615d92309847308c0e84c37822a043a5fbc7070ee61e445fb4c358a6a030239fc73f0505307e3c480fe8fbb146460f87dc87e70ae41f94c2d8606462256ac70b07f21f2c56a4c29896a0fe23bbc51914b10c461c0858f07120c443bb4c118a2e4afa3b0c2950ec129de13a8a76980b1e4c6674b9d857a2e72518c5bd1461300e0c28bf397e61c0a3a8c3bd0ea20f025c3c185170e1c0a5ffc67102c616e413d8c2497ef07746548cce97e749640884bdf8abe166a2f6c6630bda0f025eac31101812ed60028bb4978b182c5e24bc98b824a9a5e2c6710c711d462d5843f0ea2379a5ddc1dd19520a0a5dcc6710cb52ede28e83ec894719c40e98639094618da5dac205176207b40e881cf19de0e042cc838f054a32b409482cc976710fc1eb4bb1990208140e88dd3039d2eae16081dc8e2b1c540184b618cbe2d8432d4ba786c21b925d2c443048a378c68347cd8b7e1f325d1c5bd22e12e7680482b921251aae3558b9c97430c0c86b4b9f8b8228c25cec2890c752e6e15c8a2c97330a5487647178e2e20a25cbc36b0be21b8a5cac2b915d52e3e1608fd8971b0a5414147018cda1c041e34b8b944a384a3acc439013d04ee1f6875902752c4658882868a23144402c4b898a620ffa2efc6c90bbd2e1e3aa813a9707107404e4b7d86c609225b8c2b924612dae181916a96c7197c5b0c3670dc52d7e15e818a96ab13441df4b5384362a8a5a5c5350d512d1e2118a58968b0d7c0d04b418846483259fc4bf0ff92cf636386a096770ddc54a811c9673039c7ce4b37a2f2039c84f4b33a5e20dda597c7cb1a592c260c28b08965b10446314b29852e46d2000c29700012c9e55292091bb51e2639a8788964309e42624b1f85223b6a58cc49d1bb52c4e14982911f8d2c4609d8b0f8eae1e42585c4fb09fe180a393c42b046a1c9a584c4c702212c1e2988400960b0ba41504b0385223f0a580d23309052bee068805495f3034404246f58f761f8437a4af7822603fa538c2bd14e12bd614a80fe95e7001400483f1029e02ca419c7931065040638581010fc21202577c4bf102d2b9627c812295bb03440028adc8e9714643a54add8c06143e2878058958b2b143534ac3897e0ec2560c4bf248a376a557c369034111f628c870b0fc211f2552c4bf075d2a7e25e83b0953b162426b4a998106165426b4a97896a47d2549c27704fa022253bc337044d29ae0d981b70109292e19782a294931ab43444a45a46611fa51ac3e100b1289e1b5865c942b0d6c0414779881e1de2509c1ef15ca07aa506c333050127c6962809e93d3007c0f649df86d217ea4ebcbff170e041454e484198062e240828a9e904b15343fd481390262e2c0818aa4902704240838a44901b09bc07147f386d61b8a3f5c1530a711f7628c83ec8fa3481c08747cf8416016a3e6c43d08024b541fe47bf8aa6156c1ff47a9852649323d2c293199d1bd61d886f509051e862958655256610023cdc51924351e66339865a8f1f0a1c34582ad0d92198a3bec4bf0ef70c0c28d92348ef3105404f47778a6e03023b0c3030a3637fa3a8cc2b08011d3e27c83ba8e9b12fc5f2474b857e12020c6c1ad03190bfe0d782fe818b06b4062474984e21d2a3a1c54f152d05de03081768e83018c975472d8636284a38dc3cb17ed1c3e6aa83fc8def13bc3cd44a188c612821cac25d07290c062e983008da706e495e4077802201da366c5bd254d1ad61958a0c86ef13c41bb46b38aa248a2358c5bd25351abe1ed92b08cdf13c4703466980ce496a333c063257119562e08a6a8c57184493846298c2229da300c0210e1d121e2a884868b8b0d940d045ab80ce49722cbc36d0dc1164e1b681a484072db4101458589ee292a2c1c2fb0ef915fe1b08db48afb1584406457b8a063532289c5650e9d144602b850f85ee0492262c46901c1128e19f855d0d89128623283a0891710ac11a882088af0dfc1c682c88817131c1d7440989da19b21cdc26b04910e562ec860087230e341c382a086ef0b9c336411f823e128c96d874886e3087408e430183aa06c40d983930702023c11a825115e50bfe134846108110a666508c9f0d96326a117c51907f100069138735000107f603183fe83f712f458e41d98c2649e20e5c441255d063e0db81b10016001c059418d89e22f520c5c6cb0c9903060d881b302ae03046a94189898a) (q (ReplayFast.packedGroup 6 0xebc1e18b7895ff2c34664422d85720b046e740fb845a282c07d800903720e241c9822b00c24d6c9b092748bdf17bc2d1469b8846334a116c22d15fe1a6a697cd2f1baa4d8c6f04d2f884610ac6f94aff87260e041258599088a06c40d981b51b3a36ac6cb8d351a1a108c3f28b25151e2e0407589ed820a280a34dc1b70362166422283930702092c05b8cd88bdf0e242c783930b7a08ac99c935481f703ec6bc448fa6b612349a740fb845a365c4f68d9d07120e4c07d801d091e14246438d0d15ce1f2c57f83ec891f00140d881b307120e0469740fb93da1a6c0db81b103660e241c080b1016617bc07d848f1a5f03040aa830c891f163c247935b0a6a1854697448f836206cc0a98d35091a0bf42848da3250a364207dc22d07260e3c1c0838913da06dc0d880b10d3602cc2f78d2f091e2a6420e823114160b249a7862b01f60a940e881f103b61dcc3dc83b1252a368a5f6c03f007a26fa57fc403254208aa4fac1b103662c940488afe93db08b42cc844707020e6c1c781b7036206cc1c48393036a36749488d9719b2108c5f689ed138a27d404384031692041469a4bed83620e241c981b502d608ac21181b7036606d40438403242a2d241f583c300761f0c64391f900ba07c469a810703b91a6e1c48393045606dc0d98087080616641168445252e0e04125934d1b3908b634d935b186a185411685bd1a5d08b61168daa979f2f3c1f6469b845a1a6c6d54b7b97da28140498b7a8d370e241c98d4b141606e49a786cd07120e4c92f934f0b7a165469789f50d361364002922ca69f0e242c78381061e14cc0604d4b891a01841154c358712163c1c08c3493eb0e241c9822a891b06c40d983890702039c3b189f4845b0e241c9848d23ae08b466c448d845a12341c983810ba6092c0db81b101623362246c02519b108b62cc85d3011e1124116838f0712163c1c082c91a961b8c187848d0cc603042698532a4bf08ac004858f00c24d7a6a5c5990ba6023c224822d0c224984269869d034534be68e8a0a8d3b282c0dc85a3000a000c0d881b30712163c1c9822b269e1a7429a422d8b32174c656822c891b06c40d983890b1e0e0418780c10a6614e4247848d24be054a116c3810ba61b943f28599011e11241c9824b071e06c40da82d1045a2a3c5c08bed0206352c69782bb1a711f961c7838907260e049b2422d871e0e0416881b7036210943f28df9045a2fba9b2c23525212e460c28a4f8362293c5c853638842109466f5361a6b6163c30a935f8a6a4d3a9aec2170b6d4d6e2c7853926a930d61868c34a6b332cc5518c86a6af084402e535581824d4e1c48381061d4d460db81b10b32008c05880b3048a11123f5c50905fa030234dc1b103660e242c78381269e1a6c30a830f0fd51a6e0d881b30b1e14d4299869b02a54d3e2ca81b1071216641c080c102ee0c32247c3890702123a9a6cd97071e06c41c48393070206d46d5929119b234d4212823516922a3c0828b80891f039c247934b861a03026c9c01d1b25048e27f8122a693156c2595347a67a04929a2c747075d4d0e03380baa68313f424a533f83da09b40f7533d89f213fc24a4f4784f203927a2cf471e9210847a2533b89e6157404f533980c2018c29c533786fa4cd61bd82a0a6670cec36152d18aea1ba413485d525a1210e32f86e08e5f1cbc15247ef8d26165a3d5c5710d061b4442186b68a3f0f9c2a087ab0fde147a1e3c3a9078d10be1d4842ea663018c007532f83760b22996c883001d4cae13a8224a6530494992c4ff07454c86460800ea6230ccc186407f80fe4c422b1c46f00fe158c20d531f83d60b22986c47526194c7619c82a0a5cf157c25951499bb62da455244ab8956079a50ac2e91429307e24e8295183e2e323b0c49d0ec1275e40989d6a20f0f642db50858aa6027a841d1072112421428b9082a20f441c28e851b21e52b6656c84bf21dd44ee973844aa1234524848851d22754bf63df92fca637119c2f58d88a63315541f88538a5174a2c088531789ba136427a83bca62b0684058531386360b72988c56302fd0b7616e87a2a61f0294960530d84fa0382984c60f000a4abc24a41e78c1e125a0f1c6710c16008c0f381e30cba04a42f4836b04e2093a981c36304e2020a980c20503a103fe08a801301fd4bfe30784ad09294bf627989f0954f154c55352efa5de18d2957d2af07454bee4c086d30b9a25f297cc46d08d616ca97ac5b925e716cc13d9326a5df0cec15052eb86ca0b2a96ec5a722454b6e9628148a5ab18dc32f833916094af60dd9123037606e42d390b4a57301ec187835f02a94ade19782a0a56330ac20882a908014abe1d28c2b092d4a6e178927985ea16e2938c92d12620ea449a525d843623ea645c3d3191616ca92dc23522ad2aae93d8aaa995329946548b94a4a301a483f42ff8dde0bfa3a4c4710e9149360dd8710996b004c65a47a18b821e823e7c01f0f9d362e6c583a4974b008c5d24ba38b822e8a1cac4550729180e00e8602971301a45c44b0780d22c1a924c0d1003a01620fcc0251b2507de0fc81f7256d1d3e281874ea48b0bcc15152358b8248c60dd92a68f9b170421e86d70f9a17ec1c08393049148a621e83c0a42f11c46564edb857212fc38183f91db60fca906c1bb13d317042c0420b841627a2419c6710c51) (ReplayFast.packedGroup 6 0x2a642d587cc84a300cc12885ab1b2d09461c983891a6a06cc0db80330f2e32cc66c8251060206e411289cb030a354a128c389036606dc019879707020c3406083f113ee094418080070345094665982511aae05846894033986a0e3c1c089f705920e24309830d26b6030452783a50746100c1e1803309a61a5a019c38907020c34060850901d61c2c3dd87cb006612d41d783ed1ba900ce9ad838f07020b240db81b10b320e4c315824b088a02dc0198cd8949f0e241c0830d01824d6c309838f13ee0b240db81b10b320e4c05c862b04961a5c22280b7149d1a5e3318697155b168c547c0072459293e07587070f220e3c1c082c91a6a12b405c803319a6332466e8cf105722e324fbc1bb0602184c2d181b703660e241c98381061a03044fb879707ea16fc1fb822b15e2093c52749f787120e0418680c10a1206ec18086130b4603ac69a838f036216640da802d26b61b344fb8a8f13ca29ac633805f0806000c0f7931f089207c438586fb0f961c741f68ce31922192c0b58040951f06ec180838907020c340608599258600b41c783a5188a126c15281d31aa603ac1c7838907260e046598d671b6200046874a4f996617b466c4a2589120e924fbc01f0a29178e29c8bd4806734bc2cc84491a6a06d452780330212041455640eb81d6178c91080030a2a03ac4fb8a25190527de075838f07120e4c1c0801500263412075c5e3036606dc3cb89e5080634d40da802d039e29ac98381f10006002402f936101d63324671801318f6200c5b6805719be334c1e18b6f0dfa33cc21080fb19d903ae07585f90bc606cc0db8797005a33aa2fcc38f07120e4c1c0929081d727dc2f181b703661e5c0168a6b00124c1c9b0805f000634d40d8859907260e040da81d504922eb407d84490fca17e46978b81151e2c940c280eb19f52eb61c983810bc606cc0db8797005a29ac02f81d50492073c0f889e5080634d41c7859905a22eb422487e503b627743b982c10f9237e47078ca5884a0faa5d6c5e3036e06cc3cb802d14d6002498393611a424d6a4fbc1b3036e178c3cb802d260e2eb22f1c5e313ee005c00c8d0093ef178c655801b1949178e57e85e313ed2bf60db81b507be4d5a53ec49b164d03ee0dc85a30b7e03ea519c1b90b32163c5e4841a94570a544eb49eb938626e403789bd80e626f24dcc1b7036606d44e18a2b00e226e209acd350e061d5409a49e5836e06cc016808c9397272c4f249c3836606d451981b7036a29f403689c28fd734d468b8ce302c204d60c281350fd604da4e5c1b7036206cc4e58afd00da27aa4e5c1b7036206cc039807113952f8628b921a96eb147490d4b4d80ce377a578c067252d27960db81b103662dd4578806f13c9285e0db81b3142e2f840368b4c991306cc0da8a2b00de29f2640cdd9175e355a09bc185026d2aae55586fe98ff006c1fc4baf81ce2eba5c2cb851929319e0168393070216f4127805f14d5305618780c097b30f0c62b4baf836206cc5d74bb581ce14b44ff4baf8a5a01a40aa4bad836e06cc3cb8c3493cf08b44f389dd046a357a4f3c1b7036208b45c8818513ba02544f34b7b852235ba591c38f03620e240da82ab1a7237246b58d11052e275a53dcd2b098e358a537d2010081289600d8c7e943328940ed4a11884a32824ffc1b1036628424fecd571a26058465b47e58fca36aa4eec1b703622dea3e0c9dd13fe01cc50c45ed836e06c40d985ed0f8227f45ec806d164527f60488095175912361c483810a56030418689fd09191a6e34d8d809417142492b8ca31992353467a49fd87120e04034830c93ef31fc0088ca493eb487c00a8c6686030c0418849d19626359a180cbc9186909466bf8de1036e06cc2cc83930702337c2258251046a0c044e880931649276e15684b514d91cbe28483f88d3b319c142461b83e201722f1c013002e31d214dc65d0bc616ca07dc0fb03720a6a2fcc4d3245917be00b870a81f706e4366858f07122bfc3628599005a06dc0d9935b260e106c2d18065039e074c001839307024d3c18780c1040a092407d84470bde0e3c1c484850e5e186c2d685f88bdf0e3c1c082c925ee197a2f6c1b7036217b42f7869d00e6279404b89f68d3b06dc0d881b313a2025c4e545ef836206cc038809300de2bc22f6c48f00de27d2247c1b7036627f403989da81f70e3c1c084d3059217b2016c0fb005a282c0dc8aff0bde0a6e366848e81f70a6c07d802d141606dc0d983890b320e4c1c0844514f6093c5d78003000a08146f98aff091e1a741158609010e16d4951865314dd2ebe1c983810b320a6c2228a7b049e320253dc0fb036e06c41c483930046475c059429b81f600b414d84d317b90a6e07d802d141606e461a934f004e0e241c9822b14f60a6a57fc6130c224d3a53dc6cd176900b607d802d0046282c1c783811a9528460328154906f12fc2638e008c97324408a8d168067166422381b11a5e2b5c60a8103175d00be6668aff18f500b650580fb071e0e04166802d004e4a7a016c381071e0b342ca8599088e136c6cb8d35141603ec5b6802d1b82322466e8dcf0846131c019802f140500b650580fb1b722db40db81b1036a0af426388370c962ac45088a7b0df600b463d4df3840a07a2640ca0b190203ea2f7c1b90bdd352e166929e8c9747ec40a864b0cca)))) (q (q (ReplayFast.packedGroup 6 0x6cc0c780431baa1c2c3e583ed080600b40468cb7080e3772021cd0d005a06d40db880300024d3c0738d350b1e08b4671864b02ee010c65c933914d5010e0da81b71006324469a864b01d602fc4e386fb09a6290438e8c0d008505de0008595036e06c40d98599036a05dc51c89c9150601b465c422d87120e0460a8d3501d61c2c3e5802d045a04549a7802d01d606dc38587cb03660fb41f78403083a023412881b7036606d451b89c715022b5c0368ca284a3134c52086a4845b06d40db880303660fb4201808d18ea101c64b418f800234d40db81b1036a01940c78d971006009432586970165063e000806501d634d40c793511afe2bb415c8dbe831f4d3c012922d000201940db81b1004a02cc07389ff09a629041d983a2826b03ac1fc8ce6806703ac1fc8d1880030e242c78381000200cc2f141218a2e0fe2019c0331b72048411681b3036e1e5c09a8cb701d634d437f8753000237b41c080330dc20e242c781b513fa344c3628ddd0b4e35b457e8c8d022a28f451d86830d0247fa09acd35024206cc0db8797000203ac1c4858f0702131c40b83c306260304284853718ae32fc09a838f0b2a00cc11684db0b1e00041c083890626030429b8c570cfa34d40d881b3036a34a470a81610b521e045988d6716f20b4209ac0010b1e0e243628d1b070200cc00086e10b2a08b426d80eb036605843848b5d0d062d6a090c001062200cc1168d5714f603ac40b83c318ae04846b04001826a00cc1168d571a6a0004075848d1ab61f3438183c3183a2d9c6ed4135806636e40198001026a12340338d35036e03ac1c781b107120e4c1c087e5106e09445018773083a02dc059823100462f2c94841358066165411684db000206cc0db879705560a642fc8d35030a06cc0db879707ca03ac0d881b50e16131c09a87e11406205c6018a53083a0ad40c7847d02c203bc23f851488fb06c40db89ef036a294c1c483930dee08ac5bb4299836606dc000879700660a62155cd35000200cc2ca822d09b603ac66f8cf3098e1bec3818a0323f6307420e818f19ce11fc24d8d35098e303a0c7c5c118ca14ac0048400800300cc11680eb1a6a00044f28403031e0aac23e8cdf19c633cc67484c70e16205c3cd87bb0786339c62b85a50fd511f6116803301d61c2c3e5847d1bf237a430dc42307d511f60758d35045a0aac37d92c90e0e1e4409a870b0f961eec2cc84470066165426d847d1baa0fb40988d091b7d11f669a80eb036e06c40da8b09098e102c54d82c11a7e3d7456b83c30d3600ec648801f00ad0aae11680331a6a358c6ab8d5919a2131c5a4418f80be00b45354001845a00cc0758d35036e06c423e86150002358c6ab8d59098e280c37d841d084610848fd8cd11abe063c12280b6853303ac6628cf31a4a058409a4001845a11f40758d350fca1c0c39c86fb23f60e3c2ca8033053212b433e849b09b60e04016861b0002102c1e18b79059a0e3c1c482ab1a6a06c40da8b2313a2275a000ccc5000238423f5cd35098e37dc3fc8cf08c3711f414c84ad196636c401987e5005a11f40758d350e061ce437d91fb0dfe1d4c38387730c2a0a6424d81b7036a0004263840b1536063c1e1869b0fd60b045d587f90c3600ba000c0eb1a4a00049138d710512074a0c7cd35036e06c41c98381153610740c780b724ea092a3f2c22d1b2d11f614c849b045a00cc0758d350fca37a46ec8d571baa130423e47e5806634d441b80eb0e06307423f8da2853300cc2ca822d09b60a643998d35036e06cc3f28de91bb2355c6ea8cb7098214645678a2100de2d623f2cd35006603ac41b8c128f9b03ac69a8837102d1cce30a84908bf308b40758d5713fa04d466f42998066165411684db0b1e05b429a859908362892116c38907024d2c019858f0bf208b429c85350c2a01242d18a41151d08b61168595006614ac26c82990c1a0f3c93483f107750a662fc822d0b2a00cc29584d9155908b62d585f9070200cc1c986e1045a10f42fd8733049108b61c080330dc216ac0d981b70f2e0e3c16681b5100634d41c9824f1afa33646bc87e5045a28145f78cb3017e0a622fcc38100660e3c1668d350bf216ac1fb85bf07ea35ec1d28d7d148233644f38d788bf316642c785390bf24b0c62345f9805a16f41c08033071e0b3469a859914d6017c63384491afa17e466c822d0fca2772399cbdd1482012234bc41d01d62962315c79b15761d2a28ac38f036e06cc1c48393070237c43cb8cbc8603108451f425181d61c1a0ffc51707d900ce1c781b703660e044fb82c900661e5c1288613060203ec2df85a3248e1a5c0ff89fd09a648a20ffc3930702145412481fe8a2b11040c741ff81d60e241c0830d01821c2c3dd838f05921a5c00585bf036606dc3cb81b1072602c465981ff07fa100c28a813f0c564d6466c46979a6a06c40d981b5113e21d408188968c5706dc5b9806d10aa21740eb885883ff0e9c20e873303fd0c06128861300660e044fb838907260c04033830d04964a5c06083f70c550c060d981b70f2e03ac66c8cb31aa604d40b08d0c84a300cc1c7838113ee0b240758d350b2a16641c983110c221704180824b04a20e9c26b862b19b2112c6a98b91085637f46c28edb1b8d18ae0db81b100ce02c400385a286030e3c1c4839307021b34315800b000e) (q (ReplayFast.packedGroup 6 0x100c3d34393a4a6076a1c7c46508e21ac2000c001255d0e2e00087148713000499d438380024c0a1c0c00125f90c5e00092da862b00044f8431380024c22188c00121090c2e0008aa685c7000450a42d180024ac215ac00122750aae0008bb0855300043ac42a780021e8214cc0010ef1094600092d6845b00043a042238002088a105c0011e5d072e0008c2a836f00046c541b580024aca0d9c001177906c60008d68834f000438d419380021c3a018c00100610646000845c831f00041cc417780020e2a0abc001070505260008316826b0004185412780020c5207dc001055103ae00082a6818300040a4409f8002027a041c0010105018600080b7034649840018060816f0f2c046c40d07410186553840080972f2c3b6847e806732649158bca805f082c3e782ed198100b603381ca803f108c3d94001800206cc0db801f0f2e01840168084803f000400f80690b1e00cc2cc841a803f163c0198599083600bc0008baf003e0bf40608509016e368a00fc001175e34d4075801f0096360c1f98dc2809700bc0758d350e161eec00084bf01f62c1c20e8ac2803f03ac017870b0f76007c02580011a6a0e241c0830f160e170420e9231153636e2025c001175e03ac01786ff0ea632cc01981b7036206cc0da80c102a614245798531016e012c5058c93011a02fc4e0401f874e16540008baf09ae34d41c781b703620e241c081b516da007c02b83c30542049c9aa830f0a12210405b804b16f63462093c001175e34d458385c1083a48c409a402f806616642c7841b005e14249aa81b103660004017850902ae0bf46cb80eb0e0e1e440198cb3080634d40db81b1036a200c3348d911b4e321c66c8d0916a636e45198d6681f703ac3979354816f34d425f8176809734d46e184bf031d00ce0198cd91966049c01980010b2a0e241c9804b175e02dc26b8509045600bc0758d3513960aac04989ed0531012e69a8595036e069c0d9859907260e040168447139608b42f68193032234bc04982490ba6094408182ab09b618fc57f80fb056a27ec4e789f908a2153c32986591402012c37684f113c61b5215ac63f0556272c69a8251020606dc0d381b3056a2764507832903c2194c32c89f314362874171825f0dda29e215ac63f071e06dc0d381b3071201cc4ea81e10ca619644e689e100960a84171825f0dda1b544e9884d06461eba155cd351396094408281b703661f02093ccb3036a06dc4018c87074e00bc28480b7005a049c69a80bf04a204546864251836e06d44e189bd1371049e0198cd8816f00045c49354806700040d881b300ca00cc0aa80e71b46000403281b1036600cc0aa812701d602dc383879104a2311c9a84251800201940db81b1036600cc0aa8005016200340ab82fd26aa34d41c983810496311c3668dbf1a1237a205bc00100ca06dc0d88005016610740758a231a6900ce0938509036e06c4019841d016e08c4659802d036e06d44e589eb1a6a00bc07587070ee6000403283a726a2040c0ef8d78806700b40db81b50066272c12889ea8533270c0388c8884a303ac01789ed1a6908b60d98a17091e01c40378b16824f000403280eb1a6a16540db81b10366163c1c98381176a2e245a69297083a4d5428483f7005e049c0a980050e1602c41d283a10f76092c25983c3249a04d641b83aa824f00045c49352811b00040738d351a320454649402f805e02346df80eb0e1600bc04687e11a2608b46ea87cb096a094409a82991bb2127409342999a26000469a838f03620e241c081b501ce125497f86131bca0a941668a2a826b00bc0468d1301d61c0c39c8135096a000457a84811bca376407392fe84a300bc0468d1301d61c0c39c813509362bd42408de5095a3762116c02f011a00040958c810902126c017808d1a6a00040958c81098237a409a80eb036206d4689849d1bca08b45758b95021235fc52a924d07ea0e92116c02f011a34d4000812b190213046f4849d1bca182c24d8135036606d414480f9052218ec51c8d6d0a62074c2be83a4826b00bc0468001025603ac69a81071b7e04d4640870b15d61f8424080f51a2504d6017808d1a6a36fc08380eb1baa1c2c3838d130fc21f2c3c88b8d024f379494483a5188a126c2408dd8806703ac90c8032811b023425a80032459023609384b50119049e0168001036e06cc2cc858f079e4c1c093408da45a00040d984b5036200140aa83cf07760fc41d04043804a48b2019c3ef197100be000802f175e06dc69a81b50086200c046818f026a08b408a8032845b03ac5768d34831f03ac1fc8dc2826b0ab4000802f175e010c2d58135036a06dc401808d03661e5c0758d3507f20ae465d8d83017e48dc0f8818f022a29ba0c7c02f00022ebc0194043805e00045d7818e805f010c00080eb036e06c40d9802f00ca1d8c38587cb031e0094059841d07f20fbc6f8418f81d60fe46ec402f808600bc019800101d634d468f852f1a26134c0608d111a4a0bf438387911a1100be021800101d616540d881b3005e375466f870b07f21f2c6ec83ef1a3e1d8c69784db00161b32017c00101d634d40db81b51006063c0178cdd07f20af46738cf309a6347a0c7c1b5036e200c69a80eb1b3a321c6c88b0d257e0ae415e8dab257a1b346dc417781d60fe2046c0eb07f2324a021c0eb036e) (ReplayFast.packedGroup 6 0x32c35c8a290e5503e607c80f510e9157e3e688f48abb26cc4cb86211279132e2d081b9008e0bcc97744b1801a001c0058961025e4c82255c273264d06464c583a912e505ce0b9855b0aba12ac44b81910c4626044858073099506460b9855d0ab612ac44b855f03221e040dc889b0e5e437c2589109052a3e7a311c1910f0206e43ad862321a51d6e25881728997002c0b9855b0abe12ac44b808b0f0206e4258875a895705cc2ae85530f0216842cf81b90d4e210448089b7095614748638ba112c112ae00681730aa612ac2cf800b0f7e132a4dbc00d02e6154c42084ab0b42167c2ae86a703221e040dc90e31f4e0a5488b499392d2176c4894901801a05cc2a988410956002c2af815b03221e040dc9081210e0a547c6489782e6157c2ad82749083167c00581730f7e157c2ae85530f02168400681b902b61a9c4208961112e431c181907e82e74aa40b9484d852a437a3adcef303221e040dc8ecf052a3ba2265c1910f0206e486d90f9052a3e6a0b9c5a102e618ec0c887810372431c86982951f29064697292ad099605cc49e87810b4206e43ad863b1266434c7ca86ad093a435c0c890cc8eb74ab40b98553109a1d6a44bc1b921c62e84844484d82e624f40b9855f113a156c4978781001606e413a88f5011617440398ef090831684006800b0b3e06e40ad86a7210520de2f386e28fcf0a5c76a47e58436101c36947cd920203e444d45258a4a0ffa3c0c5a70f02132a3e0d159052e3eea3c0cb0322a9132e0b984cb0b421e048c292a90c751e0626585a1001a00040b984cb126645e424e8fc2899705cc005855b0aba157c2a9892f113a1d6c26588f501161de60398f008eb724dc44e893d0b420034005859f12561a9c0ad87e6899716842cf83310b8e1a7c1b084ca8eb30cfc3a0c1b904ee089a389c71305222ca2389cfd305263fd2265c30d0256132a13ac00b03720cc43b6808704ea089a2e3c00d00164ae229ec1bb04d6092a265c173125e24f4196853d0cfe1ad424388f5107e1db4389806b02e110565be891e82e716842cf81b90e821e043ac863505ea1de43f287790aaa1f040b984150996171c34288ad0eb60c0c0b08fba8eb71de42aa87c102e6002c00687cf02b61f3403581b90edd171e26587c10ef215543e687cf02e610543ad883700d6002c006815b0b42171c0dc88a100da217c420876f8ede41fa420c961001a001c005859f0a3a146c0b0812f2642374405284011fcd20de005800d02b622d44d589690fcf04c434290a68eb710543e087790aaa1f3c26586830d022582265c7cd02e606e486b821b23111056005800d0f821de42aa87cf02b61e044598967135204c420a89b70d0e429a20ac7810e82265c3bc85551352002c00687c10f9e056c2d085c712ce22cc098909d08f626843ac863505ea06e432793350dc105ce005800d0f821de42aa87cf02b616842e387810e821d6431a858902e622cc4cb8967135204c484e84cb08f61a1c4d089b70c9e13620b9c7c10ef215543e78741082a05cc4ae899302621a142654415801a1f043bc85550f9e16842e388a1115a1a142658f09082a15966a391808997002c00687c10ef215543e7815b214d05ce3e6832b0ef215542d087810e821d6431a82f50a7a06e40b9856505420dec26586850d0623344d5834b025a1b840b8864f0ca21d6c4cd894d14e615cc0848194899706e42d087810e821d6431a82f502e61594150837b0f9a0cac3e087790aaa1f3c29e896111821a042b6812f12d205c4370875b0c7e193c32887e712be250423d810909c2132a3f5d09b0a2e42722b2c1730ef215543c087410eb21fac34286830aca26aa3f5c7c10ef215543e787810e821d644b0868112d215966a7859682e71f34195800b001a1f043bc85550f9e056c2d087810e821d6431a82f50c3215942c4853d03721acc41f871302e205cc07782a106f61fac4b0888d025a4a0c466819d1e12200e0058af88fd70034003800b0262160c99647cd8ef215543e087590c321e042b2853d1216226c482832d0fd61f343e788f902621a140b887198e321aca3e7c00d00161f3a3f5c7810ef216843a087590c6a0bd42cf81b90fcb4adc56347cd8512003400587cd11f21f3e19792b88f9b241444d800d0376002c0dc82fd02621a140ad90b1212a422400c8b9520151f062d087810e821d6431a82f50f4f06e498e47a186f21c4c0b7479792ce259430e895c8f0315843bcc74107491dbe771821b213d1d4e036806f11f915960dc87590ede15842b287528edf0cdc3a085a1037218d417a82a08edb06e41144763805604723a9c75304511d660dc80468a3f15a4228851e8ea7002c0dc808714ee022a3a0c58b03720944023439183720e42397c8b30ba2229238dc35f19f91c560dd8f871f6a0ae47eb470f84d20332384c387071a0a9236ac2f325551a960c2876e8d37154c25282a9013e03ac1cf4137802e058409b469782aa0ccc18746698f161f6456f4659897a1e2c3c891fb0fbe2e12325c0050346012425082508bf315941a082808bdb178c7338e73052a38d22f1c5e31d460a5c71d45e385260a4472245ab87b20e822ccc3a10b2b118c0bb458f892a371424c45158c1e123e2568000891b105c0bb447d89e6135222ec947001d0ece2e087508757108c55c4001800212521ccc3a50746))) (q (ReplayFast.packedGroup 6 0x11fc1e18a9722c52c9659b903d1f86126c24e918507460f0c65a821f0f622c92594c2ab219d2c9659b903d154a192c8b14b0985061e243c5849b0e3a2c22591c2ad03d92c5e7e1915505222cdc81e8115002a00140f881ed055a307c14191850f16192c9649163097e043a584c3a3078632d23c4c2830f1203fa581c3df005e2f5a554c37b070e092254dca9b1552342257fc613092e125429084cf013d2bf60ae8155066634da57ccdef07452036053880c95eb4ca402d4af3858a0b1c1114af187c2015a56fc1551442056a56bc387071a0a8a567c41d160d2b1e2988b890dae2cb255dd06709a6415a1c0c381092d2ace06b80b2955b4b4c0604a33888e162c29946a386da06822acc5f9050215643514a198ae228ca0e6c571143106260e6806d03112a9e36b85bd0be914962e08524944b117c512442f88a610ba54cc0a50b252a0e22a8ce4950315ac1a9864314f71b445e0866c94f31544196817094ef0d442bb819894eb164427b91f5089527d64f089f51ef529c61b586e094df48e453a8e1694d716a48cf4a5583ea0aec4204a5385762baa527c4f5013d290622f84ef00760b7c0768ab2947b01bc0768e1c8fc7385c3f1870e890f06ac2a88dfb090d28ee1ed83a2947311b423883a0946f19cc04f468d8cee027a0b4c68d02d128ce32086d0945718b433e4a258122096c06644e982060b6408e42e189d20b82510c35f034928762ad8a1b88d6027a50cc6470da117fe22c85fe885f15bc2174a178c9e2ea2387c4610e1d2856864916304363bf23cec4630f390e2e01381eb246e07440e783630715283e252809e940b48ec185866693f716fc0c9c413032527be16084c7021d0c4e256831293cf11a47a3467b94e2342217cc50108ca027a065c0cb02e60be433d89ef013d00f64f3803d109d27d615e930a93b34514149912e939b17b449443d387a6314c72e493987be016a398c9191312175c4c7462393e639321e9c1bb13e60b0475242fb928e075c48c42ef939a2202065c0cb1409099618d832712cd051e2f4824a8197032c17a82fb028e0f4c43f8623007e216c239892c828f0be40a3826508ea16da132c2fb05ea0be44ec8731028e0bbc49480cb03760e341be89f510e6092a0a3c2fb05ea0be44ec873105de24a422780cb08e611c442d893904ca051c4fac85b1262001c0dd800b121e02d40eb80951c5d051e0dd838d06fa290c125808f0ba6051a4ecc00700aa11cc02d43d387b20f4c17c88738c0a16da33cc87d007221621e9c2fb05f2032c1c6837d0376092c17789fb13b219e4003800b0b3e06e433a86e5141e0f0c239846b07a602d41fe8a1512d621cc42c8dbd0bb609fc8a289f5217d28560dd8039110e282c43e4a0f800e06ec005859f0b6e0ef423a846d13ce02d41fe888710fa213c505c0951e8927ee44089dd007211cc42e49d9939a075c01f8039122a11cc42c48118b3e18142fb47318cf206e42f644058b3e18142f940cb8cf205cc00381bb03720be417a82ef05f60e341be88db0e6219d440889fb11ca282c06584050416092c37288d911e2176c73889d91d41282e40889b893f7204417c89ef1371204639882f505f2236c33c800705de0bec27b850100b620424f7c46508ce16da4ecc2931d79238e42a800700aa239443c88dd001622dc0598103012638b2408c879037227647258e510526396a398c67505f20bec43c8a0513f6239433d82f511b60bbc46e867903760e341be840504961b9446c88f10bb61cc42db88e108ea27ba398c8d911ca001c0dd800b0b3e11cc23583d310aa02d41fe80951b7a3d2415d8f76880b032c0038c5f09b5032e472844f10f206b446e859f03720df447489d90ade139c4fe864711e21b942e986050bee23b46278a430dde11cc235808f10aa238c1348e17100e20443e987310ff610b420280ca940b19ec4dc4a01857627fe82384bd209527f6829901f052641ea4fdc46908ca27e642a89f7807623824f9c2bd05723a124b5c96b08e6219201ec03d110927c64a6893704fe25824f6c1b913e20aec4f68e7493e306ec0dc8e63052238da4f7c03b10a927b614882bb1c8d27ae1818e9893cf00e401f886093cb04b480149e185720aec7c449dd91ba00fc4a149d991ba041c47449d591fe0ea448149d393a6252c08188ca93a7041408388be93a3228c45583a9114d22a607a80ed1151273e8139031097a40a24e6c87903ae21f24e5c31f06520c945ed49c9837631ca170c62105c219aa4e3c1b90541270e0dd82ce937b12fc8f34697801a002c03d835d0d2d208e4118173137a27061ec809e937b0f6c41149b982e6027a34ec3030d391f362d0800d0f9921061489224904706e486a8fc90036210420e870b0f96208a36ace97037243548ad8fc905224af40dd82cf20860ae408a89290daa22024dbc2911f91265e0239270908321044cb8007077a16448b481b921aa0e8c1d0841708da3c1c1149187043623ec1d48903189e26ce25684d4908306e486a88410742105c7838229230e086c47f4841a2b606e442090d4932f06e486a83a304a2262e2d491909203252c1d48942912f09b4124484183720e8c1288b13008e24c23e6c4fb09ea125221bc173000e0ef421b809e8f030f6c04f475b8372407c2d390728e5707d400a8a188c4700ec01c892d0b62236a22dc45b0a9a) (q (ReplayFast.packedGroup 6 0x27a1a6c00d0016001c99081bb059e22fc0dc905304fe22f43198046823723544658c9f0b4200340dd849b092a0d3408d88cd08f60b3c265c8cb037622fc32391b1227e0ae4836434d91aa232c64f85a10b3e1a8446984cb0196138445f8647069a18643128a4b11790d3624d85a103720d3495b863a89c306ec64244cb91a6126c46585a10c6a234430e8641069b46ec0dd914b059e41ec15c88be823700342d0849b092a232c27088d5193e001c0dd800b0cfe1a54990834d196623443208a19108e4bc410e82e1117a132c43b82cf13a619bc173906d093a046a265c49b099532ce46a88cb193e06ec6598647059e22fa659c1b905ea22f4006800b000e1a5499085a1093612544658c9f196622fc13f90532362274c25f8877234232de70487ec9967327c4e14cb1837610cc21a824c993f4c1406585a10cc6327c655c37b265d151e2a585471149327e9828c9f194705cc33886c6993f4c1406585a10cc6167c3508c9986b64cba0a6c14d262121362e785d1135d1c4e0dc87131f3e213488447318e62325e70185db0bb226c2358c6050d61292e0dc8a4a8d6305cc0dd8aa70d620924649c43b013d12c62588131025a2332648c6ef0dda26b2646c36b06ba1a82644c35f02a206725fdc34f06a62fea643c1b901024caa642c35b0595320e1b680ba938b060c25a89d3021222024dfc555013d26ee26082c1129505ae0b589c51376025c4df4c818aaa4b2a54ac37709e22a5408d4c7b89b6162429c4c75858e0b14041468b8d163422639ca79052a0a4c7674c678ca2363a629c00502ee0efa626ca4d17ae0f7c0c38a5f0422020402eccc700b930fe01283bc986b009c0f542cd859a020c13b812898570aec0ee4c1f879e16cc27e80488d7b1af420d40fd879e03f260acd4f178a0e9419d862e955f02cc55780b49827002428a4c0fa2060a5486e4c0da03a404414a8f7897eb02940d24b578b122fd25a8c3a901263d9a5a7cb57169e15242a58b50969f2d5c5a7855118992d5e2a3854d0a9e2d5a51ec03b14792fbe18486a097b70a4414b905085eb0cec17a49f981da03bc49948e3822627e44714bd593c23dfa0cfc6e9033d2f3e11a8f2c963f3e747f882931fa129e67798b1f1e1518be2b086c485eb0bd431782a28da30d6436847198e3229e2246c2f907f9072e0e5848c979713d42358d4f0ac2027a5e0c59109ad2ef607d83a0976b103404f4bb18b523a525d7c5c12446381491d846504a12eb633881630b7209ec10b475588562b020f3c4ad03cd0fbe254809e831309840c441398b4a3a5207bc3030a3a0fbc3e387cb0eaa487409c828501ee1c2a5b3c08725c20222275c59d0c71047e275811e809713040254b5d88ca11cc059473d8746058c23682508e6f006c71c4723886a0ff207ec3bf0b320ef204dc4d9077d01060208b811b2a38246998c851702365407e8da1035a06a439b873d0216026c6bb82c10c9636da04dc1a9190a06b439b873d02160ab43918041170236548fa83cd01351cde68580131702365439a83cf16cd01060d681af16ba32145d68baf0e7a087c39b8040975f34cc25a81ad035204325d6c1f1170236541e792a507422ea6236817697032e045aecbd701fa2d746d04b81990a03f46d08b8116bb12b45ae4b819a6606b40d483a307862e04658923b074a366c2018ba9268a04325d4c0fd1b4212d42638db70c2612446858509179d2e060d681af002230fa07ec1ad1a662e040d480fd1b2a043496487d924b21edc8a44b9188de0e825c0c0fd1b2a12fc69949fb80c627ea39bc0131a1503f61e780fc813706b40d781a919c248dc6be841d0462203404d8cd7015e35244dd40fd9a6603f48fa84b517020e8a07ecd7700922a5c6428d3309362e0425a83bf0776009420e8cd71a1606b40d581af0352004c07e87370e3a493c96480410136075c0854b81893606b40d48b80970b130464f8c989703327c0864b6796ce381a5bdc1f510812dde24d804896e710fc0d1480d88d220325b7c4bd08fd2db610f873c96bb36bc2d28da4968314245a04705830a1c125adce6f0b4a39ca120c02304812d6610082c503d1034e02f80d2966f146c28e916c966345e42d2917c965b16442234a0587822f44502479f84d6089a396c2ad15d5154e96985531bde027a182c31b04fe1cb43cf83049653140c992432f85b2041c08d42e3865e0b8a592c463013d2c8e280867c952f38245eb876507ae13cc49cc55b0d37128404f464b879e134c30983bf07760014024869b093100be01791850c96448c0028a968c97192c8bc903d000a24e425a84bf245a458a49cd03d12720ae48aa4b1789fa379a49cc64b22f2126c23f87d9259240f408781130fb247e481e800503ba07c47e1811512723a42325c02f230a40f4002849b094a192c8918a97855616a4867464b9f86455414a82b9171a1e243c587911d224b248fc8b6503ba3c040f883df08f22cdc0028add00b63d4408992c6805f00bc2569178805f40f424d8fc322aa192c8b18ddb0fb21f848fc8793152e00bc8914a9785722eec1418291219d00be54b8e9107be00ba3eec49b0fb92a5e23c80e90256001454b829116512a5e59b9155207a3f0c0028a9703e22c5c59190cf05061e241c5878b09360e8c8b191fb1b312a5e7e18b37207a2c9407f87370e6a1c743eb8cb51bb6) (ReplayFast.packedGroup 6 0x139c1b88309138a03143d78607145e28dc2d9811b0612271406287af001a414c82389ff032231942f3844489cf1914821437186122204517895105ce031427388bf0ae628dc4a185b90b6609ec08d89c50f5e001c0dc89b90a0e33144a38d9f0bce2444372844b06aa0df4047813f033200ac1b88766998b06e41d490130b5212bc82e4cb9a0a20aec83d4c9fa0da0aec8254a3782e61e024f2c0070376002c4f24a2f82e636b404f49e58496093413780b2938b05cc464c5a1146e197a3d7c9c513a621da184c1730612032c17583278de6027a184c11b06ce4cba171c5b908e216d2109c30925790476003800b064d03760dd80dd04950316465811b0b42031410986d9265e252c32f82e302390c9e06b80b08613496c7a540dd81ba001c0dd800b049a09b45ae8058823b40d410980c502361b64997894b023a257c465827f126a0c2409687a711550c2610980c502361b64997811d12be252c13f8935001a002c80087a702a5084e0dd82cf1296084c4cf8309064e181e95e82bb20850c9e109899f206a0c260dd82cf0c0d0b8e0818308842706ec167894b018a04744af88cb02360034005832705c61a444cd815d042604cc5ce42e38cca06ec167894b12be16844d087af126a18dc13f861f05c51ebe4d088cb03760b3c4a58103111619944af85a1001a002c66387a7132218d40a988ab0c3a04b45ce90ac864f031408e895f1196046c006800b064e1a443d788c90f4e054c4f288aa9193268433285a1119224d23d7c1bb059e252c4af88cb001a002c13f89350f4e054c455812d028d0c9e0dd82cf1296257c465800d0016266c0ae82130266051e7ff82bb20110316465811d12be0d2c0d4811b06fa0e3416a80cb133e0c9c44580c5126a0bc447481470f5e0c741908903134220a63ac85b4828f06ec12c8267123a051c4ce47af89e21bb40dc87af105228bc02340c5864e222c065899f0dda0e341be88cb023a257c1a5811b03760c6c64f82cf05d618fc36b88e90496247412c80c4993f0a24193888b0196267c08e895f023616844a589d30cbe09fc10986911342232631b8dca864f032c4cf811d12be046c2d081bb05da0bcc4a5865f126a09fc1098691134218dc30f905105c744c416091ba8427257c465800d0376002c4cd815d026642bc80182c12119047608e811b06c21a644cd86931342150c0dd867f042623244cf8b011296115c16482e305aa0bb449a888b064e13c40b24b01a57a168415682b90582197c8ad48c981964cbc303c9d30613160c4454213a57a0474465811b06c21a644cd88c90d2626840b985a11602252c4e982b90582222c84b915b0612197c06585050fda020c04f83e10426181c2db4b0183760b3c22b865105c6267c30f8934823b232c08d83610d32266c4648693134200342d0849905fa002c0dc903b206a403c80081551602186408e4b018b4206ec0dc90411602252c167865125a92c068209035257a168415682bb24e6410a464c12b025e0c3419988aa897316a4828411d8526487c49a879114961f7c065847f0c3a267a08dc5a1001a06ec2cf81b9193e0474464811b13460b3c4a582bb057a190c4cf80cb097224d417a86a10d3e0bf452585090c6212548148b01050912e60dd82cf12960af40dc82bb097132de2d3902a8237327c0dd82cf023519064b4864112c9138670c87a28237232408e92bd0576046c64f81730b4200342cf8cb3136a032c65c84fd0cfa28ac31886a11252138465f8cb71a3e4d1c50689c51102227c0768f7c997f12f42609036997316840068495196e12f426084e1206d32de81d84c7138a32dc8b044b9897240325cccb9905220a4c7f04b9997323e6258fc1b9163e303c0dc8291163d321649f86411275232664f811d119232e46424cbda18e32ee2d39154997312f426385a1001a06ec167904b196612544da84fd01964bfc33e4c859192047408d8c9f03760b3c6428cb3136a32dc4e29034996719043228954936b26d43238950990b06ec1679047143227144aa86410b06254250cc1bb208e0b0489644e1800e0efc28084e09193046c4d1811d193e28644d181bb059e252c321899f0196232408181b92022169c8264a1983760b3c4a586431b5a267a4dbc501074526660dd8cff1e852326092888a904b11d42f9411d823a327c8ad434d82e6283208ec11b193e0474412800d0b4212540dd82cf2086252c4e2917f097e45a4003834c904b327c265875a8d2b268c4cc847b1355132e15c92bc869b0efc28184e0865f0b3c4a0411d823a046c64f81bb03720b3c4a59043138a331c49489b721a904ee0a48c42823b046c64f9043037606e408181090572222c8618cc7097224d208dcc9f037606e433f88cb11aa046c46482cf117e0d4c32381cd108e08741a6813b099621dc4e984e705b20cbc08e9031203e07d414888b7117a0bc495b44cb993e235408d88c9069a04ec46581bb059e22fc3238cc7117a410c46581bb059e22fc32381b90572430c25cc29113e904ee17e88cb0cfe06ec16788bf06a6073442586470dd215c40068dcd20a6274c43b84ff09c2468425f84b90996347c6328c43029242bc8d485090d2a113c09d882511a50d3646588d5193e06ec16788bf0c8e046c46485a1001a001c005859f0d424c841a689d310ee331c45e827f22b513860b9800725a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197c06580530e5e1ade35b85928fdf06ec0dc8279009a085a35bc00725a606e406c80d701aa4c9c11486b68e5f014c00392d306da031436b87e30e5d1fa60dc889b13a228523f1c1bb0496093429e826d01a61ada397c053000e002c35c47298372268448584c912e91be606286d700a60db4003800b08ce11d435986b9816a164a35bc1b911d2235c47284c911c11ace0dd8271049518f60a086a68bff241c2e5890a8a9b0bdc17140c594720312274c1b910d2215c432886109930ea450a43c7820e0c22062c0c5019603761ec85b2818b014c1b681a100a631c41b6860509d2167c06e846308d64be42fb85b704da031206ec05318e20db430284e9001606e406e81e501060cf4043822883cb09ac139881108ca21ca06ec05318e20dd41b6860509d2079406e8143031e05cc1c3818081bb014c63883750c320db427280dc876b18142da85b304da119440843758c0a16442cf867d189e16d4066846504da17da06ec00b0116181468f812b00a613a42e9800725a6113c0dc867f01ba0f1c1ba84c9114a214444d872f0769132638c86b30ea620f4571886c86eb04ac2c8867f04aa0dcc1ba8083026a03341a184c90cfa18c45a786b71c3220d2274c59f08d20e5405185f689cb003400587ef0d22056a1e3c1b9135e21c44c083c712150ed650a8071076913264b3895911421ad447c44c3927a24bc47a86b511390c161a38304878f01c42e78a15076b3c6425e8f12872b06ec2cf846904de17da17dc2b70df10bbe0fa87e2832310ec003800b0b3e02d423a85f6823b10ec003800b047e036405a411ba34212fc8d840dd933a21a44d08e171156202451486b2819b18140dd81b90b6a16cc1f08216818b001c0dd81b90b6e085c2c1805680a706ec06284c909ca014c167875b0b061eba03ec0070376002c0dc826d042e2acc124405389ca032c003819125a6031408d81bb0db21b5c3288053019a037403e811d04a709b4125411d88d21194231844f0016167c33f8a37089a4b143488699023a233c46288d30b9640f208ec25305de04743f48912823b15cc0d48f2d0122245448b892509c60c8408e42ef8fd22482129c5730352218c430887110be138c190886d023b153437785cb1bf61ae203ec9e5146e01f4463891913121bbc12e811d0fd2219208ec94712320d3c0d48007037202f413c896b027e020c271802b009a0c6444384e905b2490a03ec9e5146e113c00381b9023a05ac2398279027e020c015804d0632094c04b8911122a21f427183c700fa13a2129c8bf1176233c43b834f04ba17640d682d924d505ae0b588bb012a214a08ec1bb0016167c7988f2b1e6e0ea42108bcf1e66245423583fc81bb064400392d309ca046c36c86d70ca2014c06680dd023a28d20b5c0970126216208ec4e50322001c969811b0dae194402986d9019a375a06ec7ed1bae001c0dd800b0b3e16dc5ae846508d609341fe80dd04a605ac08e80390cf221942ec886c823b06ec7268e53023a39520b5c1bb05de05ac7954253837606e4816901b03ea396206ec1bb049a22dc42a88ed11ca23642ec80931e6d03360dd800b0b3e119c236847508e227941fe80cd0fda16b406e803d1c9a394c72a8e59023b108417d40dd91c621e2066c475000e0ed2029c11b09ca194436b86d9000e064496980c50f5e1fb401580dd023a0e54029804d0b5a18f445d88c310a6233c27180cd118e17641d480951ec90336377825b035e113c00680070376002c2cf867f08c6113446292c50d221a6446993210a9a172c19086b9107a20fc53f880b0ff603342ff84c304a518f6227800b0b3e06a42b981091222253c4a1885d0dde138c0488a250e5229fc3e987f50c7a251c231844d128a4b142a6869112a518f62ec842e872b0474015844f000e32fc3808a0b021224444a78a1900b2250c23484e3128e0f1c31e8394943311cc232885d128e02442ec87e2941706ec005859f117e22ec0eb85b708e611942358853118e0ff45054701800e11d4238805889cb064408d85a114322ab462184c9000e06449698591018a06ec16787af05c60bdc941802b00a601342728109128621742d9846716a2251a272c4e5117e234446182db0b66113c23388c707521c02556c0070322046c0058aac997f237408488b6955b2d7451b836b155a17a42d94c438992410c0c8811b0b42286636c8a18955b16840dd86e50496115c32f4a37800e002c05884690175286632f932f05d60b8a272c4e509c625ca273c4650b65132631f800703224b4c062811b0b4200340dd82cf09ce11e468f8c43092a1a6426487af098e28dc5568a19215222fc4a0812d113d2ab615e88bf1282227c0969098946f4b8c1c28cc0899318fc26492bd057640d2264c1bb059e001c00588bf128213244a38d9f08d2244442e80b10fd3024479644c9917e0d2c0dd84c91e5a025c51b44c9917e15cc003800b011e2d740cc89430ece138c1d487e90991139e31f81bb059e001c0c892d3018a273c2738cbf207528de049891110ba0dac137c26f0491139e003819125a603144dd84c722c106460c884e714034c944dc49ff83e221024e7c9cf13fe44dc25f913e93ff1304263913285830aec16089fe89cf06440b983718a06027a184c1bb139e28043ad4191823605cc0038191077e0f5455641918612271406287af06e2) (ReplayFast.packedGroup 6 0x1b1c27181c10d45208e41185a101960bc431c80c302e6027c41ac4fb0b65208e06585b48b9b223c43d85cd11251fd6389809e8fcf03e445488888e5f032c2dc471389f616e2261c4c30d73030c0b9809f01961bca261c37d00a6130c5fa86b889cb182427246b9800e0f0402980c305e2130c35c82eb0b42032c32f837d02e6027c0d081a51a3e034451d82510daa1e7438985a70e5d1f8e5ed8f7e8e5f06ec0dc8c0d0e5e42dc4dd90dc8e5f06e460681bb163e1cbc4dd8f928f3b06ec49a89290582273a397c1bb0372303c60682951376430235cc38d042a0392272c59f0bee001c1df85a10cbe1ad439886b889870bc417585a10196197c0dc8385071a089c1be80c300a6002c04284e5034a1cbc19684c30d6a3c642d38ef48e5f032c1be81730b421e7420d802d0dca318c394c2510c71139600581b9070a0e34113808506fa030c029817309ca106c58381a089cb002c0dc8385071a089c04285a10196197c029859f065a0ff426186b510463c42261c5a1037219fc351812b09ca130c31b8c7314f21f9c77440c39472030a271c38506fa16842cf86a10d3e054418644c983724912061c0c3091b11cc5c840c5818a221a0e6c7530bf1030e0e6846b01861324065800b091a138c04284e70ae316dc0d9c5a10b3e06cc13986a1067e020a273c1b924cd138e23584630186014c0b9800700161d4c27180b5033a0dec14044e380a6030c27384e2891b073423580530186139c24684e384a616da246c053000e4b4c06184e7039a118c235848d037208a42748173001602d4271806d0fd21d4c0bf837b0339138e398890d1206241c47f88fb11e615c413489d5012a2a0a246c5b704a61cc478141cd80a6030c26484e7019616442d081b90cfe1cbc331867d0fc608a43fa832d1e0606e400392d304520cb42468a15089e1ca439884651e0220d44d8899d10da25c44be894f17f622bc3748571035e138c0e6854f13c520d62e789830bae245a394c1bb0016167c12686f9011e0ff477f842110ca26244bb85cf1be912362d08663121a240c48388f70c8e3c7439485d50df223fa196c32d091a23f23fac1730b42167c3a9817f0d7e0ccc35047e3800e002c0dc8089010e0cf43a9822706fe09cc135819d0b6e119405a4779895616da3a9c5a10b3e050c0a086a88e5f014c26480cb06ca4cba37cc1bb0e5d139e0dd859f0bea17cc21d836908ca092413685b68993030c2cf84c909ce17ca264c0c300a6168432d84c90da61ad48c684e70df21cc2397c0af04991ca648689070bae23ca37cc2530b691b4e0dd83651a791ad635a89b5133d1ae60dc91b92222473c7fc86b7852249c2264c4770186014c00385b515e206ec2cf81b90b6611942f98253099206941be837f042d1ad665989a30c86252a129c1bb06d2094a348c2e715291326003800b09ce02d2062c1b911162214264887a8187031406186510df2037231ec00d00161a44349815a8bff226c47a80ed10f51236196848d113511de23985b28187014c1b6800d0016030c348869308ee056c0d0432d8bfe01b419645ff90a201c445245d190ba09fc42f4477818a11dc06145cb82e618b436344778b42197c1a08ca28187031436b805306da030c0e08dd108ee05cc2e580d502f5172e0b9800b0b9602240bd45cb82e6001c0dd800b08c602d41258487870e0a0223bc053038205cc52841c18b42167c0a1863c81871be400581b9018607c423b81c10452375c04341c18df2030c0f881c108ca16da196c48d10c50cae42685fe838319fc02980c50dae1be406184770016022c00392d30b3e06e41fe8487078611cc3fa81c110a2226c45388b3142a01c41958eff084620d20e0c59f00160ff43fa808b0372123441f859f00160ff43fa848d011606e41968a151dfe174478a8ef1084207043d9432d8b3e002c1fe87f5011619fc1968856891b1d4c0398856890f1be46da80c288ef07c413ac46b0b6d030e00580c30d321684062865f0df21b5c029836d000e4b4c33f827508c611ac23787e30d71116e13985b6889b06e41148729131909d600685a10932032c00392d3089e002c0dc82750116172c226886312fa25e44c088a512f61b4c37785cd0ea6159c50a8f13096e121a226c0cb0016022c2e5859f258a00342d08499000e4b4c2468477089a023c41e889b1166098442680710656116a23bc0cb0016022c2e5859f258a11dc2d888e5113223ac1f387531dfd172e23984690d6d1236436887110a221ac42b85cb00e63bfc35a85191e25030e2d080c50cbe1be436b8053000e4b4c0b9800b0b3e19fc061847308ca11ac24680870fea1de4196c1b904520cb444d88a7142a2134038872e865b06e41148753065a20fe485898d142a2134397432d837208a40dd832d011e09346e8812b0d6a23fc04a88f28feb06e400580870452218c4be89771302229436985cd0ea62854397ceff08423c52061c5a10b3e1a9c37c80c50dae001c9698053001606e433f872f08c611a404382290fea023c061886312fa260445286d30b9a1d4c78040c38372002c04382290ef220fc44d80c3116601c441a483f837208a441ec753065a242c4268f00865b06e41148753065a20d448385cb1e0120d6130884d08b51de60dc822910da21c442888570b961de2404c857007621ea3facdd10a621132397c5a1018a)) (q (ReplayFast.packedGroup 6 0x30c0b9809f001a001c6f783b302d901ce02980730ea60db40e680c5067a020c13981c10eb2030c0b9809f01a614042db40d380a601cc3a9836d039a031419e808304e620a40e04073818a030c0b9809f039a014c2d081b901a6063c28084fb259e18e407c80730c52208c2b185930d6901ce07c80c302e6027c0c7807307aa112a07cc0c302e6027c0c784fb0b4214040e680c50372034c967863900a606ec0cd82c9036603e42b18abd0dca1ad20d5c4ab0b71063e0e680c3000e0efc02981bb0612066c16489c5018a073400380d300e6014c1df8309014a015c255819b0b6e153c2f386e481a7030c0b9809f0a06034a062c0c302e6027c00380c507aa0efa062c0c5018605cc04f81cd0b4206e40c785030a0213ec07c804705421afc31a40f983760734029830903360b2468f85a10c7203e20c7c1bb039a014c062830903360b2406189c5018a01cc0298309014a030c0b9809f1b52063a0c4c00700ae002c04281bb035608fc0c4879d0fce27d476a4189913e23dc4a1894910ba117c077854b00760622184c0730186003400584470a622b7a0c7c053031e073441186b501a6001c02b86d4853b21d443d806d109d08fe0d58ee11c52045476e418f80a601cc1b6818e836707342d081bb260a1b64164865e81a7030c50040c5818605cc04f81cd00a616840e080d3018a141427f89c7031b18e436340c580a61d4c2c980c302e6027c06284fb0a02014c3a9836d039a034c04182550282050c0398d1f025616840dd867f014a02bc164865f0dca2af42f38343192205940c681b311150636173818d078e240c4af831d068e13820c6c94b11ee2504488894f129a21744a4831d0692159c29f8461031906ce2d0865f11022c0418441ab8376222c4408835139d05960d78164818b014c3a9836d039a034c0e08073018605cc04f81bb059203141b685a109fa2c5c0c7c6e50bce16ca062c0c302e6027c062850682cb06b442740d386820702039c0c302e6027c6d68072818b030c0b9809f02e619dc36340738376014c272819b039a0b245838d1f0256030c0b9809f09be19fc0d581b3018a1d4c0b2808301a6198435e8073133e22ac4d1898512061d0c4bc41658b42167c35f8bee818b06cc0d586190b4206ec02984e503360734164865f000e0f0468f80c302e6027c26f81b90cfe1b9411f8083031e0c6435f81430c6a13fc27d829d042e180c06287e9089a15441a182e702c90a7606181ab0b42014c272819b039a06ec164865f0dca08fc04186bf0c6a05cc3fa41b3835616840dd805309ca066c0e682c90cbe06cc372823f01060cfc19b86368367014c272819b039a06cc2a785b4835716840dd805309ca066c0e682c90cbe001c1e08d1f018605cc04f84df0b3e19fc14e86b5035611442a785f30a7a1cc48e789bd20ed153e2d0859f0eb209dc09a86a088a31ad422841ab8376014c272819b039a0b2414e86b5018605cc04f84df0cfe06ac228c99f1296268c4c282db06a615d453d41ab80a60a743a981bb09ca066c0e682c9160e347c09580c302e6027c33f80730836034c40193270de501ce00383c10376168432f89cf0d6a137c005808b107e1e8419680a303562424458807312fd06ae005808b000e0f040dd89cf0f42137c37682db109a23fc44d88f311fa24342ba81ab069e176c228854f16fd213600383c10372285442689d10a060f1c43a484d83560ca40398977122e260c2ba834f0bb6095c0cf483f92a2251c4aa889f11ee25143a1c6ed0aea11443a1429d8372011c14e483585821e8677082b91e19147e12b87a089c70ae408d43438b42197c0dd899f12a2273c1608b0120850a7614e80c302e6027c1a185030b650d0e2728053033606ec0e682c9107e070400383c11a3e030c0b9809f106a03e62d0865f01f10a7602981cd09ca066c2d081bb0592197c372883f038208fc09a80830686001c1e08d1f018605cc04f81b91c1a08a490984ab0b724aac27d80f989c6147c07c423f800e002c2cf823f053920fe0b9863d06821b1a272c0530b26139238ac235257913960618173013e139433993048c671f9c4fc887e89cb1c540298753018605cc04f81cd0b42167c0dc8823034a28841bd837f06d21a84594883f09ca18cc15144e5818605cc04f84fb09fa167c2fd84e4907f05cc04f85a103720a841d18501107b18e42b1482383764baa38ac053018607340dd863f25d628bc35a46d38c7e141436986b4839b030c0b981cd06e2073417b872e8d7300f442a89f710f1188644488e70072219a2b1c5a10cbe03e42b1889110fe222444086210fce1c522b1c56312a224a44a4862101ea3fea2b1c1bb0372041c8188bd513fa27e444e40f9933e252c4c889350c4203e438a451f878e254449489490c4203d47f08f87098e3fea271c5a10cbe06ec445889110fe222444089cf0c4219148e891e9097e32e2261d05f13fa49c20e6c0cb071a0df4061805302e6001c005867f0986208c3048629039a38342f386b9013e0bac17885af09be06842c9812b1a3e050c58380b50ac6138c0d6851f0d6e20f228fc951129a2514376851f128d1ade00383c10376273c0dc82c1020e417c80f90530d6e2f52271c0070782222c442888711020ea45809036839b014c0e684e2907b267c4cd898512f21bb428f482389860e1402981731046) (q (ReplayFast.packedGroup 6 0x1b3c4688643117d021e3b68173001606e404f808708da2a4c62d408782e6027c01e8053000e06ec005859f09ce021c0b5846301660e6c2fb92f9019608942b840878eda139c029800b0372021c19e822704e606ac0a682250b6905362d0859f0d3e053435041ab801606e43b68087067a089c0b981e5013d05ae02984f502d50676231844b031f134404f416b82e6286a048c16b118e2194048891881f3230442f8091122503667ba85a91e7d00f601e80d900a603e40038173091a063a07cc0d901f2322401e81730016047404f846f0356022c0a1819d1ba20dec2ac41ab81b206ac273819c835700f40d5800700a605cc08e809f08e60ef407c852f09ad06ae0b98053007a11a40d8418f813e13e40c740f981f203642c940f98b3e03e40b985a10d52047404f803d08ea11cc0d58135019616ca0d5c47508e609e42db418f81c2037c13c820a831b06ec137411d9b0e014a07cc0d90b42167c0ce8dd106be1aa206cc0531b0e00f40b9809f08e611d406c80d701f1021611285b2807b02140298173007a13e404f8309000e002c2d982e308ce18141de825309ae02d40c740858b0600f2036c64f09b500f6184805302e616842cf81b9007a01b419c8085019613dc17d82f5013e1c6c350836d044a374408e8082810b0c24003805700da4a6c97a406d807a0c2402981730b4201b41a080850ea606ac6a2818d06da13dc14e41ab807a01b41a081730d8e014c01e806d07120d0418481730c5a060400581ab25f202220d5c7590b65021601e85f900db00f418481c100a605cc2d0859f02f6283435381cb074100f6003830900ae014c0b9800b037200f4043808500da09dc2368227013e0e1427b81aa80db116c03640b98b4206e431a8046811b023405c41b388ce11b41fe406d800e06ca01ec06d007a001c18481b380ae03e60dd81b90b66032c9ae406d8612014c0b9806d09e6027c23683a080db0c241d1403d807a001c184805302e6002c1bf819d00da09ec13880b508ce027c061c4f70b7101b601e83871a46014c1bf819d061205cc2d0859f0b6613dc04f811d044a1a84363862d074500f6003830900ae030c0dd81b9025606cc06582fb01f22204427887510fe0b5c1928305043209840368319007a21e42d6821704da223c1c3887d0dde0d3c3fb82ff047e172c2e6430581f206e4114887a81f30c240d982fb00a6030c07c83050cc20ca433880cb000e015c1a187590ef10d0e0038057037223ec47a88090bd90ca602984f7019628ac6a284d8860b014c27b80cb06121684327836d142e089431e8437136618ea17dc05309ee032c0dc804705ea0a84318866106f6351414ec64f044a10dc26a40f982e613dc04f844f0196001c02b8165053a24b4494889d10b603e416c806d18ee0bea14ec0cb0256001c02b829d060a228c0368860860b05cc27b809f04320cb4231846d06460b7c227816509ca13bc182803b00da3a2495e89ed114e22bc15b82bb0c9e4b4445a4305864604ac428886d10ca03b43778fbb0ba2054443585450ad24bb40b7429d86460b7c0038057037606e418284e5063200fc01d885510a2085c076825505390c660dc8e891c3e0a4470e430586460b7c0dd8943114621840768261053b329c7dd8ed1056e1fda0d9c0070612015c06181bb06320f1c19492f304f60e14178822b089a06cc4b988851286228c430892d00da03b47dd85071da106ce061830906320f1c194800700ae4bcc178827b070a08ac22681b3112221bc45883431276098452041b38186001c18480570cfe04ac18c83c706524bcc16a82f104f60e14115844d09ca059437684ed09c214d4427829d10fe0984182888302a2223454088950c7a06cc30f88928a6b00ec428885b01da3eec95e850785720aec34844e59102217444f892901da1bda270d2bd1d1213b4376816508a2213c43a845f05f5114615c82bb167511360038057037606e447b890911f617fc47a887b101238d471b8e3b05260ae43ae4329800e015c0b281b911de2374470887910aa226437682e70076117c17d822911ad0bee0dd832904c201b40678e2105f638921e3c30924fd0d0e0dc886f116201b41148908863316cc184c05302e613d44e0423f8fce18cc44e42258c9e1b920e6c3e1013d06ce449871910e9063e2d0859f2582164c5108cf8818b06ec1b4824a8187014c0b980070376002c5f3836508ae0b3c06180fb09ea027c1c78473049602d2061c05303760b3c1b282c905d6194c2dc4073800e10e41de405381860314039805302e616842cf92c10d462d140c48441169506262cf86a313be0682061c073018605cc04f80530b4200342cf8495094e06843518b4506f62cf20becb99233e05f486c416d8372011c445889110fe221444988870c3e0ea45cc919e81f300ac01f803b11b6216c13c9326818b014c0618173013e01cc5a2859f0b421a8c35081a106f60dfc1b286a9018a003407c8c6502da4c3c64081890cc60a0400581b9010e08941968f0683131a8c2d0866302e6002c0dc86d30d6a140427e82f505022d9c112832d031105b635185a103420d94331836906fe05cc04f86090e6246346d686b481f3014c03986a30b4206842cf8b450d520dec35080c302e6027c006853502da129c36340d3928e24442ed8954818b167c2d0805300e61a8c5a286a92582) (ReplayFast.packedGroup 6 0x14c006800700160a9c0d9846d164a0bfa0d9c1730016167c5de83fc80e7013c0298173001a002c2cf807304c60a9c04f82fb0366248217dc173013e17f4182891901f610c417d43058bfa05cc04f80070016167c20e83fd05ff11ac1de82fb82c61352131c08700e623cc08e803d02e6001c04f8a3704c611cc237847508d2245c4908919077a173c0d682fb238a10948df42fb8856108c8ed4263946e001c2d58cd508d62464112c091077a06b67a68f5308423d3a039c11d03e2013c043803d00a612d40b985a1000e06ec005859f03720934136814d04960dec1be8c8d013e2d7403980d7016610746128bff164a16cc0448a2b05ea060419681ad07264af208ec1730d3604720d6c1b9142a157c76b411d823a05cc202809e823b00f40298173000e06ec00586db0dae027c08e826d04922d7403984da823b05cc04f881102e6014c04f80c381f60e7a027c04f023a030c36b81ad071a0bea0d6c11d009e00f402981730db61b5c13140c381860474027803d044a06b212fc25f0aba187449d42fb82e60dd404f426f873e027a112c173000e002c2cf809f05de08940dd826e85df10ec412816684df0d7444b41ad809e00f40298173013e06b41bd83870d6209ba16bc00d0b420002165c497262d09be2c8817304c7001c0dd800b0b3e098c21b84da84c703ec27a8227013e02cc23882490bed030e0b98053018613d404f859f001603ec2388007009e0e3c01e8b5d0bee290c1ba425f8c4a157212bc00700b21c0406b8394844b17d40e0c4670bf506b60b981ac8187014c061804f02e621cc04f419f837610dc26882ce809f014c0b9804f0b0a067c17581c1013e072e27a85b88383067c02782eb00a61614171419f80a6013c6f581bb08ae067a0d6c5a10b3e2cf20cfc19f02e6167c2d0804f01060d6c59e41ab8af206620cfccab009d022e0dd80a70499013e0b98053009e03ec04583a082d71c54763414d837606e4136821706fa092a06cc09f09a21112045c053009e05cc07d8594809f00f40b985a10b3e013c4f2837b0d8e3232027c00b007a001c05d804f0115023610982931ea902160dc8f3a809f0214583800b007a001c05d805302e6024402781c1044e0ef2027c03d041606e4027827f01b1013e01e820b0122021400580070176021c02788bb1232244c1a8816b033e053404682d505ae292c14e419f810e23cc12a825f04c604d446c8921042a1dfa0b5c03d12320244583805302e6001c0dc842b084a089c1de81cb21c9053647981b906460366023829c811b00f445d85770352014c0b9867f033e249c5d386930d32193c1138925123e248c48a86eb0a86114c27687ac809f00f41058085010e1c541a7808d009e22e412b80d9116e075c95e40d9810e00f445c80910cfe09e409a82d501960bdc17888d110ee0a7437681ad09e20c8c3d18427259a4bc40a688d5174e1a4c31f883b11a5013e38a803d04160244042800b000e02ec043809711fe013c06c8135019616d410a847701c5036638a8091037606e413c8ad711ca0a740eb81bf217d013e0dd877f04fa04d406582150b72239402781d7110e040c816408d81b22302042c03d010a0234620809081b3025c4ad408d801600f400380bb011706e47aa85a91e750216045800b007a001c05d808703720214046826f044a03640b581ab1232251c13f92bd1262075c17888e484df002c01e800701763d2a112c08b010a0234005803d000e02ec04381b91ea605ac0d588c7128e09fc79c8931025a0a8c19c88a6835732440d588cf135a241c4a78921035215dc1a882db063a095c1bc92bd0ed60ae40cc41ab83721764488827f008e243a0b5c963122617644ad408d801600f400380bb00a606e40658a170e620362042c08b007a014c0b98091044e021404680cb142e0dbc2db8279010502360b98053007a024411385b2810b05cc029808b007a024411385a10b3e0dec046833b010a1a82046c38502e6014c045803d0122089c2d0859f0b6613dc50b809f0d421cc4354808d068206aa045c00b007a001c05d808700a605ac13782cb0e620d84112830d070e0ccc04582ef0dce16ca177c00b0116001c05d8091065a3b1a165c00b000e02ec0dc834d01164c34048832d1d9616a4762426f82d6014c0b9826f04e7361c04f426f88da1cc41b0822525f105ae137800702d6002c01e80bb00a609cc048846f02ed0a764878931012e22f2137c16b074106ae054826082d7021c01e826f070e0ccc0b581aa84df014c01e8087061a0dfc137427383720362137c4f502e60a0450d81aa84c308fc7e241ab8016001c05d808b0dce02441968ec8810f014c0b980870356089e27a8473013d082e45f8947012e24420e0cdbd042624620d5c76d010e02041d0408780a6021c27a84f7000e13e402b85b909ea13dc25585b3070a1d02043c1b9010e1d6419f81ab0f3e07020f2c5a922cd072e2d491c2838305cc2cf81b90bea03040f282268357014c043875902e606ac07d81b9067e16dc13982268357021c19f8759007a05cc00381bb001606e4059824d012206ac3988f3f1e923d84273822715960e34139812905963ddc15d885d129e0bbc46e41ab810e1d6402981ab038216ca0d5c173010e027c19f875907c206ac02984ab0b6a07062738224835706e41c6822682cf324c059414d82ce)))) (q (q (ReplayFast.packedGroup 6 0xf40dc82990c7a0c54114925c852f198401e807b068e03b4161830d052e266c08c9153097e40d21a3c0ed0232198484b851b22a50cf66d68b60861b167c0058401007a05cc2d0800703761d4491483bf0426093417c891f12262d8434386df124d0b0e2cf8173001603b420080fb258a05da14bc0ed0232198401e807b215215d48cc851b12c104662d0800d0016167c1c0849881db03b401e81730b42003408c858f01f614e424b826f89e609ba08cc03d00f614ec33091510d52258434c85a70c7903b68a886931d12198401e807b02e6001c14b853b0d521a644b0898701da266c1e08575075225bc1ec8780822f05cc08c40ed8cc21aa40b986b11f76045c49b80ed115a0a041c38385067a4c9c48281bf11d503b60768ae51119045e01e807b12c219840b9811702330e8c1d284f51435045e30c803d02e6001c25792df0c62195c44689a71352045408c81170d0626ac415894d013e0d1c18684d50c7e19ac38b82c2852f198401e81730b4200340dc8001095a011c3528699052e3eea363c6bf117a24d443f810520691afe3e086988d4f06e4023800d000e002c495932112be4cb40828f7f17b64042349c661007a01ec34c86a522a21a9c354869312c11aa628b851d21551a4e34986990d4a454435386610d52261c8a98c29007a266c704857507520f7c4b746b18cc206e402387c1126e1aa628b851d21391a9e330803d02e600340dc81e71f76011c14bc2970f8224dc34286c112790a5e330803d00f62584495851d052e42b2352c03d02e614e2350c1b9008e00f403d857502fa24aa34fc5a91fad1a660dc90c68d2706e4863869180363eea344c1730016167c702841324460ffc07583dd0b9d19d62d391b68cc300f48db803d0372169c871463da2aa30b484f46339f82006c86643b18982001400491fb259247e41d8841d006518a602486258806126c1f6861da4fa052a1a1c2930685092e1358d750495180e0318b668bff039c95d8bf08bdf0c0c14245d187b20e722e7c435013d17361bc92028b973d3c11a911e8b3b11d405a45958b7e0ff41ff84330641162e01e8a308b0b156c507414982921cca2c0c4a5064115f62be86c50676074a2bad14f16d642622b8c709066f0cdc1154569895a183c24840ab814a02ac02b456785721e222afcdad09e10bfe01082fe8ab3104c03480e715f909de13b85ba8aa313cc1f743cb899a13842a883cb0741154626684e107de0e922a7c0fb1c0902b605693308a970df410b4543813e14f625484188a6b30dc5b68cb48a4320643a28c368967162c2c884b30a0f0f2c1d144f1879e0c92273cc13188a0b4462b40e5955e039469d837f19ed139601e858089c310445da44d780ce1c8a21ed2d3087a0efa268c5a7213d12ae0e3870a891b120c9038c3688fb005c00c80111c69022676380891e7510f61ea809e80c30f3c1d185bf087a018223bc29f010511c61e782a688b70e8c9a483a082df05bc599875e88a71ed43ed9148889b12f43fc4445802610fe25e849d17c910de25e86f4884f4bfc0f384b516810fde11a86a516e10f3625f8110878f00f436643b589f226fa026c2f7009a4a0a040c0810f290e7e03280ba83c30bac0f042098b3a082433a865f0b720e6e27a84d6872b082433a85b50b3e16745ac874916f108b65f9870b0f760ec404b8a2c815b001400484132476381411680ad0eca37bc1e5843f17be027a116c005045a0fdc502438f88561eca1c4c18517090de6004923b1c0a0dd63df84fb013d0d7e2f78ee486bb2d7c40c88150e8a0d36334810e821b061408a8c3324b204321a1c3030d5a14743444101802604021a0c3cd16a90cfe2098b8886731074043432d98661ce407f43298b7235742d943259b1a16ca191cbed140e00e454543218a42027a18ec67116c60b62188c4fb06210c662aa8538862b3b8c77d83031e11078613681e1042d0c362508bd086131844563408d86421eaa042c08d0109051e5ce8146860b140453a42ff879a2be212fc49b04bd03361da80cc83570d640d5427596ae09d217dc5790da10b663058bb8854f110c61f42758aaa2c92131c4fb143907de5c08d9483db07d40fb41e98ce2182c31a833b1789078e0f681e303d1089600280fc83671cf41d040358fc200d4385416b8b4e00ba08ec2911e7d021e0028009048a02ea01ac01500263e5401a8037800a0aaa01ac7d9097e004c7d4801323f24b248fd800500120ebc1d88037006a10740ee81db021a0ae41188183012e02ec7904073880e2f82029c00700ae022c2f585b2809f0b641738950807b014c01e804f09ee168427986390c6a1afc27a81b925360a8201ec173013e00f42d5846d04e900f60398231023a00f40b9800b0b3e027c51b8087062a14240b58085035b169c7a8416b801a002c153804f00a612d438a80c322f60fe400c8baf1e05030e38a81b921a1021e0b9809f00a6030c043408984363d42043c1ad007a01cc1188173013e28dc043811d00a6002c0d983c3044e11ac0488089010a08940b585d911fe25ac0388976844b3dbc7b587e51e0506ce029804f035a001c1de85fd0746315c0b1847c835b00f40398173013e047402981b3044a06b42d783a0835b08c451b8173119e2ef40038989012e2f440d64225846228dc0038cd508da11ac2378225131106ce0278173013e) (q (ReplayFast.packedGroup 6 0x4b04463407d812603b4000803d0016167c0dc83fd080201f4186840f04520c5431e88ff04362e843b7418d8aae3d6203ec59f00161004076807d0619022600085a10cc6159404484cb1295022625f84c722fd01f62cf800b07fa024c076803d000e06ec2c8840f08da11ac1de8575011209345218d650be60dac03e8257250502260c681b90452024c2cf85f711e6152c2158088831b06e411480930b3e08c42fb854b085617640448906812703b401e807b0016167c0dc895b03b20ff4200809312260a64186840f031a0fc2186c03d02e616840068537267a027a0c6c219000e0f04005859f07fa06e4207846f08d60634274429983720ed4207846f0452217c47c818d812a0222049c59f0016076420083fd007a01ec4ad80ed037606e41268aa90f3e23e404985f3061a11b41da4093801a002c01e807b000e359499081730b4206e41b58537031a4cf442f829901260222186c03d00f6257c006800b000e359499080010b420e0c4a086630212181a0ecc03d02e614e4006800b007a01ec00392c12642256c076817312c20c3427c81d9013e12144898097094e1b7c32784b107ce4be44ac44b18376172c7b544a782e613e4408809e890b00f45218a7106d6193c03e82e283b303b418684f9007a01ec006800b000e4b0499081d914860492186c00d2582168424c830c870706ec2cf824d1552290c1c185f283b300f403d895b0b3e244c2fd8993012e3d4a076c0ed007a01ec0b9800d000e002c24284a7265a0764140c53912c10766006800b007a01ec96080072642256c0ec8913012e3d6479c851d1e9d0766284800d001600f403d92c1000e4c840b981bb155213544a081030502000400681bb200e051c794842303b24012140c4b1050222822cac03d2072400428e9044894f121496080ed000200f400684a70a1215942ca84d5257a0ae44a388bf0266426c79c90a708461a1c2ba895503b229c226ac1bb09a916562b2800d0b42142424c92c1000200f42cf92bd0572165418186871e72082c41585fb124e1c5485045958aca000495e82b90a124b0401e800d037645dc7ac90a7041604cc16788c703b2108c2ba4565800200f480083032089129e96080ed094e3cb43528987119a024c4358565012e247a2b2c1bb0b3e09342b286f10319159652181bb1552000401e807b037209c41c18249266e27c2253c0ed007a05cc29c84a68aaf0c0c79c454b800200f48508303231d135622b8b7c894f1214960803d0b4200340dd859f0932261c44688cd0206253422b882b16fa26ac2fd891f012e176c7a9448581da4b04186c03d0a7601ec18683a8882b00f403d853b075325841c0c03d07021fac8534381966e00f42b2430d807a14ec000830d060645dc8c090451eb214640c288cc861b4af401e853b000206ec84e90a72002426c79c85170572261c466894d012e115c20a42d78d6a410a076c03d0016167c076840102e614da161c9d305721ebc55840ed8b3e002c1fe80ed09c10a5e2d38eaa81db167c0058401007a168400680ed094e125427b86390c6a0cec2ab40ed800e1f341de803d00de15d42c880010b4200340dd81b9008e03b424a927109fa09fc13182cf08ae196c1b382c905d6016c96c86b90bd9098e480894681db1f346b9406f800e1f341de859f00161004000803d00f600340dd81b912ae4cb44ad806f008e1a8449583a912be1214267895d059e03d44fa894080df1644000803d00f6168400681bb094e125457f895d09ee0b3c31a89410bf227d407788a0800300f403d81730b420034005859f01da0a5c16b8231000201bc109826307fa17dc2fd846d1ba2027c29b82c3267a125425386a684c70b5c037821300020a5c076803d02e61684006800b03724c6429b8595092a4cf425392c1008e1b1a037c29701da00f40b985a1001a14dc13185cf267a06e4000829702e600f429b80ed04c6173c00685a1092a129c023830d263201ec003800b070202ac052860302f601bc4ac8957265a217c4958a3d114101be0b98001052e00f429b80ed04c6173c98c860302f606e400685a1092a129c02386bf062a24bc44e806f10b50e060dc8001052e05cc01e853701da098c2e7800d0b421254253804709fa11045b086df03760b3c35a86bf13ae414a131c001001a168414b8173007a0b5c1188537092a03b42cf875100f6001c00583fd016a0b0c131846f12ae256c4af809f0752129c3504375800e06ec00581b9262a015c2a5427d800e002c1bf827d26290b5e01e829706ea05cc29b848505ad0dd601e807b06ea244c14b80ed02e61684006838109aa32c429b8553a682027a26ac03d00f60dd4076800b0b3e0ff40dc8413045223e4863915504363bea1f8c22911f10e0601e807b06ea244c14b80ed02e61684006800b0b3e0e045cb87f30bd214dc1fe849504c616ca1c0c03d00f60dd44af85a10cb619048ad408b800e16cc2dc85eb029a022c02b400182e60a5c2d0803d0a6e00340004375852e00f40b985a1001a14dc1ba8001890a00021bac29702e600f429b80ed0b420034005859f092a0b0c1fe834787420c36005859f08ca0dd2161c03d000e0a5c0b98537001a168424a85530aea1a6407681b907e2098c1868299058618f418a822904362752186c03d000e0a5c00685a1092a154c2ba81b9094e011c35f92708587) (ReplayFast.packedGroup 6 0x24e01e807b00e2165c4b4806f0b3e024c2fd807d08821a944b0856b122605cc0c8809f09be0d5c2fa85d300024af415d82af03ae49bc46f88470b5a4bc43368964812701c403e80af0146024a038c03d00f601c44b48a71007a01ec0388969001a002c003932100de01f40008173122602ec0588a370882179c06086a51b1e1b844b184df12c225041be837f04ba15b426580d9807a01ec4a0891306aa01bc2e9807d011e00040068007001606e40cc87670ed208743c28239055e075c46f87ef027e1d8c9964071807a01ec0dd8071065e002c01e807b000e1b24037807d02e6167c323864312be259427b82ef013d01c6006800b007a01ec003932106b215e403785d300fa023c00081bb24de212c3b581ab059e132c4a0406f807a01ec03880d902062504097806e8207040c03e412f81b201c403e85a101f2198c081c0a900fd03e601e800700161b8c3f98c8281b301c403e803d02e6168406c80f90cc62e5c371836d146e232207cc03d00f603644a0806f80de181c00040d980e202a401e80710b4203644e18b6101db032c99740d9807a01ec038895f001a002c00393210ae601bc03e808f03760d141bd837d06ce0d8c0cc891314e61dac42582cf12d21ba44af8573035200f40b985a1037218fc5b0926f0bae258c2d682d911be0a8c36182591256099416e406f807a01ec03885a1001a01bc352858f075102a60dd82cf0b421a8c1b2865b01960b2203fc007001602a405d406f807a05cc005859f00de01fc29b840081530d8c4f2407f837600f403d8001257a0ae44a082cf00e201f40b985a10b9e2d840658505265e0d94082406f837600f403d8001257a0ae44a082cf00e201f40b985a1001a125403785cf09fa2d82037c00d0b42126403e8173000e002c2cf83fd155e11bc04f830d00dd01c601e807b00fe244c03e81731b0e027c038847508e6035c0a685b680e301c403e8093800e002c557407182e6361c04f844f007a01ec03f89130fe625a4374807d011e0034003800b0b9e03ec234846708c61be429c895710be258c4ac932112c206bc13485410af2024c4418071150e13b44b280cb015101c64ac81bb037201c412588f8812706bc277803b0b0e291c387407f8376024c167809300fa001c118800b0b8a02ec08180ed06fa0dec01e807b001a13e499684f712ca0b9c279895d264206a4415896906ae1ba40588a3702e6167c0dc84cf01b214dc1ff896100fe321c29f88a111f20a8409780ef1396147a076c4f702e603ec0dd83830591024e118807d007a01ec0b980f9110613e404981030342027c1b680ec820705cc51b809e812700f403d894100020ae404940f9807a01ec4a0800102e60034003800b0126040c15c93210d4609cc076c03d00f625a4118807d02e606ec076853912c242444c985d712b6119c4b140ed800e002c2cf84d7086a11bc05a40938372403c2d49041012600f4822900100f605cc81d851b0a6e2582049c5a1001a123a03ec03d00f6003400381bb0016024c9608133265a4c8403e89410206063412680f880fb024c003803d00f6002c0068133265a01f40b980ed01f6255c27792c12642067c0dd882b09aa0b3c3298969122618fc4b283570af20b9c0ce85d3086649bc04f884709e64bc44ae866b05c218643cb9333125506760dd82cf00fa05cc07680fb033a0e82099c56501da12d40cf807d000200f40b981bb257a0ae4099818d049a152c11a848b122215d41678431031d063603e817301da03ec0cf843302ed04ce000803d031903e64898f2d0e2a40fa076c19f00fa00f42d0800d01da046424a9319068d03b615a80932582067c03e841d007a01ec0b9800b0b3e06e40768537013e0fc420782ad01f204142ba8485097e266c4658133257a0a6437a84ab20fd1216000803d213a0c0c8c04105801a001c0058105265903e60dd807d258205cc0cf80ed013e0fc4207845709aa167c005803d0a6e0ffc03d85650826131407c8f2c882b0bac2da440f8b4219cc32f43f182e600f429b82b501264b04000807b03760b3c1f3856512c225044af8147139e327c15d851b20f90f9e4e987af11150ad6003819f00fa05cc9148431056a4ad404f43b582e603ec2cc438385d616e214cd25303b9067e95e829900fa1a94000817307ce0ae41da80fb088e027c22484cd033e0e0a1dac03d00fa0a641da83e700020ae435285a1001a06ec2c78381129a0fc4167410592be041499043f182e616840038447031e196c17c83be87cf1a9401e807b0aca16544b043b5853201f435281730b42003400380c1165a37bc24b83b50aca10521dac5a100fa1a94006800702e60a640608b2d1bde125c95e8001007a0ae4547882b07070e044a6436ba65a255c01d885e862b12840ec4299894201f212bd3190741024e03e8093094205cc003809f088e13e428183be8127024c07681d982e62ca404f40ed807a05cc005859f0a6e4b12049c07d02e61684006933d0d3501f603e809301da000401e8173000e076414c830322ee3d64211842504ae2daa14cc1d900fa024c076803d02e6001c79c909b084610942ba82578a961d3c62f809e83b305cc01e807d0a72261c1c08173007a01f429c81d9130e024c00085a1001a125c24c90a7007a0034003800b0d0e1a144c7898d1056195c22e827f126107664c380930266))) (q (ReplayFast.packedGroup 6 0x98c15c856481671684249865c815300f42cf85f30b6619cc3704089807a16842cf81b90a0216bc1f184f50be60784421407182e601c406582e3064d01c6028818900e101fe302910680e3028c03e8051048e05cc00381bb001602cc03f809f059201c203fc47310e501c695e806f000201c427b850505861592038c0a300de00f40b985b50b7217a40444051814601bc03e803d02e6001c00580f900a209c435980c506f60df41b180b308ea027c038807f0b7202261ea82270f9a02242ba407f81464af4037807d000205cc0a687ef005603442b2817f05720f9c44f888112a222fc279831f025a0edc4a44051814601bc03e8173000e002c06c807f13ca02cc1be80a9029a1fbc06b80510aca027c2d984f707cd02a603e80f900de02a42a540d980fa03e4037854b0146094c054c0d9257a01bc000803d02e602a40fa85b50b6e140404f83e1020b27ac73040d991da23c42ea88e4814701bc03e859f014603642fb854b01f21cc206cc06f00fa00f40b9859f020a036429b891f070204243a88574821305cc03e810501b200f429b891f0702173c26f80a900de121420e80a3257a0004084891d10420e4c27c84f7055e07d443e84511245042623d891b09f613f42d940d980de0414242841d01b201f4047803d02e60d2412e81090ba6110c22085750a6e08dc1c087870f06287c91f876b100e12ec0cc88cd014a385c435410980de041424280d9007a05cc2d0854b0bae0ed429b810908ca0be404f8b6109f61b7c34a40a980de000401e81b901510426037803d000e0efc2ba8485083a0e8c24d8ac10ac9041601e81730b420034082803d00fa05cc08c40d980fa00f40b9812f01b2042408cc5cf02321f3412b4109807a04bc06c81730b420034082c6a50b1e125c07d826e81b3028c037807d007a167c08285750ea21a9406c4105814604bc082810900fa00f40b985a10a6e26941c085cf026226c437186df06ce2c5c1d1413180de00f40b98687214e04c44578e0502f504be051806f00fa167c2fb89890a9603e464b4109814601bc2428001007a05cc2d080fb133a12f4082812f060604248ca412f82e603ec01e85a1214a042617c8b60820b01f401e8173088214dc06cc3811349028e03780a30ac902a65d0907e814705cc03e8093013e028c037803d000e09f4082841d015215d41ea843d0b7213e41ba80a501b1041695e8001057201bc03e8007001602ec0c486a30342152c1b280d281534af400082b902e601f4049809f00de00f42d0800d000e002c08284b5097e121424c933d0f9a14e408480bb01521172084c07d04fa028c01e85a1037611045b082cf0b720f9c0528374820b4af400082b915c2060c06c410385720a6206cc07d0126028c003800b017602c406c81730361036601e85a101b2179c5b086de81b305cc04f806f0b4200340dd865b01b24cf42b280ed859e0f9a06cc5a10cb601bc03e803d1862110c2ba89c30111028e03e8a2f0127001c00584670b3901c6037803d02e616840068007037613f427b86730dbe10f424a8575059e0222037c07d007a01ec003800b00de024c076807112c6179c35180ba80e300f403d80710b42028c0b9806f00fa03b40c8809f162e257426f894112260d3c31f808f00020034003800b0b3e17f412e85f708821a944b092bd0572075c46f810310be029413c93210ada066406c876701960bc4978896505c224aa081c06f00fa03b403880930dba001c00580bd262903b6076803d00f601bc04985f112b6040c4af856f00e2168405186dd108625042e9807d011e05cc006800700164c841a8810903321da43ea842f12ae14045ae809e820700f403d806f012617c44ad85e912c6115437780710146250431f85d300fa023c0b9800d000e002c327896505b603b499080b3035215dc1a8822712ae1024276881d104e1f4c53987fb085a065c1f2850d050103b6038809300de1b740d04093807a01ec037807d12d2024c4898247034200f403d89690126244c05185a100e2197433184f712820d4c31f806f0ba601f4047800102e60034003800b2642059c2bc80a724de256c425876b257a0ae453b40a380e218fc03785d300fa00f403d800d000e06ec00580ed06e6028c4b28103105617144b49321012615e4489926f048e211c16482ed16664cb2051c071007a01ec32880a312d1040e076807100de00f403d85a10cca196c0818b970bce244c12e8962820701c403785a10cca196c36e80ed00fa00f403d80070376002c05482c901760bac2f488df04ce258a076c03d00f603b44b486a3007a01ec03880ed12d201bc36e932f001a002c01e807b000e4c8403880ed12d219444b286ed1056257c31f806f0ba601f4047800105aa0bb4174932d020a24ac0818355122617c42f4895b12c6115406341038ae606a40cc876714e608743d1828d05c903b6038863f00de174c03e8001007a01ec00680070376002c37480931226091c05189650b8a4c840d4857906b249bc42392cd25e20b2416a82ed05d21e8c996892b051e19ba051c06f00fa00f403d80931226091c07640938d9201c431f806f0ba601f401e807b02e6167c1188357032217ec22086a5013e25842b5926f108e4bc4339803d00f605cc04f80710c7e168400680070016259432d84f906ee4cb2038c03d00f601c404985c51281) (q (ReplayFast.packedGroup 6 0xa44494408d82e600f4362408b823a3c9a044c08902e61a32044c03d02e61b0202ac25f1266097c2ae861f1329014e49a892b1266243c642893f127a097c1a48549011900ee0b9805303760b3c2d0803b01f60be432d8367265e00f45b085e70829014e0b9803b01f6168402982f90cbd014e01d817301f600f402a81f100a6029428086b5011216d2029c03b02e60be402a805302e600ec07d8007014602943e680b307c6022a052c03b08ca26e2051c03b08ca05cc051809f07c600ea051c05512a2014c01d846502e603ec000812b007a0c54440809f09f61f344a4808b0f5e165c4aa80a3128202944a682750286151c44f80ef063e05ba052c68708f647aa051c001007a16840a881410f9e20f2045c1bb037240c480f81f51cb9015601d846502e6027c0b9803b01f6022c46e85b101461ad43ad895500a62544281805511021ebc0d280a5015e2174488825b0b5e253c2eb8461018d028e232803d02e6030402a86e08117014c01d846502e603ec01e808b0b2e027c051875b0f9a05cc00380b3887a02ae0dd84e3139d028e35a86470b6223c2045c053007611940b980fb007a0be404f85030f5e1d6c35a86450dc223bc02ac1bb03720df41bf805480a700ec232817301f600f42d081bb0372014c4d180c105f2197c421808906fa0dfc8fe88e900ab0f8c10b405382e600ec07d86c900a60be435a405382e600ec07d805511d2014c2d086c90cc61194045837100f9022e4cd8001007a003400581b902b61f3c2e3893506620cd448189a1037e1a0488c405580a605cc01d80fb0d9201542d886b50af601f64cd85a10d92198c4a5803d037601f44af8687237a453415c907c80fb168436486630002050401f405588ca000401e8173001a06ec00581b902b6171c0288387042e0f8c04f40538b4205cc01d80fb0d92198c4a5846503760be404f86b50a0613ec445899100a622ac0778fd913c23eda029c5a10d92198c0008143007f0f9c821403b807600fc17b8125264a00ea01fc5b90b0600ee2cc80cd007611a4029803f06c2015201fc5990376033401f81b9007609e410b8469000e0efc0b9809f00fa111c3448b2080fb014c03785a10b32198c0dd80cd007e06e401d8279042e02ac1f38da905ad014e0dd80cd007e06e401d8279042e11a4051859902e6027c03e80d9059e014c0458da901660c92045c279037606945908249011503662d0879880a701f401d84690376033401f81b904f2085c0038599077e000416780d900a616cc1b7819b088e1a2498640d982e600ec2348da9013d01f601d80a3000200f4006800b1532057413a83a080ab00f42d081bb0592210c06c86e080770334051803f000e16641df8001007a168400681bb0016015c02a932725e60dfc1c38457061e00ec33180d90dc6064421981a51466057201dc0cd007e001c02b932706fe00f41c3830f0376115c13d825500aa028c2cc86e100fa0e4401d407d800e015c006800b01da01f41b5827f257a454c8ad89bb206903b60b28911128622044a0895510ba253c22f82df06920c6c2eb926a8077001c02b8929125a21fc42d803b00f9033601f859901960bac01e837d0b42197c37086b5042a1b52059c001007a05cc006800b01561104299815c8147166405184a101d9028e00685990b4212540b985b308ce283a01fc0a3007e02cc2cc80cd0b72032c076932f06c628da066c03f037602cc0668000814700fc03781bb0166000400680a3093e03360cd872f0591028e2cc80b3037600fc167803d02e6168429985cf08820cf201fc5990166033405283e708d2001c02d83bf037616e406c8105014603b401f89cf0582410a01fc8e9111600fc4b640ed82e61684006855281b305cc2d086630ce60302066c0b3000e016c2cc86b90b7216dc0828467000200f40b985a10372066c41b80d88167001c02d80b30d7216642db8467019a16e4076810587ce393a076c1730b4206e42c980d9813e198c33b807d008e2732066c5b708ce001c0dd8599077e05cc2d082cf013e112c2f38798818b1684331859307cd02ce0038599077e00f40b981bb0b3e11a440680e30efe0dfc22b809f089617d420786e0814f0cac97d408b80020034005815306de022a051c9dd110101f60dd83d300fa39ea045c175010502262f386de80fb06ec1e9862280e327845c78bd480df014464c4055837606e4136808b0196085a028c03d06fa0e141874001807a05cc00381bb000201f403792bd014608c4028841d014e159415c808900aa12d44108575055210e40c784f9059e015c42e8943110200ec038405581124af4000806f0aca0ae403e80a300a2029c057841d046200f40b985a1001a001c1df8575104212fc242858f092a173c27f805509260f9a044d2bd000201bc2b282b9014601f402880af083a08c401e81730b4206ec1e180fb14ba15d4154844305f2140c5b080ec80ab001c02a80710d7201bc01e817309f61f3431084850a6e11ec475888d007221aa038c06f000200f40824051814601f4028824704624af40378001007a05cc00381b900e207c4044809f080a317c370857503b61dcc3dc80b30ca216c4338864f04c609fc4cb40b38c0a00f42d080cd0b660bac1e1920b1085022603880a300fa014412392bd00de000401e800701120ef42ba80a90bd216b405989c91ae6) (ReplayFast.packedGroup 6 0x400740c7900230f2062cbd70c4a2932061c4bd182d03069528c1b183e312a05dc421156902e6268907e816b169c85940b38a0e055a054c815015102be0e28aea815712d409040a99a62013a053c4b5185d0296102838a81471f5c39a80fe812b197c048cbc1073605da046c6710c16009c0488c8b0a46081c046825103d1024e290818a8123009c0d18c3526364a92046cc750106289c6be408b897e0ae40a24089897e0ae453640858002182c3388711175a16e41be82eb05e2197414d8d5102d21b8a03ed1b5148a2da464a407185762fda01ec671007a0b62037c0010c26168c10282ab072a07446778313054901b600085a280a7131c2058747186d01460f482a11789013e8fd91f9075e4a040ee404d822a27ba01ec65f06ce083c164403b83d63624094403987ba0732006c4ad188a0e8c20183c30b19002e0ee87730e3e1d1465a8c79186d001e30a841b095a12942e0831718c500060038001001a002c235846f00ae1644287400b949a000600680010c0a000401d859f0bee002c136932701960374006400ba20e0032000c00d00a2441c028804f001a053400084730111000601c892100760004095803d000e002c0378859016a069437188bb01221cc45378926807300e4006800b046200ec00380b501ae064407c8093009e01f201cc231001a00ec408804d009e014c749806d00e2030c042803903ea4af2042c04f00760214044809100de0692044c00d08ea09e42d980cb264d021600685b708ea1ae201cc00d0076002c2cf847308d602441fe81a500de00e2038c053011101b6006803b000e2f42029c04d009e00ec118800d102200f438a8f2d00a21cc42c986df0dc60df41bf8367264e014c1f3404f801a164494187ed0a990136006804f00760f5c00683e1046220442c8803d0b6e16cc042846f009a01f406d86df00da319c3b680c51e5a1c540384085801a0f842db81f10b6600ec1eb82311022164401e800700ae044c04587310e2a3d3436f86e300da19c41bd84c9010a49c2045c03b0462003440880890122060c81f92bd007608c4006881124ca084a044c03b046200344088f52807300e442a407d807600342378473037606e42db85b304f2032c10b80d701b60934398876d00e300f40b981b92306029c17a85130d8218b41304039807600e448c88d90cf23ab42118eb4807300ec04a888711ca00e4749406f801a001c1be837f15e24c9a02ac5a72305014e32782e280a328e4006404f88da2932006c1d9001a013c0068173136e027a027c173007f13f404f400d811205cc0dd803f009e0ab41b282c9070a0bac1748be7013e00343898054801b168431b8fc70e2600040b985a1001a08fc0a18181092e014c0e5805080a7001c57d405180a200ec00383c120a2467c8d78ea3097e0454445405180a24af45bd8e9480a306e4869404f807e022400081730b42013c0a1809f00a218dc0298b1700aa08fc7e3405380a205cc01f804f013e00040a18a69011200f42cb8053061608fc03840538b4218dc01d800707821ad42b184fb02da034c0598107133e268449a861f2321014604481b9008e094405c404f8112000401e81730b42003400581b9009e011c31a809f09f601443e7815a80a34a6c3d3404f807e014c1b480890b4200ec000803d02e6003400381b9013e01bc2cb808d009e0f0424c86b5028201f4028875b09f602ac08d9105014601c2037c03b007a168432e865f0dc613d42f480a880a702242d0803f02e6014c04f806f009f137c2d08637007600f40b9800d000e165c04683c109321ad42b18cc302da0144027899f1342268c45589351336187c35d4053807e02242d08173013e014c037c65f162e045a029c001028200ec01e85a1001a001c0dc8597011a0f0424c86b500fa01443ad84fb02364414029829100e1014601d80070782168431b816d0d6e02ca01fc089000200f40b985a1001a002c037815502ba1a5c02883330f4e0c3c31b836106b61974045809f011a00fa045c03b0b3e17ec003800b017606ec0528213011602bc15d829d01861c544ec406f80de0c2c0db40718b4219740dc8635008e00f495e807112a2254c4a089551252187c3418ffc80df022406080d900de03342d0865f000200f4006800b0afe054c421837b1a4d01be00085a1001a06ec005806f059e054c32d80c71a4d036604480c10002168400681bb0016036403782cf08ae054c32d817506ce0c441c1808281b302240608001000e00ec1e081730b42003400581b907ce197c06c815300a215fc35a809f20be3e24829901f09f60a4495b927081b3168432f83e701120304000800700760f0401e81b902ea0334188884306fa0a8431b9037007606ec0dc826324e230343f18bdb13e9034e01d8007078206e426140cd8b42197c1f382d6818300f40b985a1001a18d424a80c1247614ca060c0010b4200340dd800b018201bc16781530cb63e44063c367070a0b22060c03d0b420f9c32f80c71f220dec06040c78b42197c0dc80470002003400581530ac615fc35a40c1a0861b8435a408d80761684006800709e60b2a044c08d067600f404481730b421ca4360407d80fa268a059c03b000e0f040dc892904c63f8c8d0829121dd02be4cc82bd1e59022e003803b001602ec0dc892901a6082c04540a5924e248c32189108147))))) (q (q (q (ReplayFast.packedGroup 6 0xa445ca40a182821bec8fc8703243a2a5c05f87a916e2028210ed1e104163faa0d4c17f0002087411b825501ae06a212ac703243a094e81c87a922e508fe7df820b22e90876000823702fe00047df8291152e2e5482b417f82fe03ec0008691028245420d4d0390e4e45c20a0c423028105fe07d8a9717ae12b453540fb835205fc0d480fb002a087471841c3897a070c3fe421d835203ec000801b04723c920d4c0fb035218ca0c7c18f22f506a607d81a9047e14642119241043a006c12983c71f91094e00d8fc484970f1c74b4249802a057a123c42b07ed08fe00080fb046f006c7df41a9835208dc0d480fb0477005414b8239949a1f745eb41c38fc21e4c3ec91f91856070c6674237988e1f7402441a981f6005400081a8843f459454b8e92843b28443e191f9038e384a0d4d15f152e3a3207dc1a902fe03ec00081a9157e081e38581d78f761f2c41c41cb8b7a01b20d4c0fb035200040d3870b0f961f840e58ca1084216a42d387fd1ee23dbc25a88328397069c28c8165039506a600080fb035206220dac707100a1bec21582351876280c64d82ad096a17f42ef8662835f16a48b941a98a322d1a0c7c235018d06262d3916e81f7062407d817e8313000407d916122da1c1c0c487730f2245ec1e3806283131bec9278235084a05b45c580991d1e07c405ec0bd077105d62d28f5481f70624000818f01f60004024849b152e05d481c8ba3071203b48ba418f8c56457a0c4c18f0311069e2d38f68831f00042d380fb1ed105d638587cb142205b40afc5a71d6503ee5bb874a81c7101c3cd40b582da469a000c0dd0001001e30a852b0b82002432a8007080101e615c8c02807310ac501400180720004866403980720cfc03c403981c6019c2e080fb0072000405a40fb8a56185432a92c50b0a05d2071c1af00f300040718531160e2e2403c819e81c700e400080e3213a057c7714007800e10441d180fb0921057e00c852b0b8240040bb82b916262baa071c039212d01e607381b4800300042e0818e80eb0f243de8766800301d403c800103622c1c20e85c1140612f411b407980ea00045838b8908c64324030855f09c10006000907f00eb01e403a80670b8203b42d39155230e038c7e140bf8b4e416203cc0750766064a03ac21300ea01e4583841d0032280c25e85c1040d01e600084d080eb00040eb821d171201d400c801500f2138417f81a880f3075c000821d032e01d61098b89080601a4298821f034e138417f8adf02be06b437f872100f201d410d80bf1d21087e7a69037057230ec2d480a0843b16a410e41d7843e2e24201914f03ae3bea0d3cb89160e069c2318c5282e705cc63141d79e962a5c0eb421f8002425a10ec5c109ca428a050d16701ae4592000c0a1000211e405080390256087410b80e901f1087610e821e846f03b486a421f814200e42e08751219102860d780a1007206c2050c0a1043b1704076803901864352050c0a1035e00e410f821c844f000c07e421f833a2a5c10b421d8072087401c87070ee63cec61c80db21a90876864806121a1085e23e8e1f00263b3a0fec3c721a906c677380171f29067677580171f31028601c90c680031704095800080c706dc06b81b0807306742e0812b0002067403185c1025600e2000c0630826488c25081fd000202845b340e38522301421b40398826488c25081fd0a4a180c01c859b090e038a01cc41300c6149401c42158e1610da109c5a71e01082e1488a5280b3169c8f2405780b2015c10a8cc0840f03b40ed41f98b4e3f0a0e5c5a71ee5067e2d39178833b067c0e585c101da07e477d8e231e0e07d45e6819c83f3067c0e585c101da006438387730f2201b43068cbb03f207d42d38c2b230d07e674b87a51d29075e8aa8b531d11072e2e080ed17ae126c0e581d70c2a18340f0c5a922f9075e2e0806c800f10342ad852b03ae002400341cb83c23c1c25e81cb17c9078600c870b0fc22dbc0edc5a7230d07662d38fee83af154463241cd8032072e00d8ed2837f086c76941bb8fc21eec0dccc9516d22dba0dbd15322fe1e948be41b1a2a645fc61c917a835f170407541ab802a06a62d38e26833f064c1d98061033e041c0d0c5a91d2a3d540b6918a833f2a5c0c9419d8ee630aa0ccc41309ae0de201cc0391c09065e00c85a71e1d064e2d3916281d73814209922301d607f20c8cf5b02da3a6a0c7c063032506362d3919a8313169c7b1417f8b4e3db20bbc4e70ad105d61d182d1092105ce372837b06c22b120a4c93909b605220b7c5a9239905b60fa8bcd1a8505a62d391ac812b182c338809482cf0f0c20186fc82cb12f41fc41598046032a0abcab7105a48f20aac02701f9054e2108a0882a312fc1d5414d804608ec5f54143854e2e942d78acc8283280c6288a58827f0af4575413380361c1a098c60b00da4c1434782510c6904be1d184af15b904b601280fc824b2a5c1e7808482431ec40fa821f196904762568c14820b184433884ad03d2353c5e282a1020a0ba432e411b857e052a08cc2910505045e3858b2e800300042e640ad800202b2084c0011089041e00089e8820b00040b440ff8002355207cc0011b2503be00081f881db000495340dd80022e7a06dc00117910366000920481af000460040d380020562066c0010e21032e0009202801f) (ReplayFast.packedGroup 6 0x5400d801901f6002c00f80d10572063a068c0051d9a38cc0688bd707be2c2c288409d832203ec08981a10e161eec3e581050e0e1e4404e858b1f8a40fc1488a650f52294c0fa918b231a031c74941a1832205b40cac5a72079040e5858adc81f70654089800b003e040c35781a10b161c2c3dd87cb020a03ea081c10302d1068600c801b002a3b5471d83df15b904861ef9248820b1084696882d0759040e0818121034212fc082869e8343040c25c41218206002c1128a6a820706540819035097e035c089915b1f76031c0d991571d120f0c09091f6832b002c112914e8207002c00f810303220ec43ec81b916de1eec24d870d07462eac1e181c715dd0646005815f844a064a081c103097a3dfc082c01b182d040e0058225208d02ce03281048133484490b8128801702640058d1f096a14bc00f8065000202cc08281e70b1606249048bb103ea057c15c8103108210847e2415f8b524102059c099001611e405985a902bd063e0e381c92449002e0cf8cbb003e026403281050002002c2d485a722de3a440fa918501ae063c42082b92079063e7be8fc5097e1084081400b9976007c04c8065020a07542d485a722c600940d1922d08e210e40c78e951f8e41040fa82b90015063e1e7808509b213dc278416d897e305a076c2b90df62e548fc80e3838a077205ac23103060e7a04cc099002a006c00c80b5003d026604c80e3000206242c58c6b00a9038e04c80b30325026604c819e813b45ec06b83c7036d026605c801f013205b400c801501c614640c781c304723a5c0768611097e483c04e418f825a08ea071c16d0002007c00a80190036038a0b6c0b9022605b428c818f0e1605943e585a70282460c1e385a923e1063e00f822f096a010c0c9416d81ae02e4089816d0e161f2c2d38141230505b605c81130e161f2c0b641858b4e47220b6c51907da100c6238192822700040c44105803a003a07dc5a72365038e76c80d91c7d026600f80990032006c00a80e281db393c06c8ede81c73b5406c8e3a816b3b4c06c8e38813302e400f80b50a3240d43858d4101321f2c06780250b7a453c0a09156818f0f7c0d940b58002454204ec1cb1d2502660658efb01c6455203cc3cf15a501d625f8f5c803f007c031c01b03f1010600a8736803f06b40008079017232ec089801f0082018c2118f5d0df612d468f917f078e063a031ccbb000245d40768ba322da08d421580c7020a1e2c12940418c7e01043838f5d0ee61e4425a8d1f00c501060208c3901f645b2020c2bb0ee2487414182911f7d007e02080b50312108c00f87071eba1bec3b984b70976169c9278075046a461c1e3918280eb1cac0ef809d01320adc0ca845f00e9010625e8707057619fc3b98791103230ac0ef8ccf245e19340f9823305161ba4183804124ee4c4a0afd16122ce12b46a24113997601e438387730f22044c0c98a9703aa057c09283c70341057e74b816d231a035c4c541138cfe0aec5298c2b18721e9491781df051607cc0fa8233060e010410f927701ae36cc98940fb8b1645c205ac2b90169033e076915a817b169c2d49184816b12fc11640a18b4e3f7203cc00101f6162c05080b500f2006c00a80bd0226033c78f41138b4e3fca067c2551ef902f61d38dbd1e423dfc7ea8e3b07be0e8411a84031c361c946964079816a028403c80fb0b16033c05e8f530217108408b882d0f6502f637d92c9000a19fc00f80bd078640fc15c818514ca042c0f881f50226016c74940cf840e3d2a05ac0a100f203ec2c580b50036033c0af819104aa08947914191800a03f47ef415f800a03f47c040cf800a03f47e640b5816a033c7968a6503ea057c7a68e3103523d5a0afc1c514a5033e1128f5a816b162c33f80b5017a40fc11b8fc4817b1bfc93d870b0f961c1c4028773046a10940b68b8b1872329404e80990bba17840f982fb08b2212453f880b019e1ffc3ba40b58b1602d4112919c816b1bfc93d8235084a05b45c58e1b013207c472880bd208d028603c80fb0b16000405080b500363c947c18feb048e3f3a05ac00100f203ec05081a70b16185405a823f036a45c205ad0490e4e469a050cf4f0142006c1128fda8143162c38386ff0ee649ec050821d22e205b45b890571caa2aec70440a1a32e02d482480a1234d05062108ca08277196466740a7896a2b42050c3d7030a08d45c140798282029c00a80a100f2057c07d40a7814201e407d80010322006400d8e2b1e4a3b0c52686af0b16100c20b8f27014e04ea0c8c079014203ec0a0815f98d6169c38387911e6a3d7c7b787a901ae3dc20a0c00100f2069a050c0fb00f202cc7a64079828201e400a801b014203ec0008e3f0b52109c722414181f6028403c801b002a02cc71e4079814203ec0008079028218540af816d174601b20b7c5a91f8d02d605a8e9c80f3028407d80010322095c059858b0e161f2c30a816f096a01e4729816d20b5095e0598256843b1bec8fc863f1872087212bcea902da16a48e080d72385064607d81910167192c05984ad094a03041f7846d188d064607d80a10b1606448ce416f89324bfc2848bf902dd07062de86d703822a9a0d4c4d31c1102be37d91f9057602bc615417f896a4bfa050c0a1003606a40bf80fb1efa09542c58fc484ab10941fb40a1835205fc05080fa846f)) (q (ReplayFast.packedGroup 6 0xbae3bd8cba85d33f2c08c915c856b0ba474b918d002a0ad2174c519097a295c2108c7f1f8909268ba91772136092413d42e7801e003483f90d521ae341c25e82ad0ef6431a172c01b167d0b8e25f82e30a2e336c16b87e11d121e4c08c42e3897e2c3474c42e19f7e3a348a88c3705221cfa0abcfbf22a20a442d4917302ae025424d82ad14d90b768b8917522ee3efc15b9150817740e48219045017640fa16dc11515610b5e25f848c85ab0a442f74025804a43aa168c4c71c16102a165d345186d096e12d85b6837f06fc7e142798936055a133c5a70135068e25f928a8137174c012404382260f3c021832509ee026a012c025152e009a012c025004e011410f4025804e00940aa90cb000242d2022c1a304b900ee0d983c307b201140f8803a842f1694874413797fa43a2012c00d004a02b606090c8804b009c54b8025042e099c86e8f9721c604140568f3d2102436c28d870b0fc22a8424d923b1dd204dc8084267a19a085c01290d720fe39947ca83030a36004c79d8b87201d085e096802681c310646a781e90d89009600680e1004a068e7ca80131cc9038654b90c8815b43748718c111e7900960138267004902ae0558042804f00348644025801a009c07080250346008405641a38356104c6238056815b1fc40ce4025804a2ecc8644025815a009486440e1a1ca3e6c54b80131cd502b60d580ad00af3e640098e68804f0b2c01390ca8043008405b83d1015a0e8c1d08057042e038422d827909fe1802013c027218e42d40d18f3a846b104c62341a3846a2e6c8074027801a43240348027016e0f3c1128bdd034613c418284d9013e13840468527073a4b9c56f42cba1960034864802516e50b269438e6a8587105c2d542c18c2601b215fd0fd221a1ffc77b4141884214640a087c30f8e47ec60e84810936492c1d142b7857a0d72053c421014d0ad6210877684cb30840e1c49b0731055e2918050813b131c132400d801a4342049c4bf0a2e055a007c02300ca003a006d0c70126070c86582b51f2a403c04e800d0f22434c5c682b9160642d215ac093219639947ca82af8026042a154c02301a50a8e0088aaa838743340e18093219642d48078421097e0ae456180fb1f2905860b08e7684fb12fc5e141c383862c0c73241c3a19a024c86584211f2a004c511900e82c3004c7d3409381264342063c0110185024e8678093082616948698c451c0a48ec86683c309362c9c8074093a19e431c06382290b4a434c9068161012505ee181827c81274334063920d21ae2c0c7328f95074e05ec80784bf0126435406681c300a1024e15e8092854316441ed8677064905ee86680c7241a3e5424d900f1bb61f649648815219a2c0c73290d7074e045425f810f16be0ab404a90d482c3435c7738f95095a0c4c15081a920fe01ec0bd816116ca0c0c3c88287162a0ab42e48c45267e309c5a1418ba1c2169486f40c7a18e42d486880011f2a435c86785a521a60a8c866818b21aa031c04283c3201e0a9e15c8aa5097e03ea0c5c2bb097a062c40c88150e8a19a44f7900e85470004256860f17ae48ec7328ee7054241fc5d092550a122b9c3dd82d28543039c29681e6852f0a5c885429d8526433a14dcbc720310a5e2d2911485271694869428f9c0a48ec1e18a7c818f0f7c52680c7065219cc22d428d88562a7a145c3c3071d0a0600b843e84ff005c60b427d8a36495213dc51b02c909d60d5870684e72efc85e42719626035c7e5426f8c5e18ea118c26f0462087c138801504b909c654b8e4700360a445ca8e5c84df02bc118426d829609a628b849b18b908c61188a9702aa09a47424231846209a600a8267843e0976024849b188e100c3858be50f9612d41f5841d24c108c654b80fd004e393412e8e36838f08c473640af838e02ba10fc0c1043e433211fc5a7227908c60098f9c843f03040cf421787a20084257851108de085a0d3c7931845029e053821e8183192c0604179a0662c347dc415b82f2056a060c0c108e2315406080250462069a11dc23b052208fa0d3c113034e068a089c02502250996365867a84c740bc2d2902a84c30044654425f8606327212ec01b027d096e59185b484b3006c12bc2910d3909567c5801b2041094e1298013002e3892129ce3b00223b52082c1051c7600547cb410580360412123ced1002238da10bc0e1071a09e466086008357085c23e81aa847f0a54860423b9f260a4c7da413982723a4211cce4b00263de20e3c2bb038e07245338c2a846f08cc0098b5a84673e8c2d28f9e83e70c0c28e8b1082eb05d47a841a1a07a1694820418f8b8601b2060cc550c9606841e7818f03e6030462383bb08da069a118c589099a10f20d0c0c10c0a0682117c49b05120cb2116c5a920e1087e28e8a3f06061f1c90e88310f1d04fe148813e843b107451f42098c16128a0c7c3cb031d07ce2c8855e83870b141044125811a04920dcc5610af906de2968558836b14b42ff41a988220e92005c1bd0015063e325818f035203020c7c313031d06a61e78ba9188d069e06084f1184a0e3433e41a1988e161402441918b52464a0c7c1a3095a141c22440f3898203c60798a6d08fe03c43e8411388722f42082c0131ccd040e002810281f71edc8fd92590699034624d8af6813b1ee43e48104803f1f7c8a4400b813a) (q (ReplayFast.packedGroup 6 0x19c007807901ce02e40178023020a1c2c3e5807b048a341c5098365010e087433a407ba2ba0c048ab407980ca00bc00785152411019601790c6802b0054724402f80ce003c03280e701720304017916922d63ef42ba90370a3a03dc15e8b110d1610740c186cb010e4592017c067001e019407380b9001201e4011802f048a341c5668a1318b20d9404380b1087602344f3402f805e02743c8807b05aa3f2204ec7c9060204cc7e2402fa31e46547e5802f2089019604e807900ce0f9400780c1017a019497f8c7b03cd027603383e5001e170c03c8109017901e6033800f0182008c03c80e7013602e404e82451a0e284c1568365010e10745d082870f221f2451f911921e22a6c810409d801a43aa03cc067001e030404e80ab1a0e0ab403c80b917420a1c3c6882f21ae433c869851d149102ae0068136813b019c03c83e5001e02e45d0860f00da170c68382ad050e1e441228c590046032c13a40798552003a033c06700f216a487a40798106003c06085a9001a085a033c07900ce43e42d391dc80cf003c06080670106027430a85c10a56195420092c5029216240b9409d801e2a4407380c1010602ac90480c10b4e47cc8f691c723e218f404e9070815700348764079815601e49068188815701e4906800f0182439404fc58b001901e603c8d07048a003c0118a1306f62c1430784ad04de3112046c6af0a85020e0598a9080f70b541818d091ef901e603c800f0c1e063a03cc00f0087183c0368067095a0a840d485cf003213841fd401987ea1744190400f8032087c00c82250032044c007807b0086008c1a0809f04820ecc0a68227011a148c04180ab017201e40d740ab8a5204d40ad40438032050c011804280f700640a1803b81364342017c01b02a500660638019005e43340078c6103c100be03d8019818e003c00c802f18c24824863402f818e003c00c802f18c20f1c68382ad03ca43b48098f9915b22b22017c00f1a0e0ab463083c7017a434c86a84bd15923e5200cc02f0032466c2d380ee805f009c00c80230b4e079482c8fdd1606006c7558c6d022a1bec8e4871d0075006605580270b4e00bc8328f85003241ba017c02f1fd209f47f940ab818e02ac0078027241a0792055c00f004e17049188199241a169c2d491f11e2e2c0c05540c782ae031c866800f01ae07820abc0c700f7067c03d40ef801a4362063c0c703264322063c0c7001e03bc06b80bc80cb09140ac8c5900c903be0638a9101de06242d485a72306461402c842109362b0481e40ef9522031c0778188829740f43ff8ede81df169c8c18b35230d031e006800f219e02ee2d280d721a502ae0638eb8814f0c0c14381f30f22060c3e4821d010d006600d810a801f0064007819e80334334007c019044a003a028c24921e100be00d816c803300bc0288d07159a0ab40f88019229e3ef481b82911612029a00cc051005e00640078d07055a02ec68382ad01de145c055819481df40e425f8b0305c102ee7e5904522ee2c0c17140ab897e2ae40d1818306710146017819300a20064017800f004602ac07780bb206903be25f8dd319b600d45818e9281773df405d85a92082016404a849b055a052c9198118815740e425f815705b901460178051234641847f282910b52474c5818eaf18da0cb405591d480a3006401780ef00a209f40c840efa0d241e412a810a805f43240078019004e341c156802f1a0e0ab4865900f0a2e068c0c18339143d00be87190f11f4e408425f80f102d9006600c80ef001e05ac91d401981de006400785a90b4e00bc02c9184837f169c8c441918b4e47ba00cc00f01de02cc00c86df09ba076c109805504521b2c0df84bd03222f8c10d9154837f08a450a903709822f8a0c8c6cb045212f45f181bf04360adc81e401981de00642d38f1a803300642d391cb02da41d2077c00f004e02ce01182451a0e00b42209343029e1712055c49b00b1029e5818e8a80f700348734065848a008c0f78a1306ca0194011839f0162279c0f540598482008c0a6852303d2020a028c5a723bd003e0288143001e01640cf809a80b30164880400f814e014401180b3152e003c05c807b01563efc71c8519002a2b52055c01b015501ee00780b30a76014405380b9004601ec03c915080f7050c36f807b017208c48b8917514c645da055c0ef011a02ac0c840ef811a06ba059c0ef00a1029e028814301363e84889802301de2a5c87b8e710a2e004c56a4051814e45840538a91219245ac7de915f229e145c0ac8efd00a202e42ba82d5161e47fa028c0a7004609648648fbd229e0a4481b80b31d160cb424d849d0a4601448b34259814e4584053916b1522457c28b8fbd2192453c12c80b90aea0b543c8875723fe056477e4259814e453c8b48fbd01663a2c63690368493169c8e540a7801e02e405390cd1f82460412c9152814f003c54882490172008c15a80a71a0e0ab40ca84bf05d645dc1728fca814f0b9c13c82e91f8a3eec053860b02dd0ba600d8b3f0e0e1e4416a903484f3146c7df915106060a443b08dff04f245ca173d177231e3f2c210801b1446411215ac00d21ae431c68382ad0efa403a124c249033e4332124cb031522003c05c82e704920ad468382ad05d23a5c7e480150e0e1e4408c915a85d30ad468384bd0ffa1f843c982ad05d2) (ReplayFast.packedGroup 6 0x453c8a985c10186033a069cefb229e45548a99151080e030c08b8126818f03dc1298efb229e034c8a7870b0f76031c8a9860f095a042416986af0031031e8a78fbb018609fc8ad84b501fe031a069d1551df645748a880730e16454c3dd81d70c1e0c4c2568c4505a63d2c0698318820b3f448d8804d209503de0a4814b00e2041406d814b00e2041465483c70e161f2c07b9036800f18342568515188a0e8c003846b2586106c35e85690b1218d433884da829305240a5c01300223b4a0a4c13f0c1e12b462283a3029219c40388104829306e430b413f995201c481b903b2086305c30582090ce212d409f414385720b5a07dc4e104a228ea00fc2b9097e03ec00f80dc827f0a24396865e826f18740ff413385722c32093d15b078e455a089c223039d03de07b903881d703ac8b141059e0e410c1308e9682033c142d28f0081ef40fc210814a81e746442d29186812f45cc2d2916e80972e1404b804a81df1f1c18186aa803b08441ef801d15e903ae2d2916681bb1dcc3c88bba81974544030915680e70044039402197660082064c0c10965031e305831c818b2ec45ad40b1857a03ca056c1cd036101160cb819c8087003c85d402f805e00e2012c025007100ee25481a8801f003c01c40019e76000401d8043043e439a01dc043219200ec02280612195011654b80448157145c06240698a2e18a462340678136443a021c001219a0a7403380690086435a034c60d0161019e14e80692196003403390d50362030a034c00d01fe432a000c0ad0072003405585bf00d2000429590bd02ee2efa034c00d015616fc08482c100d102fe2df82c080d300e41398297001a02ac05f80c700ca01a2063d28f00ce41fc0d8825e817f003405585bf00da183c0c540b3895a0382055d0cb219e02ac14940b183960032055c4ad0731029e80b80c12025027e04d901a80eb030412440639d263a5c59a8e8c808345d403c9194807300e486380391e762c0c020404388460992020c0390086010403180e70a2a08da031c041007201d404f806301722e84164842302c21c1411c40418072027c02180630e161f2c8658041053901a62df80e700d214b45f881b708222b7c0d2837b0301027e02180630072003403d829c80eb010c0318039013d010e01c8075038e00e4053804300ea018c0598013016202ac807405588460152058c0391f3502ae21184bf15720582021c0ab0085029e03a80630072003406b823680eb010c03a80ab00c600e405840758086029c0558063007202fc2118a5b00ea408205fc16d202902ce73b8e6b02a2392a055c0630072019c00640a7808600e403180a7015602c610390f28157018c01c800d0b7a03aa053c0630072030c05340438356010a02ac4bd03860322021c039008602ac0588eef00c600e437f87c500a902c6031842300721bfc3e283e514b60afa055c063008600e437f87c501563bbc02ac05521fd02ae03180430df647ec01c844d014f07f400640438072010c8658039219a1c2c0318039001a16fc7ca8ee721ae05ec928843721aa493414e404380c600e400680d7008643cc7768f9b21f2003414083c721f5010e01c90cd00c600e47ca800d01ae010c0068e6520fe434c222830921a9010e73290d3052a010a043c4ad188a059c1d1405588461ffa01ccb030071010662284030c3500e602081ad017a00e402a808381ce145201cc063040e169c8bc85a700c602f402a803922de01a407f85bf042a461a01cc5a700c6460c01c84bf207901e62118a5a80ab32ec02081ad00c60154103818880ab134403c80630106183c0438055013b16fc036408797b20e3a041c5a91f8e037412b919280f716fc084407980c601e426880bd00f6021c38587e101060a447e285bf019a09c45428fc881070e9c0fb86190e0e1e4457585ef010648348c780ff2329020e385881b0f762a7c25e8165192a0acc214841f0a160f14530864880f701ec04180879f82095c9069180810710ac38387910e161eec1d3828d1446483404182911ef9020e57585ef055a02548ca407b8e0e1e4438587bb162617bc03d828d03c101ee2d49193246a464203cc0791cc21c2c38387e10f223a4c03d80d713d60a1414880831c8209ec724407b8bc601ec7478e3925d23a52041c2910bc6390c72385bf249901ee14289eb04963a4a03cce610856280c7478e39097a095c74b92351d31018e03181552191019e2df80ea80cb104c29681b50a7a153c333406382aa064a021c49d020100be01791550b4e431c017c025005e0f1c006804300c60f1c08580548087003c012802f078e03740c4800c805f003c017806501ce010c04180b9037e019c0c44043801e019402180790049010e021802e80f3184c2e18c4880cb01941228c59005e019468382ad02b206ac575829103f101965488025001e184c0c74043801e010c05e402f801e0034017806501ce02e486b80679a0e0ab40534065801a091462c800d1a0e0ab40078159201e06ac7ca870324b21c1c3c88b8d1cca434c0bf8c36805f003404190ca804b003c060802f0b160194012818d001e0304017858b00ca0094033801b1f79019e007802f0b16019400780c1004a3ef405f813f03090196007802f0b16003400786af0b52169c8c280c1188a12b41d184db024e1cca017c00f005e03048a78b0300ca)))) (q (q (ReplayFast.packedGroup 6 0x3ec201fc013002e3882012c00719d608140e88cef0ae21c2415282c30c1200566dd85b4800f0c4c0128007003a0272003c0250166454400a8025188a100c00380c1010602e402c90b700a201d2012c4ad17ae311420180b3009212d4003860f095a0c4c0608025003a14541d180e707860aac88f8bcb014200fc8474025988a009420b808c814314740504025800e311420180b3009212d430784ad03560054012921b223e40e47df81331d190096284849701ce02e428e8303223e0fcc81c4015895a005401240b3988a012462b84f509c101262568569074a012425683a50ad21554003867f25fe039c29c40a181de2eda04ec2ab223501d67d5802f1f99016600e80b9218e3eec028c01b16e900e60508f98802b016401c4007802a001c18980c1055600bc03a90f080330aac0124015802a44ac003c019000d00fe8468fff028e3e3c1658e5e803312b41d18c4508d6023200ac0c1003a0054005858b004d0056060801d00a2047401f8019095a2f5c72480151d82082c753403f803200742568bd71ced006600e80191f4e408408e8c7d2231006601584ad002a047400c8c450746100c1e18817096a15a4284921b1fda478c52a91aa8033183c256809d021200fc3dd82a100320b4a024c3f5021100fe6348049007e3a62024c01d21ad00fe2d38ae71fed007e00f8061079e012462380b7064a104401f406b972644d200fc06b003e0322058c0b1057a12fc3a68aeb01ea2bb2003c0c1000d02a626e9322801b003485c40998b2219f45bc40878982021a049c4c7057a0b2a043c2bd101d020617982f703a101f600e82b90002038c141407b801e42d2033c01d001a0e9c039807d21aa019c86690cf0b4a434c059807a80cf007403e90d500e6435c006800103aa145c043923f010210741e180930c1603340b1808500ce17949094093803a0a72043c4bf201d02068498cda80fb007403e84c7201d01f600e807d219a01cc86b801d1f2a0aec31f83a701521e2c9178283171a0c0c14490d30172183c08484ad01ce13ac24a84f709b501f615d8073003a435c28b84bd090602a43ec4073803a002c867807301764342039c01d0135005600d800b002901c673f85a51d0501b62d485a72285019e00e8ee70396435c0558e6500e6433a032c01d00cd018e238800080a72eac38681ba807700ec0738005001200b42208b4d09121034032401d81960074063923b05860942027d23b016e0942025c40d01f5007600e804b1f7d0136338860b020a035c36e820901c20b6432e82890936276a025c04d003a032c02780c10092311c096849b0806034c7e08f7d1e3e3f2402581a715d1013e063804d003a03c47de80cb020a3f0403e804f01ae3f24065806d03e2018a027c07d0196045c7e4404d9f76007600e80cb003f030402483cf188e12bc39e84d91272498200ec071003a0204029801f018e01f462690631d6201343a280dc803f013c0408053003a476400f906680a7020400e804f018e032c8ba82bb095a31341d18e8d20720f0c0294081803a013c8d4801d018e31348248c7d1d39013e00e804f22bd01b60658671023602041e18bc10649013e06580c7009e018c0f881050c1601b40d983c30b860206338860b0db2046c5e9865c809f013c038c01d22bd013e06580c70c16041433886dd0cba196c1568363096a013c03885bd0b1607042fd8a9d149e107490881f1053101c63ec878b096a032c06382ad003a082414480b301c2126c141847f2349018e04c81ce803b032c063801d01ee041407282c30126048404080cb00c6042c038918c80c7004c74980630842021c747412186fe18243068671036604c436c8129078612d432e81f1055a051481b85351d15046e36c82d8820b083c111811303a6083423b40f78196035c00e40e5a29e031c00e80cb0c1a072c16180931d120abc8ab4093830e084452f8bd707be32b4072401d803a017407b80c70126046c065401d81ee024c00e80c681030414040401d8196083c00e811b820a01c408b9168820b004c74540f7820a017407b4105818e03dc108812081ef024c078810501ed045e161825101c10416009813f019503de747801f1c9d03c607880c68127453c0638c4d01e2045c38192590196024c08280c301ee46f408d9054820b032c8258105023703841178208822f004c049cea71d3e024c72840f185860232072c6310b7503561088a5f07be49e4083406581e2039201dd23b094a019401d84130b9e199c2c080d50c05032e94692990196068462680dd15b604e2083c01d00b903260248c470192323a07bc01315ce046c3e58268814712740518b1881e30e941d183dd09c1031e06380df8422061c52f83df17ae15c419b863104ed0206038916880bb08440c38a5f07be29345eb808100b9033e15c84bf01e1032e06381870ae2297a063c0c71d12031c7118e39002e32a4727407b80f612b428a8c450746039c235841b063216242b48bcb09b5031e06392990296031c65481a0818f032c08380c701962a3406f91571df645440968f4b24b6033a06fc0f7018d032e06380f70182454c12981d50e161c1c3f087cb0ee6045c1f28061016e032c0968f4b049a037c92d8e13079e01240918322822f4574136915081ef052c0388ca92086034e1e781b2819f109415140c781ee094c063800701a6) (q (ReplayFast.packedGroup 6 0x21c558809501024aaa016c02b01ae00dc23c801901d20034004803b00ca005c6ed849b07460f0c0168e811f6600cc0499146806700ac06b8037003211e407480171bb6126c03381e9178a00f4582402d806e006423c80e90056035c00b8ddb09360e8c1e1800900762a943dd802d04fa447a016c00d001200ec016803f0e15005e00c8037097e0034015800900761f6401a91fb1d0247dc5618acf223d0036015800501fa002401d803708f200645eb849b0066010c25f8ddb0fb247ec00b80d7001a03a456185a7083a450458391f7223d005e01b801900ca2f5c24d80431bb61f843c984bf00660f7c004803b08f203a422d823b008e04ac26f84fd09fe13cc6378a6d050a302440982b10cda04f40a7881f1656301c9368545063e05c41cb80170e99010e019800501fa002401d815f217100ce0028cca8057001407e8009007600cc022802b2172035473e402b807600240159127008600cc032803708f2006425f8049223e015c52683df17ae0354208845b217a08ec02386c109e61ab46054057801200ec022802b00e10126022803b001200ac893807f008602ac01b4045807600240159127006e006402284bf006a2fa40244045807600240158039a24e001407e808c8057001407e80090076019401b84790032015c0158039041e4aac0228fad022a00f416789cf015244da01ec03708f2001407e803b012200f2022c0370032015c0158043001200ec25f803519b6447c14780448073010c019800501fa002401d8037003242e401a803880af010c019800501fa002401d805721720004731803907be1f84097835f1f25015e004803b041e041c73c4045807e05b2021c033001200ec862804301aa3a1a021c03b0012011400c8037000a03f489c84bf006a2fa4893806508f202c40bc80432299011601d80091f7100e600c8037097e002401d8ddb19b6126c88f83a514761382019c00900764b72016c037051e0062004c065006e002400c802d054e001407e82b90066046400d82910b4e21043c881f103ea1cec02d8eaa8067007400280fd00ca00dc0048019005a0a9c864402d801200dc23c801901d2019415c801d005a12fc019808b075e48f43db853f24b248746f183cd021e0a0c143834b05be189c0e2831b023e340c0f6402d800a03f400e8038801300dc23c801901d2001407e8065057200741e183a30742126c0198009081a00b4141825102f900b600e800501fa0f0c00480370746126c3c8847901d200cc70280450e0d009e000802d004d002601b8479003203a41d1849b0066001407e8065057200740048fdb21ca046400d82910f22159c39d8ea913fe016a004c00501fa015c004403380ca006415c8037000a12fc6ed8ac10fb21f8420e92c923f21e4c08881df016a01f2004c3a108060e8c24d8037003200740328005001204dc03980891bb62b040b6827d0fb210740e48fa1259247e40008fa7078e00cc7d24073803a3e640058fe480af0e8420183a30936001407e806500320ae400e8037026e01cc04a8aeb0036015c022810300010256032829102fa009c06b90f080e7019401b8019019e05b2032c065003a32f2032c03b2235010e1568066807702ec01bc043006e01d40328fba806f00ec021801d006e001c050403b8076010a030c0071d7d010e0398005006e010c05b806080ff169473f4073806e01b60039293224d01860608005223a0aac8644043806e03040de8043005e01b47de404380da3ea201bc073006e43740308fd0806f00dc03980e903b22ce201bc03b00e600dc7d78061008500f6305803c80e7007400282ab224100ee00e806d219a007400080c1000e009c01d807300962e62039c01d0182009c00c82b9050601cc3c5801323f207740f88007018a01fc526858517ad01b6030806500da001c00c82b9108207d40f88291003606f414187910e76016c062406d800e03040f28007037a00bc0364073972a0062032c061000e4822030c16900c20192033c225012901960de800f047d018600c82b9108207d40f8829100360a0c3c885a70e763adc02dc00507be2f5c068805a809700748658067218d00861c683850456345200cc0210032012c23c80610b4e403401780a680c3012c00c8005000e038a010c0190096030400280208033012c003801d003208b480c401980960064073801d017240d40039039208201cc80783432089012e81e80c7003a169c8074021813a032a00cc04b0032008403080bf20e6413406580af2031012e00c80050191006605f80050032027c2d280210b4e000480e804b1699008601080b301a6169406e80210166034c89385a700c9037600280bf0031034e002906f20e216a404d80c9803a0276155902a8043001404e8021013f00748114021819202fc04f9019205641cc8358f850522295409d8e570042416204fc5a7013d0326827904d006e409400e8266818f032406e40bf81a6031c07280c1016602fc013806f04c5039606380d301bb037400282ab2045038e155826281bb003c80640d3818e06f406480c10b4e032e815802f20b103260de800f196d031e0ca801d0136406c07f829a817711e401b40b7855600ba050c16f04650276155800e806f00dc007408d8b4a44d2041ccef00b101d600e90c680b3008c0e8824f06fa0a9201fc03f048d014689380498b4a) (ReplayFast.packedGroup 5 0x4c8a889fb0b7e00840669298802712fc9318f5c8007001c0078205071600e41558023000618fc01b903f1e5a08f402a80352071000e003800f040a0e2c01c82ab00462c0c00180331eae3a5c8c6823d1f92035c01a80130081000e0d08007001e08140e78219071600e41558023160612fc0018453163a1c842018175169204e401489fb012d00a603b8100802b0054003800f16060814155838b039e008c01c8219005200dc0fd8f2d1c9e100c02a8aa32072104c76f4029a06a001c00782050556008c003800f071600e431f8f4b0eaa015424d9151074a104c0104015802a456c0199298802b174c001904300660682001c0071606003c10281d105120e2c01c82ab0046000c0e784bf163a32bc9518015078648f455285090f6e48741418285055a0bf46f9803106d2005c01780331f923d5c74b810d2149009603190d08017001c0de800f25ba002c65d802501da065200dc2350fe200a2005c0070b4e06f400792dd001602f48bc8fc32312006c01d8039007a0064748903d03ea12fc0299187010a2c6c070403d800e0b0c8bc8f5100f245bc128923a807706f405e8125000e169c8bc8007037a003c96e85a7001600ec01c804f231201a48b7403b8b4e3f0c00d80c303b500e60c990c9000e007488e9161229e03ac58180331d1645a481b8c6d1f7900be003800f040a00bc1554035839e07444fd83368067001c007820503c60b141639301053e0b346754025803a02b2003c025000e4a62017cceb04d6020a016c04b223d00ae94e8206804b00cc01a802f004a00ac1028ceb05560b041ca8cef04422bcc0898df303c6090c02c402b806600d401680370056183c079402b806600d4017820503a20a24675820300723474003802b15d60ab46f985e5002a096a01cc033006a00b401c8037857a00bc10281d105120a0c3c591fb102a00da01cc03900c2169475d403980263f22010c021039e0744677833715120dfc60c4037857a0b42012c035006600bc012820500de33ac0e8823d066d00d6060800701d500ce036801d000e02f414e402d800e0682015c02b040a096c90b8099195900ae00a8dbb242e2de2002c00501f1006600280d8802f00140ae401584020052006c08f000100260968f40800b003400280fd001200ec032803708f200640169127002e273c019802b052a2b2405189f2805700ec004802d00a1005e01d8009005a449c01b8479003203a401583c701b6447c01a84bf002e2fa413e8fb2806b002401d8039005b001407e8009007600b4019803d00d500ce00c80090076003400280fd1cfa3eb408a802b0cfe00dc0328479059e273c89b84dd057a))) (q (ReplayFast.packedGroup 3 0x1400c90231cf212fc2d29127009a083c89484dd059e3ea495582bd05b50016003800b00f63be406f8e79002205b481140018072002c00e8075009600047ca8005004e39942848143201d00260058009003a003c012400d8016023c006805d003a39e4009803901fa007c77c801b223e4a7412e40138016003400e808f00ba39e4009800b001a007400a802b00590056005800d003a27ec7029125078610ac94e87b28027002c006801d2246023c02e8e791df2004410380c3005a44a42d2912701fe449414581b2801f002c04d4003800e003c00a82ab0046000c7a580070006003c102838b00722c0c8ab90351d12) (q (ReplayFast.packedGroup 2 0x433400e9121006e40ea002c00700022cc2001c0070002002c866801d00664482000c003001a00240008f41000200e4891800f224a0014003800b00f6017c81184bf08a62c743e285a50806104c893802d041e041421081411ba60dfc1f4908b225614240cd8135002d003e00380012246446c005807b0072) (ReplayFast.packedGroup 1 0xe000400590cd003a448400180a50071000e003800122a60014001917f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38032 : (runProg 6 (evenMask 217) (s38032,get4 s38032 0) p38032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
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
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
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
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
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
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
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
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h66 h74 h75 h85 h89 h98 h111 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s38032 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3820,(R (R (R Z7295 u21 21) u75 75) u85 85),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1017,Z4810,Z1017,Z1017⟩,⟨(R Z1923 u97 97),Z5597,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2865 u52 52),Z6646,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z289,Z4074,(R Z7400 u89 89),Z289⟩,⟨(R (R Z1275 u9 9) u17 17),Z4960,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z5964 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3108,Z6814,Z3108,Z3108⟩⟩,⟨⟨(R Z484 u9 9),Z4342,Z7548,(R Z484 u9 9)⟩,⟨Z1482,Z5066,Z1482,Z1482⟩,⟨(R u112 Z2285 112),(R Z6178 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3322,(R (R (R Z6977 u21 21) u85 85) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R Z723 u74 74),Z4614,(R (R Z7672 u21 21) u85 85),(R Z723 u74 74)⟩,⟨(R u96 Z1646 96),Z5227,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2463 48),Z6418,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3533,(R (R Z7179 u74 74) u75 75),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R Z7319 u75 75),(R u65 Z118 65)⟩,⟨Z1133,Z4889,Z1133,Z1133⟩,⟨Z1989,Z5704,Z1989,Z1989⟩,⟨Z2962,Z6718,Z2962,Z2962⟩⟩,⟨⟨Z333,Z4146,(R (R Z7430 u21 21) u85 85),Z333⟩,⟨(R (R Z1354 u74 74) u89 89),Z4981,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2159,Z6026,Z2159,Z2159⟩,⟨Z3153,(R Z6835 u89 89),Z3153,Z3153⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4406,(R (R Z7571 u21 21) u85 85),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1523 32),Z5104,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2326,(R Z6222 u74 74),Z2326,Z2326⟩,⟨Z3375,(R (R Z7042 u74 74) u89 89),Z3375,Z3375⟩⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z4686,(R Z7703 u89 89),(R (R Z773 u75 75) u111 111)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5263,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2519 113),(R (R Z6465 u21 21) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3613,(R Z7211 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3879,(R (R (R Z7340 u21 21) u75 75) u85 85),(R Z162 u3 3)⟩,⟨Z1191,Z4922,Z1191,Z1191⟩,⟨Z2019,Z5748,Z2019,Z2019⟩,⟨Z3005,(R Z6757 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z359,Z4210,Z7498,Z359⟩,⟨Z1380,Z5007,Z1380,Z1380⟩,⟨Z2205,(R Z6084 u118 118),Z2205,Z2205⟩,⟨(R Z3205 u118 118),Z6883,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z647,Z4470,(R Z7623 u118 118),Z647⟩,⟨(R u96 Z1561 96),Z5143,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2350 48),(R Z6268 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3425,(R (R Z7095 u21 21) u85 85),Z3425,Z3425⟩⟩,⟨⟨Z895,Z4740,Z7772,Z895⟩,⟨(R (R Z1817 u97 97) u115 115),Z5312,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u113 Z2724 113),(R Z6502 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3660,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4010,(R Z7369 u75 75),(R u65 Z225 65)⟩,⟨(R u32 Z1215 32),Z4939,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),Z5859,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3050 u115 115),(R (R Z6781 u21 21) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z403,Z4274,(R Z7519 u89 89),Z403⟩,⟨(R u32 Z1426 32),Z5036,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),Z6136,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3260 u111 111),(R Z6930 u75 75),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z676,Z4534,(R (R Z7653 u21 21) u85 85),Z676⟩,⟨(R u96 Z1602 96),Z5184,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),Z6338,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3455,(R Z7124 u89 89),Z3455,Z3455⟩⟩,⟨⟨Z967,Z4765,Z7813,Z967⟩,⟨(R u116 Z1863 116),Z5473,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6586,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3706,(R Z7262 u74 74),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R Z7305 u75 75),(R u65 Z28 65)⟩,⟨(R u116 Z1024 116),Z4817,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1946 u34 34),Z5640,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2890 u118 118),(R Z6684 u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z296 u66 66),Z4094,Z7410,(R Z296 u66 66)⟩,⟨Z1307,Z4968,Z1307,Z1307⟩,⟨Z2116,(R Z5986 u89 89),Z2116,Z2116⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z6818 u21 21) u85 85) u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z531,Z4358,(R Z7558 u118 118),Z531⟩,⟨Z1502,Z5070,Z1502,Z1502⟩,⟨Z2295,(R Z6184 u74 74),Z2295,Z2295⟩,⟨Z3326,(R (R Z6981 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z737,Z4634,(R (R (R Z7681 u21 21) u85 85) u118 118),Z737⟩,⟨(R u96 Z1650 96),Z5236,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2477 112),Z6440,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3553,(R (R Z7186 u74 74) u75 75),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3864,(R Z7325 u75 75),(R Z139 u75 75)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4905,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1995,Z5712,Z1995,Z1995⟩,⟨Z2978,Z6729,Z2978,Z2978⟩⟩,⟨⟨Z343,Z4162,(R Z7435 u89 89),Z343⟩,⟨(R (R Z1358 u74 74) u89 89),Z4992,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u98 Z2167 98),(R Z6036 u74 74),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3157,Z6848,Z3157,Z3157⟩⟩,⟨⟨(R Z617 u74 74),Z4422,(R (R Z7576 u21 21) u85 85),(R Z617 u74 74)⟩,⟨(R u32 Z1533 32),Z5116,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2331,(R Z6230 u74 74),Z2331,Z2331⟩,⟨Z3392,(R Z7053 u75 75),Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4702,(R Z7710 u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,Z5267,Z1770,Z1770⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R (R Z6476 u21 21) u85 85) u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3617,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z174,Z3884,(R (R Z7345 u75 75) u89 89),Z174⟩,⟨(R Z1195 u85 85),Z4926,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2027 u111 111),Z5792,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6763 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z375,Z4226,(R (R Z7503 u21 21) u85 85),Z375⟩,⟨(R (R Z1407 u75 75) u89 89),Z5016,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2211,(R Z6102 u74 74),Z2211,Z2211⟩,⟨Z3211,Z6897,Z3211,Z3211⟩⟩,⟨⟨Z652,Z4486,Z7629,Z652⟩,⟨(R u32 Z1574 32),Z5147,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),(R Z6284 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3433,Z7103,Z3433,Z3433⟩⟩,⟨⟨(R u50 Z903 50),Z4746,(R Z7789 u118 118),(R u50 Z903 50)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5368,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u50 Z2747 50),(R Z6522 u89 89),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3668,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4026,(R Z7376 u75 75),(R u65 Z238 65)⟩,⟨(R u32 Z1221 32),Z4943,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z5870,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3056,Z6797,Z3056,Z3056⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z4290,(R Z7534 u118 118),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u96 Z1440 96),Z5053,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),(R Z6150 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6948 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z680,Z4550,(R (R Z7658 u21 21) u85 85),Z680⟩,⟨(R u96 Z1606 96),Z5192,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2403 48),(R (R Z6356 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3464,(R Z7147 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R Z984 u115 115),Z4773,Z7830,(R Z984 u115 115)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5505,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2822,Z6594,Z2822,Z2822⟩,⟨Z3719,(R (R Z7267 u74 74) u118 118),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3831,(R (R Z7309 u75 75) u89 89),(R u1 Z36 1)⟩,⟨(R u116 Z1031 116),Z4843,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u98 Z1955 98),Z5658,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u113 Z2930 113),Z6702,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z308,Z4110,Z7419,Z308⟩,⟨Z1315,Z4972,Z1315,Z1315⟩,⟨(R Z2130 u97 97),Z5998,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3134,(R (R (R Z6824 u21 21) u85 85) u118 118),Z3134,Z3134⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4374,Z7562,(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1515 u89 89),Z5078,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2308,(R (R Z6190 u74 74) u89 89),Z2308,Z2308⟩,⟨Z3333,Z7014,Z3333,Z3333⟩⟩,⟨⟨Z741,Z4650,(R (R Z7685 u21 21) u85 85),Z741⟩,⟨(R u96 Z1654 96),Z5250,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3560,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z154,Z3870,(R Z7330 u75 75),Z154⟩,⟨Z1148,Z4911,Z1148,Z1148⟩,⟨Z2004,Z5730,Z2004,Z2004⟩,⟨Z2988,(R (R Z6736 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨Z347,Z4178,(R Z7443 u89 89),Z347⟩,⟨Z1363,Z4996,Z1363,Z1363⟩,⟨(R u98 Z2179 98),(R (R Z6053 u21 21) u85 85),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3167,Z6856,Z3167,Z3167⟩⟩,⟨⟨Z628,Z4438,(R Z7585 u89 89),Z628⟩,⟨(R u96 Z1547 96),Z5132,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2341,(R Z6244 u75 75),Z2341,Z2341⟩,⟨Z3397,(R Z7059 u75 75),Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4718,(R Z7716 u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5287,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2674 116),(R (R Z6482 u21 21) u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3642,(R (R Z7222 u74 74) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z186,Z3978,(R (R Z7350 u75 75) u89 89),Z186⟩,⟨Z1199,Z4930,Z1199,Z1199⟩,⟨(R u48 Z2032 48),Z5816,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3032,(R (R Z6768 u75 75) u89 89),Z3032,Z3032⟩⟩,⟨⟨Z380,Z4242,(R (R Z7508 u21 21) u85 85),Z380⟩,⟨(R Z1411 u75 75),Z5020,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2223,Z6110,Z2223,Z2223⟩,⟨Z3234,(R Z6904 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z660,Z4502,(R (R (R Z7635 u21 21) u85 85) u89 89),Z660⟩,⟨(R u32 Z1578 32),Z5163,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),Z6298,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3439,(R (R (R Z7113 u21 21) u85 85) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4754,Z7794,(R (R Z933 u66 66) u114 114)⟩,⟨(R u98 Z1848 98),Z5380,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2754,(R Z6528 u89 89),Z2754,Z2754⟩,⟨Z3677,(R (R Z7241 u74 74) u89 89),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z263,Z4042,(R (R Z7389 u75 75) u118 118),Z263⟩,⟨(R u96 Z1236 96),Z4947,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),(R Z5887 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u116 Z3080 116),Z6802,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z473,Z4310,Z7538,Z473⟩,⟨(R u96 Z1450 96),Z5058,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),Z6158,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6954 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z695,Z4574,(R (R Z7663 u21 21) u85 85),Z695⟩,⟨(R u32 Z1628 32),Z5203,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2407 48),Z6394,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3503,(R Z7164 u118 118),Z3503,Z3503⟩⟩,⟨⟨Z989,Z4779,(R Z7846 u118 118),Z989⟩,⟨Z1899,Z5534,Z1899,Z1899⟩,⟨Z2833,Z6602,Z2833,Z2833⟩,⟨Z3756,(R Z7275 u74 74),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3856,(R (R Z7315 u75 75) u118 118),(R u1 Z41 1)⟩,⟨Z1095,Z4870,Z1095,Z1095⟩,⟨(R u98 Z1968 98),Z5692,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2946,Z6710,Z2946,Z2946⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4126,(R (R Z7425 u21 21) u85 85),(R (R Z323 u3 3) u5 5)⟩,⟨Z1328,Z4977,Z1328,Z1328⟩,⟨(R Z2135 u97 97),(R Z6012 u118 118),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3147,(R (R Z6828 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨Z580,Z4390,Z7566,Z580⟩,⟨Z1519,Z5097,Z1519,Z1519⟩,⟨Z2313,(R Z6206 u74 74),Z2313,Z2313⟩,⟨Z3341,(R Z7029 u118 118),Z3341,Z3341⟩⟩,⟨⟨Z749,Z4670,(R Z7698 u89 89),Z749⟩,⟨(R u96 Z1658 96),Z5259,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2485 112),(R (R Z6460 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3572,(R Z7206 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z158,Z3875,(R (R (R Z7335 u21 21) u75 75) u85 85),Z158⟩,⟨Z1173,Z4916,Z1173,Z1173⟩,⟨Z2010,Z5743,Z2010,Z2010⟩,⟨(R Z2996 u114 114),(R (R (R Z6752 u21 21) u74 74) u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z351,Z4194,Z7492,Z351⟩,⟨Z1374,Z5001,Z1374,Z1374⟩,⟨Z2198,Z6070,Z2198,Z2198⟩,⟨Z3182,(R Z6875 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4454,Z7604,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),Z5139,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2345 u111 111),(R (R Z6250 u75 75) u89 89),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3417,(R (R Z7070 u21 21) u85 85),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4733,(R Z7728 u89 89),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1809,Z5304,Z1809,Z1809⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z6486 u21 21) u85 85),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3649,(R Z7226 u74 74),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3994,(R (R Z7365 u75 75) u118 118),(R Z190 u66 66)⟩,⟨(R u32 Z1206 32),Z4934,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),Z5836,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3044,(R Z6775 u75 75),Z3044,Z3044⟩⟩,⟨⟨Z389,Z4258,(R Z7513 u89 89),Z389⟩,⟨(R u32 Z1419 32),Z5031,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2238 u75 75) u111 111),(R (R Z6122 u21 21) u85 85),(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨Z3250,(R Z6909 u74 74),Z3250,Z3250⟩⟩,⟨⟨Z668,Z4518,(R (R (R Z7640 u21 21) u85 85) u89 89),Z668⟩,⟨(R u32 Z1582 32),Z5178,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),Z6318,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3449,(R (R Z7117 u21 21) u85 85),Z3449,Z3449⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4759,Z7801,(R (R Z957 u3 3) u17 17)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5422,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨Z2797,Z6574,Z2797,Z2797⟩,⟨Z3699,(R (R Z7246 u74 74) u89 89),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4058,(R Z7394 u75 75),(R Z272 u5 5)⟩,⟨(R u96 Z1244 96),Z4951,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,Z5956,Z2083,Z2083⟩,⟨(R u116 Z3093 116),(R (R Z6806 u21 21) u85 85),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z478,Z4326,Z7543,Z478⟩,⟨(R u96 Z1457 96),Z5062,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),(R (R Z6172 u74 74) u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3317,(R (R Z6959 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z707,Z4598,(R (R (R Z7668 u21 21) u85 85) u118 118),Z707⟩,⟨(R u32 Z1642 32),Z5217,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),(R (R Z6402 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3512,(R (R Z7174 u74 74) u75 75),Z3512,Z3512⟩⟩,⟨⟨Z997,Z4801,Z997,Z997⟩,⟨Z1912,Z5541,Z1912,Z1912⟩,⟨(R Z2838 u115 115),Z6622,(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3761,(R Z7288 u74 74),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R (R Z7296 u75 75) u89 89),(R u65 Z24 65)⟩,⟨Z1018,Z4812,Z1018,Z1018⟩,⟨Z1924,Z5602,Z1924,Z1924⟩,⟨(R Z2866 u52 52),Z6648,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z293,Z4078,Z7403,Z293⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4961,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5974,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3109,Z6815,Z3109,Z3109⟩⟩,⟨⟨Z518,Z4346,Z7549,Z518⟩,⟨Z1485,Z5067,Z1485,Z1485⟩,⟨(R u112 Z2286 112),(R Z6179 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3323,(R (R Z6978 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨Z724,Z4618,(R (R (R Z7678 u21 21) u85 85) u118 118),Z724⟩,⟨(R u96 Z1647 96),Z5230,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2466 48),Z6422,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3536,(R (R Z7180 u74 74) u75 75),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R (R (R Z7320 u21 21) u75 75) u85 85),(R u65 Z126 65)⟩,⟨Z1138,Z4900,Z1138,Z1138⟩,⟨Z1990,Z5705,Z1990,Z1990⟩,⟨(R u50 Z2964 50),(R (R Z6719 u21 21) u85 85),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z334,Z4150,(R (R Z7431 u21 21) u85 85),Z334⟩,⟨(R Z1355 u89 89),Z4983,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2162 u34 34),Z6030,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3154,(R Z6836 u89 89),Z3154,Z3154⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4410,(R (R (R Z7573 u21 21) u85 85) u118 118),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1530 32),Z5106,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2327,(R Z6224 u74 74),Z2327,Z2327⟩,⟨Z3382,(R Z7044 u74 74),Z3382,Z3382⟩⟩,⟨⟨(R Z774 u111 111),Z4690,(R Z7704 u89 89),(R Z774 u111 111)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5264,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R Z6466 u21 21) u85 85),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩,⟨Z3614,(R Z7212 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3880,(R (R (R Z7341 u21 21) u75 75) u85 85),(R Z163 u3 3)⟩,⟨Z1192,Z4923,Z1192,Z1192⟩,⟨Z2022,Z5749,Z2022,Z2022⟩,⟨Z3006,(R Z6760 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z360,Z4214,Z7499,Z360⟩,⟨Z1383,Z5013,Z1383,Z1383⟩,⟨Z2207,Z6090,Z2207,Z2207⟩,⟨Z3207,(R Z6884 u74 74),Z3207,Z3207⟩⟩,⟨⟨Z648,Z4474,(R Z7624 u118 118),Z648⟩,⟨Z1570,Z5144,Z1570,Z1570⟩,⟨(R u48 Z2351 48),(R (R Z6274 u75 75) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3427,(R Z7096 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z897,Z4742,Z7773,Z897⟩,⟨Z1818,Z5342,Z1818,Z1818⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6506 u89 89),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3663,(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4014,(R Z7370 u75 75),(R u65 Z227 65)⟩,⟨(R u32 Z1216 32),Z4940,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),Z5862,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3051 u115 115),Z6793,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z404,Z4278,(R Z7521 u89 89),Z404⟩,⟨(R u32 Z1430 32),Z5042,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2247 48),Z6138,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3261 u111 111),(R (R Z6934 u21 21) u85 85),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z677,Z4538,(R (R (R Z7655 u21 21) u85 85) u118 118),Z677⟩,⟨(R u96 Z1603 96),Z5185,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z6342,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3456,(R Z7140 u118 118),Z3456,Z3456⟩⟩,⟨⟨Z968,Z4767,Z7817,Z968⟩,⟨(R u116 Z1864 116),Z5498,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2815,Z6588,Z2815,Z2815⟩,⟨Z3708,(R Z7263 u74 74),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,(R Z7306 u75 75),(R u65 Z29 65)⟩,⟨(R u116 Z1025 116),Z4820,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1950 u34 34),Z5641,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2921 113),(R Z6686 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z298 u66 66),Z4098,(R (R Z7411 u21 21) u85 85),(R Z298 u66 66)⟩,⟨Z1312,Z4969,Z1312,Z1312⟩,⟨Z2119,(R Z5988 u89 89),Z2119,Z2119⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6820 u21 21) u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4362,(R Z7559 u118 118),(R (R Z533 u3 3) u9 9)⟩,⟨Z1508,Z5071,Z1508,Z1508⟩,⟨Z2302,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2302,Z2302⟩,⟨Z3327,(R Z6989 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z738,Z4638,(R (R Z7682 u21 21) u85 85),Z738⟩,⟨(R u96 Z1651 96),Z5241,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2478 112),Z6444,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3555,(R (R Z7187 u74 74) u75 75),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z141,Z3866,(R (R Z7327 u75 75) u118 118),Z141⟩,⟨(R (R Z1145 u85 85) u118 118),Z4906,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1996,Z5723,Z1996,Z1996⟩,⟨Z2979,(R Z6731 u74 74),Z2979,Z2979⟩⟩,⟨⟨Z344,Z4166,(R Z7437 u89 89),Z344⟩,⟨(R Z1359 u74 74),Z4993,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2168,Z6046,Z2168,Z2168⟩,⟨Z3158,(R Z6851 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z618,Z4426,(R (R Z7577 u21 21) u85 85),Z618⟩,⟨(R u32 Z1534 32),Z5121,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2338,(R Z6234 u75 75),Z2338,Z2338⟩,⟨Z3393,(R Z7055 u75 75),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4706,(R Z7711 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5272,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u116 Z2671 116),(R (R Z6478 u21 21) u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3618,(R (R Z7216 u74 74) u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z177,Z3885,(R (R Z7346 u75 75) u89 89),Z177⟩,⟨(R Z1196 u85 85),Z4927,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2028 u111 111),Z5794,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6765 u75 75),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z377,Z4230,(R (R Z7504 u21 21) u85 85),Z377⟩,⟨(R Z1408 u89 89),Z5017,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2212,(R Z6104 u74 74),Z2212,Z2212⟩,⟨Z3222,Z6898,Z3222,Z3222⟩⟩,⟨⟨Z653,Z4490,Z7630,Z653⟩,⟨(R u32 Z1575 32),Z5152,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),(R Z6286 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3434,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3434,Z3434⟩⟩,⟨⟨Z920,Z4751,(R Z7790 u118 118),Z920⟩,⟨(R u98 Z1845 98),Z5375,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2748,(R Z6524 u89 89),Z2748,Z2748⟩,⟨Z3670,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z247,Z4030,(R (R Z7378 u75 75) u118 118),Z247⟩,⟨(R u96 Z1229 96),Z4944,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z5871,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3075,Z6798,Z3075,Z3075⟩⟩,⟨⟨Z470,Z4294,Z7535,Z470⟩,⟨(R u96 Z1444 96),Z5055,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),(R Z6152 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6950,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z692,Z4558,(R (R Z7659 u21 21) u85 85),Z692⟩,⟨(R u96 Z1607 96),Z5197,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),(R Z6358 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3465,Z7148,Z3465,Z3465⟩⟩,⟨⟨(R Z985 u115 115),Z4775,Z7832,(R Z985 u115 115)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5508,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2823,Z6596,Z2823,Z2823⟩,⟨Z3724,(R Z7268 u74 74),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3832,(R Z7311 u75 75),(R u1 Z37 1)⟩,⟨(R u116 Z1034 116),Z4848,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u98 Z1957 98),Z5679,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2933 113),Z6704,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z309,Z4114,Z7421,Z309⟩,⟨Z1316,Z4973,Z1316,Z1316⟩,⟨(R Z2131 u97 97),Z6002,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3135,(R (R Z6825 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z565,Z4378,Z7563,Z565⟩,⟨(R Z1516 u85 85),Z5083,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2310,(R Z6198 u74 74),Z2310,Z2310⟩,⟨Z3335,(R Z7017 u118 118),Z3335,Z3335⟩⟩,⟨⟨Z742,Z4654,(R (R Z7686 u21 21) u85 85),Z742⟩,⟨(R u96 Z1655 96),Z5252,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3561,(R Z7202 u74 74),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z155,Z3872,(R Z7331 u75 75),Z155⟩,⟨Z1165,Z4912,Z1165,Z1165⟩,⟨Z2006,Z5731,Z2006,Z2006⟩,⟨Z2991,(R (R Z6748 u74 74) u75 75),Z2991,Z2991⟩⟩,⟨⟨Z348,Z4182,(R Z7469 u118 118),Z348⟩,⟨Z1364,Z4997,Z1364,Z1364⟩,⟨(R Z2185 u74 74),(R (R Z6054 u21 21) u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3175,(R Z6858 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z634,Z4442,Z7598,Z634⟩,⟨(R u96 Z1548 96),Z5133,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2342 u111 111),(R (R (R Z6245 u21 21) u75 75) u85 85),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3399,(R Z7060 u75 75),Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4722,(R (R Z7723 u89 89) u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1796,Z5293,Z1796,Z1796⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z6483 u21 21) u85 85),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3644,(R Z7223 u74 74),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z187,Z3982,(R (R Z7351 u75 75) u89 89),Z187⟩,⟨(R Z1200 u85 85),Z4931,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2035 48),Z5825,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3035,(R Z6770 u75 75),Z3035,Z3035⟩⟩,⟨⟨Z382,Z4246,(R (R Z7509 u21 21) u85 85),Z382⟩,⟨(R (R Z1412 u75 75) u89 89),Z5021,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2229,Z6118,Z2229,Z2229⟩,⟨Z3235,(R (R (R Z6905 u21 21) u74 74) u85 85),Z3235,Z3235⟩⟩,⟨⟨Z665,Z4506,(R (R (R Z7636 u21 21) u85 85) u89 89),Z665⟩,⟨(R u32 Z1579 32),Z5167,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),(R (R Z6302 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3445,(R (R Z7114 u21 21) u85 85),Z3445,Z3445⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4755,Z7795,(R (R Z934 u66 66) u114 114)⟩,⟨(R u116 Z1850 116),Z5391,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2787,(R Z6532 u89 89),Z2787,Z2787⟩,⟨Z3680,(R (R (R Z7243 u74 74) u89 89) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z267,Z4046,(R (R Z7390 u75 75) u118 118),Z267⟩,⟨(R u96 Z1238 96),Z4948,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),Z5951,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u116 Z3086 116),Z6803,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z474,Z4314,Z7539,Z474⟩,⟨(R u96 Z1451 96),Z5059,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),Z6162,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6956,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z697,Z4578,(R (R Z7664 u21 21) u85 85),Z697⟩,⟨(R u32 Z1629 32),Z5211,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),Z6398,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3505,(R Z7165 u118 118),Z3505,Z3505⟩⟩,⟨⟨Z990,Z4790,(R Z7847 u118 118),Z990⟩,⟨Z1900,Z5537,Z1900,Z1900⟩,⟨(R Z2834 u115 115),Z6614,(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3758,(R (R Z7283 u74 74) u118 118),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3857,(R Z7316 u75 75),(R u1 Z43 1)⟩,⟨Z1114,Z4873,Z1114,Z1114⟩,⟨(R Z1974 u118 118),Z5694,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u50 Z2957 50),Z6712,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R Z325 u3 3),Z4130,(R (R Z7426 u21 21) u85 85),(R Z325 u3 3)⟩,⟨Z1333,Z4978,Z1333,Z1333⟩,⟨Z2136,Z6014,Z2136,Z2136⟩,⟨Z3150,(R Z6830 u89 89),Z3150,Z3150⟩⟩,⟨⟨Z588,Z4394,(R (R (R Z7567 u21 21) u85 85) u89 89),Z588⟩,⟨(R u32 Z1520 32),Z5100,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2314,(R (R Z6214 u74 74) u118 118),Z2314,Z2314⟩,⟨Z3351,(R Z7030 u118 118),Z3351,Z3351⟩⟩,⟨⟨Z764,Z4674,(R (R Z7700 u89 89) u118 118),Z764⟩,⟨(R u98 Z1749 98),Z5260,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 (R Z2487 u111 111) 112),(R (R Z6461 u21 21) u85 85),(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,⟨Z3579,(R Z7207 u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z159,Z3876,(R (R (R Z7336 u21 21) u75 75) u85 85),Z159⟩,⟨Z1180,Z4919,Z1180,Z1180⟩,⟨Z2013,Z5744,Z2013,Z2013⟩,⟨(R Z2997 u114 114),(R (R Z6753 u74 74) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z352,Z4198,Z7494,Z352⟩,⟨Z1375,Z5002,Z1375,Z1375⟩,⟨Z2200,Z6074,Z2200,Z2200⟩,⟨Z3184,(R Z6876 u118 118),Z3184,Z3184⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4458,Z7608,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z5140,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2347 u111 111),(R (R Z6252 u75 75) u89 89),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3418,(R (R Z7083 u21 21) u85 85),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4734,(R Z7730 u89 89),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5305,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z6488 u21 21) u85 85),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3651,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3998,(R Z7366 u75 75),(R Z191 u66 66)⟩,⟨(R u32 Z1209 32),Z4935,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),Z5837,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3046 u115 115),(R Z6776 u75 75),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z392,Z4262,(R Z7514 u89 89),Z392⟩,⟨(R u32 Z1420 32),Z5033,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2240 u75 75) u111 111),(R (R Z6124 u21 21) u85 85),(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,⟨Z3252,(R Z6914 u74 74),Z3252,Z3252⟩⟩,⟨⟨Z669,Z4522,(R (R (R Z7641 u21 21) u85 85) u89 89),Z669⟩,⟨(R u96 Z1599 96),Z5181,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),Z6322,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3451,(R Z7119 u89 89),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4760,(R Z7808 u118 118),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5432,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨Z2807,Z6576,Z2807,Z2807⟩,⟨Z3701,(R Z7257 u74 74),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z281,Z4062,(R Z7395 u75 75),Z281⟩,⟨(R u96 Z1245 96),Z4956,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,Z5958,Z2084,Z2084⟩,⟨(R u116 Z3098 116),(R Z6807 u89 89),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z479,Z4330,Z7544,Z479⟩,⟨(R u96 Z1458 96),Z5063,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),(R Z6174 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3319,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3319,Z3319⟩⟩,⟨⟨(R Z719 u74 74),Z4602,(R (R Z7669 u21 21) u85 85),(R Z719 u74 74)⟩,⟨(R u96 Z1643 96),Z5223,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),(R (R Z6404 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3514,(R (R Z7175 u74 74) u75 75),Z3514,Z3514⟩⟩,⟨⟨(R Z1014 u52 52),Z4804,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1919 u97 97),Z5583,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2839 u115 115),(R Z6636 u118 118),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3762,(R Z7290 u74 74),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R Z7298 u75 75),(R u65 Z25 65)⟩,⟨(R u116 Z1019 116),Z4814,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1933,Z5603,Z1933,Z1933⟩,⟨(R u116 Z2872 116),Z6652,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R Z294 u66 66),Z4082,Z7404,(R Z294 u66 66)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4966,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2110,(R (R Z5981 u21 21) u85 85),Z2110,Z2110⟩,⟨Z3115,Z6816,Z3115,Z3115⟩⟩,⟨⟨Z519,Z4350,Z7550,Z519⟩,⟨Z1489,Z5068,Z1489,Z1489⟩,⟨(R u112 Z2287 112),(R Z6180 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3324,(R (R Z6979 u21 21) u85 85),Z3324,Z3324⟩⟩,⟨⟨Z735,Z4626,(R (R (R Z7679 u21 21) u85 85) u118 118),Z735⟩,⟨(R u96 Z1648 96),Z5231,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2467 48),Z6434,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3540,(R (R (R Z7183 u74 74) u75 75) u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,(R (R Z7321 u75 75) u89 89),(R u65 Z127 65)⟩,⟨(R Z1142 u85 85),Z4903,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1993,Z5706,Z1993,Z1993⟩,⟨Z2965,(R Z6720 u89 89),Z2965,Z2965⟩⟩,⟨⟨Z335,Z4154,(R (R Z7432 u21 21) u85 85),Z335⟩,⟨(R (R Z1356 u74 74) u89 89),Z4985,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u98 Z2164 98),(R Z6034 u74 74),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3155,(R Z6837 u89 89),Z3155,Z3155⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4414,(R (R Z7574 u21 21) u85 85),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1531 32),Z5107,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2329,(R Z6226 u74 74),Z2329,Z2329⟩,⟨Z3384,(R Z7045 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z4694,(R Z7705 u89 89),(R (R Z775 u75 75) u111 111)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5265,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R (R Z6473 u21 21) u85 85) u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3615,(R Z7213 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3881,(R (R (R Z7342 u21 21) u75 75) u85 85),(R Z165 u3 3)⟩,⟨Z1193,Z4924,Z1193,Z1193⟩,⟨(R Z2024 u111 111),Z5785,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3009,(R Z6761 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z372,Z4218,Z7500,Z372⟩,⟨Z1395,Z5014,Z1395,Z1395⟩,⟨Z2208,Z6094,Z2208,Z2208⟩,⟨(R Z3208 u118 118),Z6887,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z650,Z4478,Z7627,Z650⟩,⟨Z1572,Z5145,Z1572,Z1572⟩,⟨(R u48 Z2352 48),(R (R Z6276 u75 75) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3428,Z7098,Z3428,Z3428⟩⟩,⟨⟨(R u50 Z898 50),Z4743,(R Z7787 u118 118),(R u50 Z898 50)⟩,⟨Z1827,Z5353,Z1827,Z1827⟩,⟨(R u50 Z2745 50),(R (R Z6516 u89 89) u118 118),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3665,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4018,(R (R Z7372 u75 75) u118 118),(R u65 Z231 65)⟩,⟨(R u32 Z1218 32),Z4941,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),Z5865,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3052,(R (R Z6794 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z405,Z4282,Z7531,Z405⟩,⟨(R u32 Z1431 32),Z5044,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),Z6140,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3262 u111 111),Z6946,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z678,Z4542,(R (R Z7656 u21 21) u85 85),Z678⟩,⟨(R u96 Z1604 96),Z5186,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),Z6348,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3460,Z7141,Z3460,Z3460⟩⟩,⟨⟨Z970,Z4769,(R Z7823 u118 118),Z970⟩,⟨Z1871,Z5501,Z1871,Z1871⟩,⟨Z2817,Z6590,Z2817,Z2817⟩,⟨Z3710,(R Z7264 u74 74),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R Z7307 u75 75),(R u65 Z31 65)⟩,⟨(R u116 Z1028 116),Z4822,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u98 Z1951 98),Z5649,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2924 113),(R Z6688 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z299 u66 66),Z4102,(R Z7412 u89 89),(R Z299 u66 66)⟩,⟨Z1313,Z4970,Z1313,Z1313⟩,⟨Z2121,Z5994,Z2121,Z2121⟩,⟨Z3132,(R (R Z6821 u21 21) u85 85),Z3132,Z3132⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4366,(R Z7560 u118 118),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5072,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2304,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2304,Z2304⟩,⟨Z3328,(R Z6990 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z739,Z4642,(R (R Z7683 u21 21) u85 85),Z739⟩,⟨(R u96 Z1652 96),Z5242,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2479 112),Z6446,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3557,(R Z7188 u74 74),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z152,Z3868,(R Z7328 u75 75),Z152⟩,⟨(R (R Z1146 u85 85) u118 118),Z4907,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2001,Z5727,Z2001,Z2001⟩,⟨Z2984,(R Z6732 u75 75),Z2984,Z2984⟩⟩,⟨⟨Z345,Z4170,(R Z7441 u89 89),Z345⟩,⟨Z1360,Z4994,Z1360,Z1360⟩,⟨(R u98 Z2170 98),Z6048,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3163,Z6852,Z3163,Z3163⟩⟩,⟨⟨Z621,Z4430,(R Z7579 u89 89),Z621⟩,⟨(R u32 Z1535 32),Z5122,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2339,(R Z6240 u75 75),Z2339,Z2339⟩,⟨Z3394,(R (R (R Z7056 u21 21) u75 75) u85 85),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4710,(R (R Z7713 u89 89) u118 118),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5277,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2672 116),(R (R Z6480 u21 21) u85 85),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3619,(R Z7218 u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z184,Z3886,(R (R (R Z7348 u75 75) u89 89) u118 118),Z184⟩,⟨(R Z1197 u85 85),Z4928,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2029 u111 111),Z5800,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6766 u75 75),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z378,Z4234,(R (R Z7505 u21 21) u85 85),Z378⟩,⟨(R (R Z1409 u75 75) u89 89),Z5018,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2217,(R Z6106 u75 75),Z2217,Z2217⟩,⟨Z3228,(R (R Z6901 u74 74) u75 75),Z3228,Z3228⟩⟩,⟨⟨Z654,Z4494,Z7632,Z654⟩,⟨(R u32 Z1576 32),Z5157,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),(R Z6288 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3436,(R (R Z7109 u21 21) u85 85),Z3436,Z3436⟩⟩,⟨⟨(R Z930 u66 66),Z4752,Z7791,(R Z930 u66 66)⟩,⟨(R u98 Z1846 98),Z5376,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2749,(R Z6525 u89 89),Z2749,Z2749⟩,⟨Z3672,(R (R Z7239 u74 74) u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z261,Z4034,(R Z7381 u75 75),Z261⟩,⟨(R u96 Z1232 96),Z4945,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z5872,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3077 u52 52),Z6799,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z471,Z4298,Z7536,Z471⟩,⟨(R u96 Z1445 96),Z5056,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),Z6154,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6951,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z693,Z4566,(R (R Z7660 u21 21) u85 85),Z693⟩,⟨(R u96 Z1608 96),Z5198,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),Z6366,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3500,(R Z7153 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R Z986 u115 115),Z4776,(R Z7843 u118 118),(R Z986 u115 115)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5524,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2827,Z6598,Z2827,Z2827⟩,⟨Z3733,(R Z7271 u74 74),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3852,(R Z7312 u75 75),(R u1 Z38 1)⟩,⟨(R u116 Z1035 116),Z4854,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1959,Z5681,Z1959,Z1959⟩,⟨(R u113 Z2936 113),Z6706,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z310,Z4118,Z7422,Z310⟩,⟨Z1317,Z4974,Z1317,Z1317⟩,⟨(R Z2133 u97 97),Z6004,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3141,(R (R Z6826 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨Z567,Z4382,Z7564,Z567⟩,⟨(R (R Z1517 u85 85) u89 89),Z5091,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2311,(R Z6200 u74 74),Z2311,Z2311⟩,⟨Z3337,(R Z7027 u118 118),Z3337,Z3337⟩⟩,⟨⟨Z747,Z4662,(R (R Z7687 u21 21) u85 85),Z747⟩,⟨(R u96 Z1656 96),Z5253,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2483 112),(R (R Z6457 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3564,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z156,Z3873,(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),Z156⟩,⟨Z1167,Z4913,Z1167,Z1167⟩,⟨Z2007,Z5733,Z2007,Z2007⟩,⟨(R Z2993 u114 114),(R Z6750 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z349,Z4186,(R (R Z7489 u21 21) u85 85),Z349⟩,⟨Z1370,Z4999,Z1370,Z1370⟩,⟨Z2189,(R (R Z6056 u21 21) u85 85),Z2189,Z2189⟩,⟨Z3176,Z6859,Z3176,Z3176⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4446,(R Z7600 u118 118),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),Z5137,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2343 u111 111),(R (R (R Z6246 u21 21) u75 75) u85 85),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3412,(R (R Z7063 u75 75) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4726,(R (R Z7724 u89 89) u118 118),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1798,Z5298,Z1798,Z1798⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z6484 u21 21) u85 85),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3645,(R Z7224 u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3986,(R (R Z7352 u75 75) u89 89),(R Z188 u66 66)⟩,⟨Z1201,Z4932,Z1201,Z1201⟩,⟨(R u48 Z2038 48),Z5827,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3037,(R Z6771 u75 75),Z3037,Z3037⟩⟩,⟨⟨Z383,Z4250,(R (R Z7510 u21 21) u85 85),Z383⟩,⟨Z1413,Z5029,Z1413,Z1413⟩,⟨(R Z2236 u111 111),Z6120,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3236,(R (R Z6906 u74 74) u89 89),Z3236,Z3236⟩⟩,⟨⟨Z666,Z4510,(R (R (R (R Z7638 u21 21) u85 85) u89 89) u118 118),Z666⟩,⟨(R u32 Z1580 32),Z5173,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),(R (R Z6304 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3446,(R (R Z7115 u21 21) u85 85),Z3446,Z3446⟩⟩,⟨⟨Z936,Z4756,Z7796,Z936⟩,⟨(R u116 Z1852 116),Z5414,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2795,Z6570,Z2795,Z2795⟩,⟨Z3684,(R (R Z7244 u74 74) u89 89),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4050,(R (R Z7391 u75 75) u118 118),(R Z269 u5 5)⟩,⟨(R u96 Z1241 96),Z4949,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),Z5954,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u116 Z3087 116),Z6804,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z475,Z4318,(R Z7541 u118 118),Z475⟩,⟨(R u96 Z1452 96),Z5060,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),Z6166,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6957,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z705,Z4582,(R (R Z7665 u21 21) u85 85),Z705⟩,⟨(R u32 Z1633 32),Z5213,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2409 48),Z6400,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3506,Z7167,Z3506,Z3506⟩⟩,⟨⟨Z992,Z4793,Z992,Z992⟩,⟨Z1905,Z5538,Z1905,Z1905⟩,⟨(R Z2835 u115 115),Z6616,(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3759,(R (R Z7284 u74 74) u118 118),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3858,(R Z7317 u75 75),(R u65 Z115 65)⟩,⟨(R Z1116 u21 21),Z4875,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1977,Z5696,Z1977,Z1977⟩,⟨Z2958,(R Z6714 u74 74),Z2958,Z2958⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4138,(R (R Z7427 u21 21) u85 85),(R (R Z326 u3 3) u5 5)⟩,⟨Z1348,Z4979,Z1348,Z1348⟩,⟨Z2146,Z6020,Z2146,Z2146⟩,⟨Z3151,(R Z6831 u89 89),Z3151,Z3151⟩⟩,⟨⟨Z590,Z4398,(R (R Z7569 u21 21) u85 85),Z590⟩,⟨(R u32 Z1521 32),Z5101,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2315,(R (R Z6216 u74 74) u118 118),Z2315,Z2315⟩,⟨Z3352,Z7032,Z3352,Z3352⟩⟩,⟨⟨(R Z771 u75 75),Z4678,(R Z7701 u89 89),(R Z771 u75 75)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5261,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2515 113),(R (R Z6462 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3589,(R Z7208 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z160,Z3877,(R (R (R (R Z7338 u21 21) u75 75) u85 85) u118 118),Z160⟩,⟨Z1181,Z4920,Z1181,Z1181⟩,⟨Z2015,Z5745,Z2015,Z2015⟩,⟨(R Z2998 u114 114),(R Z6755 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z353,Z4202,(R Z7496 u118 118),Z353⟩,⟨Z1376,Z5004,Z1376,Z1376⟩,⟨Z2203,Z6076,Z2203,Z2203⟩,⟨Z3190,Z6878,Z3190,Z3190⟩⟩,⟨⟨Z645,Z4462,(R Z7613 u118 118),Z645⟩,⟨(R u96 Z1559 96),Z5141,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2348,(R Z6260 u75 75),Z2348,Z2348⟩,⟨Z3422,(R Z7084 u89 89),Z3422,Z3422⟩⟩,⟨⟨Z883,Z4736,(R Z7732 u89 89),Z883⟩,⟨(R (R Z1814 u97 97) u115 115),Z5306,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u113 Z2718 113),(R (R Z6492 u21 21) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3654,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4002,(R Z7367 u75 75),(R Z193 u66 66)⟩,⟨(R u32 Z1210 32),Z4936,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),Z5849,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3047 u115 115),(R Z6777 u75 75),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z398,Z4266,(R Z7515 u89 89),Z398⟩,⟨(R u32 Z1424 32),Z5034,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2241 u75 75) u111 111),(R Z6126 u89 89),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z3255,(R Z6915 u74 74),Z3255,Z3255⟩⟩,⟨⟨Z670,Z4526,(R (R (R Z7642 u21 21) u85 85) u89 89),Z670⟩,⟨(R u96 Z1600 96),Z5182,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),(R Z6330 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3452,(R Z7120 u89 89),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4762,(R Z7809 u118 118),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1859 98),Z5453,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6582 u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3703,(R (R Z7260 u74 74) u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z282,Z4066,(R Z7397 u75 75),Z282⟩,⟨(R u96 Z1247 96),Z4957,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5960,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3101,Z6809,Z3101,Z3101⟩⟩,⟨⟨(R Z481 u9 9),Z4334,Z7545,(R Z481 u9 9)⟩,⟨Z1466,Z5064,Z1466,Z1466⟩,⟨(R u112 Z2280 112),(R Z6175 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3320,(R (R Z6973 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨(R Z720 u74 74),Z4606,(R (R Z7670 u21 21) u85 85),(R Z720 u74 74)⟩,⟨(R u96 Z1644 96),Z5224,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),(R Z6408 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3528,(R (R (R (R Z7176 u21 21) u74 74) u75 75) u85 85),Z3528,Z3528⟩⟩,⟨⟨(R Z1015 u52 52),Z4805,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1920 u97 97),Z5586,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2840,Z6638,Z2840,Z2840⟩,⟨Z3763,(R Z7291 u74 74),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R Z7299 u75 75),(R u65 Z26 65)⟩,⟨(R u116 Z1022 116),Z4816,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1934,Z5638,Z1934,Z1934⟩,⟨(R u116 Z2885 116),(R Z6680 u118 118),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R Z295 u66 66),Z4090,Z7408,(R Z295 u66 66)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4967,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2113,(R (R Z5982 u21 21) u85 85),Z2113,Z2113⟩,⟨Z3121,Z6817,Z3121,Z3121⟩⟩,⟨⟨Z522,Z4354,Z7551,Z522⟩,⟨(R Z1490 u21 21),Z5069,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2292,(R Z6182 u74 74),Z2292,Z2292⟩,⟨Z3325,(R (R Z6980 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨Z736,Z4630,(R (R (R Z7680 u21 21) u85 85) u118 118),Z736⟩,⟨(R u96 Z1649 96),Z5235,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),Z6436,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3542,(R (R Z7185 u74 74) u75 75),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R Z7323 u75 75),(R u65 Z130 65)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4904,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1994,Z5707,Z1994,Z1994⟩,⟨(R u50 Z2966 50),(R Z6726 u118 118),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z336,Z4158,(R (R Z7433 u21 21) u85 85),Z336⟩,⟨(R (R Z1357 u74 74) u89 89),Z4991,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2165,(R Z6035 u74 74),Z2165,Z2165⟩,⟨Z3156,(R Z6838 u89 89),Z3156,Z3156⟩⟩,⟨⟨(R Z616 u75 75),Z4418,(R (R Z7575 u21 21) u85 85),(R Z616 u75 75)⟩,⟨(R u32 Z1532 32),Z5110,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2330,(R Z6228 u74 74),Z2330,Z2330⟩,⟨Z3385,(R Z7049 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z777,Z4698,(R Z7708 u89 89),Z777⟩,⟨Z1765,Z5266,Z1765,Z1765⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R (R Z6474 u21 21) u85 85) u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3616,(R Z7214 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z173,Z3883,(R (R Z7344 u75 75) u89 89),Z173⟩,⟨Z1194,Z4925,Z1194,Z1194⟩,⟨(R Z2025 u111 111),Z5788,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3018,(R Z6762 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z374,Z4222,(R (R (R Z7501 u21 21) u85 85) u89 89),Z374⟩,⟨Z1404,Z5015,Z1404,Z1404⟩,⟨Z2209,Z6100,Z2209,Z2209⟩,⟨(R Z3210 u118 118),(R (R Z6889 u21 21) u85 85),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z651,Z4482,Z7628,Z651⟩,⟨(R u32 Z1573 32),Z5146,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),(R Z6282 u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3430,Z7099,Z3430,Z3430⟩⟩,⟨⟨(R u50 Z899 50),Z4745,(R Z7788 u118 118),(R u50 Z899 50)⟩,⟨(R Z1843 u52 52),Z5362,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u50 Z2746 50),(R Z6518 u89 89),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3666,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4022,(R Z7375 u75 75),(R u65 Z233 65)⟩,⟨(R u32 Z1219 32),Z4942,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z5868,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3055,(R Z6795 u89 89),Z3055,Z3055⟩⟩,⟨⟨(R u65 Z450 65),Z4286,Z7532,(R u65 Z450 65)⟩,⟨(R u32 Z1432 32),Z5046,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z6142,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3264,(R (R Z6947 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z679,Z4546,(R (R Z7657 u21 21) u85 85),Z679⟩,⟨(R u96 Z1605 96),Z5189,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2402 48),(R (R Z6354 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3463,Z7143,Z3463,Z3463⟩⟩,⟨⟨Z979,Z4772,Z7828,Z979⟩,⟨Z1873,Z5502,Z1873,Z1873⟩,⟨Z2821,Z6592,Z2821,Z2821⟩,⟨Z3716,(R Z7265 u74 74),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3830,(R (R (R Z7308 u21 21) u75 75) u85 85),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u116 Z1030 116),Z4840,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1954,Z5652,Z1954,Z1954⟩,⟨(R u113 Z2927 113),Z6694,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z300,Z4106,Z7414,Z300⟩,⟨Z1314,Z4971,Z1314,Z1314⟩,⟨Z2128,Z5996,Z2128,Z2128⟩,⟨Z3133,(R (R Z6822 u21 21) u85 85),Z3133,Z3133⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4370,Z7561,(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5077,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2305,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2305,Z2305⟩,⟨Z3331,(R Z7004 u118 118),Z3331,Z3331⟩⟩,⟨⟨Z740,Z4646,(R (R Z7684 u21 21) u85 85),Z740⟩,⟨(R u96 Z1653 96),Z5247,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2480 112),Z6448,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3559,(R Z7189 u74 74),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z153,Z3869,(R Z7329 u75 75),Z153⟩,⟨(R Z1147 u118 118),Z4910,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2002,Z5728,Z2002,Z2002⟩,⟨Z2985,Z6735,Z2985,Z2985⟩⟩,⟨⟨Z346,Z4174,(R Z7442 u89 89),Z346⟩,⟨Z1362,Z4995,Z1362,Z1362⟩,⟨(R u98 Z2176 98),Z6052,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3166,Z6855,Z3166,Z3166⟩⟩,⟨⟨Z622,Z4434,(R Z7584 u89 89),Z622⟩,⟨(R u96 Z1546 96),Z5127,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2340,(R Z6242 u75 75),Z2340,Z2340⟩,⟨Z3395,(R (R Z7057 u75 75) u89 89),Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4714,(R Z7715 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5286,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2673 116),(R (R Z6481 u21 21) u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3620,(R Z7220 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z185,Z3974,(R (R Z7349 u75 75) u89 89),Z185⟩,⟨(R Z1198 u85 85),Z4929,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2030,Z5813,Z2030,Z2030⟩,⟨Z3031,(R (R (R Z6767 u21 21) u75 75) u85 85),Z3031,Z3031⟩⟩,⟨⟨Z379,Z4238,(R (R (R Z7507 u21 21) u85 85) u118 118),Z379⟩,⟨(R (R Z1410 u75 75) u89 89),Z5019,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2218,(R Z6108 u75 75),Z2218,Z2218⟩,⟨Z3233,(R Z6903 u74 74),Z3233,Z3233⟩⟩,⟨⟨Z657,Z4498,(R (R (R Z7634 u21 21) u85 85) u89 89),Z657⟩,⟨(R u32 Z1577 32),Z5158,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),(R Z6290 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3437,(R (R Z7110 u21 21) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4753,Z7792,(R (R Z932 u66 66) u114 114)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5379,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨Z2750,(R Z6526 u89 89),Z2750,Z2750⟩,⟨Z3675,(R (R Z7240 u74 74) u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z262,Z4038,(R (R Z7388 u75 75) u118 118),Z262⟩,⟨(R u96 Z1235 96),Z4946,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),Z5883,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3078 u52 52),(R Z6801 u118 118),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z472,Z4302,Z7537,Z472⟩,⟨(R u96 Z1446 96),Z5057,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),Z6156,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6952,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z694,Z4570,(R (R (R Z7662 u21 21) u85 85) u118 118),Z694⟩,⟨Z1624,Z5202,Z1624,Z1624⟩,⟨(R u48 Z2406 48),Z6374,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3501,(R Z7163 u118 118),Z3501,Z3501⟩⟩,⟨⟨(R Z988 u115 115),Z4778,(R Z7845 u118 118),(R Z988 u115 115)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5531,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2829,Z6600,Z2829,Z2829⟩,⟨Z3735,(R (R Z7273 u74 74) u118 118),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3854,(R Z7313 u75 75),(R u1 Z40 1)⟩,⟨Z1036,Z4868,Z1036,Z1036⟩,⟨(R u98 Z1963 98),Z5684,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2942 u89 89),Z6708,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z320,Z4122,(R (R (R Z7423 u21 21) u85 85) u89 89),Z320⟩,⟨Z1327,Z4976,Z1327,Z1327⟩,⟨(R Z2134 u97 97),(R Z6010 u118 118),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3145,(R (R Z6827 u21 21) u85 85),Z3145,Z3145⟩⟩,⟨⟨Z579,Z4386,Z7565,Z579⟩,⟨(R (R Z1518 u85 85) u89 89),Z5094,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2312,(R Z6202 u74 74),Z2312,Z2312⟩,⟨Z3339,(R Z7028 u118 118),Z3339,Z3339⟩⟩,⟨⟨Z748,Z4666,(R Z7697 u89 89),Z748⟩,⟨(R u96 Z1657 96),Z5258,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2484 112),(R (R Z6458 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3566,(R (R Z7204 u74 74) u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z157,Z3874,(R (R (R Z7334 u21 21) u75 75) u85 85),Z157⟩,⟨(R Z1172 u21 21),Z4915,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2009,Z5738,Z2009,Z2009⟩,⟨(R Z2994 u114 114),(R Z6751 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z350,Z4190,(R Z7490 u89 89),Z350⟩,⟨Z1371,Z5000,Z1371,Z1371⟩,⟨Z2191,Z6066,Z2191,Z2191⟩,⟨Z3181,(R Z6864 u118 118),Z3181,Z3181⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4450,Z7603,(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),Z5138,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2344 u111 111),(R (R (R Z6248 u21 21) u75 75) u85 85),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3413,(R Z7064 u75 75),Z3413,Z3413⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4730,(R (R Z7726 u89 89) u118 118),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1800,Z5303,Z1800,Z1800⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z6485 u21 21) u85 85),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3647,(R Z7225 u74 74),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3990,(R Z7362 u75 75),(R Z189 u66 66)⟩,⟨(R u32 Z1203 32),Z4933,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2039 48),Z5834,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3041,(R (R Z6774 u75 75) u118 118),Z3041,Z3041⟩⟩,⟨⟨Z386,Z4254,(R (R Z7511 u21 21) u85 85),Z386⟩,⟨(R u32 Z1414 32),Z5030,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2237 u75 75) u111 111),(R (R Z6121 u21 21) u85 85),(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,⟨Z3248,(R Z6908 u74 74),Z3248,Z3248⟩⟩,⟨⟨Z667,Z4514,(R (R (R Z7639 u21 21) u85 85) u89 89),Z667⟩,⟨(R u32 Z1581 32),Z5176,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),Z6314,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3447,(R (R Z7116 u21 21) u85 85),Z3447,Z3447⟩⟩,⟨⟨Z941,Z4757,(R Z7798 u118 118),Z941⟩,⟨(R u116 Z1854 116),Z5417,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2796,Z6572,Z2796,Z2796⟩,⟨Z3697,(R (R Z7245 u74 74) u89 89),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4054,(R Z7393 u75 75),(R Z270 u5 5)⟩,⟨(R u96 Z1242 96),Z4950,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2079,Z5955,Z2079,Z2079⟩,⟨(R u116 Z3092 116),Z6805,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z476,Z4322,Z7542,Z476⟩,⟨(R u96 Z1456 96),Z5061,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),Z6168,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6958,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z706,Z4590,(R (R Z7666 u21 21) u85 85),Z706⟩,⟨(R u32 Z1636 32),Z5216,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2410 48),(R (R Z6401 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3510,Z7168,Z3510,Z3510⟩⟩,⟨⟨Z995,Z4799,Z995,Z995⟩,⟨Z1911,Z5540,Z1911,Z1911⟩,⟨(R Z2836 u115 115),Z6618,(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3760,(R (R Z7286 u74 74) u118 118),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3859,(R Z7318 u75 75),(R u65 Z117 65)⟩,⟨Z1121,Z4877,Z1121,Z1121⟩,⟨Z1984,Z5697,Z1984,Z1984⟩,⟨Z2959,Z6717,Z2959,Z2959⟩⟩,⟨⟨Z331,Z4142,(R (R (R Z7429 u21 21) u85 85) u118 118),Z331⟩,⟨Z1351,Z4980,Z1351,Z1351⟩,⟨(R Z2158 u34 34),Z6022,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3152,(R Z6832 u89 89),Z3152,Z3152⟩⟩,⟨⟨Z591,Z4402,(R (R Z7570 u21 21) u85 85),Z591⟩,⟨(R u32 Z1522 32),Z5103,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2319,(R Z6220 u74 74),Z2319,Z2319⟩,⟨Z3357,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3357,Z3357⟩⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z4682,(R Z7702 u89 89),(R (R Z772 u75 75) u111 111)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5262,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u113 Z2517 113),(R (R Z6464 u21 21) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3591,(R (R Z7210 u74 74) u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z161,Z3878,(R (R (R Z7339 u21 21) u75 75) u85 85),Z161⟩,⟨Z1184,Z4921,Z1184,Z1184⟩,⟨Z2016,Z5746,Z2016,Z2016⟩,⟨Z2999,(R Z6756 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z354,Z4206,Z7497,Z354⟩,⟨Z1379,Z5006,Z1379,Z1379⟩,⟨Z2204,(R Z6082 u118 118),Z2204,Z2204⟩,⟨Z3191,Z6881,Z3191,Z3191⟩⟩,⟨⟨Z646,Z4466,Z7616,Z646⟩,⟨(R u96 Z1560 96),Z5142,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2349 48),(R Z6262 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3424,Z7091,Z3424,Z3424⟩⟩,⟨⟨Z894,Z4737,(R Z7771 u118 118),Z894⟩,⟨(R (R Z1815 u97 97) u115 115),Z5309,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u113 Z2719 113),(R Z6498 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3656,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4006,(R Z7368 u75 75),(R u65 Z221 65)⟩,⟨(R u32 Z1212 32),Z4938,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),Z5852,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3049 u115 115),Z6780,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z401,Z4270,(R (R Z7517 u89 89) u118 118),Z401⟩,⟨(R u32 Z1425 32),Z5035,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,Z6134,Z2242,Z2242⟩,⟨(R Z3258 u111 111),(R (R (R Z6920 u21 21) u75 75) u85 85),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z671,Z4530,(R (R Z7652 u21 21) u85 85),Z671⟩,⟨(R u96 Z1601 96),Z5183,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),Z6334,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3454,(R (R Z7123 u89 89) u118 118),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4763,(R Z7811 u118 118),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5459,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R Z2812 u51 51),(R Z6584 u118 118),(R Z2812 u51 51),(R Z2812 u51 51)⟩,⟨Z3704,(R Z7261 u74 74),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z288,Z4070,(R (R Z7399 u21 21) u85 85),Z288⟩,⟨Z1255,Z4958,Z1255,Z1255⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z5962 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3105,(R Z6813 u118 118),Z3105,Z3105⟩⟩,⟨⟨(R Z483 u9 9),Z4338,(R Z7547 u118 118),(R Z483 u9 9)⟩,⟨Z1476,Z5065,Z1476,Z1476⟩,⟨(R u112 Z2281 112),(R Z6176 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3321,(R (R Z6974 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z721,Z4610,(R (R Z7671 u21 21) u85 85),Z721⟩,⟨(R u96 Z1645 96),Z5225,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2461 48),Z6414,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3530,(R (R (R Z7177 u74 74) u75 75) u89 89),Z3530,Z3530⟩⟩,⟨⟨Z1016,Z4807,Z1016,Z1016⟩,⟨(R Z1922 u97 97),Z5592,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2864,Z6644,Z2864,Z2864⟩,⟨Z3764,(R Z7294 u75 75),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38032 ok38032)
