import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s26948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 9076689890457726533674) (lf 57349)) (node (lf 129204227498123) (lf 7379409283991684235292) (lf 129204227498123) (lf 129204227498123)) (node (lf 1071978771065200838) (lf 9298059835337991585850) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 16712098005) (lf 6124958618387998687240) (lf 16712098005) (lf 16712098005))) (node (node (lf 15944059559941) (lf 1134996726899245086) (lf 15944059559941) (lf 15944059559941)) (node (lf 3288670225) (lf 6715398556030482104350) (lf 3288670225) (lf 3288670225)) (node (lf 47834326425623) (lf 9371927891819419615318) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072701) (lf 1071933684510277644) (lf 2072701) (lf 2072701))) (node (node (lf 46731190542357) (lf 963883580894396494) (lf 46731190542357) (lf 46731190542357)) (node (lf 104466222637226) (lf 9371846801737359360040) (lf 104466222637226) (lf 104466222637226)) (node (lf 6241755165) (lf 1071934784021995534) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 8781596013080202592270) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 7600761203478323494936) (lf 1318945) (lf 1318945)) (node (lf 2105505) (lf 9298086850338686091310) (lf 2105505) (lf 2105505)) (node (lf 16577781927) (lf 11409563690) (lf 16577781927) (lf 16577781927)) (node (lf 3244363) (lf 945864778902454294) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1006706695) (lf 1080953530431176720) (lf 135254024044626) (lf 1006706695)) (node (lf 11879686315) (lf 7822203199355556839452) (lf 11879686315) (lf 11879686315)) (node (lf 14027448525) (lf 9371927876426256826426) (lf 14027448525) (lf 14027448525)) (node (lf 66528440148023) (lf 747672307484508168) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 112710479126669) (lf 1144006675268616232) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716973625493) (lf 9150404802561591132190) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568621101266) (lf 93469293944874) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204578889951) (lf 115458116829196) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 954862087519248530) (lf 6715299469142098378768) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8389107741) (lf 9371927866530652176424) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 1107974028952256532) (lf 8523604055) (lf 8523604055)) (node (lf 3490077) (lf 8781388850795878055956) (lf 3490077) (lf 3490077))) (node (node (lf 3557105701) (lf 7895963151853741735960) (lf 3557105701) (lf 3557105701)) (node (lf 127007486189767) (lf 7379517383576880857140) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846282987) (lf 14094180434) (lf 16846282987) (lf 16846282987)) (node (lf 3490133) (lf 7748398213060121411620) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 981874339165716504) (lf 1122313) (lf 1122313)) (node (lf 61026049810471) (lf 8043618171436002656284) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211795902611) (lf 9371927884122838220872) (lf 118211795902611) (lf 118211795902611)) (node (lf 9372063017957162926262) (lf 8781397851398063046664) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 9961593105864873598982) (lf 819754099167117364) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 135252682408119) (lf 8043708244528061857822) (lf 135252682408119) (lf 135252682408119)) (node (lf 16711885015) (lf 1157560353292206088) (lf 16711885015) (lf 16711885015)) (node (lf 2105593) (lf 747675606019391502) (lf 2105593) (lf 2105593))) (node (node (lf 972878685320454280) (lf 7822131135164449013776) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309039) (lf 7822347323339725979692) (lf 4228309039) (lf 4228309039)) (node (lf 761945) (lf 141303216979990) (lf 761945) (lf 761945)) (node (lf 3326251) (lf 135249863294996) (lf 3326251) (lf 3326251))) (node (node (lf 127004935774343) (lf 7896026202248525037592) (lf 127004935774343) (lf 127004935774343)) (node (lf 14564270279) (lf 9298122882434240004148) (lf 14564270279) (lf 14564270279)) (node (lf 62129856700463) (lf 1157560357452955718) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342703) (lf 1071946878650482724) (lf 3342703) (lf 3342703)))) (node (node (node (lf 110511187370119) (lf 981874339434151964) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015105872015) (lf 9298122869240100470812) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564368595) (lf 9298140911126400680014) (lf 14564368595) (lf 14564368595)) (node (lf 69827243499579) (lf 78074720927756) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 82208726765350394861289480) (lf 981884785264377910) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639145) (lf 9371927861033094037534) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139091) (lf 1071945231396356108) (lf 138003542139091) (lf 138003542139091)) (node (lf 3547567) (lf 747675610448707598) (lf 3547567) (lf 3547567))) (node (node (lf 103914386137229) (lf 7600977371862391160848) (lf 103914386137229) (lf 103914386137229)) (node (lf 466993) (lf 7600878309163263246382) (lf 466993) (lf 466993)) (node (lf 1777825) (lf 765703206922960934) (lf 1777825) (lf 1777825)) (node (lf 3440961) (lf 945847186716147734) (lf 3440961) (lf 3440961))) (node (node (lf 97318121808009) (lf 8043735262827291246616) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679501) (lf 9298086854736732602422) (lf 1679501) (lf 1679501)) (node (lf 9372026984762097385646) (lf 1157562559160598638) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3187075) (lf 9076689888258703278118) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 734173610343907344) (lf 9224317886243199926314) (lf 1335431)) (node (lf 8633913990596238000266) (lf 7895918118056491204636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1071978770998018190) (lf 8043708259921224646714) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980582613) (lf 8781289765007005958152) (lf 16980582613) (lf 16980582613))) (node (node (lf 42334217707533) (lf 810740302842593320) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702697) (lf 7895990176750040891422) (lf 11879702697) (lf 11879702697)) (node (lf 103366625961301253300994070) (lf 9372081014206750490710) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14020102025499227422780) (lf 90169349013516) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10182981059645553156100) (lf 963886879429279828) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 137451571470506) (lf 8855364989270316662824) (lf 137451571470506) (lf 137451571470506)) (node (lf 14832853149) (lf 738678859507204116) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 1107963581578412046) (lf 3424537) (lf 3424537))) (node (node (lf 270353) (lf 6198817661073102192664) (lf 270353) (lf 270353)) (node (lf 1671368) (lf 9298113871936450363438) (lf 1671368) (lf 1671368)) (node (lf 7584161865) (lf 945849391041364010) (lf 7584161865) (lf 7584161865)) (node (lf 3457357) (lf 135247849914390) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1543626759) (lf 734173610880778264) (lf 16778215528) (lf 1543626759)) (node (lf 12684992683) (lf 9371729701549977747484) (lf 12684992683) (lf 12684992683)) (node (lf 14027432137) (lf 9372062984415078187066) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672215) (lf 1107960283042856968) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 918820095555379338) (lf 963864889196724268) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12685058197) (lf 7600896314765679738910) (lf 12685058197) (lf 12685058197)) (node (lf 1777753) (lf 1157503178686709768) (lf 1777753) (lf 1777753)) (node (lf 140204578693311) (lf 137448349712396) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 47830836387863) (lf 5829873768000938803216) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091067) (lf 9372080988917983051816) (lf 16980091067) (lf 16980091067)) (node (lf 8523603999) (lf 91270269943830) (lf 8523603999) (lf 8523603999)) (node (lf 3490079) (lf 91269397528596) (lf 3490079) (lf 3490079))) (node (node (lf 10773132750418941878276) (lf 8043555118842196099096) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 963883583378350214) (lf 9297996781644673400884) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16980517069) (lf 2105448) (lf 16980517069) (lf 16980517069)) (node (lf 3318163) (lf 108862657576996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133315338245) (lf 1144003925751349272) (lf 40133315338245) (lf 40133315338245)) (node (lf 61026049777679) (lf 9371783744745506291740) (lf 61026049777679) (lf 61026049777679)) (node (lf 981902380739747986) (lf 9372062992111659581512) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 13872528070710259417144) (lf 765686710423339016) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 96217938911371) (lf 954862087988478004) (lf 96217938911371) (lf 96217938911371)) (node (lf 1515577) (lf 9371873817837565493278) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 666609719321985036) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 945833992576483342) (lf 3219847) (lf 3219847))) (node (node (lf 6107389981) (lf 7527055287578597376016) (lf 6107389981) (lf 6107389981)) (node (lf 8523341871) (lf 9371873825534146887724) (lf 8523341871) (lf 8523341871)) (node (lf 106390194915959185433296928) (lf 11007172644) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359023) (lf 945837292588253204) (lf 3359023) (lf 3359023))) (node (node (lf 8486322021408760414342) (lf 9297978751853001097240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270217) (lf 9372026952319524274228) (lf 14564270217) (lf 14564270217)) (node (lf 140203907735783) (lf 1108000967859552338) (lf 140203907735783) (lf 140203907735783)) (node (lf 3482023) (lf 93469628776486) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110512261177481) (lf 774708756708950046) (lf 110512261177481) (lf 110512261177481)) (node (lf 8781505959783715651750) (lf 9298140883638609985564) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916693) (lf 9372026966613175435342) (lf 14295916693) (lf 14295916693)) (node (lf 140204713140411) (lf 666609712141336588) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 82209907429036952849055752) (lf 1144014371850010678) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622745) (lf 7822203205952626606120) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967399051474) (lf 141296773808142) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3178765) (lf 9076563774274997141518) (lf 3178765) (lf 3178765))) (node (node (lf 990895282853224588) (lf 9371873810140984098832) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564849) (lf 9297978763947629002798) (lf 1564849) (lf 1564849)) (node (lf 1925351) (lf 891803996489564198) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 1125991174495322134) (lf 3547567) (lf 3547567))) (node (node (lf 792726454291169416) (lf 8855401009271242670104) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731143) (lf 9371900852629469298742) (lf 7449731143) (lf 7449731143)) (node (lf 111225898279995991730552880) (lf 630578716099051528) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342715) (lf 9224317884044176670758) (lf 3342715) (lf 3342715))))) (node (node (node (node (lf 89070240874630) (lf 810737552788455440) (lf 9224480015829785559082) (lf 89070240874630)) (node (lf 33538124898341) (lf 9297870667660967264284) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965263) (lf 8043735281518988918842) (lf 7583965263) (lf 7583965263)) (node (lf 138555110080724) (lf 6124985639985762959368) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 9887797121270329483268) (lf 918826693899681832) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879686289) (lf 6862999530218191224862) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415315) (lf 9298276025712291807322) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072797) (lf 6272640659568023879692) (lf 2072797) (lf 2072797))) (node (node (lf 117108525670547) (lf 1117010366271782998) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124077) (lf 7896161319033439420456) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 10805739540) (lf 14832738461) (lf 14832738461)) (node (lf 3162395) (lf 738671705165316116) (lf 3162395) (lf 3162395))) (node (node (lf 1319057) (lf 7600770210677578252312) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 9371909855430677545006) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047028777) (lf 1071950180607967274) (lf 7047028777) (lf 7047028777)) (node (lf 3195219) (lf 7305658340891777351716) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4764917767) (lf 810737553325326360) (lf 945864780378947654) (lf 4764917767)) (node (lf 11611185293) (lf 6863008536317934354460) (lf 11611185293) (lf 11611185293)) (node (lf 14027399313) (lf 7896161336625625464904) (lf 14027399313) (lf 14027399313)) (node (lf 136905775308983) (lf 90169080578056) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1171471) (lf 918829992434565166) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 9150422816960100646942) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401625) (lf 738678858701897736) (lf 5973401625) (lf 5973401625)) (node (lf 9445881518900173848766) (lf 6051198666989325418510) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10256777044239291965446) (lf 7822122127965194256400) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12684992669) (lf 7822230229749414133804) (lf 12684992669) (lf 12684992669)) (node (lf 14967070879) (lf 1318934) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 9224119715764967358484) (lf 3227943) (lf 3227943))) (node (node (lf 98967590576290) (lf 7895990173451506008088) (lf 98967590576290) (lf 98967590576290)) (node (lf 1646665) (lf 7896134304032744914996) (lf 1646665) (lf 1646665)) (node (lf 138554573144268) (lf 16510099574) (lf 138554573144268) (lf 138554573144268)) (node (lf 3473761) (lf 135250937036836) (lf 3473761) (lf 3473761)))) (node (node (node (lf 40134926016521) (lf 783715955829489692) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403519221931) (lf 7822347314543632957468) (lf 131403519221931) (lf 131403519221931)) (node (lf 1744981) (lf 9372062994310682837068) (lf 1744981) (lf 1744981)) (node (lf 16712130777) (lf 130851011411976) (lf 16712130777) (lf 16712130777))) (node (node (lf 6420178585566483398790) (lf 1135006073083625524) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8120639543) (lf 9298113863140357341214) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 1157515273583230988) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 1125977980355657742) (lf 3293443) (lf 3293443))) (node (node (lf 155037179789342) (lf 7896026197850478526480) (lf 155037179789342) (lf 155037179789342)) (node (lf 12819325087) (lf 9371900847131911159852) (lf 12819325087) (lf 12819325087)) (node (lf 2105567) (lf 945846092506480676) (lf 2105567) (lf 2105567)) (node (lf 3506485) (lf 11006148630) (lf 3506485) (lf 3506485))) (node (node (lf 22542605918217) (lf 7896107267041817853976) (lf 22542605918217) (lf 22542605918217)) (node (lf 22146662476) (lf 9371783759039157452854) (lf 22146662476) (lf 22146662476)) (node (lf 132507191861423) (lf 130852689133672) (lf 132507191861423) (lf 132507191861423)) (node (lf 3252619) (lf 115459861659686) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900812294115631238) (lf 837759151492251678) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 8781505959233624260750) (lf 9372080982320913285148) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832803989) (lf 8855401042256591503444) (lf 14832803989) (lf 14832803989)) (node (lf 140204578791611) (lf 81373255860236) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 114910844559497) (lf 1135009371618508858) (lf 114910844559497) (lf 114910844559497)) (node (lf 16711622809) (lf 7896026211044618059816) (lf 16711622809) (lf 16711622809)) (node (lf 6241869909) (lf 1157516373229092878) (lf 6241869909) (lf 6241869909)) (node (lf 3375377) (lf 130851414065166) (lf 3375377) (lf 3375377))) (node (node (lf 6375596055) (lf 9371909838938003128336) (lf 6375596055) (lf 6375596055)) (node (lf 1548465) (lf 7600959373956556062766) (lf 1548465) (lf 1548465)) (node (lf 1925283) (lf 141298385092646) (lf 1925283) (lf 1925283)) (node (lf 3342663) (lf 1071950177184858134) (lf 3342663) (lf 3342663))) (node (node (lf 1400875) (lf 9371927857734559154200) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 9371909859828724056118) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507191877809) (lf 76974940848136) (lf 132507191877809) (lf 132507191877809)) (node (lf 3441021) (lf 9224443984833743274022) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1409392645) (lf 918823943845543952) (lf 135253218738246) (lf 1409392645)) (node (lf 11068316684945203691532) (lf 9371702679952213475356) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5436448785) (lf 9371909862027747311674) (lf 5436448785) (lf 5436448785)) (node (lf 138555109834932) (lf 666607518621007880) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 95118293049483) (lf 981877088682983464) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174686353) (lf 7600878300367170224158) (lf 16174686353) (lf 16174686353)) (node (lf 135804116164807) (lf 9372081028500401651824) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138711704186634616894) (lf 9224119711366920847372) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 117110136316053) (lf 1144046257687216240) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074909) (lf 9371909852132142661672) (lf 4094074909) (lf 4094074909)) (node (lf 6376087631) (lf 1157540562887917588) (lf 6376087631) (lf 6376087631)) (node (lf 3326235) (lf 6125057704176870785044) (lf 3326235) (lf 3326235))) (node (node (lf 1351717) (lf 8855148807692109463576) (lf 1351717) (lf 1351717)) (node (lf 1468216364308684806) (lf 9150666020136072118318) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 66527500509225) (lf 1125993376136511530) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342675) (lf 9076545771971115532324) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355786375) (lf 918823944382414872) (lf 1071965570348154950) (lf 13355786375)) (node (lf 61026184060971) (lf 9371765730346996776988) (lf 61026184060971) (lf 61026184060971)) (node (lf 185823237144659) (lf 9371909869724328706120) (lf 185823237144659) (lf 185823237144659)) (node (lf 135805189939383) (lf 9224110701968642834440) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 43433863553039) (lf 981880387217866798) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802102669479) (lf 7600977379558972555294) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 1157518571849728008) (lf 8120901705) (lf 8120901705)) (node (lf 1056889) (lf 666610817155891214) (lf 1056889) (lf 1056889))) (node (node (lf 84628054252200188107210760) (lf 6862900443329807499280) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341815) (lf 9297978762848117375020) (lf 4228341815) (lf 4228341815)) (node (lf 17114587343) (lf 115457378631702) (lf 17114587343) (lf 17114587343)) (node (lf 3195179) (lf 108861583835156) (lf 3195179) (lf 3195179))) (node (node (lf 1324087979945549830) (lf 7896017195049270280216) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 12101460473106039095304) (lf 8043735278220454035508) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 138554572898476) (lf 141300532576326) (lf 138554572898476) (lf 138554572898476)) (node (lf 3211631) (lf 8781541981979301953572) (lf 3211631) (lf 3211631)))) (node (node (node (lf 79791760605869319544422404) (lf 918823944650850332) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96218744414351) (lf 7896161312436369653788) (lf 96218744414351) (lf 96218744414351)) (node (lf 1531272257522515988) (lf 9150548944137946316878) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056315) (lf 1071931485487693832) (lf 2056315) (lf 2056315))) (node (node (lf 7600842271574581174406) (lf 918834390481076278) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3825541145) (lf 9371909846634584522782) (lf 3825541145) (lf 3825541145)) (node (lf 8255135827) (lf 10805673996) (lf 8255135827) (lf 8255135827)) (node (lf 3416479) (lf 8781388847497343172622) (lf 3416479) (lf 3416479))) (node (node (lf 6241361941) (lf 7600959357463881646096) (lf 6241361941) (lf 6241361941)) (node (lf 17114325175) (lf 9372080991117006307372) (lf 17114325175) (lf 17114325175)) (node (lf 2105565) (lf 1157555957124677668) (lf 2105565) (lf 2105565)) (node (lf 3391803) (lf 1107975676205760534) (lf 3391803) (lf 3391803))) (node (node (lf 89464347826477860678582280) (lf 8855364980474223640600) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1712333) (lf 9371864823832450269238) (lf 1712333) (lf 1712333)) (node (lf 9372026984762366017742) (lf 137449758998632) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3449251) (lf 137450094542886) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11476770955) (lf 963859941058854942) (lf 11476770955) (lf 11476770955)) (node (lf 3288719377) (lf 9297915704756752678942) (lf 3288719377) (lf 3288719377)) (node (lf 48934106488855) (lf 9371927890719907987540) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372081034555501134010) (lf 9076464693983683182604) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 14161191059) (lf 927853684363739212) (lf 14161191059) (lf 14161191059)) (node (lf 8254873643) (lf 9297996775047603634216) (lf 8254873643) (lf 8254873643)) (node (lf 6241820749) (lf 891801246435426318) (lf 6241820749) (lf 6241820749)) (node (lf 3490065) (lf 891790798524825614) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614550765582) (lf 5829873772398985314328) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 7822347324439237607470) (lf 1515681) (lf 1515681)) (node (lf 16577847527) (lf 1157560355305472038) (lf 16577847527) (lf 16577847527)) (node (lf 3490121) (lf 851990) (lf 3490121) (lf 3490121))) (node (node (lf 163831125229611) (lf 6420178592157042720796) (lf 163831125229611) (lf 163831125229611)) (node (lf 131406606491847) (lf 9372026953419035902006) (lf 131406606491847) (lf 131406606491847)) (node (lf 1990867) (lf 9076428662987640897544) (lf 1990867) (lf 1990867)) (node (lf 3359103) (lf 130853293113386) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 17314136068) (lf 3506559) (lf 945849387216158762) (lf 17314136068)) (node (lf 6862972516324592599178) (lf 7526983236581629083676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 999913480378695822) (lf 9371846811632964010042) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16980533461) (lf 78074452492296) (lf 16980533461) (lf 16980533461))) (node (node (lf 42332338626565) (lf 1144003926154002462) (lf 42332338626565) (lf 42332338626565)) (node (lf 7583703081) (lf 6862972508620426952734) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003799) (lf 9150666042126304673878) (lf 65426781003799) (lf 65426781003799)) (node (lf 1711438235534573660) (lf 1107962482066112524) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 46732801155093) (lf 981897979403911246) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004373065261226) (lf 9371864816135868874792) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8389369885) (lf 1071945231530573838) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 9076743918260092289038) (lf 3277079) (lf 3277079))) (node (node (lf 270367) (lf 7895909108658213191704) (lf 270367) (lf 270367)) (node (lf 9445588753034933305504) (lf 9371873826633658515502) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15503777959) (lf 17248370730) (lf 15503777959) (lf 15503777959)) (node (lf 3260747) (lf 108858631045142) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1543577607) (lf 1134996725959720976) (lf 137453047332946) (lf 1543577607)) (node (lf 103915460059301) (lf 7895990175650529263644) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448521) (lf 9298239979323086733370) (lf 14027448521) (lf 14027448521)) (node (lf 69826975031351) (lf 9126985736) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 112711552868493) (lf 783720904101576748) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622757) (lf 9297978755151535980574) (lf 12416622757) (lf 12416622757)) (node (lf 1108004270019068102) (lf 17247830049) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140204578889919) (lf 9396092940) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 954862087519273109) (lf 7600743184681767469072) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107381) (lf 9150666016837537234984) (lf 12685107381) (lf 12685107381)) (node (lf 6376054815) (lf 1125988427461771284) (lf 6376054815) (lf 6376054815)) (node (lf 3522845) (lf 9076536755975767752724) (lf 3522845) (lf 3522845))) (node (node (lf 2751766533) (lf 9297915701458217795608) (lf 2751766533) (lf 2751766533)) (node (lf 113812943986823) (lf 7600878312461798129716) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943787) (lf 17248698450) (lf 16040943787) (lf 16040943787)) (node (lf 3539285) (lf 765702103586127908) (lf 3539285) (lf 3539285)))) (node (node (node (lf 22541129293831) (lf 1080953530968047640) (lf 22541129293831) (lf 22541129293831)) (node (lf 61027123585067) (lf 8855274910680699322396) (lf 61027123585067) (lf 61027123585067)) (node (lf 120410819158163) (lf 9298239987019668127816) (lf 120410819158163) (lf 120410819158163)) (node (lf 9372058511608756486326) (lf 9076545756577952743432) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 96217938927759) (lf 837768497676632116) (lf 96217938927759) (lf 96217938927759)) (node (lf 135252279746726) (lf 8855364983772758523934) (lf 135252279746726) (lf 135252279746726)) (node (lf 14564384921) (lf 1157562552315494408) (lf 14564384921) (lf 14564384921)) (node (lf 2105585) (lf 765690004797308942) (lf 2105585) (lf 2105585))) (node (node (lf 7969822190145161560200) (lf 7895918111459421437968) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228309023) (lf 7896134299634698403884) (lf 4228309023) (lf 4228309023)) (node (lf 761937) (lf 141303753916438) (lf 761937) (lf 761937)) (node (lf 3391789) (lf 137448886583316) (lf 3391789) (lf 3391789))) (node (node (lf 6715398561535624495238) (lf 8043600154838469885976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512009) (lf 9371909858729212428340) (lf 13490512009) (lf 13490512009)) (node (lf 69826438094895) (lf 1157562556476244038) (lf 69826438094895) (lf 69826438094895)) (node (lf 3408241) (lf 1107975676206317604) (lf 3408241) (lf 3408241)))) (node (node (node (lf 110512261111943) (lf 1134996726765027356) (lf 110512261111943) (lf 110512261111943)) (node (lf 131404458746023) (lf 9371909845535072895004) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832804051) (lf 9371927887421373104206) (lf 14832804051) (lf 14832804051)) (node (lf 1702428837122097210) (lf 7305550241306580729868) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 82209907356971112272592904) (lf 1080963977066709046) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416639129) (lf 9298239963929923944478) (lf 12416639129) (lf 12416639129)) (node (lf 138003676356819) (lf 1157555955514064908) (lf 138003676356819) (lf 138003676356819)) (node (lf 3178761) (lf 8781397854696597929998) (lf 3178761) (lf 3178761))) (node (node (lf 846764701413179532) (lf 7822347307946563190800) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 96718788214909369626001440) (lf 7822239238048180518958) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105553) (lf 1157518573862993958) (lf 2105553) (lf 2105553)) (node (lf 3473729) (lf 91266444738582) (lf 3473729) (lf 3473729))) (node (node (lf 101716168319113) (lf 9298113859841822457880) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832738445) (lf 9371873831031705026614) (lf 14832738445) (lf 14832738445)) (node (lf 9372022478413690945710) (lf 1157562559697469558) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3219847) (lf 9224263840848648126502) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204363) (lf 756694357259911184) (lf 1071950177185366058) (lf 1204363)) (node (lf 8633913991695749628042) (lf 8043492070646436053020) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 8855364999165921312826) (lf 1712209) (lf 1712209)) (node (lf 16980582581) (lf 9076437670186895654920) (lf 16980582581) (lf 16980582581))) (node (node (lf 24740957888517) (lf 819747502097350696) (lf 24740957888517) (lf 24740957888517)) (node (lf 11879702673) (lf 8043564129339985739806) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038939215151126) (lf 9150666044325327929434) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711438235534327868) (lf 8781388846397831544844) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 99516071190675) (lf 1144030864524427348) (lf 99516071190675) (lf 99516071190675)) (node (lf 137451705688234) (lf 9150512894450206359592) (lf 137451705688234) (lf 137451705688234)) (node (lf 14832804045) (lf 1157515274120101908) (lf 14832804045) (lf 14832804045)) (node (lf 3473689) (lf 9076870019049658892302) (lf 3473689) (lf 3473689))) (node (node (lf 1319071) (lf 6420178589958019465240) (lf 1319071) (lf 1319071)) (node (lf 1736904) (lf 9371900848231422787630) (lf 1736904) (lf 1736904)) (node (lf 7584161833) (lf 1157540564364312618) (lf 7584161833) (lf 7584161833)) (node (lf 3490125) (lf 1126035154961088534) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617368583) (lf 756694357796782104) (lf 135255903092846) (lf 2617368583)) (node (lf 11611234445) (lf 6862999529118679597084) (lf 11611234445) (lf 11611234445)) (node (lf 16174948557) (lf 8855365006862502707272) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672183) (lf 1125974681820774408) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 918828891648401546) (lf 810743601377476654) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12148056213) (lf 7822257243650597011486) (lf 12148056213) (lf 12148056213)) (node (lf 5973401685) (lf 725160912994074632) (lf 5973401685) (lf 5973401685)) (node (lf 9445881521099734106334) (lf 891789699013197836) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 47832447000599) (lf 6420169578360718196752) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 7895990184446622285868) (lf 12685058221) (lf 12685058221)) (node (lf 14967070935) (lf 141298384551958) (lf 14967070935) (lf 14967070935)) (node (lf 3522847) (lf 747678908983590932) (lf 3522847) (lf 3522847))) (node (node (lf 99517413531813) (lf 9297933715856727310360) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035941177416278150) (lf 7896107282434980642868) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16980517037) (lf 15973228654) (lf 16980517037) (lf 16980517037)) (node (lf 3375457) (lf 115459727441956) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40133852209157) (lf 734173611149213724) (lf 40133852209157) (lf 40133852209157)) (node (lf 91277957943850287122169894) (lf 7896107269240841109532) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1089988771796639890) (lf 9372081006510169096264) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 13872528070710259286072) (lf 108860778528776) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 113810124955787) (lf 963869287243235380) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825655861) (lf 7896161313535881281566) (lf 3825655861) (lf 3825655861)) (node (lf 16711885001) (lf 88520081457164) (lf 16711885001) (lf 16711885001)) (node (lf 3227907) (lf 78072305074190) (lf 3227907) (lf 3227907))) (node (node (lf 6107389983) (lf 7600842263873569800208) (lf 6107389983) (lf 6107389983)) (node (lf 8523341855) (lf 7896161321232462676012) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 17248321572) (lf 1827037) (lf 1827037)) (node (lf 3522863) (lf 9076743921558627172372) (lf 3522863) (lf 3522863))) (node (node (lf 8486322024707295297670) (lf 9371765728147973521432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972891882211819656) (lf 9372080995515052818484) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507192058063) (lf 1157560358258262098) (lf 132507192058063) (lf 132507192058063)) (node (lf 3506545) (lf 765703203097755686) (lf 3506545) (lf 3506545)))) (node (node (node (lf 110512261243017) (lf 783715955963707422) (lf 110512261243017) (lf 110512261243017)) (node (lf 8781442908838841073806) (lf 9371927859933582409756) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777877) (lf 9372062995410194464846) (lf 1777877) (lf 1777877)) (node (lf 139105067229371) (lf 6051198665889813790732) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 79724190736521) (lf 927843788759089210) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622837) (lf 9297942731852075089960) (lf 16711622837) (lf 16711622837)) (node (lf 137453853442267) (lf 738678859104550926) (lf 137453853442267) (lf 137453853442267)) (node (lf 3211535) (lf 108861181181966) (lf 3211535) (lf 3211535))) (node (node (lf 8117414157133615890572) (lf 9371900831738748370960) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564833) (lf 8043618181331607306286) (lf 1564833) (lf 1564833)) (node (lf 1990887) (lf 1157533967026012198) (lf 1990887) (lf 1990887)) (node (lf 3211591) (lf 11408850966) (lf 3211591) (lf 3211591))) (node (node (lf 828755251310133384) (lf 9298122867041077215256) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302181903) (lf 8855401025763917086774) (lf 5302181903) (lf 5302181903)) (node (lf 13577380161131920359472) (lf 6051162634893771505672) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3375485) (lf 1071947978162110502) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 872488965) (lf 819744752043212816) (lf 115462009143366) (lf 872488965)) (node (lf 24741897609229) (lf 9371657643955939688476) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465169) (lf 9298113878533520130106) (lf 5436465169) (lf 5436465169)) (node (lf 138555110080692) (lf 6272559592575707807752) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 86321394720907) (lf 927833893154439208) (lf 86321394720907) (lf 86321394720907)) (node (lf 16174686381) (lf 7600869293167915466782) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415303) (lf 9372063002007264231514) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072765) (lf 91268860657676) (lf 2072765) (lf 2072765))) (node (node (lf 117110136283283) (lf 1135024764781297750) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094124061) (lf 9371900844932887904296) (lf 4094124061) (lf 4094124061)) (node (lf 16980353181) (lf 891801246838079508) (lf 16980353181) (lf 16980353181)) (node (lf 3244315) (lf 747678904554274836) (lf 3244315) (lf 3244315))) (node (node (lf 1351843) (lf 7822131139562495524888) (lf 1351843) (lf 1351843)) (node (lf 43435608825863) (lf 8855419035764380090414) (lf 43435608825863) (lf 43435608825863)) (node (lf 66528037642313) (lf 1157555957527330858) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227987) (lf 7748380198661611896868) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4765048839) (lf 819744752580083736) (lf 8781596043866528170054) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 7822239228152575868956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174948497) (lf 8043744296414825070664) (lf 16174948497) (lf 16174948497)) (node (lf 140204310421687) (lf 738665112659066888) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 25839664226311) (lf 927837191689322542) (lf 25839664226311) (lf 25839664226311)) (node (lf 65424767508519) (lf 9297996769550045495326) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973385289) (lf 747686057956655112) (lf 5973385289) (lf 5973385289)) (node (lf 2105473) (lf 6272559595874242691086) (lf 2105473) (lf 2105473))) (node (node (lf 1253401) (lf 7895909104260166680592) (lf 1253401) (lf 1253401)) (node (lf 16980091053) (lf 7896017206044386557996) (lf 16980091053) (lf 16980091053)) (node (lf 14967038159) (lf 2105366) (lf 14967038159) (lf 14967038159)) (node (lf 3309863) (lf 93468420816916) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 8043564126041450856472) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 9298086853637220974644) (lf 57729796874311) (lf 57729796874311)) (node (lf 138554573144236) (lf 17248993398) (lf 138554573144236) (lf 138554573144236)) (node (lf 3490145) (lf 137449960325156) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40134926082057) (lf 810737553593761820) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318524477583) (lf 7896134290838605381660) (lf 97318524477583) (lf 97318524477583)) (node (lf 1531274456747122770) (lf 9372081008709192351820) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 16712130745) (lf 135249057988616) (lf 16712130745) (lf 16712130745))) (node (node (lf 7600770206283894702214) (lf 1144013272338382900) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825639465) (lf 8043744273325080887326) (lf 3825639465) (lf 3825639465)) (node (lf 761947) (lf 747686058225090572) (lf 761947) (lf 761947)) (node (lf 3318163) (lf 6125057700878335901710) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 9297978747454954586128) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 9298122878036193493036) (lf 17114325179) (lf 17114325179)) (node (lf 1826977) (lf 1157540563961659428) (lf 1826977) (lf 1826977)) (node (lf 3359031) (lf 891802890870751254) (lf 3359031) (lf 3359031))) (node (node (lf 57727112241189) (lf 9298059816646293913624) (lf 57727112241189) (lf 57727112241189)) (node (lf 22146662478) (lf 7896107283534492270646) (lf 22146662478) (lf 22146662478)) (node (lf 131407411798191) (lf 141303216980072) (lf 131407411798191) (lf 131407411798191)) (node (lf 3375481) (lf 11140923430) (lf 3375481) (lf 3375481)))) (node (node (node (lf 900812294652502150) (lf 900809546275553310) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1450033) (lf 6715371534432717832222) (lf 1450033) (lf 1450033)) (node (lf 1745045) (lf 9298122900026426048596) (lf 1745045) (lf 1745045)) (node (lf 140204578660539) (lf 7748299120674179547148) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7674638256168252850316) (lf 1144016570873266234) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1531963) (lf 9297978760649094119464) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 765700456868823054) (lf 6241869901) (lf 6241869901)) (node (lf 3408145) (lf 135249460641806) (lf 3408145) (lf 3408145))) (node (node (lf 4228112399) (lf 9371927853336512643088) (lf 4228112399) (lf 4228112399)) (node (lf 1548449) (lf 8855337970971087274030) (lf 1548449) (lf 1548449)) (node (lf 1990819) (lf 1071947978161569825) (lf 1990819) (lf 1990819)) (node (lf 3408201) (lf 1107978974740693014) (lf 3408201) (lf 3408201))) (node (node (lf 32438747504683) (lf 9372026936926361485336) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405666967751) (lf 8855419040162426601526) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731607728) (lf 7748263089678137262088) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3473789) (lf 108863060230186) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 2483134469) (lf 927831143100301328) (lf 137452242026566) (lf 2483134469)) (node (lf 11068316686594672459788) (lf 7895981168451274506268) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7583965257) (lf 8855419042361449857082) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 8781316786604770230280) (lf 2023543) (lf 2023543))) (node (node (lf 112710479093899) (lf 1080956280485314600) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 7822239229252087496734) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 9372081032898448162936) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711704186097745982) (lf 93467883945996) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 117110136348821) (lf 1144050655733727352) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107765) (lf 8855419032465845207080) (lf 8389107765) (lf 8389107765)) (node (lf 8523604059) (lf 141297177133076) (lf 8523604059) (lf 8523604059)) (node (lf 3391773) (lf 6272631656766815633428) (lf 3391773) (lf 3391773))) (node (node (lf 29140078370853) (lf 9297870665461944008728) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762355195910) (lf 9372026949020989390894) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1958123) (lf 1157562554597195818) (lf 1958123) (lf 1958123)) (node (lf 3375445) (lf 9224119724561060380708) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208351879) (lf 927831143637172248) (lf 1126008766681907270) (lf 11208351879)) (node (lf 26941189316623) (lf 7379535384781250838556) (lf 26941189316623) (lf 26941189316623)) (node (lf 185823505580115) (lf 8855419050058031251528) (lf 185823505580115) (lf 185823505580115)) (node (lf 9372063017957968363734) (lf 6272640657369000624136) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 25840603750407) (lf 1080959579020197934) (lf 25840603750407) (lf 25840603750407)) (node (lf 135802505322663) (lf 8043699237328807100446) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 88519813693448) (lf 8120901657) (lf 8120901657)) (node (lf 1056881) (lf 8781316789903305113614) (lf 1056881) (lf 1056881))) (node (node (lf 84628054252200188107194376) (lf 7379409277394614468624) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341807) (lf 8043618180232095678508) (lf 4228341807) (lf 4228341807)) (node (lf 14966972575) (lf 10805379094) (lf 14966972575) (lf 14966972575)) (node (lf 3244331) (lf 115458653700116) (lf 3244331) (lf 3244331))) (node (node (lf 1324087980348203014) (lf 9297969744653746339864) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 99135754527527676485877768) (lf 9298113875234985246772) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1957999) (lf 1071965573770756166) (lf 1957999) (lf 1957999)) (node (lf 3244399) (lf 9224263839749136498724) (lf 3244399) (lf 3244399)))) (node (node (node (lf 92918464454791) (lf 927831143905607708) (lf 92918464454791) (lf 92918464454791)) (node (lf 131403384971431) (lf 8043735265026314502172) (lf 131403384971431) (lf 131403384971431)) (node (lf 1531274456545771540) (lf 9298122896727891165262) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 69827377979483) (lf 9076870015751124008968) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7600842271574514024582) (lf 927841589735833654) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639529) (lf 8855419026968287068190) (lf 8120639529) (lf 8120639529)) (node (lf 745555) (lf 891801246301208588) (lf 745555) (lf 745555)) (node (lf 3449251) (lf 9076536752677232869390) (lf 3449251) (lf 3449251))) (node (node (lf 6241361933) (lf 7896107262643771342864) (lf 6241361933) (lf 6241361933)) (node (lf 12819226783) (lf 7896017207143898185774) (lf 12819226783) (lf 12819226783)) (node (lf 1810593) (lf 1157560355171254308) (lf 1810593) (lf 1810593)) (node (lf 3350935) (lf 765703198936973334) (lf 3350935) (lf 3350935))) (node (node (lf 97318121824421) (lf 9298086838244058185752) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027432077) (lf 7822347328837284118582) (lf 14027432077) (lf 14027432077)) (node (lf 9372026984762366017710) (lf 141304022384744) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3473785) (lf 7748524314949199642662) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11476787339) (lf 981874339568369694) (lf 11476787339) (lf 11476787339)) (node (lf 7583703087) (lf 6862963501421172195358) (lf 7583703087) (lf 7583703087)) (node (lf 65427317907539) (lf 9372026969911710318676) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372081034554964132026) (lf 738667307118805004) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14094074003) (lf 963882481382768716) (lf 14094074003) (lf 14094074003)) (node (lf 11585104751533025091626) (lf 9371783751342576058408) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8389369941) (lf 1157533965415399438) (lf 8389369941) (lf 8389369941)) (node (lf 3522833) (lf 8781541969884674048014) (lf 3522833) (lf 3522833))) (node (node (lf 122058542678175) (lf 6420169582758764707864) (lf 122058542678175) (lf 122058542678175)) (node (lf 2105529) (lf 7896134300734210031662) (lf 2105529) (lf 2105529)) (node (lf 16040911047) (lf 1157562554328760358) (lf 16040911047) (lf 16040911047)) (node (lf 3539273) (lf 15972810774) (lf 3539273) (lf 3539273))) (node (node (lf 102816082665643) (lf 6641539521041959993372) (lf 102816082665643) (lf 102816082665643)) (node (lf 122609439662223) (lf 9372062982216054931510) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846348531) (lf 5460875831733246869512) (lf 16846348531) (lf 16846348531)) (node (lf 3383707) (lf 135251339690026) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 1138823) (lf 3539327) (lf 8781596028473365381162) (lf 1138823)) (node (lf 8633913991695816810658) (lf 7600770212876601507868) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1071971074416623758) (lf 8043699252721969889338) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16980533429) (lf 7305550239107557474312) (lf 16980533429) (lf 16980533429))) (node (node (lf 24740957921293) (lf 774711505823563816) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703057) (lf 7600842271570151194654) (lf 7583703057) (lf 7583703057)) (node (lf 65427317907479) (lf 9298239994716249522262) (lf 65427317907479) (lf 65427317907479)) (node (lf 1711438235534573628) (lf 6125057699778824273932) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 46731190509573) (lf 1080977171206242382) (lf 46731190509573) (lf 46731190509573)) (node (lf 137451705696443) (lf 7822347321140702724136) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832853205) (lf 1157555955648282638) (lf 14832853205) (lf 14832853205)) (node (lf 3375385) (lf 9224317870850037137422) (lf 3375385) (lf 3375385))) (node (node (lf 270365) (lf 8043483061248158040088) (lf 270365) (lf 270365)) (node (lf 14295867593) (lf 7896161322331974303790) (lf 14295867593) (lf 14295867593)) (node (lf 1108016365720617126) (lf 891806195512819754) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293515) (lf 1126008766681628694) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2617319431) (lf 1144003925214478352) (lf 15972810856) (lf 2617319431)) (node (lf 95119232770189) (lf 8855220867485170778140) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948559) (lf 9372026955618059157562) (lf 16174948559) (lf 16174948559)) (node (lf 1684415537855774774) (lf 891787497707847688) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 112711552966797) (lf 819749701120606252) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915996881045) (lf 9371765731446508404766) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568621101254) (lf 725156514947497992) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204578824415) (lf 130851279847436) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 17044108140551) (lf 7822104113566684741648) (lf 17044108140551) (lf 17044108140551)) (node (lf 12685107373) (lf 9372026945722454507560) (lf 12685107373) (lf 12685107373)) (node (lf 8523604047) (lf 1157562553120800788) (lf 8523604047) (lf 8523604047)) (node (lf 3359007) (lf 9224110708565712601108) (lf 3359007) (lf 3359007))) (node (node (lf 3557138469) (lf 9371702677753190219800) (lf 3557138469) (lf 3557138469)) (node (lf 127008023060679) (lf 9371765743541136310324) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250155) (lf 1319016) (lf 16846250155) (lf 16846250155)) (node (lf 3359063) (lf 8781415881189735350308) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13745036271621) (lf 1116982327987077144) (lf 13745036271621) (lf 13745036271621)) (node (lf 61026049810447) (lf 9150422815860589019164) (lf 61026049810447) (lf 61026049810447)) (node (lf 133605361377491) (lf 9372026963314640552008) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 93467615510536) (lf 2039929) (lf 2039929))) (node (node (lf 113810124972175) (lf 918833290969448500) (lf 113810124972175) (lf 113810124972175)) (node (lf 1107989974287311014) (lf 9150512888952648220702) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368585) (lf 725157614727577612) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 9529638926) (lf 3162371) (lf 3162371))) (node (node (lf 3959676957) (lf 8043492064049366286352) (lf 3959676957) (lf 3959676957)) (node (lf 8523341879) (lf 8855364991469339918380) (lf 8523341879) (lf 8523341879)) (node (lf 1056861) (lf 747687708901818404) (lf 1056861) (lf 1056861)) (node (lf 3457325) (lf 7748524305053594992660) (lf 3457325) (lf 3457325))) (node (node (lf 8486322024707362447522) (lf 8855256894083166552088) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119310502125705) (lf 9298140896832749518900) (lf 119310502125705) (lf 119310502125705)) (node (lf 1648379043718479918) (lf 141301337882706) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3441009) (lf 9224443983734231646244) (lf 3441009) (lf 3441009)))) (node (node (node (lf 92919001391241) (lf 1144003926019784732) (lf 92919001391241) (lf 92919001391241)) (node (lf 131403384938639) (lf 8855419025868775440412) (lf 131403384938639) (lf 131403384938639)) (node (lf 1745107) (lf 9150666037728258162766) (lf 1745107) (lf 1745107)) (node (lf 1702429936633724986) (lf 639588119879991308) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 82209907429036952849072140) (lf 1116992774085738550) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 9372026940224896368670) (lf 16711622839) (lf 16711622839)) (node (lf 1126021967399051474) (lf 1125988426924900364) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3211529) (lf 93468018163726) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489035404) (lf 9150512881256066826256) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564861) (lf 7896026214343152943150) (lf 1564861) (lf 1564861)) (node (lf 1712289) (lf 11141390374) (lf 1712289) (lf 1712289)) (node (lf 3506497) (lf 1071947978161569814) (lf 3506497) (lf 3506497))) (node (node (lf 6789194545579406164104) (lf 9371900836136794882072) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695823) (lf 7896161326730020814902) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 5239505895649074839560) (lf 1974385) (lf 1974385)) (node (lf 3244411) (lf 945847188192903206) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 1335435) (lf 774708755769425936) (lf 1107978974741200938) (lf 1335435)) (node (lf 1417261) (lf 8855148809891132719132) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 9298086856935755857978) (lf 5436465229) (lf 5436465229)) (node (lf 16711852213) (lf 666607513118081032) (lf 16711852213) (lf 16711852213))) (node (node (lf 42333143932933) (lf 837761900606865448) (lf 42333143932933) (lf 42333143932933)) (node (lf 16174686383) (lf 9297942726354516951070) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215052822) (lf 9298239996915272777818) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072827) (lf 9076536751577721241612) (lf 2072827) (lf 2072827))) (node (node (lf 117108257235091) (lf 981902377450422358) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548349) (lf 9298086847040151207976) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 747686058761961492) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 9224443971639603740686) (lf 3490073) (lf 3490073))) (node (node (lf 1319069) (lf 6862900447727854010392) (lf 1319069) (lf 1319069)) (node (lf 1736908) (lf 9150548926545760272430) (lf 1736908) (lf 1736908)) (node (lf 8121032777) (lf 93469293740074) (lf 8121032777) (lf 8121032777)) (node (lf 3359055) (lf 6272640672762163413028) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764852231) (lf 774708756306296856) (lf 137454926381166) (lf 4764852231)) (node (lf 11879686309) (lf 8043591149838238384156) (lf 11879686309) (lf 11879686309)) (node (lf 14027432081) (lf 9150512912042392404040) (lf 14027432081) (lf 14027432081)) (node (lf 136905775440087) (lf 6125057697579801018376) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 918828892453707914) (lf 819750800632234030) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 846777897163456660) (lf 8043618172535514284062) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5973401673) (lf 88519813021704) (lf 5973401673) (lf 5973401673)) (node (lf 9445881521099733975230) (lf 8781596011980690964492) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 47832447049751) (lf 6862891436130552741904) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 9297942734051098345516) (lf 12685058205) (lf 12685058205)) (node (lf 14967070927) (lf 93469293232150) (lf 14967070927) (lf 14967070927)) (node (lf 3178789) (lf 8781397857995132813332) (lf 3178789) (lf 3178789))) (node (node (lf 94569275629730) (lf 7600842268271616311320) (lf 94569275629730) (lf 94569275629730)) (node (lf 1035945575462789254) (lf 9298059832039456702516) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16174915757) (lf 17248927854) (lf 16174915757) (lf 16174915757)) (node (lf 3408225) (lf 11006705700) (lf 3408225) (lf 3408225)))) (node (node (node (lf 22541666230281) (lf 756694358065217564) (lf 22541666230281) (lf 22541666230281)) (node (lf 91277957943850287122137102) (lf 8043699236229295472668) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1089990970819895442) (lf 9371927886321861476428) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 113643749955258445145505848) (lf 115457848393736) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 113811198697611) (lf 981883685752750132) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825655849) (lf 8043735266125826129950) (lf 3825655849) (lf 3825655849)) (node (lf 14564270233) (lf 141296639590412) (lf 14564270233) (lf 14564270233)) (node (lf 3252619) (lf 1071934784021905422) (lf 3252619) (lf 3252619))) (node (node (lf 155037179559964) (lf 7822203192758487072784) (lf 155037179559964) (lf 155037179559964)) (node (lf 12819325111) (lf 8043735273822407524396) (lf 12819325111) (lf 12819325111)) (node (lf 1827033) (lf 891802896977936420) (lf 1827033) (lf 1827033)) (node (lf 3391797) (lf 1107966880113295380) (lf 3391797) (lf 3391797))) (node (node (lf 1384489) (lf 8043618169236979400728) (lf 1384489) (lf 1384489)) (node (lf 181425459019852) (lf 8043618185729653817398) (lf 181425459019852) (lf 181425459019852)) (node (lf 132507192058031) (lf 1126015366369067090) (lf 132507192058031) (lf 132507192058031)) (node (lf 3539313) (lf 8781415882289246978086) (lf 3539313) (lf 3539313)))) (node (node (node (lf 756688309946753158) (lf 810737553727979550) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8781505959783715651726) (lf 9372026939125384740892) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564368533) (lf 9372081009808703979598) (lf 14564368533) (lf 14564368533)) (node (lf 139105067032763) (lf 6124985642184786214924) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 114908697059469) (lf 963872585778118714) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416524441) (lf 9371729708147047514152) (lf 12416524441) (lf 12416524441)) (node (lf 137453719216338) (lf 738668412871671822) (lf 137453719216338) (lf 137453719216338)) (node (lf 3244303) (lf 115458251046926) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 8043744265628499492880) (lf 1302559) (lf 1302559)) (node (lf 2105535) (lf 8855274920576303972398) (lf 2105535) (lf 2105535)) (node (lf 1892515) (lf 1157540564095877158) (lf 1892515) (lf 1892515)) (node (lf 3227975) (lf 891806189405683734) (lf 3227975) (lf 3227975))) (node (node (lf 828759099802173576) (lf 9371909843336049639448) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7449731087) (lf 9150548930943806783542) (lf 7449731087) (lf 7449731087)) (node (lf 16175194321) (lf 6124949611188743929864) (lf 16175194321) (lf 16175194321)) (node (lf 3391869) (lf 1107976775717945382) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1409359877) (lf 837759150552727568) (lf 13288407110) (lf 1409359877)) (node (lf 90671650296583557193433100) (lf 7895963154052764991516) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436448841) (lf 8043744288718243676218) (lf 5436448841) (lf 5436448841)) (node (lf 136355683926196) (lf 81372987424776) (lf 136355683926196) (lf 136355683926196))) (node (node (lf 95117487743115) (lf 954855490918711336) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879653521) (lf 8043591150937750011934) (lf 11879653521) (lf 11879653521)) (node (lf 122609976631495) (lf 9372081016405773746266) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089087) (lf 747674510937079820) (lf 2089087) (lf 2089087))) (node (node (lf 99516339658901) (lf 1144031964036055126) (lf 99516339658901) (lf 99516339658901)) (node (lf 8389107771) (lf 8855401018067335692328) (lf 8389107771) (lf 8389107771)) (node (lf 1826911) (lf 1157533965818052628) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 9932292116) (lf 3277083) (lf 3277083))) (node (node (lf 1368227) (lf 7895918115857467949080) (lf 1368227) (lf 1368227)) (node (lf 47834057990151) (lf 9298140893534214635566) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642281) (lf 1107978977626996778) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277139) (lf 747687705076613156) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9597689991) (lf 837759151089598488) (lf 9076743949046417866822) (lf 9597689991)) (node (lf 1433647) (lf 7896026204447548293148) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 8855401035659521736776) (lf 1728595) (lf 1728595)) (node (lf 135805995245751) (lf 8781388844198808289288) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 25840603766799) (lf 954858789453594670) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633159703) (lf 9371783745845017919518) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901717) (lf 1157516372826439688) (lf 8120901717) (lf 8120901717)) (node (lf 1056895) (lf 81373390077966) (lf 1056895) (lf 1056895))) (node (node (lf 13745439023113) (lf 8043483056850111528976) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091037) (lf 8043591158634331406380) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 108862456250390) (lf 17114587351) (lf 17114587351)) (node (lf 3326247) (lf 8781415872393642328084) (lf 3326247) (lf 3326247))) (node (node (lf 30239724216359) (lf 8855220865286147522584) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 9371873829932193398836) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957100478636) (lf 17249026170) (lf 131957100478636) (lf 131957100478636)) (node (lf 3514795) (lf 7748524313849688014884) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79790579942186610048679940) (lf 819744752848519196) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 131403519221927) (lf 9298086840443081441308) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544200349672429731860) (lf 7896161339924160348238) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16711884985) (lf 137448081276936) (lf 16711884985) (lf 16711884985))) (node (node (lf 7600842263877932630150) (lf 837769597188259894) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825639449) (lf 8855401012569777553438) (lf 3825639449) (lf 3825639449)) (node (lf 6376087635) (lf 765700456734605324) (lf 6376087635) (lf 6376087635)) (node (lf 3326211) (lf 90169483231246) (lf 3326211) (lf 3326211))) (node (node (lf 1946329101) (lf 9371765723749927010320) (lf 1946329101) (lf 1946329101)) (node (lf 12819292335) (lf 9298140892434703007788) (lf 12819292335) (lf 12819292335)) (node (lf 1810649) (lf 90170758856740) (lf 1810649) (lf 1810649)) (node (lf 3424567) (lf 90166933094422) (lf 3424567) (lf 3424567))) (node (node (lf 57727112241161) (lf 9371846792941266337816) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 9298059833138968330294) (lf 1679437) (lf 1679437)) (node (lf 131407143362735) (lf 135250735710312) (lf 131407143362735) (lf 131407143362735)) (node (lf 3408249) (lf 130853024677926) (lf 3408249) (lf 3408249)))) (node (node (node (lf 900812294652559497) (lf 927831144039825438) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288719405) (lf 7822176178857304195102) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 9371909876321398472788) (lf 1761367) (lf 1761367)) (node (lf 138004481663163) (lf 666609717644263436) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 7674638256168252850312) (lf 927851485340483656) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124075) (lf 9371765736944066543656) (lf 4094124075) (lf 4094124075)) (node (lf 8389369947) (lf 1157518572252381198) (lf 8389369947) (lf 8389369947)) (node (lf 3440913) (lf 137448483930126) (lf 3440913) (lf 3440913))) (node (node (lf 6375596047) (lf 9372026932528314974224) (lf 6375596047) (lf 6375596047)) (node (lf 2105533) (lf 9371846805035894243374) (lf 2105533) (lf 2105533)) (node (lf 133056612319394) (lf 1071947981584711718) (lf 133056612319394) (lf 133056612319394)) (node (lf 3424585) (lf 13288128534) (lf 3424585) (lf 3424585))) (node (node (lf 163830319906859) (lf 9372080980121890029592) (lf 163830319906859) (lf 163830319906859)) (node (lf 114912858267791) (lf 9298140897932261146678) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023667) (lf 630578721601978376) (lf 2023667) (lf 2023667)) (node (lf 3506557) (lf 115460130095146) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 2483200005) (lf 954852740864573456) (lf 14093713490) (lf 2483200005)) (node (lf 97318390292645) (lf 8043555121041219354652) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416017) (lf 9150566947541339553850) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511255) (lf 9076464691784659927048) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 112711552835723) (lf 1116985077504344104) (lf 112711552835723) (lf 112711552835723)) (node (lf 1387141674337476628) (lf 8043600158137004769310) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 9076798002144061571270) (lf 90170759061540) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711701987074490430) (lf 9076563773175485513740) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 954848893111279762) (lf 5829855753602429288464) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4094009373) (lf 9150566937645734903848) (lf 4094009373) (lf 4094009373)) (node (lf 6376087583) (lf 1071945231933227028) (lf 6376087583) (lf 6376087583)) (node (lf 3440925) (lf 90169885884436) (lf 3440925) (lf 3440925))) (node (node (lf 24741763391493) (lf 9371657641756916432920) (lf 24741763391493) (lf 24741763391493)) (node (lf 1468220762757849094) (lf 9372062977818008420398) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 2056427) (lf 13288874054) (lf 2056427) (lf 2056427)) (node (lf 3391829) (lf 93469494558756) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355835527) (lf 954852741401444376) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060967) (lf 7527109337371195686940) (lf 61026184060967) (lf 61026184060967)) (node (lf 185823505596499) (lf 9150566955237920948296) (lf 185823505596499) (lf 185823505596499)) (node (lf 9372063017957968363702) (lf 91268592222216) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 43433863667727) (lf 1135002774548742190) (lf 43433863667727) (lf 43433863667727)) (node (lf 104465954168998) (lf 7822347315643144585246) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564384981) (lf 141296371826696) (lf 14564384981) (lf 14564384981)) (node (lf 2105599) (lf 9076464695083194810382) (lf 2105599) (lf 2105599))) (node (node (lf 828750302635262088) (lf 7526983229984559317008) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4228341791) (lf 9297996777246626889772) (lf 4228341791) (lf 4228341791)) (node (lf 17114587295) (lf 17247830038) (lf 17114587295) (lf 17114587295)) (node (lf 3260715) (lf 9932963860) (lf 3260715) (lf 3260715))) (node (node (lf 100617059377319) (lf 7600878297068635340824) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101532535098593320968) (lf 9371900851529957670964) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 69826572574799) (lf 1157555959406379078) (lf 69826572574799) (lf 69826572574799)) (node (lf 3285391) (lf 8781596025174830497828) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110510650499207) (lf 954852741669879836) (lf 110510650499207) (lf 110510650499207)) (node (lf 131404458746027) (lf 9371900838335818137628) (lf 131404458746027) (lf 131404458746027)) (node (lf 1531274456747122708) (lf 9371909873022863589454) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 69827377979451) (lf 5460875833932270125068) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1187857) (lf 954863187500105782) (lf 1187857) (lf 1187857)) (node (lf 8120639513) (lf 9150566932148176764958) (lf 8120639513) (lf 8120639513)) (node (lf 8255135827) (lf 88520082128908) (lf 8255135827) (lf 8255135827)) (node (lf 3482023) (lf 91268994875406) (lf 3482023) (lf 3482023))) (node (node (lf 6241624093) (lf 8855337954478412857360) (lf 6241624093) (lf 6241624093)) (node (lf 17114325167) (lf 8043591159733843034158) (lf 17114325167) (lf 17114325167)) (node (lf 1777873) (lf 1125990077601628196) (lf 1777873) (lf 1777873)) (node (lf 3375425) (lf 11140382742) (lf 3375425) (lf 3375425))) (node (node (lf 101716168335525) (lf 9371873814539030609944) (lf 101716168335525) (lf 101716168335525)) (node (lf 1810637) (lf 7896134305132256542774) (lf 1810637) (lf 1810637)) (node (lf 8855513644349823500462) (lf 1108016361022341230) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506553) (lf 891803992664358950) (lf 3506553) (lf 3506553)))) (node (node (node (lf 93468018966667) (lf 1080953531370700830) (lf 93468018966667) (lf 93468018966667)) (node (lf 3288703017) (lf 8043555122140730982430) (lf 3288703017) (lf 3288703017)) (node (lf 52232641470487) (lf 9372081013107238862932) (lf 52232641470487) (lf 52232641470487)) (node (lf 9298289549712696230074) (lf 9395421196) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1220629) (lf 981896879892283468) (lf 1220629) (lf 1220629)) (node (lf 138001394393259) (lf 7600959370658021179432) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241820701) (lf 945844441963970574) (lf 6241820701) (lf 6241820701)) (node (lf 3178773) (lf 9076689875064563744782) (lf 3178773) (lf 3178773))) (node (node (lf 999903581619609742) (lf 6715317487938654404632) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1450145) (lf 8855364992568851546158) (lf 1450145) (lf 1450145)) (node (lf 16040911015) (lf 11408850977) (lf 16040911015) (lf 16040911015)) (node (lf 3162443) (lf 16509747222) (lf 3162443) (lf 3162443))) (node (node (lf 96218878664843) (lf 6715326497336932417564) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405532684431) (lf 9372080996614564446262) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 639585915353808904) (lf 16577880275) (lf 16577880275)) (node (lf 3408255) (lf 137450362978346) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 1204359) (lf 734170311808974864) (lf 9076743933653255077930) (lf 1204359)) (node (lf 8633859947400709554314) (lf 7822131141761518780444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071978771065200782) (lf 9371864826031473524794) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16309199029) (lf 7748272096877392019464) (lf 16309199029) (lf 16309199029))) (node (node (lf 42333143965709) (lf 783718705078321192) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702701) (lf 7822203200455068467230) (lf 11879702701) (lf 11879702701)) (node (lf 65426780905495) (lf 9372026971011221946454) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020102025499227422780) (lf 6272631652368769122316) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 46732801187861) (lf 1144027565989544014) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004373065261226) (lf 7896134297435675148328) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832853197) (lf 1157562552718147598) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 1071934784022577166) (lf 3408153) (lf 3408153))) (node (node (lf 270361) (lf 9371648634557661675544) (lf 270361) (lf 270361)) (node (lf 14228750536) (lf 8043735274921919152174) (lf 14228750536) (lf 14228750536)) (node (lf 8121098345) (lf 1157533967294447658) (lf 8121098345) (lf 8121098345)) (node (lf 3342667) (lf 130849266532374) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764803079) (lf 734172511369134104) (lf 16509747304) (lf 4764803079)) (node (lf 11611234469) (lf 9297942725255005323292) (lf 11611234469) (lf 11611234469)) (node (lf 14027448465) (lf 9298276008120105762874) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672231) (lf 1071931485487022088) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 774704907479523466) (lf 954857689941966892) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12685058213) (lf 7527109338470707314718) (lf 12685058213) (lf 12685058213)) (node (lf 1108007568553951430) (lf 1157502079175065608) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204578824383) (lf 135249326424076) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 30238650343447) (lf 7895891089861657165840) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107357) (lf 9372062974519473537064) (lf 12685107357) (lf 12685107357)) (node (lf 6375989279) (lf 141298250317846) (lf 6375989279) (lf 6375989279)) (node (lf 3440927) (lf 6272640663966070390804) (lf 3440927) (lf 3440927))) (node (node (lf 3020201989) (lf 7895981166252251250712) (lf 3020201989) (lf 3020201989)) (node (lf 127007083520135) (lf 8043618184630142189620) (lf 127007083520135) (lf 127007083520135)) (node (lf 15772262573) (lf 1056872) (lf 15772262573) (lf 15772262573)) (node (lf 3424599) (lf 9076563786369625047076) (lf 3424599) (lf 3424599)))) (node (node (node (lf 22541129293829) (lf 1134996726496591896) (lf 22541129293829) (lf 22541129293829)) (node (lf 34637770711055) (lf 9297996768450533867548) (lf 34637770711055) (lf 34637770711055)) (node (lf 1089990970954121427) (lf 9298276015816687157320) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 66528440295481) (lf 7305676339897124077576) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 113811198713999) (lf 927840490224205876) (lf 113811198713999) (lf 113811198713999)) (node (lf 135252682399910) (lf 9298086841542593069086) (lf 135252682399910) (lf 135252682399910)) (node (lf 16711885013) (lf 725160913262510092) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 891790796242731022) (lf 3195139) (lf 3195139))) (node (node (lf 6107160605) (lf 9297933711458680799248) (lf 6107160605) (lf 6107160605)) (node (lf 4228243487) (lf 9298086849239174463532) (lf 4228243487) (lf 4228243487)) (node (lf 729169) (lf 1157518573728776228) (lf 729169) (lf 729169)) (node (lf 3506477) (lf 891794097059708948) (lf 3506477) (lf 3506477))) (node (node (lf 8486285992611741450374) (lf 9150404799263056248856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399305) (lf 9371927873127721943092) (lf 14027399305) (lf 14027399305)) (node (lf 1648386740299874350) (lf 1157555960211685458) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3457393) (lf 9224480012531250675748) (lf 3457393) (lf 3457393)))) (node (node (node (lf 110511187435657) (lf 756694358199435294) (lf 110511187435657) (lf 110511187435657)) (node (lf 7010555477762724118670) (lf 9150566931048665137180) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295916693) (lf 9298239990318203011150) (lf 14295916693) (lf 14295916693)) (node (lf 140204713140443) (lf 8781289767206029213708) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 82209907429036952849072136) (lf 1135007172595253302) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622761) (lf 9372080983420424912926) (lf 12416622761) (lf 12416622761)) (node (lf 122060556427474) (lf 1157562552583929868) (lf 122060556427474) (lf 122060556427474)) (node (lf 3326217) (lf 7748398200965493506062) (lf 3326217) (lf 3326217))) (node (node (lf 990895282853224596) (lf 9298086833846011674640) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1564857) (lf 9150404811357684154414) (lf 1564857) (lf 1564857)) (node (lf 9445732885817342951584) (lf 17248337958) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522881) (lf 1107976775717404694) (lf 3522881) (lf 3522881))) (node (node (lf 828759099802173604) (lf 8043744270026546003992) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 44535523106831) (lf 9298113876334496874550) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577380161132323012656) (lf 5460866824533992112136) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3309947) (lf 9076743931454231822374) (lf 3309947) (lf 3309947))))) (node (node (node (node (lf 1335443) (lf 783715955024183312) (lf 9076870034442821681194) (lf 1335443)) (node (lf 26941055131685) (lf 9150296715071022415900) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465225) (lf 9371873833230728282170) (lf 5436465225) (lf 5436465225)) (node (lf 16980287669) (lf 6051198663690790535176) (lf 16980287669) (lf 16980287669))) (node (node (lf 42334217805837) (lf 900812295390167080) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 9371729702649489375262) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748167) (lf 9372026973210245202010) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980598973) (lf 9224110704167666089996) (lf 16980598973) (lf 16980598973))) (node (node (lf 99516339626131) (lf 1080981569252753494) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094124085) (lf 9371873823335123632168) (lf 4094124085) (lf 4094124085)) (node (lf 16980353229) (lf 1157518572655034388) (lf 16980353229) (lf 16980353229)) (node (lf 3522841) (lf 9224480000436622770190) (lf 3522841) (lf 3522841))) (node (node (lf 1319065) (lf 7379409281792660979736) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 9298122879135705120814) (lf 1630279) (lf 1630279)) (node (lf 8121032745) (lf 141298653528106) (lf 8121032745) (lf 8121032745)) (node (lf 3408207) (lf 91270471270436) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617434119) (lf 783715955561054232) (lf 137455463252086) (lf 2617434119)) (node (lf 12684992677) (lf 9297969746852769595420) (lf 12684992677) (lf 12684992677)) (node (lf 16174948553) (lf 9371873840927309676616) (lf 16174948553) (lf 16174948553)) (node (lf 136905775440055) (lf 6272631650169745866760) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 918828892453732493) (lf 837765199141748782) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1499191) (lf 8855274911780210950174) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 141296371154952) (lf 8120901719) (lf 8120901719)) (node (lf 9445881521099197104318) (lf 1071933684510949388) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10256632915856673923078) (lf 7600761199080276983824) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16980091061) (lf 6862999537914772619308) (lf 16980091061) (lf 16980091061)) (node (lf 17114587355) (lf 141298653020182) (lf 17114587355) (lf 17114587355)) (node (lf 3211559) (lf 9076545763175022510100) (lf 3211559) (lf 3211559))) (node (node (lf 98967322140834) (lf 7822203197156533583896) (lf 98967322140834) (lf 98967322140834)) (node (lf 1035945575865442438) (lf 9371846808334429126708) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16980222125) (lf 16509747233) (lf 16980222125) (lf 16980222125)) (node (lf 3440993) (lf 130852890460196) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40133852274697) (lf 774708756574732316) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318524510375) (lf 9371864809538799108124) (lf 97318524510375) (lf 97318524510375)) (node (lf 1089990970954113170) (lf 9372026965513663807564) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 13872528070709319761976) (lf 9127657480) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 113811198697607) (lf 1080962877555081268) (lf 113811198697607) (lf 113811198697607)) (node (lf 3825655833) (lf 8855392005370522796062) (lf 3825655833) (lf 3825655833)) (node (lf 16711884953) (lf 738678858970333196) (lf 16711884953) (lf 16711884953)) (node (lf 3260675) (lf 1107963581577740302) (lf 3260675) (lf 3260675))) (node (node (lf 155037179789340) (lf 7822239221555506102288) (lf 155037179789340) (lf 155037179789340)) (node (lf 12819325103) (lf 9298113870836938735660) (lf 12819325103) (lf 12819325103)) (node (lf 1827025) (lf 1157533966891794468) (lf 1827025) (lf 1827025)) (node (lf 3424565) (lf 747687700647411734) (lf 3424565) (lf 3424565))) (node (node (lf 26940786663461) (lf 9297996766251510611992) (lf 26940786663461) (lf 26940786663461)) (node (lf 22146564172) (lf 9297996782744185028662) (lf 22146564172) (lf 22146564172)) (node (lf 140203907735727) (lf 1157562557281550418) (lf 140203907735727) (lf 140203907735727)) (node (lf 3211639) (lf 108862791794726) (lf 3211639) (lf 3211639)))) (node (node (node (lf 900803498022609030) (lf 819744752982736926) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8781505959783715618958) (lf 9372062967922403770396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1810645) (lf 8043744303011894837332) (lf 1810645) (lf 1810645)) (node (lf 140204578791643) (lf 6272559594774731063308) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 114908697059465) (lf 981886984287633466) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622825) (lf 7822239234749645635624) (lf 16711622825) (lf 16711622825)) (node (lf 137453853434066) (lf 747686058359308302) (lf 137453853434066) (lf 137453853434066)) (node (lf 3293455) (lf 9530310670) (lf 3293455) (lf 3293455))) (node (node (lf 2080563215) (lf 9298122862643030704144) (lf 2080563215) (lf 2080563215)) (node (lf 1548473) (lf 9371783754641110941742) (lf 1548473) (lf 1548473)) (node (lf 1990891) (lf 91270270484518) (lf 1990891) (lf 1990891)) (node (lf 3293511) (lf 945849385739436054) (lf 3293511) (lf 3293511))) (node (node (lf 828759099802157192) (lf 9298140881439586730008) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 61028197523471) (lf 9298122883533751631926) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175194289) (lf 6272523563778688778248) (lf 16175194289) (lf 16175194289)) (node (lf 3416479) (lf 1125991174495862822) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 2483101701) (lf 900809545336029200) (lf 130855172161606) (lf 2483101701)) (node (lf 11068316686594672508940) (lf 8043537106642709839900) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7583965261) (lf 9298122885732774887482) (lf 7583965261) (lf 7583965261)) (node (lf 138554707181748) (lf 7748299118475156291592) (lf 138554707181748) (lf 138554707181748))) (node (node (lf 112709673787531) (lf 963862690173468712) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174686377) (lf 6863008537417445982238) (lf 16174686377) (lf 16174686377)) (node (lf 135804653068499) (lf 9372063014101892137072) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243729007) (lf 9076545758776975998988) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 117108525703317) (lf 1144034163059310682) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074925) (lf 9298122875837170237480) (lf 4094074925) (lf 4094074925)) (node (lf 6376087639) (lf 945844442366623764) (lf 6376087639) (lf 6376087639)) (node (lf 3293467) (lf 891794094777614356) (lf 3293467) (lf 3293467))) (node (node (lf 1400995) (lf 8043492068447412797464) (lf 1400995) (lf 1400995)) (node (lf 1468220762757857351) (lf 9371927869829187059758) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 62129453998121) (lf 1157560355573907498) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293523) (lf 8781397866791225835556) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208302727) (lf 900809545872900120) (lf 9224317901636362715206) (lf 11208302727)) (node (lf 26941189349391) (lf 9297978754052024352796) (lf 26941189349391) (lf 26941189349391)) (node (lf 50033618231379) (lf 9298122893429356281928) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204310192311) (lf 9076536749378697986056) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 43432789811215) (lf 963865988708352046) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407757334) (lf 9298059819944828796958) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 765700456466169864) (lf 5973385241) (lf 5973385241)) (node (lf 1056893) (lf 7748299121773691174926) (lf 1056893) (lf 1056893))) (node (node (lf 84628054252200188107210772) (lf 6420178585559972954128) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564735) (lf 9297969755648862617644) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 141300532297750) (lf 14967038111) (lf 14967038111)) (node (lf 3522857) (lf 9076563777573532024852) (lf 3522857) (lf 3522857))) (node (node (lf 1324083581899038726) (lf 9297942723055982067736) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 12101532535098593321030) (lf 7896161325630509187124) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 138554170245292) (lf 945864784204152902) (lf 138554170245292) (lf 138554170245292)) (node (lf 3539297) (lf 891802893152731172) (lf 3539297) (lf 3539297)))) (node (node (node (lf 79791760605864921497911300) (lf 837759151358033948) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015105904807) (lf 9371873816738053865500) (lf 105015105904807) (lf 105015105904807)) (node (lf 12544200349672429731860) (lf 8855401038958056620110) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1153058410315055288) (lf 8781596009781667708936) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7600842271574581174410) (lf 900819991971561526) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8120639541) (lf 9298122870339612098590) (lf 8120639541) (lf 8120639541)) (node (lf 778331) (lf 1157518572118163468) (lf 778331) (lf 778331)) (node (lf 3350935) (lf 738668411193950222) (lf 3350935) (lf 3350935))) (node (node (lf 4093878293) (lf 8043618164838932889616) (lf 4093878293) (lf 4093878293)) (node (lf 12819292319) (lf 9372026947921477763116) (lf 12819292319) (lf 12819292319)) (node (lf 1810641) (lf 141298250874916) (lf 1810641) (lf 1810641)) (node (lf 3522871) (lf 1071946878649925654) (lf 3522871) (lf 3522871))) (node (node (lf 57727112224777) (lf 7896134288639582126104) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495245659191222284) (lf 9371846809433940754486) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 140203773255855) (lf 141303753916520) (lf 140203773255855) (lf 140203773255855)) (node (lf 3424633) (lf 135251071254566) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9597722763) (lf 954852741804097566) (lf 9597722763) (lf 9597722763)) (node (lf 3288719401) (lf 7895963155152276619294) (lf 3288719401) (lf 3288719401)) (node (lf 48934106587159) (lf 9298140914424935563348) (lf 48934106587159) (lf 48934106587159)) (node (lf 9372081034555501134042) (lf 8781316788803793485836) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 7674638256168252833928) (lf 1144024267454660680) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8254890043) (lf 8043618178033072422952) (lf 8254890043) (lf 8254890043)) (node (lf 6241869853) (lf 10805690382) (lf 6241869853) (lf 6241869853)) (node (lf 3457297) (lf 7748524301755060109326) (lf 3457297) (lf 3457297))) (node (node (lf 6375858207) (lf 9372080975723843518480) (lf 6375858207) (lf 6375858207)) (node (lf 1515697) (lf 7600977388355065577518) (lf 1515697) (lf 1515697)) (node (lf 860197) (lf 1157555957258895398) (lf 860197) (lf 860197)) (node (lf 3457353) (lf 14093533206) (lf 3457353) (lf 3457353))) (node (node (lf 163831125213227) (lf 6346391615862070296604) (lf 163831125213227) (lf 163831125213227)) (node (lf 131405666967695) (lf 9371927874227233570870) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056435) (lf 8781280757807751200776) (lf 2056435) (lf 2056435)) (node (lf 3539325) (lf 11409358890) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1105927) (lf 963859940119330832) (lf 130855977467986) (lf 1105927)) (node (lf 97318390292621) (lf 7600842270470639566876) (lf 97318390292621) (lf 97318390292621)) (node (lf 7583965201) (lf 9298140900131284402234) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511223) (lf 738665108095549448) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 95118293082253) (lf 1134999476013858856) (lf 95118293082253) (lf 95118293082253)) (node (lf 11363464596172608667668) (lf 8855256897381701435422) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 999917878962176198) (lf 91270270689318) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204578889967) (lf 108861046964236) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 954862087250813074) (lf 6420151563962208682000) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8389107757) (lf 9298140890235679752232) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 1157555956050935828) (lf 6376054863) (lf 6376054863)) (node (lf 3473693) (lf 7748371182666264117268) (lf 3473693) (lf 3473693))) (node (node (lf 3020234789) (lf 6715371531134182948888) (lf 3020234789) (lf 3020234789)) (node (lf 118211393167559) (lf 9372080992216517935150) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925291) (lf 17248600134) (lf 1925291) (lf 1925291)) (node (lf 3424597) (lf 7305676355290286866468) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13356032135) (lf 963859940656201752) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 7822257242551085383708) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953392339) (lf 9298140907827865796680) (lf 120410953392339) (lf 120410953392339)) (node (lf 9150697582724241866934) (lf 747672311913824264) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9961593105863934074886) (lf 1144009973803499566) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1107989974287311014) (lf 7896134291938117009438) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384969) (lf 1157555955245629448) (lf 14564384969) (lf 14564384969)) (node (lf 2105597) (lf 738668406630432782) (lf 2105597) (lf 2105597))) (node (node (lf 972878685320454292) (lf 7600770206279531741200) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8523341883) (lf 9298059827641410191404) (lf 8523341883) (lf 8523341883)) (node (lf 778329) (lf 130852689133590) (lf 778329) (lf 778329)) (node (lf 3309867) (lf 130851816718356) (lf 3309867) (lf 3309867))) (node (node (lf 96218610196615) (lf 7822239225953552613400) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027399367) (lf 8043744285419708792884) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574767) (lf 1107994370789785670) (lf 69826572574767) (lf 69826572574767)) (node (lf 3309935) (lf 9224317882944665042980) (lf 3309935) (lf 3309935)))) (node (node (node (lf 92919001325703) (lf 963859940924637212) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403384971407) (lf 8043744272225569259548) (lf 131403384971407) (lf 131403384971407)) (node (lf 14564368595) (lf 8855419053356566134862) (lf 14564368595) (lf 14564368595)) (node (lf 68727731871803) (lf 6272532573176966791180) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 9346855575561) (lf 963870386754863158) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 9298140884738121613342) (lf 12416639157) (lf 12416639157)) (node (lf 1007707) (lf 141296640262156) (lf 1007707) (lf 1007707)) (node (lf 3514795) (lf 7305658328797149446158) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736230924) (lf 9298059812248247402512) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325151) (lf 9297969756748374245422) (lf 17114325151) (lf 17114325151)) (node (lf 2105561) (lf 1157562554194542628) (lf 2105561) (lf 2105561)) (node (lf 3408193) (lf 891803990382395414) (lf 3408193) (lf 3408193))) (node (node (lf 92919941079177) (lf 7896161310237346398232) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832738445) (lf 9150512902146787754038) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762365821102) (lf 1157560360137310318) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3539321) (lf 8781541983078813581350) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1155085) (lf 1116982328389730334) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 9297933719155262193694) (lf 3288702993) (lf 3288702993)) (node (lf 65426781003847) (lf 9298140915524447191126) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372076526007534436538) (lf 891789696731103244) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 29139004497941) (lf 1144026466477916236) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001528610987) (lf 9150485872852442087464) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389369933) (lf 141296774479886) (lf 8389369933) (lf 8389369933)) (node (lf 3277077) (lf 945833994053369870) (lf 3277077) (lf 3277077))) (node (node (lf 999903581619609742) (lf 6862891440528599253016) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105521) (lf 9150512897748741242926) (lf 2105521) (lf 2105521)) (node (lf 16577781959) (lf 11409825834) (lf 16577781959) (lf 16577781959)) (node (lf 3195211) (lf 16778215446) (lf 3195211) (lf 3195211))) (node (node (lf 102815948431499) (lf 6862900449926877265948) (lf 102815948431499) (lf 102815948431499)) (node (lf 131406606491791) (lf 8043681238323460374586) (lf 131406606491791) (lf 131406606491791)) (node (lf 16846315731) (lf 6051171642093026263048) (lf 16846315731) (lf 16846315731)) (node (lf 3441023) (lf 891806191687614506) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p26948 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1420f85ea974b1afc35e8bfd0d66045c08a8be9174a13ec8b6c31b0d1545ae16e82d7139604545d240a58d861afc5e885b10b661af42ac838106ea45ac51c80a502d545ae5ec86bd0d822fec3618bf90d7e2ff4359855f07020dec28183210d1645a43f6836105b60b7436c8af513961f0c0a185eb00d6106c5eb51698642140c327868b0faa459e3f787eca2cb12d425c8be9070a2f5a86fc56307020dfc05180f6a0b71afc36085f920b51d3e3a790958fb21fc2387c6e10e1d2fde0d581e697b31af43608bfb0d8642525e8c6bd0d822fec3618bf911d215641c0837f06f60dd41b685690b3e166c5e88bd922ca2fdc2ca859315ea2f5c0f781e700d2018c0e5826d00ee059c86f4bf78b3a1b042b786bf0c2211946ed86bd0ab215442728dc509b22fda8b2c6c10ade1afc2cf859d17b2184435e8bfb0d862fe42ac855106fe0dd411985b9070a11945eb84e50b262fdc6ed84d91b892f665ec86c30d7e45925ecd16917a215bc35e86c117f61b0c5fc86bf17fa1acc2ac838106ea05ac51c850306421a2c3f686d90f8618448b383850b722f640d5841715ea0a0c2ca85eaa2d315bc36086bf0c25459e35e86c117f61b0c5fc8bd70b2636a25e8c56f0d821afc309856f0d821afc308859d0b3e1af42ac855106ea0db408d8a39060e13ac5e8814917ed459611885e187c216e22efc5e10ad2177a8b1c55f07020dec09f516180f600428afc37506da4234182515d83a62c928adcdc307d23782366c6cd215b1b0c35f859b0b61371e21e879580061e543de86ce8fc315ec1d746e38fc21b8a39ac735215a0e6a39dc37f06da00fc01e82668d9b455c36186bf0b6216746f0856f1b2616e410681f50e761b343c986c10d7e184422884651b8e456626c843aa2af1b0c35f859f0b61455635e85390acd454e2848168a24f449c0af51518aa2100a8a7c36d0aa205f28a6c4bd0715452e2a486990ff21eaa8a4c11b02cd451e1939145831a059a8a1c18d064e0d341c144498892139a81fc37706ce40fa8a0c0b9016e262a89fc5f70ae944f63b5839a9a17342c6848382a277168c2ed5139932202d44d651378ebe0d8a89ac12d13791126224844b0bfe13aa899c4c90715448e8918362a263064c0ca81e4a25f17d431e43a387460042896c5fb0c7544ae37087b6a2531b6c3eb51278a921c6c3f787ac88ab145c22a5125831a1444052816888ab12ac21b854908aa1eb43cec7ef0f391ece36f87b30a911e2e2a684028e8f13fc10d83d70e8e1ed43c551238eba1fe63fd87f88e031f8c380512189b63efa3a6c7ef0e99447e0f6803f079544762658656a2371e4c389c7d10e25446617c8f9ca22f16742db51158b3a16d2889c28f065606ac1194d5d9aba357c1c15111831e43c42af8382a21f06ac0f7471d82be0a7c38e910d8fb21d3a885c5fb0ae944262d28574a203132488051078b0615d209ec18f027944162ce8574a20743c4880c4cd071543fe0c5818f131143f66c18d7f0705358e35385da9ac335846b18382a1f70d3418050f9807e004287bc193054207740d7509d887a427438050f58e2a1ef439e50f387aa0f42835c3cf20d607da0a0c18f099a0502878c18f028143be21d90ed87a243ae3c08792a1d31ea43f350e78af615d286dc32121b543962d190e0a1c70304376c7310d3b1f44376447d8d6a148434e447788fa11dc2a450e18af215d2364c76b0d921dfc1e750df87c202a286ec6b50d39436e35b850306c6057c3af90d98fde1c6a86bc3630f8e1f243b150d58f261f963e887e48f4b1fec3d2478d8ff61e32869d0770e71434615581b08e071ef438150cf8d861afc35e8c6d0b7e319a67ac241049233d2866c56307020dfc05180f2a10f17f484350cb8f521dba864c6210b320e6a863c5771a8d43161e5838aa187006483dd097000641ec38950c1802200d40f650bf82da0542641c6c30d82320a85ec77103f21b5e36b8740a1771cfc85cc0030da31b4c36850b787a642d683581f8a167417c1cc50b18dae1cd2857c735073a42b636b87708dd71f8c37550ab88a20e32854c39907620e22853d09f0739320e2cb85991905429623f90a3873a428621e909f8ed642763f187908f031f443c0508d8d7e1af42ce908d213717dc33b5099846616ca847c79308751c4636186bf211d1bf638887e10df9425e0aa814ea12b161c5fc47978f521e5a849c1fb0b6542463de8794a11f089c2d9508da0de15642a884e6a11700cc0dc5089848207d26e0cddf07d23702843c6c10d7a0dec1b682bd0c79421622180108213055400c8108a0df17fc837508381f2420a396c7e10e591ba63f086e8a107119c09050818d821afc2348610a0ff0f4483ec0030f0241ee3e886caa0f303ac01a807701a941de82581b6a0eb1cfc369878507a141ce3118b9ca0e31884635506f8d821afc82d506780ee419a836d06907a541ae39f90698f521e12833c03d002141961f4906387a641861ce905fa0a61dfa82ec6c10d7a126431d505b88ca18425c9c6c30d7a2e4c5cb85bd07a5416603b80350021415e03b8010a0ab1cfc0fc50538fc61daa828c7d10e75413e01780331a6d413639c904b8fc61cba6a0cd41048234ba824c6c30d7a096c2ed504787360ec41c5504587d20f4a821c033037541061bf836d207f06540cb8266a07b0dfc1bd81bd03cd) (q (ReplayFast.packedGroup 6 0x6f45cd834704ea0d8c3af86d90e8608540f881f3013507061b181390ec205ce3ec8708821f29b428180ff23022f4409b40e38ec20d8a031c05f00c61af436189f30d861af42a8838106f60db40bd8ae5024e0af4052406383820dfc1b6875700c6016c07186c30d7a34ac6748551070205fc57280790d82325c02f89f305ba12ec0c389190d660dec020813900221c1c38486d90db61d0c3b082191a4e05cc0878363039e079c592410f8d7e1af43618c9906f60dd4190831b14da2f2408782ac8eaf016c03180e30d7a1b043618c9700be27cc16e84bb030e01fc1bf837b0162070402080eb027225d403687090db6079c37a822501c209fc5ab41c1995e34ac36186bd06fe0dec69e81ed03811b4e36186bd0af644ea071cd2b0d861af469780e319d21b4c5cd8d4107fa177a369cd2b1a5e038c67486bd0d860dfc1bd836d04d20ff42bd83ab078634f40f68caf0383075459240e38d861af41bf836d016208fc1338b9a80c734ac36186bd06fe0db40318ce901c6099c0e08d2e81c71af436086c3192e017c4f982dd0976061c071804102721c1c36c87431a560dfc1bd8d3d0432079c8ae8d26843307c435e86c300fe1afc64c8199044a2d5c18f821881c7017c8c740639a5634dc827805f00c608d48c780b100b61af436086c3192e017c4f982dd0976061c03f804101d604e44ba806d00de1c240e683b10db606dc37a873301c61b4c209876f0731018e35e86c300be2e6c8c780b10d7a1b043618c9700be27cc16e84bb030e01fc02080eb027225d438482790db61bd4070405b80c6017c8c886bd0d821b0c64b85630aa20e041bf836d01ea017402d817f2319070611f8b9a80c71af436189750eae07040318c45083a154401a836d070205fc57280370072010402f89f306fe0dec0f3895504ce2e6c05a8b0319e233a467a91110af23412581c1c1006a00e42b18ca892ab066435e86c300be27cc0c3807f0d7e32640f8822516ae0c7c13f821501d21d0c3f786f283831d5c2b1837f06f62c0c4aa81ed038232a68a88ca892ab001c00286c30d7a246401d895499531d5c35e86c312ea31a46548b9b0bbe02e468283e919f5464e27f854899531b0c35e837f06da06fc133826f0b461762581c37f06f62c0a3abc6bd0d8625d402f89f3164a1d5c824804d0ac6157c1e58007000a1b0c35e89190aa20e041b683a3007a31a4654817f016e2b923abc6bd0d8625d4592828100be27cc02686c1192e0b7425d818700fe1acc01a8039006e1d5c07486f50db61c243eb81392222186c32547578d7a1b0c2b18756a32300f401a803b231f158c2af837f06f607b41e59048a2231b0c35e855f0aa20dec1b684a5058a321c09580a48f431b7c3d047578aa2104c2018c688ea71b843ab409d8ff61d4a04dc3011849017e1bf837b06ea0db402f911081331afc361809880bf1b0c35e89190d82325c04d809d0022017c0309177006a46365808ae5231734f40b78cfe813b0e041bd855f027e1afc360810d0216186204dc38106f6157c09f80fd0d7e1af4361855106da01dc0bf8ae5013a29b404cc09b013216e204ec18300f201fc35f86bd0d8632643608c970d660dd4281832123021c6c36c875f013a2d5c8c58b2505b609f41b18343067a029487d8c24a3171af4361806b00ca31144ba827f2315027635f86bd0d863264281818300fe460438d86d90de601dc03c804106fe0db404a809d12ea293c20c80e904f22e6c856826ca3171b0c35e841d030a1bcc2af837b01d2010402790f113e546263da870ca30f09ec2f551858d861af42be82650bb5044e0898010a30736e41f48dd2a2db0b5c8b685410c9d4606190815ea2ff03e422550c58ac6157c23990c4a23f1b0c36086bf0c2215bc2d94b018d861af45808593223d2c0636186bd16023112887c37f06f6443a603c595180d45f636186bf0b6545ee39287aaa2f31c243ec87ae8dbb1b7437b51778aa20e041b6817a8e4b1fec3925095a12a1e7a8bac13b17a2057a3e7c7e30f9d45ce0ef81ae8e9f1d3c14e517186f60db415e516b8d821afc8b2c5730c2545260ca81e6a23f166459241af832606ba580c5951601437e3108c86a183046c30850498d861b0435e8c9713e62c94622859900a632f2088c6c10d7e0444087861898a311cc1c64c4f8c42350a626c37b06ea11cc1564c07809a32f25fdc56307020dfc05780ad00ee03d238ec1850e392f662d1904897af158c2af837f06f6018c88f4b03807e07b2527c6c10d7a31443618c4f0d7e16e45278ba522ae444c58185951b51293e5278ba58d861b0435f86130ade16c2527c6bf0d8616e411586bd0d8215641c083750b6215bc2ce8611174a45245274bd18e361fbc3834ba58d7a15642a8837506da0c1c2758c07029231323e3c6dd0f8d2bd632783bd0fb61dde3e487768eeb1dd43ec87c492ab0dfc1bd90c08e6f1b8439b4361813a0042052cbd10d7a1b045fd86c30d7e16c48b280a501fa2f6435e86c117f61b0c5fc86bf17fa1acc2b1838106fe2e9451c81850a060c848b4868b06c20b6c16e87ed0fea2bd44e586d90dbe1f0c39085eb02be106c20f807f17ae255403580f6974b029407e86c30d7e2f442d885b317b21af43608bfb17f21acc8b5864f0faa1f5c3ee86d90db61b7c3f687c50e1a2e944e581870276010486f895522df) (ReplayFast.packedGroup 6 0x127c64446498786010482d81850d7e1af43608c9b00b61acc033806b12ee2ca4142841f0b2a37146dc87571bae19242fa87d70c221f641c286f518a6021c07447578d7e1af42af85510c3611fc24e8c888e571afc35e8a710e421b0464d805b0d660e042af837b05360b5c30c872b13ea050c020874718960e145d247478836164c25c8af48e571b0435f87210d7a326c02d80ff0b0e346a390c4730d821afc30885510bf217d435f86bd07020db4390817b15cd08560c2832104291c8635f86bd0d82326c2af855106f60db425082c119120294310812d1a850856281821523011c6e1bd837503260ab48b546db87860e22369c7b50e411a1e2fa857483ff0f0c039405fa11a017a064c1950b06441202fc36d06ea0c142ac8375070205a435e80c903fe017c8bb86398e361b4c34341ff8d7e1af42fb85a50cf1017e06485590aa2017c0cb84e90bf21b0435f86388193156402f86c10d7e1af42a880c903fe13a406585f911e618e6842861083ff03242ac805f0d821afc35e85510bee19e42b88611210a139a064c10f019615641ba838102d2032435e8c210aa20e041b6814702f62ad2065cdb505f2360a064c6bf0d7a29c45358a490cbe36d202fc6bd0ab20e041ba836d02d207fc03d805f06021c2408780cb0c7212d406486da8c730dd41b683010ab20e040b4805b0d861af411a85df0c721d1c3958c0e8e8f15641ba838102d20db418086390d861af411a85df00b60524631872b8b82338c0aa8d1e8c731b0c35e82350bbe016c35f8a7114ae29ac52485c10c71032e1ba807b06da0c0438486bd01961b6e36d871b942629ac0a58a48821f1afc35e810e8e131afc35e85590aa213ac273859d0bfe19e236dc37506da0c0438486da8dc31b8439547098d7a1b4a36dc6bd0d0f30840a38ab483ff07fc03e867b8d861afc2cf85b288f7165416d8201a1ae17aa0ffc3810ac60dfc079855906ea05a402d86c10d7e1af42a8837b00fa08040ff8687044e416c0f384e70cf61b7c23d86db14de165450c46df878601c236dc5590aa2139c1c0914f0d7a11ec36986d980b61b0435e8c290b2a2bea369c149028a2b82343c07d0aa2158c0fe86d3080e00341bf837b0b060eac0e383c3044e07ba25ac6bd096a28a233ac2f903ed18e632f8de0896b1af45cb814916dd11ee2a8855909ca158c1bf838101e61af466f8cbd19fe37146ed80df09b225ca02fc6c10d7e0dfc1ba84730c32447c155823280b71b0c35e855907020dd402d805f02d229b2087c59d0cf5017e35e86c3021e017c63d42158e421b7c3fa868a80bf1b0c35e855f0ab215441c0837b06da05ec5728145028e309464784eb09ce19d402f89f308ce04fa087c6bf0d7a1b0c64c83210a061b0464b86b30abe15642a8838106f60db425a817b15ca051c64784eb09ce196421a86870fe21b6c3cf845701fa040409f89f280bf1af4361836d0aa2017c1c0817b15ca24642af8129024e321c052843f094218e408741118db61e7c22e410f8c6a15d204dc03522c1017e36186bd00be1b643f686bf19320c8428186b30d15017e35f86bd0d863264190818500b61b0464b856307020dfc383805f1792026c4f984bb05ba04e409b8041020203dc63d8975009a013c5928c45021e06640d58b57010a09fc1c28a4f08321d1a087c37f06f607ba04dc6bd0d86017c5e487d50d82325c35f855f07020dec1b6813f023231ec25a809b05a2029416085f50c21026e1c0837b0abe04fc1b686bd0d821b0c64b86b30c96186c16080a50e12018e2fc908080bf1c1c35e86c30d82325c02f89f300c612d463d855f07020dec239813e80c71af436186c1192e1c1c02f89f30abe0e041bd806301fa04fa031c6bd0d821b0c64b82d70d661f54325864f0e0e017c4f9829b00c6026c35f86c10c320e041bd855f0286010430d87ad0ee61af43618c990a06061464b86b30aa2119468c810f070a3114580806512ea10742a483b908f60e3c24e8c86821f1af43618a4f0712021c033897481371afc360829b08e61862031c05b1999017e16b8185097603fc09b405b8d7e1af43618c990d82325c03f805f13e6061c25d82dd00c62f2404d805b021d026e35f86bd0d8632643608c9700c62f248bb8ae500be27cc16e84bb00fe1acc1bd836d024e0294160861b0c961f5436c871b0132016c5364099830e140c07f918080b71af4361805b123215641c0837502ce0264088801080c7016c03186c30d7a246404d85630eae157c10a83cb0b0607248bb8ae50d82325c02f89f305ba12ec0c386bf19321acc1bd836d0582186c2fa863b0c9618441cf87d7070a31a436d8a4f0a4e10343d79192842b026c02d805f00da085482d809b0d7a1b0c8bb8ae5123215642a881ad013e29b42738147191d1d7e0c391748eaf016c02f80732091026e04d82ab042b1af4361917715ca017c4f986c10d7e0dec1b68c4d20b618442fa82c1014a049c384409b8d7a1b0c8bb8ae500be27cc1bd8375055a06640d58b5701360294093821520b61c243a1c6c10d7a44ba384c6bd0d821b0c64b855f0aa2350c25090de843317e430842158d7a1b0c8bb8ae500be27cc052812700c61b0464b86bf0abe15442b585830b021844232849d189e321a04dc6bf0d7a1b0c64c831f22ee2b9403186c1192e017c4f982dd030e01fc359837506da))) (q (q (ReplayFast.packedGroup 6 0x1274646908d1b3e2e442a88559211a13a45818c971b651c463888d4e993712d43434641896a1b0435e855f0aa20dec1b682bd093e190264bc47f1b45323625a86bd0d86168c2ed85630bb2154412f84028ddf1ea43774c8b890e0e72616c4dd08792b1601c801092cb2b1405a896497bf1b0435e8bdf20e202925efc61d0c462f7a365c6cb000530ae01b801095fb1b0c57e8c2d0b3216546154c2d8d861b0463285971859321e0ea81b8984b309462e4c83817202f44a14afd8d861b0457e4c6198c2365a625cdc31896378a631cc631af132061ba836d060931a6115820898c735ac23f8d6c98c3362c23f8d8698a70db41ba8306989f414c39c4c4b88fe373a61cc5771ab530662bb8d5896431b0435e805b192616545904af595ea059c60c4c3382aa290260cc6bf014a2bd432e8bf4962b1b0c35f805b191a197460d4aff8d822bfc58a49738d861af44b94c178d7e1af461c8c330cb630da581c6bf0d7a2c0c0b38c190cb6305a5c8d15b1721311683e83d2972335ec6f18dcf0066136c8524aff8b0e162c57f4b6f89be0f4a581c6bf0d7a2c0c60a44b596de12d2368c0030da21cca5b7cda90ad21c442bb8d4a8fa300cc5b747bb8d2e1f443dd85c696f71b0c35e8b9116f530d610981f6984b2f7430f8c58962b1b0c58a4c0f890200c45fd44b58d7a15ac2b486bf096a19e41ba836d06012f3e5e78d66962b2c546418c34981b199486a843c980f00c42438bfa8e831d04332875b0fd12fee1ce8bd780061dac3f186c697a31f8c89e4bcf9b660ad46994aff8b122bfa5e4c37f06da0dec1ba90fc96171afc35e8b8317022c2632e865b216d2bf65848b0b0b262bf25cbc6970b8d1f5e36086bd0fad2dc636186c116fe2df42c98b70972331742df8c568faf1f5c5c8861f0c3a2d925c8c6bd0d821f5c052862117211ee63f187b8971b0f941e94b6fa15e06ea5b6c5771ab92c9e82d8dca960731fc32e8c8095eb1afc0528bcd0cb62f3a0b3c6610cbe059a397c6c10d7a016c2c58587164d12d62ac855106fe0dd41b6830709d612d45818d9b09be1cbc6c98b6d0b0615fc1348af51b2d2db66c986bf0d7a158c2a88d8708020fa45b3cb0118c61974630472f8ad21b0c36086bf06fe0dec1ba836d0afa15e42bd8d8f1ac2365c6c380330b620f541e8877f0fc61dac39781bb036e43245abc58b19152bd634b8af4960715a436186bf1b6a16c42d983d5041a07d439f87a90f0a2bee26f83d0896b15642a884eb06ea0db41838235096a366c26f8afb1b2628945ab8b0318112d5e6c986c10d7a158c2a884010afe0e846cb86971882324c2c68d8e9607289435e90cf0cba318a57dc6c30d7a0dfc1bd837506da15f42bc857b0bbe35846cb8d8707ca00cc852905b1b1512d611a837506da0c1c2b486c30d7e2bec2d885b307aa449410684b496031afc35e8c09181e196c6064afb846a1b0c35e85df07ca15a435f85b10b660f5410680cb20d52bd635e8167172e197c5b74a6f8ab215442754a6ba0ea07da25ac4b50f0a1ea439f8a6a896b15642a884eb07a20f3c53684b5144b170c2e0805a896b1b0c25a85bd16da05245124a6d89be3782535c0cb03ed258682d8dce929325244b080bd12792926228843a92eb0f842d8497396e230bc2df8c2a8bd71aec14185970bd5255614880f2923317141e790690f7d1fb629786b08faf2d9c8398b8c8f6f10cc14c80f48ee710a428385668bd31aec2f4476f886203ca0b5c18d02d51d8619086888eaf12fc29984230acd1d1e2cd85e28e6b15248bd8178877312cc1dc472b8b5e0e32390c4b1025204da0afc185063a02140af470d8d6e13ec345470b8a9245e409b470980ca034237dc5fb0cf11be66e982411ae11bde39a81b88c930964105410f8e12043a242c57f0909140603c801089ab167c38844858bfa417223bc7cb07031ed437c417f850a107c07241678e420e042ac837502ce1c8435f86bd0d82326c02d83810ac60dfc26a916313ea05fc2808485189603dc5eb8977180e2ca20bfc6bf0d7a1b0464d84d514e2016c1c0855106da00d40bf8ae708ee312c2c9918a890b1af435f872109aa458c4fa800514e20e042b1855f06fe140462583cb090a00f407a80a88a031af435f872122c627d43608c9b05ba016c35985930e8e346c09a8d3c89ab1af435f905b09aa312c02d86bf0d7a1b0464d85931b8a15642a884e709b6325226ad05b0d7a1afc3958bcb14e2061439086c11936016c35983810ac6157c2ac855106f611dc0a183cb13ea017c16e84bb090a314c5fd84170a02443c59485951b8a193c3eb87d90f5e152426a84e71929121682d87210d821afc35e85590aa20e1463e8611020217dc68c8d2509ca136464a44778d7e1af43608c9b08ee0b6c16e8b2900d627d223bc3c30082416c39086bf0d7a1b0464d805b0d66157c2a8864913ea12ec23b8595165201a44bb8285083e1c34325861b093a32242428c53070a31f40808d190eae3452242c1850a02021c07486fb0dee1da43e487b70e16152424281388e1b016c20f82850d7e1af43608c9b097606143eb87dd0fb21ed437a870d01d204ec043810118a60e1463e44778d7e1af43608c9b0c9227d425d83c30082416c0c2872100b61acc2af85511a36371432781010fae1f7463e87d90f6a0e143d7870d18a604e420b850108ee) (ReplayFast.packedGroup 6 0x1b0c48291a7896a46962ce913ea34736e45ccc563233e154420086c30d8216242c68b99144a31928d0c59d19152dce01b81c692e71b0c35e8973144a2dcc2de8b74996b468465e81d3196946860e881d71ae1467e25a86c30d7a166c2ed519d8b3617628cdc5d70d6146661728656a32f05940b4832d023d465628284eaa32700fc0e5519186b605f28c7c3c1071546365eb8398a317036c069828b01ed461e012802f1c4946061f483cea2f70d541605179a2ce44da85dd0bb03ed34f60118d3ca2ef064c2ba5175841a41228b7c0190da145b619582870705358e2d082631ac545ae85d81f4a2d30f0c0f65163899204fa8afd1290c9d44f6016913c858f34943f183d50f220e2482982c6a1db120c15a90eca10311fc8404d77804a35da891d1230d35457617381eca2b70a8c0d75153885a25528a8c03f007a3b4a86dd0db0f0d1ec61f487b0a29f08d40fc43f387e643528a0c67d0cf20d643f6513d87d633ea89dc3d5071944e6223847507160b1e1d8908085870b1c1b382c299f733ec1cc477788ca0e2a2a4c7770a9144be0f3806c89c313842718566a25711941c651278bfe113a892c023002a1b3a875c3d321d610ea88fc5a1227d432686483ce880b136c202511d8dde1cfa888c795087143b60178130a1d30c3c3b350df856a00bc0dd50db8dae07d286bc3c3071543561df83aaa19343243c150cf848a07d2864d091087142ae2108388a137009c710508d87d20e5a68cc0171a31421e1ea8de0a10b0f940b680daa10300cc1cd507d87160e2425e850b0acd1d663ac9136a0e70ec4228838aa0e313441e85063847e07d2830c3b5073541763cb9069209f136c5b35049839a06b26f1c02d07d641841e74de187120e341d884511b0f0e6c84f84389aef005436a4d6d85c20b026b5c5a10afa065489f4d4f854607740d74d4b885a03d2152c2a50361350e8b3868884ab15f412a81db038d35061ef838c9a7b005485c4d3780620e6a699c47f09063d4a697c3d31a5711d41f283ae9a4f136c1d583ad07ca11d42024d2589b6347e87687e29a3709ec0714d19804642e268ac265038d34162d0857b191533ee1e78cf5876233c61ea838897a32f4436347d9805a1f62645c193227d31861e18b8d807201ba3f7c5e309a22e323f1c4db08791f661f5839c8f930f54628447b850611ea3dec185224d1c7618c871c8f6b1adc8b447b18062322a3d7c6b922d91eb68a091388f53061486d47798c8231821dcc41507711c860c387208ec31adc3b047698d76461a327c6b90c9d193635c864c8d331ad434c469b8d6a1a6a070c18901c1192e35c864a8d0b1adc34240e9831203a2072c18901c904ee0c3813a826f061c09b4139830e04e2345c6b70d151a0e35b86828d131adc34445e78d76179a3a5c7690e951c8e3b487228eb71ed43bc47298f6a1ca236ac75b0da91c663ad87188dcf1d6c37347178f521c5a3c4c7c90f111d163e487448f4f1f643d3479f8fb21e7a3aac7d90ea91d663f787588e2b1ef438a46ff8f7a1bfa372c7e30dc915263d885488f571ebc2a447658f5a15223b1c7ab0a910d8e3b283628d8b1d8c1b140038d8a000a36ac6d500051b1e363800299d31b0c25a86bd0bb1039e0c480e682f3060c0bc45eb883617aa3f6c6bd0fd9338e360911c92ab06444aa476f83221dba666c31b0e1905fe0c4817e995f1aec8b74c9b831a454a646ca25219d03de0c880f681eb064407a40f3832203ca0b2c18d02c9058e0c6816282d306340b4417b831605ea102c1970409080e0cb82028be71b0c2f94143831e050a09fc18f027d070e0ca81c2838f06540e341c9832a07220e5c195039507160ca81c48d631af435846578d82195a0d6c193035906c60c981b082fb062c0be4209832e0822105c1970415081e0cb82068d5f1af435746ad8d7a1ab2355c6bd0d5531a603c8c688f6f06443db4743896a1d0a640c3312249319e3208d8697b315f45ec476786c6152489587668ebb1d741b14c5986c61da43b34c578af60ff401e83ae989701dc07580aa96cf0f4421d8b0787aa42aa580c0eb01a51fee07580d08e9311fc204c4d9080b0f4c875843c84e310242a7840484d709ac1b482708137065c04d47118ff61d2237bc0330ded19062cf86411b7215dc38846418b3e1902324c19700f61922320c6410ed7065c64d4641960219046468197096a158c2a8840118ce2d9c5838c8107d2312c6ed8d07005a1dac1e783d522ad312e2d28c24960f2c042b18c8d0aa210043208c6716ce0fa458386bd0b4a1afc2ac8bdf89ce426a583c55f0aa2127436186c11bc6376c6258bdf18b22dec62b8595037a2c1a633c563191a15442008197096a157c1bd836d1aee35e46bd83e90b4a0afc5ef849d184b17fc2ba4bdf97be1b0435e8c24985f1b0435e805b18d6164c6174b0196ce196464685630ab215442008c6707d213ac5804ca9805a418a640c4b506f60db41608b028f0b1994874878498d3065c2cf8c6896cf32346d6476b8d861b043bf87e30ed60e642c6858918c91b3e36780029607065c12c803b039519060d98b03096a421c32046fb8d7e1af437d4b019602059c5b34c678cb23202605c05b0d861afc6054b678d7e1af45b34c0b981619746334b038b3e2c0c0cb84b50bf215d264bc59f0ae92e4603d80da9607457c0d9855f0aa2)) (q (ReplayFast.packedGroup 6 0x1d0e5cb8dd68df7135432080a5096a158c2a8837f06f6079c0f78bd904b206fc1e1896082cf1bec2cf876b02cd1c6e0de863c8df7059c031c0a5096a1b0435f86bd06fe0dd41b685f50e8618ec30880630b36167413481bd060628942ac8551087e1392031c6c10d7e17d43098743014a08d436185590aa2018c8be85b107aa360c38d8a4f09a2139437d82f3216a0f42527c6bf0bea1af41ba836d0cee0c0c512c6d91b691c6e0d5903c82cf1afc35e85590aa21c6c21a81670b3a2f7a4b0c4070755059e0b38db48e37059c38d896092eb12d436186bd23391c6e837859d014a08d436186bf0d7a17dc8be85b10cf219dc10681fb07aa13446c590db07a1018e25a80630e3615d24b9c59b0ae91bd686d83ce83fb1b0435f8ba5070a18620b3c1fd03e219645378c530dea059c58a85871449059e36186c10d7e059c32d8c230b0e309a37ac65903fa07c44ba46d9949e1b621d1c0a5096a1b0c35e837f06da09a4133859b07451b3625a86c30d7a0dfc1b68571032a410413483a387fa17620fec6cd014a1bd40cb86410b3e25cc8be81fd0746004467487c48db31b640b38b2092e71bd42cf80a50d861afc849865914de001c37a84d50c8202941bf837b18d2017c4b98a4f03ce40f45ec8af51bbe187c5368a24949f1b0c36086bf149e059c32d8c23184e165457c4a4f8d7e2c545128595163e197457b4a258d821afc648865d183925ce37a84d50d2e30e237ac6591b2e25cc6c986f512eb016c5378c530b0e1b0435e8c9302ce30a24b9c4b50d861af42cd85d907ca1d6c633905b0e92362a3add0ad07aa1af42cd84b50d8617641f2917d0cb2029436086bf0ab215441ba836d07fa41042ba83cf0bf21e0c18184e51b16424426c843b0eb62c5422885770b0e18646a381ab163909b625a837f06da09b4134803b03911de637a8d928e77196405284b50d7e1af42ac8551032e167c33d857503f617e4272873b02ce1de239dc6bf0d7a2ffc620865d187d1b36366905b0aee25cc32c85590aa213944ba84d90e7525d636186c1187a161c61d473b8cb2029411a84b50d7e1af41ba836d1aa6135439d83031b160eac6018c0107ca2c223bccc030cb63002366c9730ef2029411a81f90e7e41a43668969164e13641e949738d821afc35e89730b0e311c32e8c4892e71b0c35f805b0cba310a366c0a5046a1b0c35f89730b0e016c3668c4292e7029411a86c10d7e1af46238c490d9b196c34b86cd07a11de632c855f0ab2154482d84e5093a1de460b4969896a1b0c35e83e5233a37023ebc16f01811f2e6ac8d5b172e357a3a0c74103f11f161bf836d007a00fc13747af849200ac0db423980720eb2052c0a5096a08e43b4c197192d1b9e2cf822b00f2081a25cc6c30d7e41443c083d307a2289425c81f48d9b0f5436644b9841a12e22f0d1670ec91216836873e847308e425a837b06da121430d87af0ed20afc01f81c70dce1a5c05282390d861b0435f86110c26017c62681ab0bc11da611c84b5233e464c6d684850f5e36a411c869717921da41208d668f5f029425a83bd0aea16746da4485814a12d41de85750b3a36d46d98239014a12d41de85750b3a15642a8848509ca029411c84b50d7a1b0431d8475090a467c6d184d91b5a10f43c9878107a628945c9475b8d861b042c78b568df3376c34b8a4f07c2017a052c7af22e217d42fc85f70eb61b9c36186bf0ade16cc37c8bcf01491be62ac855109ca1be43e285bf0d860dfc1bd8db50d2e35e412081b509b21bd458d822703cd1f162df86c309b62fca3d7c4b50f5e08e23adc239096a1d6c3d7d19306f60db42fa82c08ed31b0435e8b9d00b60dfc1bd85950b262bb48b48b748eb745c42fa855f0aa236cc3eb905b09411cbe4e28129153d1be66e586971b9d1bd66cd86971b2d1b9e8cf8dac8d671b9c3b843bd8d861afc2b88975077912e61ea85b88473467c11c8dac88371f1c400423984720fa46cf43bd8d861afc1bf8375032615c484c42398ac6157c8cf855108020ef44b983cb0c8212d436186bf06fe0dd420d82390b3a16c42d983e10466064c2ba85ff0bf612745bd87790482318c121c1df16e508e620d8563233e154420086410472366c6c786c10d7a1be402d858718d508e62b1919f0aa2100420d8c8d0abe0ef44b983cb0082190436086bd048608e412286f500d201ac25c86f900b631ac359858720f233fa37cc37506da16fc60546f58482323425a86c30ab215445b986f91af61cbc2df865b20b6139462f46b38d821af4359855906ea016c635896913ba062420f80e705ba12ec37a838102e60d8c09d832101fa05ac52b44b98482091402086bd06fe0dd45a28d071af616fc83c81df19ce08cc6af82131691106e2b1919f0aa2100436186c116fa2dfc2c38563233e154420088b30c8212d420d43bd8ac6467c2a884010c8212d41d891a307d20ef45b888b30837363c58591a51bb50ef68d183e90ac6467c2a884010c8212d45cc8d8f0df2091467f803b038e0ef48d491aa877b19046c782390486328c64686c10d7a1acc2af837b083616fc3b48c6b0f961f343e187c509721d6c8b39129077a1ebc0208bb5218a443c0a18b4913ba0c7c16e8c58a357376c1ba836d18170c0c6054b458d860dfc1ba8d9b198609141208d071af641e40ef8ce70466357c1098b44a353) (ReplayFast.packedGroup 6 0x1c230cc72b0c312e662c0910a9727120421c4b7f8afa00dc0ef81fd048609540d782630ede010a5bdc43101e91dbe01b876f05d206ba3b7c06d0ede017a5bacb7507da0fac80b4b759de20fa47754b71844a2dc25b9c2270b692dc610382090df6018a5b6c52f0ce61ab25abc4cb1693131c1c54af586ba2bd25a2c3590d592c9e2958383163712fc8a64a7b8a5629ea584c2270b6d018e112806316122c6c0d84b2389b243aa590c005163b082410381ad03622c2c1918b1c96370c8c58d4b1f8b46081a58ec34f16370a241854b158a2205aa585c1b105ce06b20f1c1e3035d2c26112806305ce06c257fc7190f0d1f2e01f87ca95fb10bc2f9477d83be1df257cc03b0afa09940e5477d835a0cac0d7432f807e0eba111c59f04460dc40d8832f0ef92bd629c919a95db160c8c94ab5826a0162537c07b04b200ec2d1857d14de192254fc47f080929f61058325040d29ee25f86f6949f160c01f81c7149e082a537c1c7149f081c1a682e1149d29b61058a4f040d295e29d853d0bc5293e14783250615291e26f8664945f071c0e18569069a082a4bec03b12f927f60c8818f006e27f2512c1551a1927f60ef806c93ef06440c5897d84b203424bacd490aee36924b4c1910316063c4eb8927016e26524b0c5a90c1e0e322e8c4250ba20a342f947cb8b060eaa3e2c5690efb16dc3bcc5b30ee710ac2f9463b8af21a7c31d476b80ee03ac62580a9066245123adc4c10cad1d5e25e843f09410b5e16b864a8c6f14d431b474381b214dc1ab817a8c6f0d6431b86ac8e770a6407b472d899e04fa38fc5fb21c11c6e1f083888df701e4103834f0411010e021916c8df3010c83e44e18086138237bc0430ee51ba602187568acf010c8a143838086159a185c04307050c26184836506150e5e23f83968dbf17cc14686d98442081a366c02d07310dfe1bf8ade8d872eec4dd8101145d1b0663b8bc5020627ba35fc147148d14060cb85008d7b14a41a5914a8cf70d2c34d412fa24a1c0c09746418a520d2c3b346359412049c4c145a793fa04a44be45918bfe016a2b7c5fb00b5158e3fc869a8abf27dc53e814914f5156621f84e68aa302dc05a86f489ab1b7438f44b985e607e225ac2f903f1111609a89cc8883121c15a86f6877b29cc5788129133d0e8e233838c86ff307c0a28a6886f7137c17c90b686eb01e4055436d807e0722136c16d046a036a0d4c6971819059e88e80c0821f196c55a410d8762033e1f5802d019742cc1e740a5807e0eb2031c2250359017e01b81df00e5016e0cb91088087010c06780cb014a016c031805f07fa41042cd84b5227e1d6c6cd4043819e017c02186c30d820dfc1bd84d517b2079c2c8858d0b122c8a067c05b00c6017c1fe8cff0196363c5ec8d71005613541bf837b03ce355c2cd83e5014a08d436186bf215a16cc1ea90cd079e1dfc82581b7196a033601c86de8197017c2cd805b00c60f9405282350d861afc85681a90b65017e02f80cf0196431c6c740cb814a016c06786cd096a03342ba859d00860ec41c483d500c60f9411a83cf0f0e1b5c06581f880bf010c1d880cf0712029402d86cd096a03342ba85a70b3a0f841ea83a30f8a018c1f282350d821af40d681bd0c7a017c0658779216a0f3a066c0430762033c1c483d5014a016c36684b50f8a0eb423a80630ac6154420380cd07ca08d436186bf0ade16cc10686f50716004422884412192362a067c05b096a010c1d880a50f8a0eb42a886c30d7e15640cb859f09aa1bec2ba85b303f6033c086810f1aae1b6422284e4821f016c05287c5096a033c2cf81970aea455c1ea85771ba61be42fa8dd6821b0dfc1bd837506da2db46ed40cf814a1b0c35f859f0b6607ec087409183a606da031c0430762029425a89750f8a0eaa02dc091032a043402d91a71b85016e0868db90122033c4ba8dbd0c82010c36186c10b1a162402d8c6500c61a5c4b4410d8122033c4ba8043076204348c1839107d20ed465f838907c2059c2d38c1903fb077c0d64167814a0dfc32080cf12ea065402183b1096a1b0c35f855f0aa20dd42d985750466077c1368aff0c6a1292086c0a5046a1b0c35f810d02ce16cc2d881a9841a0f5437a416780860ec40b385a70711059e2ce856f021a024406789750086029411a84b50d861b0435f86bd0b720f5437a83cf0efe1ee41f081a90426059c0d681df037a18f40fe8dd30e86376a0fec3b1076a30bc6618cbf0d2e33020d4c0430762337c0d483b515fa33440ef8ca6835315dc66f41678b3a15bc4ba80430762029411a84b50d821af46ab87cb0e362bf2086c091019e25d432080430762029411a8d8f07120f546c985891231033e2b185510802100c2cd91848123190402183b1014a08d436186bf06fe0dec1ba836d04d2099c2cd8975215a033c2d983e5019a031c1ea820d0dea363c6338d61077a0f841da803319ae32e41c5807100de00440e6810d036e45bc687404382ce1b0435f905b1b8a010c6c780910ade166c2ce86111ba6376c22884d90972423a048c1670086363c1de905b1b8a029411a84b50d861afc8be85b1227e08341ea8ddb03ea136483a404382ce416c6e284b5032e19042cf84d522ae19ec89f8d5707aa0f841068ddb19be1cec26c801b078607f41e88cbd05361df43c386e90e5a1b5404880430351)))) (q (q (q (ReplayFast.packedGroup 6 0xdec51e85870b1a290c51d841b870a16a430884db0bf237321bdc18b031a27fc28e8191125a25fc16e84bb0d720de40c0837306fa0dac20c84f30f661f743fa864f0d0615dc2c386bf1aba0bd4521410f92fe05c44c682dd0976051c08786bf09be062c0c88939188606341bd864f0fb61f1c6578aaf0b5216ac0578aa70abe0224672437b86f2062c1b9837d06d615dc2c38d5d155e0bd62d589610361043e0c58191028e24e427b897f02e2263416e84bb0d72310c2a98181031a15941be836b06421a2c3da87eb0fe21fd42c387f922522abc32585f30c3616ec3568639021e146c34d87b30692104c54185d1155105c6621818b031a0bd41bd897f0836051c27b88710d0e18e42de86bf15661a0c3f8879f0c622aac25b81708c63062c3068a9101fe11cc69145bd83160634621837b0836051c4bf818f0c12182c0918aab020216f220dc37b12fe310c0c5818d031e215c3438639083618243058123147e28ac08185bd89be348a20dc18b031a27fc1a5851d0ac20de435f8ab309ea106c341437b988615841bc818b031a05240a5884b0d0e18e4330851b067e0dec50883150d0a106e3f587f90d32186c32b437b8316063c0c689790c12182c0918a0713f6040c69142f58ac20de432b837b08360e7c35d8997188606440c58181031a0bd40a28313128a21ec64682850d0e18e43188c6b0c12182c5668a9502020b542de463183160634621814510f61a1c31c8c8d0626186c4cb81810e9a0dfc56f868b0fd61fdc3fc8c590d320b3c2908a9d0c622b4a3a6c18b031a063c304860b02462b340808d2285eb186c1bd841b073e1aec4cb8c4306f206440c5818d06e60df41b58861126a282c3438285067a18e4294874d1bb21a642bb87fd100a35748b38a3106220bd450e82271b3128c60c0818d0d0a316453482d50c1628b23a6c18b031a310c43086870c72282c19e899703020bdc63586090c16296c51682d5020616f689b874d0539106e1bd818d1562106c0a288611925106e0c5887b19250e7e0c5818d14ca051456d437b91de0dec60d8c9315610dee2b083790cae06444ab841f1462062c556818d188623bc34386390a52291430d85f509aa0dec2c5858915ee2ffc57085690b3e0e7c86e841b02fd0e7e0c5818d0c72154c2b2837d06d616fc2de8b6b181209a420081bd073e190a570c8ef0bea1354518818b155a0634520819112ae063c4e691770b0215fc3168c15188204a469a8d291a7e332c1f4808118cd0dee1be836b1ba216fc5b5837b22ee160457082689463062c0c68c4311de1a1c31c8a310aee2ac42fa8c91192613542ba8c1b06f7167c1bd4c938aca0df460ec5f509aa17ca518c18b031a310c47786870c723074518437b9bb237446c685bf0b7a0dea648c37d0aca23bc2fa84d50be6306c0c789cd03162ab41bc85810c5a079c60a8af70252162c69d46878aa60dac35786ad0c4e166c3434c1d831a29041bc837306fa0dac0c786090c16048c6088ba7020e342a518c3790ac20dfc32b818d1482140c190868b0fd61fe43fb818b155a14a464e8a450322255c0c789cd06f206042b2837d0c3643746aa85bb0be6306c142858b0b7e316457b8b6b059e079c0de8a3094cf299c60e437f831606341bf4bcd88fe136c6e34ae1844e0df41b58209040a01ec1374a97844e0812533c18b031a299a518c18b031a2f3454b814714612b7624084048ecf11fc6f0467b8af2167c0cb86868cbf160434345e78af21a1a26ac57912e505fe14285e682ef1354074417587da091437a410f821e197c32e8ae0821f043c5564171820211720adc5290cf505660b8841f050a1d9c1b1815902b60e048c4817f02de04da0b8c28502ee05d40b883630702462456e4a4583162ab40c6834b068618e45228bcc991b062c0c68339067e2a745228638956315841bc8656948b15841bc862b0cad122e3d587a7091526360c5818d1562051c52246bf8316063435f497f831606340c7897f028e263256ec17f02aa04da533ca67028a2b7256fc1450a062b7a4cbc18b031a063c4cb8145130931ae0c5818d0cc219741bf4ab38316063432d86bf8d7e2aca633cc4b00661dc41cc46c987d20e2c1c683b107aa1b2484645098a124512632c1850312060c49480671401050e17481190992050a631c259038d171612285c498bf14dc0bd4291852203da629c46b08de0e0a626c5a304be082a625c0330da931261d68423075d311e19582ac86670ccc143823282cf059c0fc4c438b3a17dc346867c8b97172c21285f2988308c42ac83e10b6a25842db4239878608e261fc02107da311261ec78707a52c9e283838b08522c9a61dc61105d6185a590c59f164130e61d88c0a985f120c0d44bf1832206340548cda97d706440c5837d06d6035c069803b04d12b560c5818f17d62b5409389e895b3062c0c78bf115b2049c4f64c298316063c4c8812b157d309e0c8818d014d308e0c8818d015130660b980e2982f07546aa4c0b8322063c0e6804d00ea3292601c2e30391300617382df0391156611881b081b31414295855881af035c00280d897e714240b54bdf80da01cc218895497b3250c0938926979f0b7c0d744a7850a107c2f444a3894e15342514bc9883213e43d54ba5845e08b41854637875e17742ef85a10c6d2e7601d857d1a291cae57e85f30866) (ReplayFast.packedGroup 6 0x2dae1208b3b83ea45d40db477d8b4a082a121c77d0486077c0fe81c9035e0a1c1aa8c0106152c8615a81b895ff30040214ae18b462dc256fc67715b70d4c3584ab580462ad2566cb71044b08946134ac1854e06c239dc2590e751d6e30b861105d61d6a55dc57f0add28ae0158a2a82bb0b340ae43e387b60f8a559c3fb07ea0e0a558c49b07f60eba557c3d115fe0542555c4db0f321e1c554cd2f0fc528ae85c8a2a954f0fb448c4a9d848a45aa507cc5707fa099457c8b9d153a283c3a14a9d98ae0ff41328af9173a1d0c03483aa952f1c540a84a95800e002c1fe858718ae097c06d835118bd124e24983ac80b300c41da813503aa0162548c1d5036d2a2e14c829700e12a0e1f58a0d187929be1a8817a94d33ddc07c8f1494cf0fac6544a6584be001c005820b17220bcc85f4a4f89021f8a526c3950fc529160188bd712c1290e3c383ce947f1e1c8c04a3d8a7605ea51dc69f0cfd28c64b0909f1725058e0b1832706620822517c70f0fed28b61d88a2c8f9b076439b87cc931b009c4c64a2d81ba01c2515c73f20c528761a98304941f0a544fb4a0d805a1b52505c1df17392806853843885730ae40e549ff890242844b049fb88fe0e6a4fbc1c703960b840f749979f5a07547c7498d8062388a3abc4db0ead13b62768070927324e4036497f805e25fa4c2c48100620e724bfc24122d525f6075907901a60d6c0bd4961890234da4a2c25b039524e609e813f099a01c2053c0a7015614448a243e387c60e0a49ac52d23290cbe23a832e925b0a4c14c80aa90f7029c6a580ac8127001426184bf023a024c0374861890200c485146418306190242bc32906011f761a6830a8fb7072c6b681c68fab0d341a78aec8fa313fc3d947b589b610ea3cec4db07a11dbe26d907e8ec313a4087415382a60834056421f843e094410347578f2a10ea320c6b50c81056625b81588293061c0a442018312080235ec1830d7911ee35c847a83830b340e0415d831205723a6c1df0edd18de2bd86368e8b27f45bf4063869e018a39dca4f15d90e7e210839e85bb09ec16e472d85c22f3a38fc5a10e3d1afe12b8a2e8d0f167c54b417f883e05fa342c03b18c507ae239838a83d307ac1bb81e88c9f089c590463b94de2be231cc52b0ead18c603d89f68c0701ec4be45e98bf618ea2dec033036d163e2be8d6283ff00e40ff458d8a061d822c3c07b18990cbe2c1832e814b160c052455f88661cea28ec2f10e5913de1a98b6c89e7064c86844ef844e06c2276c2ed027d12ee0ca9106873f108c1c4437f87de09243e8437b86d20ddc15e431989de152c27642f7850e099a17ac23103590b762e085e884373be41f48f06842f0ddc1b882ac83830d24258812b0c4605c60da8139056e0274382415d862209fc62c4159820204ec22e81578f3a1c1a0a4c4bb05ba0702088c5030d15043e0c8818b030206340c78c4302e2043c53386b905ea085c4778aad139a255c0a484bb0c7214a40ac831d063205740ab832116762e9c60f860f0b5e3044602811117910566087818b042e2ab40c68c4311de052431c834b02e2299c0c789cd05ba12ec0c8895705ea1ae40c08159167609fc04280e30d8a44a43a2864f0aee086a0acc10f042e06040c58aad0322255c17a818f139a05c453386b905ba063462188ef029218e41a584bb02b2306c29485ab0b5a0dfc60285030d1610642f0421785ea05c40878a670d72310c0c8818b030206342b2837d132e051418982dd128a21ec0a48639067e0bdc1cf821706fe31ac56f87610fd61fdc2f987f918b216ec13c869b151614942e88ac0842f043c0c0817114ce0bd4189899705ba06440c58145128a0634621887b029218e419f82f7073e1ae42d485ab1576157c057808704fe339436282f90e8a085a17bc6b90b0e0806142841f04010bd60b8810f14ce1ae46218191031606040c6818f10c2290449a8985141612ec16e81490c7214a417a8311062a0c3c50e8a69145a16bc2d5860f149a0e7c52d8bc90b0e457a17ac2f5031606340878a0b188621840a486390a52290419e817114ce063c4c282dd0976064449a86b903020bdc13f828509e628741cf837f0b5a1a145269167083213fc3b242f78d7206042b2837d01c61d7489487f90c9e1a6c2c385bb09ed0bd60c5818d1886043c43081490c722904505833d02e2299c0c7898505ba12ec35c81810aca0df417b8c6b06f60bd427980e32252193c2c384f78be60e7a279c18d032224d4520827f050a28742d5839e86f7063c0c689850c06181452d8a2d0246040c68842f58b36043c0c68a410316310c43081490c7231ac0b88a6706f20df42ba857d1b4a163c2c38a17073e0bd40f341498aa60dac279410f9886154c0c5818d06d6043c0a4814b10960dec330863909e71abc356841b8bea13521bdc10f0292062c0c7818d029625e40b88a0f097606444948c4303020dec5018419083628446ec8379031606341b9837d06d615dc2c38d5d05ea283220dc4f30d7214743fa84d70f650dee0c5818f031a25e450782dd09760dec32785870b1a283420d8a0086f706340c8818b12521f543ed91670f8e147450885a9141a161c657410f82e2310c0c8818d12fe263425d82dd021e24b426f837b147a13dc32787d50fb6459c3e38caf148616a435f851d89ea1a0a27bc18d131a)) (q (ReplayFast.packedGroup 6 0x177419085030af21ab432b8d950cb22594344864722f105fe3e183eb0b76154c0c5818d06d6063c3d680b5140a2df466a859b010e2ae42d785ad158e177c2ee817f15852df61f58033032206340c780a907aa033c6f183cf0762013c3bf8cb7209601d40e68d2d025606e23e1c3eb0322062c0c6818f135a2a143e18b7781520f546f181291a591f0e0c8894b031a287c2dd855306d633542cd808716ee16bc2d68b810bbe17745be817f8642140c2bc817f0d5a1f0c32c8d4297d719c46de820d0aa60de40c8818d06e615941be836b080209a45f58231181636446b08cf319aa370c1248a1f1296021c6d64c0b9b7a08c42a985650ce210045f5837d06d609a41068191031a33e46058dbb1aea340c67083eb047e30a2605ccf906fa0dac1348191031a370c6058cef198a0904614ca1f010e252a605c37d06d609a40c8818d031e30a40fa8a1f135a252c39c808720a6412c6698cdb0b7a302c1d886cc99f336a467c81751b7536b61be836b04d2154c2b284011b5919c618386711b7a2ffc2ff8cbd0af636aa6e2c59b22ed2d861798a6a8ce30dac2a985bb16c215fc358856b0ad219c41be82690322062c1b9855b19ee035c18083a1021e13ac6e0c6790b5e0e225b0c36b1b7a154c1b9855b0602043c27584e70bfe32f2338c30716c20de41b582bd0ce212645ff4c8ba2ee36f2338c5fb0afe36f43218c8b0ce219bc0874bff8aa60dcc2ad836b17fd2d861b585530b7630a42b280b1080e0df413483790316063c16283ed135a2a145b081271a6130a61bc837306fa0dac6144dbd832206341b9856506fa08cc6de871b015200341838dc10b3a15d46e58dcf0af637126e7c5610aca0f2a614c2450492358254cc18b18522a626e6c5610aca12ec1e54dcb8322063405483070b3a00346e08575000a0de42b2837d031e01b40f3857d1b8b17cc34687369b870fa41f68cf89b830c1c2a9855b0bfe139c6d94485890a07d2183c5530ab613ac1834dbd86fa0dcc6dcc3e104652ffe1808bfe9a8b0f543b74cdd83ae07546a24ccf999e15dc66e4db5847e16f2183c10f06e60dac1834db386e60dac6d24dad9b5a36ec67c81751b0936b61bc818b06e60df41b5818f1b5236446b08cf31a5a0fb41248de3135a04a45424da99b52340c677824107d21bd26d4c3eb02ea1bd411f8d749b4b0c040874aa98f2e41a40038aa888e311b46a0918f070511b623684710705368e29984a086b72d5c32b41c98392072c1ad830a8a1b14348a34d9f898e112a6cdc1cb006e07ba0e4c1c90512072a6ccc59d2281130e26184c908950976264825c9b2f0a5407b4d939dc60fa476f4d8f8356185a6c5c2e9022a04fa6c3c4db09be40da1ddc3910775360e1c883f08e6f15a42d841d983b21cdc3ef4d7b832a0af241ac835002135e62fc861690e321c40084d37814234da105c355069a082a0a6c4db029935c621685b49adb10b41c44d6783c206b26b1c473023d357e1ec83889abb160c1214d5b8f22293a5c9cb9320e625823eec2df0fb9356612081b68a0b1a342ce8c430cf214bc28284e6952b01ec54a801084bb046409f425184ba09426abc4df2241355626f8ff09aa7136c26f8fe88dfb425c37e81089613167c5844d4b8a0e13aa6a4c7c50ae9351e3bf87b9172d04c684e81309a7f128c25084bf075508760ed821c947b034451e80d49a6b0c3c69a420b8b3e082a69dc51302d11d4e3a988049a6f14440b44d3585a61d72697c11522891d2e3a58804843b08740d64d298bf2001c674844a9a4717e42264d158bee343e30b861109960bac32b4d0b8bf211942254ce999d20e2a683c4cf05e2195a67fc19503263e342bb8fca99d30e3453d844c985706546154ce7847e09247fc4ce5855606ba02cc01500b1283e2bd8a0e812712f4049415989fa0562100c6bb04011af635a86bc959b01e4566465f832a197a646c19721c9090e01b8242956b005455a474d86ee1d32593cb270719085635b821494db01ec5364ab18b02323215cc5810571251601e8ab08c7715f44a242dd88220b7210fc079043d18c631d803b0c61337e075803500e1335e01d916099a32c0c342864914da0d346b64b99832a2e62128c251061503262fb80c88e7700fc318807b0e75332e2a684e699870c941804cc18d1a19da536c5810076096431882b914d932fe11384f2844b01e41124cbd83264412536c68504b232345364cb98d1a445a65ac47f204d32be26d847f14cd2b362d28acc9953089c151c68d0b65078e15181e2994f0fa454f4ca38066361a64ed09f073530262fb8c08992f00c46434c938b0215ba648c4bd0c7d323615d82610395218626c83e910c1321e3ca8a4e98d7459c3454c6385e6425a62fc68d0b61313626d83d298830a5407a4c3d8a6a1aaa612c0251c051fb62b5868d188619e43e283690fd91d0634b8740983f08d425a405b8bee016a60dc00f2349305688d909695bf1a3456f8c4298131a3430b4c058cd616da600c025190d2ffe273810e979f089c0d64bc982de054258ec59f16392e9e26d90ee963b002c1138b1c97231b5c555476186d6156c1b983050ec12dfe26c8c3e96e3168461247038e061b3a54bc02902de2a5c36747038e0604c25b6c305021d090e4fe8242967717d47cc46e1a1ba05e4370880495c3090485c87330e7e2cea112c22515c1) (ReplayFast.packedGroup 6 0x34c40c5818d031e0af4096812b21fe25e40da894a857b0dac2a9804b0d620de41628d31031606340c78ad90c6a16fc4a5823b856a377205dcd310316063c56a812d02562662059cd310316063c05940af87d22dba046c715029d020e26c83d0810334c40c5818d031e215441381271095012e1bc836b01020af42b085530106100c5ff84430ade17ec646857f093e012c67b408386f20dac04082bd0aa60dcc2ad85fd01060c04183810f08ca0e341ea808d0afe126432184490cde003c89f408d86e60dac180810f09a201144e5907e8107119404085fd191a020c2a9855b09d616942c8857f0aca0df42f9836b088609bc1c58dcf19520e34338837903220dcc1be818f055a079c0368005040e16bc30b408386d60dcc0878305010211942fe8c8d0aca0df42d285f30b2215fc1bc8191031e0e2c2268dcf000e32a489740818aa60dcc2ad836b0102324c4c54081832a16042e985fd0aea1674183404b8176154c2b284071a62063c54c823b025a04a44de4045808a01261f080ae808b012c66c8019009201140418ac28093023466c804b01020122046ccd90032012c0c980011a6206440c78671011a31844fe893f1a1a1194895838b07aa0ec449d81cd019611041f48d210836347219dc38b07aa0ec42a8404b999e06440c6818f0032006c0098d09196219c46308d51129211cc025811d0016001c55c840117fd023619d85d4809300640098cab13fa063c0c88c611a2634c42b0855306f20dac68b849f0902012415e808c810334c42b0855306f206440c5818d06d6063c33889210582128404049218ce234c42b0855306f206440c5818d06d6063c2e985810afe0af424f80818092023409485a701022482046c191031a28d40408950809334c40c8818b031a063c096863501022f62022c0450716336402484731955012e69885610aa60e3c240849f1525012655f818f032231842b08553093e2a4c0c7819118c224f2022c18b031e012c0228049131d020e00c801301060e140468abf127b34c46ce84811b4102360c8818d031e318465582ab0245020e0c8818b031a02344948083140502360c8818b011a020449e4ac39526004c00c85610aa606440c78ac318c20e9465586710ba61282561c5610aa6127c55fc6711a212ae6698816f19d52a4e0c8818b031a250c0408a0895132a2409389b0950b023c0a740af8322063405780a900f201d2521c4831b8d289685c9054939734c401780311ad1271e00e8dc6931713ac5b6496988ca348a49dc1ad179e01d2338c0f90ce11f0e36a8a42888701ec3e143a7938e04a45f6411386d615ec2d285530afe1ac42b083790cae24ec1d3856b032e1a3430986110cee044c008844301f524ee4b480a50b0625d2025c1910316063c49d804b123925d62b085530ade262a4b4c975179e0de40c8837d031e2e340f647c38f8625a401a84008f871f0c4b4498b8b2212824b4c1910316180c4ba837d06f207b45e74967832e1c7a200c5530322062c2b280d3080203424a5ca2519a5252666d801b1a9924fe66d80191a251b4601986d10b7924de1f68c4c8803097c20046f58dea33746b747c38322063c630476195d62c3405e8a788deb074460b45d58baa32aa338c18d031e119c08e464788ca11321e6d05f079917560098cc68ba7100c2b78bfe8aa30fa406544038aa61d8219dc0150032329203ac075067616046de83070bf632f219dc30717fe17fc03a8dbd13fa154c1b9836b060208dc2ce86b11b9a370217bc481090e372211dc5530aca100c0c580bb12d22f740938abe846f15f46e241ab938e270430e89ca82ff005437286c680eb359469886710ac2154c0bf81ab094a01d40058d0b17fd06ae6de81930e3e0c1a0c0c2b51b6105fe01780750ce208346ce8d7f0aa606440c5856506fa0dac20082691b56035c1208dc319ee00140c8818b031e07d44d6894b150a1ce482986cd073a0ec4027812900de32b205dc3eb1b8636ea03acd650ce2367405d8db300ea00d43388beb0ac2154c1bc85650ab60df41b5830709ce16842ff8c8b0af207b41e58657058a12946d88d31031e121c15a89c115e22f4c5f680530b3232ea05dc07517d606440c5837306d6034406985d50ba636942a9855b060e139c2ff8c8a816704ac096898a80eb36f4338836b05ee154c2b2840302fe33dc10681910316063403a83eb1ad2418c11f873f20d202cc49b892b0176051c1e840bb841a0f546118cdb011a28aa059d0630e7e41a411f83eb0316063405b89f901660f441ea808717e102ce2688db280eb083405d823b0c8e41ac37a83cf0aa20c4c19d823f046e02cc3bf87811ad2414c03a80810d9501d60c5818f0f5a1b3464f8191031606040c783b1009e107465980e900ea0e040d5836305aa2a4a323c23b031e062c3d6820d07aa308c0438cd319b600cc831823f0e72414c8258399187216f211dc18b031a287c05a8a04817708340c8818b031a252c49f892f047e02ec6b4823b07aa308c669808d07120ec4123cbd70d9908ee0a2906a82ff19c42a9856508060dac17b8beb06f206440c5818d06e60df40c78d611b0a33cc1f587c302fe24fc4918b771b0a0fac0c68191125e062c11d824719aa191c4a4808d12cb0e241d88c668c8f36342cd818d032224bc65085610aa60de40c5818106d616bc2d689670bbe))) (q (q (ReplayFast.packedGroup 6 0x14cc2a7854b0a9a064429683e50ce206540cb802f05861ba437986f71de6406437a83f905e609ac0b388b7025a22b237bc23f04823bf41fc8f0a8de71ba42b9800f0ab614cc296844f0a9e152c2a6819107ca19c477986f5204208fc17990bd13091ba62b9800f0ab614cc296844f0a9e152c2a6819107ca19c41ff86e90dea408481582f3130a090485e46e98ab615342a582f72031156e2b680090ab60ebc0ae8671001a064c7d890190dee1ba417986f301a600cc2ff86351d4e03ac72946f38ae615c4298853d0de51bde004800d0ae215b411a824101b6295c81546e98ada00242ad83af203200cc0c98fb102ba19c40fc8739209616f482181cd03a2394c7be867103f21ce482981931f6215342a78573001e002400681970dd2408422782190a620c24476812d10e11ba64b085ff0762337c753455b82ba19c4004800d032614ac29b853501b608d42ad802f1f621bd417981f90e72412c04890268ab70024006815d0a6e036c29a852b0ae615c40cb855b0cfe19dc1a788568ab7156c7c5852b0b2219c20aec1950ae2065c2b6815d0a5614d4374826b0bb20a34133834f0deb15cc2b886f38cfe19c42c8902e8dd33bcc2b6857102ba14d42f18671047e22cc1f6902a82bb05742b68009075e40620aec6e902ba065c0ca826b0ae615c42b684750a5614dc29a85d9051a099c1a7867f0de60fac5338875029623aa379c6710b223c3a0aec197032a1ba413585bb0ae6003c77983eb02ba113c48184db204105761f5823500661454338819509a214bc29890b707a6241c43a833d0efe1e1c35a90dd05861bac82586d7100a236c05f85bd02ba418a374c6710dd208fc77946e98ae6003c2b8856d11660fac1f48f0b0bc61a9429a852f1e1e113c45c84d91e0519ae2b9800f0cd519c60cb81931f4e19be2bb900c8cd7131425f844a8c9f0f841c6464d8ae6003c225852b0899191e2b9800f001215b424a83af0a5a113a31cc1931eb215dc7c4463583a2005c36845ff8426006c8b54419883213fc072868922ce1bca083c1070206209a2eac89b113a164c44745d385f2064c7d9459189be0be4477456f8e7e1c5c0a745658326065c192c325046504ee081813a850f06540cb828704d11586192830106d208ca2adc19706110ee61c883b88aaf0be4754454b8a960f741c640e980a203a22a5c5570a960b1210bc193042d154e16d85950c99144e14280e689c30ba409e404581f2119c02244a18a5a063a238c02b21be05bc871446d832a43e2221c3ed1a8e0f4a203c513066a4512201c5fb0b4228ea200c5330712108411d43e3889624d422743bd8bf20e9e2328045808a112a086c38d07160f5408640d58016001c06a4045808a33a21c1c04515fd0946022825086fb01142364379808a11c21b9c0451a510dae02287dc839301140e4430b808a0f8a183c04516390bde0228ab2858b011462942bd808a2e92148c0450c9d09b60228a7a848f01145934063808a018a021c045008508ee02286f88433011427041fb808a1bda0d5c0450dd106460229154831f01141c1418d808a0c2a0c5c5b703030a4c57e411389b2347a087d0ed04da437a05dc0a30521021e63b8c790cba3042040c3eb005a091a03ac59d173101162a983730ab60dac022898a809318d451a404580920112025c3eb079d011604084650102114403a804b0ac2154c25280451a62062c2ad818f09ce021c6df8db70906444426d89e7024a2b4a043c04b1a620bdc01885530ab6139c08782f3008a42e436386cf0e7e414c84884391a6200c4022819103162fec1f287d919fa110c06b914f1b11020602585610aa601d42528081016634c40c8818d017636fc6db8cdb0906136c692896d010e297a05dcd310096011401882f70d8e414c6988031208d02ce2ff84468103012c2b085530ab60de432b84e70d1a086203ac37306d601d40878301060a16940c7819118c2012c1bc82c106fa02045e781ed0b0600fc57684bb12ea0ebc0fd85d10cd616ca040c36b06e6043c182830100960de4160818f032231842b0855306fa07bc040856b0b06044c1d3800b0166191c2504081831e0644630837906fa07bc1b9836b021e0c04182804b05820db41d38975016501d62a9855b077a13ac27385ff00ea439c04040b3858a0c1a040c5530ab613ac27385ff0ce20ef402580b30c7201d42ba83a5071501d62a9855b09ce19c41b5804b06f20b040c7819118c234c41be8197032600340ca8081226201d461383a71296060444540b386d6012c1bc82c1031e0644630837d016615d40c9819522620e9c162888a816715941be85f306d6012c1bc82c10176063c0c88c610b0607b411d8443022609bc03c81ab057a02ca1dec5530ab6167427542c5858a34c21d3c6f5197632c40e98cb2860f34c40c5818f07790b16162812d025643fa162cd310316063c4d0812714ed08ee1bc836b058a154c1be86b104d2100405d81ab060e08ec2df80b2835715841bc865706d6154c3588d3103562b645b28bed15e216fc2ca8dd0835715841bc865706d6154c358818b03562a045528aa10b7e18746ee41ab8ac20de432b8d31031e04a41d381ab133e16546ea40bb9a62062c0c780bb0e5e2b52200c56506fa17ca059cd310316063c0598a88847734c411d8d74860f34c40c5818f15b204b4095899c857b) (ReplayFast.packedGroup 6 0x108c0c7410787ae041c403449d91b606d4459443f8c9a20ca209c5cf04d11036004806d086201ca1fdc82f009a203a19ccfeb03ae3e5a181c0b91b250b26216843107110a06215842f0711047e405800900da224c415888b001a219c0698127016e37f2061cf7508fe3dda044c54b05de0b9417886550ca60224061811f111620ac37a8281031e14ec29980c7112e188c7be4281884e108c027c80b009e223a0e0c19503260702136c1950326029c0e0ce4f1c3e074c710416b83ae3d8a061c0890186195417782e505e205ac0e0854b031e064442488e904da0f2c47b805301fd09b629d8883032a065c1bb836707f20fec13480f5117e20940da80b5009a38020e0c39f011105ae2a588a1073e0642044c6530caa152c2b980090ada0bbc1758367011214540c7811f1126149428f85191142225c44c86ad0cce185c21f90d50939047e06180ff014f06540c9808e813323d4218881a811f265c0e881d71fa502260c9819705e20dbc1bb80990112201c41d8413011e20e40538db91059041e0288836814f0bc404480991076201c209808f10720bbc41582eb1062030c2b980090ada066c0538617070a0eac0e08836814f0bbc178808910560bac418819b041a0264403800f001a0dbc304811f107a029c2a5819302d6209c08380851cd5023e178880705de20ac175883105ca20cc061854b001e00340c982c906de0ddc1b383d504da182408f883d011e0a0441680ab033605ac0838e6a8503003c0048195001a064c0cb85ab0d1a210c181883506720c3c07f820103ae265a136c807050206240c9819705920dbc1bb88470d6e0c6c27f826d105a08cc03f868b0fe61fdc36e8c5901ca0d04058903f105d09b61ea8571041a16da044c099018619540c9819705de0bac17882c906de0ddc251840d1112224c40584130df208cc442831704fe09b444880890e0e182437b47079112152c007811f112a05ac25b810309f2213466487bc84db152c004856d0852063c1e58385075e225413685370a6a12dc44c8867114213c432046f985de103444980991016104c37c83e111211be603f82ef10160bac44482e51116061c006819705920dbc1b383d501561bdc304868d0b562254181889b096e13e444686bb050a1c1a37bc6f7113d103637a8099001a0bac17282c906de0ddc1b3804d1026204440d86f900fe0f8440c80ab081a1c5c30488230def0c6c27f86f68e2f20440c38573032e185c40e868d0b5612dc27c83031042205435d82830e0f0ce487446f9902206540c98197046620340cd89968deb030c379c1931c9e15dc71840ff832603fa251c0990186064c17784a3111e0f5c07f44a38946014c027880a894715b400483ab0382105e2bb8e4e81ff03fc71843f1832e0c021ebc04d00a6205a04cc00f05d60bc46b1809883ff14d433b40ff832a03fa0e0c1931c623ea41da8fac81ff38f407bc1d31c9d02660618099085a0ddc1f080f6813302641c440c7818e237c0938878818f04a4095886e8133030c32a854b0ae6003c0048195001a15c40cb856d05d60bc41b7837706ce10c40c780f701ea0f2c03f80b1071e0ebc1c6852b0a6e14d4304867701b60c0c13485bb228a031c07f8099108220a40a5883481ff2334436814b1185026618d80ff0f1e070434587f30fea1e24369809910b2216c20683d68383150c27f83f111f103fe18d916721b21a2c04c84ff10b1031e44088f1028a218a061c6530caa152c004819505de0bac17282f10592010403680730862063c28a80ff0c12105c0ff838508ca11cc25180c703821bcc4898847113e04ac25886e9027206d438288bd0e4a40fc06180b111020d0c0bc46f3801201b41b7837706361bd43798839107613fc206808f0def1a2c1eb87890fe5023e2a58193032e01fc119816b105a023c41346f58a96064c0cb836f06ee240447d84ff081a1a2c3f9878907ae01fc119816b1152023c42f46f380820654164836f025612c437481390e0e459c34584ff09ea140c44888fd10b206d45f988b101d640fa0e0c83311b2239c46f88db030e13fc20686b7063612c46358764818f152c2b98571032e0dbc1b3852d0a7614e433b8303228a031c0e0885511c2051c43741c183821bca063c0c7207d1bce42888b9028e21aa0e0c5710ae619dc0e0889910ce052c44641c1832a06d46a989171082070448644178a960024039806d0862063c164888911a21adc4188187118214540208195070a0f0c23288c5094613fc465812b096204e40b986e90f5606d420684171156231c2e888ce8dd33d7c7b3847f1ec103fe32a82f105de194c17582e501fe0e32326c82b036a20ba07fc00f023e152c004807300da10c40c7864d0082064c0cb82c906de0ddc3798233162a0f0c37484a30dea242446e88c9114e20f442e812b01fe066c78846f583261bd40ac8855109e214c42f819b020e04ac78846f5832620c4416883f020e066c7918d331e3d1bce2a5800900e601b4218818f059201fc05180a101d640fc007811f0c9a00240398041032a0f0c37484a30de622d446e88c9107a242442e81b501fe1bd2379c1950de6214442a885310be209c0da81070deb04ac78946f389fa0564418882d020e066c38e46e9912a20ac0ac884c8ce3148c294891485af12a426782d711c9059e0b386388ab7065416141678ab6)) (q (ReplayFast.packedGroup 6 0x17440508b8f18fe0d2413a84f118b21e8c22e40e3830e1ad4254829709f604ec5998bab063e1c343f587f50ff214945d885d101422d6c5df80c58692146c32d869a814b32245e1813b13d9025e2d482ef0c020a5c2f988bd0982131c26784cb0ca22214043854d1812185c2b588c9014a06cc2fc84a90aaa16ec04b85d1037a098c132818d061a031409b80e302ae139464a4157830e1adc27d870d0276055c3fa8bb50a3e1cd2071c18d061a038c0be81a509ca2fd20d2c6b5030e13ec386813b0fea14945d1417d97aa04ec5d040e38c460d14167812b01c61d4c15b4137826e05f43f5870d09ca27ba0bec7f901c613944e1413789ca27c2071c62308f903160c6830d09e210dc06280e30d6a04dc4e989c913b6188c1c89034826f05f409b8bad09122eca0bec129025605f455140e397fa2f2c4fa812b026d031621b84f10349025e2cd81b3095215342dd8747118a028404b84f1086e038c06281a588a613d20abcbaf02762752062c43709e203145d68bcb13761ad40c381a50ace048c3618156834b2d7c59b8205034a2ea2062c0e3086e13c406282c1069a0d5c10281bf030e040c16a813708ae04a43cf8ae7151a09d444a41bf93ea26dc4e781a583e61984804415788aa3d241d98f44826f040c16a845702ae04da062c43709e226ac5ac8b3f030e040c16a86b508aa115c20e87a3128e1c3c3908a7f06ae03140be40e3861a06341a680e3034a0c5c1878b3c834b038c59b83111751038e18f831b062a2cba04bc09701c60c7c18d8b3481c72d5418b8bc4812f025c3608b9513de32545aa8bc5069209d40c382d50d6a038c88681a5053d025e27d868b0fd61fe4388809716ba2f1c59a834904ea0934058878a812f04ec4d989f113520d2413a85210d36092c32e81f106122732043c2970be6153460486170ad623242fc85bb012e06f405081bf0dc2145c5a689e118ee2ee463c8b87030e1adc16a8521069209d462c888f0fee021c088856714b51b863708b4f062e2eea370c31f06362cc228bc6e1030e145a370c9e511b2278a28bc51716a231f45de8b8b0d6e13d416a82750fee234462c45178a2e0a5c2f985bb11b22d3c5dd8b8905aa0d2413a86e118260d3416048d98a2e0a5c2f985bb0cb613d43f587f90d36234619b82c0837f31cc5a58bb718ea277c5c28c6f063e061c16a834904ea146c32d888e814315342aa84e4812f0a5c2f9859b0b6e2be446281bf036207bc03780f3012e0284615812301f5233e1c880b71df92336094812b1535232614b85cf168a23160d888c2917b0a5c17788bc8c030a5c2f988c50c0122f645e8656918b0a5c1778ce3117b17d445e4601852e17cc30085ad070d18061778601098e22f432b48c39b36079a09dc10305aa333418d813b0fe2010488681ef03320a7a09dc13b145e33320c4c189030a24c245ec5790b3645dc8a484d491731a84352865706ee17ca45ac5771f5122c61a38528823f132c1c5404f8266013c08f48a7852e079a09dc4b70275225635a834901c5223e35a9122910b0bbc0d881e68b5316a4304838c90c725ac4a08925129e0d24093852890bb07440e98e4890b709041248ec28673216419c8e4090b307440e98e588ac704043b1447d868a11f2293c1b50a4d0cfe35a833f0ac634d21a5c34b0d31214e2a7855d093d2146215818e909f0f54854484d803237ba13fc5f70b3a33020bbc27f02ed211e11883db19712106211843101a51e76678879c907b17ec2ba857f079520e61d68da3075505360c281830299203601c8239101a0eaa200c0a508021f2a40cc3c3071620641c4443988fe10e241bc03b15611ede29584ea81eb1edc6b880f48f1715743c54835a19641a489e4831806641ea3b1c2cf025604da344c689212a115a36cc59f0db10dae191836a8913147c2588187081e0e443b187a5091120b62968421031d209e299823a9047131c648481d876a2ad240cc45107aa2e9a40bc3d51a491e262bc87888d9b0fac366480d8a662032172c2e50c5e338a31bd0cf07de313c366438387fa0e0c2af863680af015c0db48158b3e089c5e78209040e06c458582890a3107b617681ec902310a41e5480d87120e2c210837c8a23144408e4807a32e047202bc0b900ad1f761d78c4903211f3600986ce8f7b0a2c5bd46f586be1bd2332c5210cc905de0af808502ed1eae14b8c1c8f1f32f411947898d3e16842ed474b859a06d415b4743883a1c1a329c40f0ca51c2e0c384fd02021c2a370c6b5061e198489141d98b2a07642a940518bd601442cb87cc8a5314a405e85c30dc1149e86e874b0499079617681e4894f0d0c293817888ef0c14184834f040d0cce2d883330b69107e2538477083d044619081108a4b149439ac40f0f6517860c285030bc21632397c29715f91c7619a8d368e2f2d0c6418b2a8e0f02d413c80e68df3049c16781388def149c39a42f185e2133c87846f58a7a05ea356c42d0175199631186988cab195433289a1025a267a332c12702522bc232aca77131204ac53946538a3e360a289c6bb1a35107e20f851282770b5409d464d868a1a62229c7f10f3e114a29dc6570bea185a27ac4f50d151466191834f03190e0e1fe874318ad0db601f8583038e0db40d781ad06aa0e0a27fc3e9048242da1b9c46506e5128e33281f90d2a08d43a343d78996) (ReplayFast.packedGroup 6 0xa6406b827306d21454316862f0afe1c7c30d867906461964074831706020ab437380fd04ea326c09982f103d601041d88085018a062414f817709fa11743cd87a30ff21c8c15b815f16722d6453f8b4701ce2cb214fc4fb08ba4254341417794aa29c45088a27146e039e1a28528818b063c28a86590a82151c25581770d061fac3f987f50ff21b7436980e7018a298c3268a3481cf250c1a58970818b057c38b80e6810b2dd40628a5112c602145a0418983120dfc27e84fb142204b451b418988ba1e6c3d187a10ff21c8c3fa868303120a7c15b815f14e2193451b42b792ee19344a9429f967204b453f418996a625bc0af8a6080b717dc346811f0c21001665c80cf04fe3024346859d0bee19e41918005086a16cc02d8575001a0622067ccb90b3a1a342d9842b0bee184460480cf0a0e0a7a067ccb90b3a1a342d9842b05d617dc621832306a606342f780cf15be194415b40059972167434685b3085617dc3088c0905d6152c002827f18860d4c191818d0bde033c0c7865115bd033e2a688b8800b17dc2ce80cf0aea152c006800508ea306c225805b19721a342d98c0905aa19e4191818882bb06540ae8fe6831310ac1808189062e0d3c3a342d58bee167465c868d0b6610ac308829f8a5e047c0c7415b8aee40c2067c59d0d1a17dc30880cf0cfa19e431382d4819f17dc34686110b3a16cc2b6800508ea32e421583d518120bcc191815b055645fc14f84cf1a0e189c38f8c1d0afe09fc1b4828d05321344283882d031e14c418080d70dce07ac1d880cf20260aa47de8f011d5a006c54b42a980621542067cf81019e3b2214fc15b0d1a16742d9856d197210ac13a8369183a34540f5427598120c8c2fb868d0c2216742d98cb905d606342f7828d04ea0aa413f4275885616742838301062e1b9c0058806842f040446641898a0e14b4273415b981217dc346861106460bac1568b5701d332e460485f70d1a18442ce85b30ada10ac17586570f5606b2002ccb90b3a1a342d9842b0bee184460482eb000a085c28380e9031e14bc33c832302b615b432b87ab035a0ab2074ccb90b3a1a342d9842b0bee184460486590952133c26080e906e20cb419185f30cf217242ba8909053e20fc080885e81d330242fb868d0c2216742d98005042e0bac074815ba3420ab2074c5f70d1a184432884c10996133c2548cb90a0e16742d9842b18120bac32c82d50cf2451c074818d0b960dac28c85f306a216ec0ad8c7318ea2d2c5c28c3113be296462a8be515960c8413a850305c9056e1bf815b031229845318a4b1306286c5118a53146a282418f827505cb103c16786408313061408089d113da27ac4eb86b50d0614943fa40e984e60a5c146829903120dfc0748c3716a627ac58b896f14c20b640298085063a04043af40e98d6e1a0c3f887f30fee1e7c36e845701d2260c50d8a151446061c18f82d918b20d2453140e9820227444d389271342021420e80e8831331cc0c48c7516962c445c289df14b21adc18f82d9069245e42c6421785d616742fb827f18860d4c191818d0bde085c2ba82a98c4e195c2a68ade800b32e42ce868d0b6610ac2fb8611000a12a4154827f11720ade2a5818e855300142a0853f0952302415480fd1972167434685b3085617dc30882eb0cb2141c0c7852f0a6214ac15b8c73159631d434187eb0ff2195c30d834a856f10ac2548507031e14ac2a385410cb212cc25b81770d061fc43cf845a82ef0bac61b8b53122627ac671883d1a5e019c0208a6102ee25ba002cc0905560aa407e8cb90b3a1a342d9842b0bee18441758659056e14542a681eb07c20ec4671861b0d42197c33c827f114e14c4295852d19360a7c89f883d0e3e3074172831704e60a3414c800500da31941d9845308b21e6c3d087f90fea1a0c56b834b1911114e5f28b8518e6315463a8b1116960d142e1831f086f0b3444743b38a8a150c1bf8c730bc2296215bccb90b3a1a342d9842b0bee184415b8507031e13048bf84e686ff13f427d8a6082b7115c3cd87a10ff21fd43418ad702b6322218bc5f306d21b7c18042d58b3a1a342d984f70b921fb215bcc09055203f42ce868d0b6617dc30882eb0cb209fc6218353031a17bc35886290c4e15d414fc909122622a418f84fb0d110a7629584a50aaa13aa12ec4db187d093612484708497137460a915883e719d417c856e838f0ba412e406398d2018c37341bf85fe0632090c2ab024106f601a807701d628f20d2c59f179e1cbc5b94181847e418c01590d282fb00fc2c181c682af009c00990b8826f121c15a837e818b031474f857f020717d400685750b3e01f2062ce6107d6031475281031d5204dc5cc8ea31d26092409d83d5019e0f3c48c877f0b2e412c3d7413b8d1a0e2465c81810b6104de2ce8ea882070fac04b8ea101c7029408640c5801a106a052c451164502862fe84d4812f002c1de4087852e17cc45e84cb099e131c26084a90a9a18042cd85bb05de16a43288617181222142b585f91192021c04b80a501c626e44e889eb199a13ec3f587f50ff2040c2e880a1136203144f341038d6a178c4eb82650a4a060c8c8899481c70a5c05284a90a9a15542dd80e316a62f0461b8317020604dc62d813b09e213a463f413b85aa061c35a85250ea20a7209bc2d502060c5c0c386b50952))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1842033c0c50d1e15b42b98643032e43ec2b6912d00ce152c2b985710cfe14b41eb80cf105a0e22067c54b0a5a0f5c5a440678ada03142b986430ae2065c033867f065243ea033c56d001244b4062860b0ae6190c30d800f032a00342b881970cb219b4072833706ca0da41aa85e301b6019c4388879110621d4436886b0a42170c067886704ee0cfc6be8d01047e35ca067c089032a064c0f34067811206540c981e70ce2060c2b8856d0bc6182c067891511e6241c46988a1117e0c3c1698277017a042c69a8c5906c61c943bd838102f2051409488651092101c64d82f1022e01fc020890b01c22094033871d11ee0ee447f410b8326068467640cf83061ad41a587f9021604444558887019e0a0c13e88bb0b56228a088c0bd0b863bc2085c8eb118e224c45982771a6903962b6912d011215cc6bd8642819f22bc69a8886818b15b489680890ae6190c2b88679069a35ea024c3f7031d001600280490b5a0e3205dc35d069e19e204ec53515b5018633e852f0cf1016e210882d032209fa029c34d057d010e1a7804280a3041c0e040498d1a012468a838a80931a342ce85b11812001419585f70c220bac3288217031a1a8c13f804903f60e2a024cc090bee1a3430882eb000a167432f85b10ca2085c5fb832b031a1a8c33c8c8104fe141c41683510a320dac17f83370c36196428a84e30a5606242b6804900b602ec0288053013a147417882ab02160104119836101460184062869910021b743e380cf156e17ac57140cf825a2da45ea874312a503165fe812d15cd02762558177030a13f404e80c515ce2e7c64c80bd0d76104437b40c58d6a1a643ff88030f4e1ca43d9848d07ce10440bc8ae2813b2f846368b810d321d4c3a54053895609d43f587f90e4a02743d28699018a014c0c1812d02f204cc246874b07ce2e0a029c6b714262b940298ac8818b1adc5f18a3900a62fe2028c32b0a3a0bc407e82ab021608cc1b0807f01460184062896f171e30dc6428bef050a0142062c275042a1fcc5298a231266282452586dd017a09dc20e80e481770cac175818d066e031405d8acb18e631c45f28a5903061adc0888283059a0c848bc40c5818a0b34067869914ba2e2c63e8c7b06421d2c3aa81850a25033e3fe87ff22ce1d543a58a210b1a2e22062cbe915362d8c4588bda81770cac175818d066e147407e82ab046601fc05180bb146608545f340bb825a0b344a08a0715a22b3c14287a880b702ec5888aef14ea04b402d40bb81761a643fe880322ce1ca413a8b1715e629e43b08b0d025a129a05dcb1916522c3c5928a1909561adc029c4110bc1012660485f70d1a1844002832b05d616742d88651042e0634351827f09c619e429581890ada14542a7865f17ee3204283882d06a214641b583370c361964024805300b602ec34c8b19134a2ca45878b250962061c0af40bb8ffa1ffc8b3817304ea2c5c0bb89a302562bca02dcb1314ea2ba44588b0480a7186c32c805b030e02ec0208053009a20f4356895b12b2257c4ae829f018902ee16c80bb019e04e438287f90d322a940b88a8e819f12c425b8aca81770b6405d80cf06961ffc0b98139096212dc62a40cf85b231745c18be3096205c205dc2d90176033c05e81790e4e05cc3aa81390e9612c425b8be4819f28a45cf8b8b17361adc25b84110e1502ee1a588b10ffe05cc09c84b1096e2e1202dc05b12f225ec4c088b1130d016e0ac805b135e2794458899280b7061427e805b019e02ec25589ed116226c20acc18513b627744d689bd13b20c842df8277086d033e20889f3116226d205dc1330d7a27d202dc2e51329012660485f70d1a1844002832b05d616742d88651042e0634351827f09c619e429581890afe14542a785190f123204283882d06a20dac17f83370cbe186c32c8049030a016c05d80a301e6010488980b10caa033c0ac82b704420b964cd899913220a7e208829e856f27b44f489c11362275c13d85c10a4d088609684ab137a27244e2815f882204ca0acc9bf13be04b44c940cf85b205644668acb024e2f9202dc00518120cac2fb868d0c220bac0c6859d0cf232041a8836b009209fc283882d0a320bfc02d8db91b1e19541c583cb0082033a02dcc090bee1a3430882eb0b3a19e428c8005065606341a88c8104fe13441b582ff07aa016c1558db880b7035c179820d02be016c5358eb2842f001411083690bee1a3430886510b3a16c41ee83d9031e1a846618678819f021406782d902b1016e06b821700b60214067831d02020adc18b421781ae012410b82e51b2605547338e6309fe397a10bc21713ae44d44c84217842e040462a431d810a033c0808a05125e02d450f431793f202dc49542e5810a040406742d58aee399215bc085019e02f405c810112510a7e2558132853305b423a80c7025a20ca13ac4fb0d0504ce35b84fb0265062617585f7031a0dac1a9827f0c86195c2aa8cca82bf0cac11882ac82671d948b38682825712ac2b14051859a06d402840e98be6157432b40e789060ad446f40cf818a033c55e80b516f1033e05b80b9150d03164b18863129902163d68923123a02f448f405b9d9a3b0476384ff1d85012602485a7025a04ac4bc40059972033c13f850700b620b42ce868d0b6610ac0c78531000a15b42fb861118120bac32b8c1d051a) (ReplayFast.packedGroup 6 0x21d20a5c4811fc1052606186388257152c0c7819111b621bc004800d032e1aa4352811f115a036c05e885b1d99047e0048195001a065c134826b0516034a039c12700a6152c2b9856d00e604ac350818f1046047a095c08906b501ce0368127018e15cc0ca8193032e15b431f812b00e607a44458867113a0d0c257862105a238a47b98f671eb205243e9864a8293148c39287a502f2123411f863480e715b42b981270c7e01b406380731f1215dc0a44073824e01b4063805300e604cc061854b001215b41e287dc8267003c893866b043101ce093806d018e003c00480530ae606540c9856d075a01cc037829503ce0b9c7ba847f1eee04cc893414980da031c0c98f50825715b42b981270c7e01b4063800903260734136807302563d4406381d31ef104ae007800900da014c2a581950ada04ac3ee818f0dd214bc893412b832a0f1433586e8818f0a640638828824f01b4029854b032a065c1ac812706ee022417082df05c60b0c350869f031e09a400485f3025604e41e48072827306540c98139067205240e081d102d505260ca8197028e05240ac812910fe052c43e4159832a2114421814b8b2a3f4a0a4c24110b9051e4358129105d04e60ca8193032e04e40a4812910fe21ac0a3887c829306540c98197108a210c41781478b2a3e8c7e082411f2904e60ca819303823d3c0ea8f548257219c41581290ae63de42ea84c50c29049e02983591af503f60ca819301fa07540eb8ed2822b08fc1228fea81fb06540c98ed703a23b82070c0e1032a03f476e40e1832a08fc1228fd4819f00240068146814f06540cb80e104d101b643c80530a9615cc2b68659022a23b403680a70d421a8c34f8d7b11be18fc0678127107e133c178818f001206540068197025633fc7ea813904d222dc1228edd028f03bc0684139832a3f540cb8cff0012003407880e101a222dc1228edc825721e4093883f067a060c004800d032e0ac4095813901e2038406888b719ce3b9209cc1971ff236040ca90fd04d20c3445b82fb047a1d62095c009032a00340cb812b04d222dc0da823f0482225c3848ef08257002400680f101c222dc068823f01fb090477840e181e200240ca800d032e09ac144884100e1033e0368053014e1a8c6bd88df0d3e21e408a88ed067a06540c981971ed63d447ae8f7b048222dc134828705120a2c14688a9112e207c4878211059a074c10040a78cb2045409c891100a604ac33380a711da244c18a86b7019e13440ca82c311be01b443c833d0306064c0cb8f7d1ed63d447ae8f75056603f407087250eba09cc0e781e7112d03f60ca8197016208fc45b835d15ea099c1458901016e207a070c1951eba00cc7be82c311be21e42a58573001e3b142538901214a03840c88d9f1eed029e47681950586237c43c8573024e20fc267851d01fa185c6c580a682731914036811511da21e4029812b0cce04e432291648273027c053c14510bd027e2b98193065a4304156406d90f20454476833d00a600240c9819706ce0ddc1b780891222051c41f813911960b7c17380c7112e052405383130622217c4548233013e01b41364149832a065c13b8283116e104c48740a78d72029c0a441398536022408a80530ae604e20a3c089022a014c2b982e9027304ac099c6670c2504ae47688790296243208ac87900a60d4c339890d032e051c180832710bd042e2bb8f62818b11fc2418f6c80cf0f1c6af4053818a042c029847f090e003c6858f7680a7042c062805300ce15cc0ca857105860454099812b019e3302099c61d0c4223a2095c91b0c46239208ac19505863dd4088829911d2187468388e4822306547ba82b51f9d033e004856d075a132c06740fd81fa182430681171226232c42f82cb06361d3c2c6410b922a0314033810b032a0b0c46f861f16ae2442085c067018a24540ca82c311be187c48880890cad03966b680d281c3002400688410229031602980670a9606547eb80e11efa031c062812d107e4404085901902de3bcc0728167031e044408ad0ab12010446004800d0ae215b41f283e901a640ac21985d881cb06547eb854b0012003442080e4818b019c02980e1001e3df408886710cb223a41a587ff2252237c14c857302de3bcc08a8855028e238433680c511ce4064281848108f21af4810840b0986086208ac54b001200340cb83271a5e05a418088c106ce0d3c16b87fb21e1044646f82990ae6003c2b886790cfe2354062901909024084225814510aa045c20340e180ce156a062c0090ada0eb426680ce80a7019c441805310ee038417988790cb20654161886f068a199440186230d6a14840078daf1efa031c41484c9021640642408479018a449c10c84d10cda102c55787d11101042e0ca8fd70a9600242b68c4901cb059c0c740e190f219644418067032a0b0c43783450cca2014311805310ee1ad42b9800f001200342b88193032e19e44388f7d018e20a40e3886d061e0b2c6d78fd71ff63ec462c8273041e073c43488670b560794032887d050a2022067c54b001215b462484a1075d014e3468052818b21e443786232041014e441887900ce15cc2b886590cf20314044805310de0d1433287fd0ffe459c0b9805310de220425584510ae6064c30b83230b1a0ab442580fd022a1d8c4144053832a014a062c4510ae6)) (q (ReplayFast.packedGroup 6 0x33fa038c04d0ae615c40cb85310a7a01c433b835110ad01c62b985710a6214f433f404f8502013c038804c80cb0ce40328f9703aa3f02038c57100da0a8c2b98571032e16bc33c8351198501b62b88c5e80cb06540c98e3510b23902029c009032a064c176806f03d1013e2a7804d06be05ea026c0730aba030c0448657018602242b6800900e631240368053032a065c351869f0c56031c070804d009e0194144826880cb039c138404f832a065c08f80e7009e21d445989050d7609ec032881b016a3b0c76082411d99019646d88b30682060c0c980dd052a02640f7818d095a0104032830d10761be41678c18809f047c07381930ada013c02882951185014605b886b01722022027cec707d23b32026c0730ada002462480c300a61a8c34f862b018e03840ca8193009a029c067808500e2108c02880e5009e03b407780b71d7e074c76540b7817a02dc40740ef87d63b02076c195103622cc24e80b51d81021606180730ada002462480530d3e18ac06386a301c201340448571085a03c40c6868f0b61013e0ca81931ebe3d4c0e98f82809b0bc41648009032a00340cb804f1082108c135805101da0214077804d07f6206c2e0882081df065471080ef1c4902160ca843f010a3b02076c19503263d947ab81d11c4d01460ca819704d6219c405889b1126221c2e080b71d99013e02890ab009d03860ca8425086610bc08f80e105e203b402781071c42389471380ef87d21272027c04f105503b604480fe81c302240ca8193114e0382063c053018618ac34f86a3011215b40048073189201b40ca8193018e0bc402080a7019e03b40358065114e03bc4358873101221f413888750b820e4405c8efa81df04b445688e311ae204c05a87430de21e34077827111b503be2e0865281db033c020840b001203b407080e5025a22b447180ef00e2235c21384ad0b2e236c1dd877505b903be0ca81930862108c40988db016a170420f8d9303a63b62072c19510de21ac0da80e50862108c404830310e9039643e819719fe06544398597022a3b82070c009086610bc03840c38ada00240398c4900da014c2b98195032e038407280c30d461a7c31f826b1af60b841718147081a03bc094886702721094219842f10ea041c4048873072202e470240ef881a20ac14081388187039407080c30ada00240398c490aba01b402981950586031c07782ed21e201ac0328111025a235c4098117084a233c46d411791ae23940ca8193032e238c0f3859305123fb4784900d047e22b2088c87f10e603fc43e8593204d03fe0ca8193114d03be0ca82c301da03bc02080ff10de21fc16884af022221ac0da827703b23fb443e8599085e21ca088c195032e09ac2e7887d0b2a409a07fc041032a065c09688e5095e03fc08888ad06ba09ac1338af50b76173c14588db11c6204c2ca80b7083d044616d80410a9e00240cb823504ee044418681170d620da439588e30b2a0764784823f2019045e00485710ada1a9c0c685f101e217742118070822309dc1a382db0d72060c20586c518b21b743ef87070aa6204c21988e281ff060c2a781950326065c1b3837706de0ba481f86b1118203fc45640ef832a0b0c076855d0a9e064c0cb90f106ce0ddc1b782e9207e1ac40778183025a22b447288c101ff0d1c07f88a503363e6476d823f1f4d03fe20585730ae2065c2b6878f07b617b42d888e30cd211ec18788d481df06540c9886f10d603fc0da8f9903ae3fb2072c00900e6153c029800d1082039c1ae80e481db222c096886681c3030c039854f00a600240ca800d0326038442080e706ba03b42f483f70b9e034c0778f8904da07a42ea40e18186014c0ca8193032e03841ae826b04ce17a42eb828905163d647b38ecf1f12074c4338893016e202a070c0c31efa01cc0298573032e15b4351869f0c7e35ec17082e3081a09b444380e119fe216c7b840e581da0fdc07240ed8ae606540cb856d0d6209a41bd863e81cf002400680d1084e036a061c61b0ada00240398c4900da014c2b9800f032a0b0c0619127089619cc07380c7090e03b4088886f11aa051442a40ed822e14241b7916281cf064c7a880c58aee3de2061c61b032a0b0c2b6800900e631240368053001a15c40c981970266030c43780e7024e11fc062812b11b6052406980db085a10cc0768332829306540cb8ec7047e02dc456881306ba0a2c133412b832a0b0c004800d15ea109c45680d1047e3b1a093c19502660b0c004800d032e3dbc7c0812711ae0e4446d8af5084e22b4068823f1d91049e4378009001a21042188423024e3b22073c86f0ada00240398c4900da0034073848707b20e24420843108463bdc093c813016e236a039c073025644cc09341338dd205247f084811fcd049e004856d02560eb4007806d00a6152c2b98195001a063c0c886a10a5e1aa4352844f023e036c09386e90266052624184871fb504ce0ca814b02b9049e2a58053031e1a840b3800f0ae6014c2a5818f0a5e113c0c880090ada04ac1d6812700da030c09988da81870ad40614133801a152c02981910012063c35486a5023e036c2b6812b075a2dd2095c0730012049c03680530a960654006856d099a04cc3ee818f03221a8435486a5023e036c0a4886f11b622b405e8d930256059c07384871ded05260a4812d16ea) (ReplayFast.packedGroup 6 0x136462240e98b3e03a2150cc45041e371a14fc78507a505be2fe85550a9a13ac0b7429987c208ac63480ad0a1a0e3214ac6b315690a3603c827c85171e548ac4287989628fa004c00916e1028600480a0850b002488f40ed801203b2141c0091a910a06004906684fb0024562427b8012335a13cc0090bcd09de004841a84eb002426a427380124162138c00920ad0046004801084df00244b9419588ca342c4b482150f6d041e01c8106818f0654063426d80124412135c5f90ed109a63dd8730847716741158c0518d1050615584f303d605040914177855613cc2398618816f160431f80b710a605dc11d421b80124692107c3e5065d01ae15584f303d601ac09140ff8afe0f0c01c83ad01fe126c11d412388e6048c1c641aba0e642020cbd11120e62f420aec8110715010e0ef803703fa010c0e140c786e6087c895815d018e0eba0cac499092a123c2328215041e063a0c9c03108ca0cec89540e79a56371a037c4ed00dd014610d83ed07d640e2026c213003642ea024c5390d55003e01990af21150026004804d0a9615cc007804907c614cc0d584eb089a12f40284049809a065c184831904d2137c477826f0aee09a40cb82f91fed002600486f304d20134024831909be06540c981e9011e2262024c573001e0e9a004c00901ce0124134804d032e0c242c88197022f15dc7fb4049809a152c0078319009213aa073c269009a065c184854b032a064c2b68f9d1f1e174c13784df11d60c64275852b0c8e23b47d48395189613fc85c87e91f5e1cfc2514009809a003c1358009063201262958d0a801b0f843b5400984d615cc2b6826d008a039c137801b0a9a09a402681970612152c004800d02b223bc48182f90442045c7fa83e907d63fe477280eb009214dc7b58481121909be134804d032e0c240c9826e84db09a402681970612064c136801d04df16447ce426d84d201340cb83090b223cca135c54b009a13ac134804d032e0c24004800d032615b426f859111de240c7ce801d00363ccc08b80e704420fac4be8ee484d301340c982679f66095e2bb9028839f14e40e741ff8afa06540ff424f8066120c003800b20a61c04825839d07ca043a11ec3f90fc108ce19a8d3a8317062c39b421987120e3412184c5079502ce10c80b284433fcc17c901a83e705540f9421f88ca17e4223421788ce435a10ac5f90eb6143c895421188c63502107c3bf071508268268d5884030be425a90f5179107fe2fc897283f7119400241e78b3616d415e835506b2177a0f2c5fd008907662408a6683af0f0c0f5416182c211da0eac0190036004c70741cf8c662d120e0c4dd05f230b460687930d2a414460f85e2836b3c6400d8e6c834b144440341a1847e01c20cdc1db03ba06320c8c76d0f262e4a0c4c3eb0e91061e3768166830b013438f4179864643ea051c0a322a505de25f849e82d30da40b44173847e41dc363417180322f420b7c4610922111a0aec3c1091e0eb209ec15d027905ae88e80be82d30a5451e416780521f5a0a5c017003637c20a4c14b005e05220a5c14b1d8200946fe414b805600a40a5415f8782124a0aec2ed1805056626d84df2045052e0108e20829300a40118e00828f0f7c1c3414580321b3a0a1c3e5010904e65c886748267095c0c641239902048a096c14309c20a84881412b88ee0822094c04d0af6447a093c6130c2e131c8cc411f84922a9a08bc5571d3504562cd818f07b217b42d84111807e160c083c239078603fc41383aa81ff0e7c86a40fd8a0a0012078c03d070503be00c883081db00f454a40e980f6334204fc09f0361039e1e1880c81cb00ec50740938016024a070ca0b0e8903660178b2081a7009c83040cf8af60fca063c5071059030e2bf8944817b168c10f40b98b46299205bc63f0a6a18f2054c3e10462027c2ac40a7849e1b6204fc1ad071a0e2430785b90b6e166c3974099834a0e22044c007001621048c54085800e002c13280da80e7009c24087930f021e44829839b07621e72038c025152101b6135828b0df609ba032c4f90a920eda029c52d1a95013e29985350bc50136026804f0a5614d413f404f80e201342a58073009e028c02984bf0862063c04c85ab00d9014e039804f01460e22027c04d1636013a028d0ab031d012606983ff0091013e346807300fe013c2a58009032a00340cb86590132063c042842b125a109421780a901a60cc42f6826b00ca0d9c029872b00a20fc4433880b110e227c448888d04f202d418a841880cb0214039800d0a9602640c7842b015202240ca8197009e002421280d3032624b42f6826b00fe196404f81e70e560144433880b110e227c448888904f202d418d841880a306540cb800d0012034c135806500a203f470140898a9602640c78073001a10ac49685ed0ae201342b9808901d218a400280d90ced021604c80730ae20c2c2d8407380e616bc0428099809a15cc2b8852b03fd021604280730a960f640c74085809a12f4002407380da16ac14985650ae215cc33e804d01b20012028c05100e622ca032c19503260192027c005009e013429b854b097a357c0c74071809a152c2b8868d000a32e42d984bd10a1013e02685370a9612fc0c78429085e01b2026c04d0dea15cc038857114de19fc027854b031e003c273845f089101ce0cb8249048a))) (q (q (ReplayFast.packedGroup 6 0x16cc14b8772819b017418881bb029200ac1688f7d1efe3dec1f68249172e1efc3e086ef216202fc3d780dd039a0bd473e80df019a388a0ddc05d05a20524188802b21721ccc39f81bb056a40ac3d78b6b039a2f3c7fd41bb805606e40dd81cd179e339a170ca2b22ea0b82168c1fb00ba0b44194c30f1da90b462fc814906220b442bb8fb11f663ebc34b83ed04920b3402285c71c623c743df8d3d1ea10b4681290272052137c16843278aee409a191c3d9070d0c862bb8f8e863f0f94251414985da3b740fd81490daa1e1c063857b22560f5405e8d5507a10c562bb8fd2862715dc7704149859a0522032c41500c901560118054842b119410a4169851205a2091c12309e501ae0358ce482bf15fc0af42a38b3a0a8a02bc02b00ad0bbe177853a80cb12cc032413b8b3a04ea188c57b018d0bb62c180c685d706147d842db950a07da136c3e10e360e341d884510621093e1fa90d48413005471841d9830a3ec40dbc47f058d069e015831c8347009418e400f801e15dc0fd901c80ab04d402a413787aa2d82087c2711ce102ae10d868d0bda1cda007c10f018a02ac007802f049e15dc24084db20ca04da087c57703460314055800f000e002c08790151576409a0d1c577018a02ac007800700163fdc0878137005e09040cf81a7034608240fa40ab8156006c0db40ab801e076403d8035018a00bc05541b78aee003c06281d9005e0b6c75181d11a321ccc0db82350dcd02ae85c86cb0aee1ccc3c08e4f03a202ac2fd826d04ea405407a902483b3003c0ec801b002e15dc16dcea304e6393a0ecc1170aee0314007843503b2405452283b105b61c6c75141d9805e1b2c3c090b90e7e00f41388ea3042617fc4bf81f7046a409417985a10af6315c1fe81d9009e34fa16dc01b0066136c10385ff204e090417642d9a19641a416bc3e9109e4602127c24f1ab5043e24187e3080a1e441f287012096043a16ac4d104fd027633b809d0cf903f62fb80fd0ac20a8a14ac29512c109f600d801d1ce108ee2bb900a8473394c0c28e5083b316842bc869f0fde100a0e9c59d19720a8c1ea85e5123106762f285c4817716742fb868d0175061e1ea8183a0e244e2007c1fb001d059e1f086e7045608ec13785cd2229003e007815b859e03ea0a3c57b020d04de175902481eb0fa462640d987d23112060c6d50f0e313205ec3ed079d003e0fd800e81573de406c9026812715dc79e40918aee4092036c2171ce101762bf80c6809715dc7a3400f801e0b5c00782d5002e380c00782d5003a012c18f84db03d611cc1d8838d1d8a0f544b0905f07a1012e007881905b5003e02e82d5002e393416a801b00ba012c036901307d6024480e896703a640840078f7681230fac80e901f03a609242de81871eed01b601c801100f23a82025c2d500ba01b400080910126012c0c290068127017403682d5015608fc41a809281570fac80181d3001e3dba048c2d500ba01b400080910156012e11f832109ae134c02580938e661cfc0498db480970fac86586ef20d21f6436681670182012c20a84ad030634e424540ab80ba3fd2049c19d03e902461f58091047e11c47bb4091a00a04dc7b7406d80ba0b5400b80911c9a007403680ab202600e41e1827d0af6033c1d5807d04720fe4049818f06fa051a055c1851e9501b630d806d02b600e41e1827d0af620e403e80930471024616a805d002e393405e800104920fb405581670d3a1bac39887390f5e02440ce90cf200502f618a903281570c547c0406d803a0c547a2405d85aa005c00d800103660b641f584db062642940ec83230b4a01b40c2805d1bf201e405e822b07c203d4055405d80363a0c03c850104560f8438d805d015501b600d85a51d0201e411583e100d90c8e16a82d909b60c840ec800107d642941898f71030a3dca190c3eb047e0c820c0c1a703460602190c48507a606743bf904b1b690b6616c812905c50b6616a8327002e0c4c16c832300f209f4190432380360c8a193c2d5002e0c4c80b8315064315dc72c431580720f0c008871b00f90c4e49b877f2096068c3d7406d80da0dd216ac2dd05aa00cc18a42d585ba0b5418982db07c21b6c1c68451184a1d5a18ec75708a235141c6431385aa00ac1f0831307190b5616e8321063a0b52191c5771d5d0c8618e85f7000a03f4228847305e6136c21d87930e26425c18fc5771d7109b62fd857f04d90c76015831486370bcc18bc5f701f90c56002831388a21d5a188c47f19450c3e2bb8eee861b15dc7ff430b9cf6004c70f430383aa37ac00a8e6a8603004c74642e998960ba217fce8700323c6a007c2b5090e003a17dc5771e910bc62bb8ea285db061481242eb830a409a174c7990ee206ae0d58438840f11fc6e3406d80da081a173d0b90e663562172c2132111067e85c87330e7e35640cf908882e700ac515819f02e50b8e2bb901485c300ac0b942dd8aee407201ac03500210b6e2bb8ef885b315dc81c42d78aee3bfa169c07b04be2c7a168c24908850b3e2398004859b119486b412b8b5e04aa105c685160601ec170820b0581080e01f868504b201ec08389f706d20dc414783050405032e23981eb071a0ec41ea80ca85970fa450084510d910b2601d82708587044c67a89fe857f008c15042b7890630b2159c02314850ac61f48c06855b) (ReplayFast.packedGroup 6 0x51c2c1803b07060be455580e71842273455687190dae04940a784b5116204045914383803a395415f8f7e8353012c04480e507063ccc79f8f411e860be40d44383822e136c1648577205207cc7514089809603942c1803b06ee3e947e28f2109b20be45558719212e0a04745404b8112012c1a4c30d1f3d012e0448fa90692361c02581f30aee0b24755434981123ea418fc5772075043e18f83d28113043c7fa810f0112160418c8fab20463cec26f82f9061200ec0f98ea11eee09cc09e84451c99043e08782fb822e3e72168d0690f2e42e45268b6e821f00ec16882fb06923c5464b801b021d0d2626e801d03e6325c1648e7c85f73d0c1c18f7e85a300ec7d982d1002201dc744801905863c42168cc971ea1022604482d101123eac81182fb0592092e26f81f31d4108ee1f4829e8113092c1a4823b04ca2be4337857d011108ee3378a9f07d208ea044c2af01110d267ce824b8692092a1c3c01b192d0e0e00e8c9686930d24132857d15f20abc1c184db070e022623f8a9f0fc60f943c887cf011218921c1c57d09b604741c1902f1e8207cc1648ea68707136c23f8207153e009c1f28e550383166c0e043498692136c1c18387a05e3d040f982731d4d0e0e54f838187d202421a4c11d06fa394c815802706910df626d8a9f040e0fa41be424b85923ec478e8fb31d1211fc08982f9160e092a1bfc487180e4214381437d804e39420f9c21303e5068e0d18fb886f711fc7a041318062120409843778b76068a1bac3ed005603021b8c4dd05f230ba1b1c4d905cf008c073425d80460c720d1c25d03f6068a12ec25d028e0d8a12ec2e7023a3b54718825d1f550b9e1b182e71c6204740d185a50e763e3c0128f1d1f5601ec01e8fad02b609c474490b90e6601c411a877d06df0bcc26d90c286ab00940178e1e85cf0d54718811d1f3a3e3c012808f05cd0d561b180c90347064c0d182a180ba3ea20d1c363028e068c08e835483470d8c7d98fab1c6204741508f9d023a38c41b381a31f1d0d860aa8a168543137417c83611f1e0a840118f5086cf160c101436383263ea21b0c241004a28921afcf1b002a38ba1aacfab1f6638c45bf8ed4866b0cd471c434f80621b520c3c465030e44aa0d2c34b00dd04160d28e1e80d3180c0348776811b1e0c082808c869b167c32f433d89b6313419e878286970f8438d822b0dce1ef41ba434987d20302156c3e905590a7e34b84df053d064e0c98fae868f064c7de8f57006212048438d24868b005418e42db89b6009c00987cd02ae1dbc38a873f05b50b0e24084d905850d06009831c83270d040c98f5086830d047d543438ee21e1c89e434187d203d43bf9053130a3d4214fc2f9053d0c061808e36867f11fc165433da122292408642d78daa1dc43c382d686770fa456e433989020b2a07ec59d01fa001219bc7c319ea463207ec13b01fa0e145458772866b0054792433387de1712198d05103210cbe26e80ee865b1374103432b804e0ed45e84323a2b20c4626c845121e60e32181c473227629aa107c02101cf039c62241a989b21a5c0d4820f053d0bb61f08c5085a3400c2bb8fa0813b1364150405b8a1611ac02d868d058a0ea4295809c828f20640a383c300ba0b441c582ed1fea13bc307809885db0f0c168805d08023f4480f871b03ae3a8479d801915c200bc7bb42d180ba0b3680e85771f550ad67c985771fc90a36183809a849f3a9c0318ffa80db15640d8822700f9017602e806c83ab137c17c9096818f0be436a87e9042d012661e8049075d022634a874680db01b416680c703f607543bb83a1074a44ac10f83dd07c213ac2988088842f1a5c5234215807a093a104c0971029075606384651a1608542478495074a0c8c0c740f381e6005400c8df683770a3410b41a5802a3c42096c12d002a00646f8412d9c2a004c738411d8166385400b8f1c81670074104406d816601b2079ce770026386a066ce6d00263842037c30303aa005c00e8de680db0174166806f00da033405480f301f20e8c08e8467036204b40d240f381e6379400a8e5c81e700640098dfa80df0b3403680cd037601bc6ff801d1bf501be00b80151d6101b603680a900da03cc01c806e81e703cc054806c81e703cc066828d0376085a146c015003237a210bce0d002639a2079c06d01520a3401c806d00df0f0c86b82170db6117c037842d01e6028c6b3428d819a0a3472a801503763d0a146c06d01520b44066828d056a394c0098ea6856b0ad41768df10032011470a42ed802600546008e710e660e8c83483d515f50b4603680a9019a0bb4134428d9c9e004c75142699c7a004c749411d81f2119c1d18c81210604b408e40458bf20112126c24d1bf2006470e424d8026005473c406d819a01b47a88017003a388c10b8f1480db033418882d100da3ebc7d98fb107da092413490de80db01b400e8017030209347a08e531ff603e4146424d859a39441f6824c85a30b441768f8e85a3033400e8017059a38540ddc0f9032901b600e801b00da052a0dcce8f002638e206fc0f90021033606f80cd1d890526399873f16d5037e02e82d10292033406f802f1de63bc415a90b90e661cfc0dc8b6b039a2f3c77240df8af60b442fc8dc4819b07ec06640b3a2561194063838b231e10a41d280b28133167c1138099179e)) (q (ReplayFast.packedGroup 6 0xc0408984830615041636a87870f320c8a075c57b050a03646ab80eb0af6043c083833506be08fc1008104821f00ac36a87990f0e2d9a075c0eb028e0bb407240eb80561f243b740e581ca38c2047c08f1c61038e06c8fab01d6038c04481930b4209e409340eb81c602240c98f9b03123e642bc8b3b04dd038e06c80e3021e03ac65788351f4e3f0c399873f047e06840fc8e3705e6019c07e40eb87d600b465780cb1e4603ac74680190169043e06c810f01c704c41f5802d026a0fac0718fc6826b355c852413184ee064a093ccaf1f31043e0c2819281d7059c0c940d981b20a82059c5fd00ba09d40f281a281270ddc7ab40898166024c76a8fab01120fac07580e31f6503ae04480931daa3eac0c98caf05d503960098e8881bb0f5408940a5821a0fac05240b38112024c0ff819281270c3c06e80b3003a011404940dd85ba02241f5833c81b3119408640c98f0e2bea059c0b3061d031e01683ef048a05ac86740b58daa0d0a059c089014f28341a1409d804e37f2044c09d1f5202740538f9d00ba3eac0448fb309b23b540a3803f0b060c6418482f91a4e2aac38c86d702a212d41df80b5046a255c620817c814f027402e8fab01123ecc26c8ed5028e38c401f8583041e047400980a71d11027604e82e2814f01e42cf80a7045631a40b0887a813b0c3c02e82dd0166031c00b80210139031e0a384168167022412b40918b3a0fb412281d3041a433c0ba873907aa1ee40ce8c5e8113032409e407f86ee3eba02ac3771e41013601480231c09012e034807500d220dc024803b0262002c07c804b0122013403f82650c622e7451e8f6b1e663a6c0e680dd006200740de86c700aa391203fc04902620134025809100d2160407c800b106e10d401d808904b21a1415c8169016600c403f81bd03dd01fe7548e711d4a137c03f40b39ef629a47bf8e7d07d2007426f81bd131a3112044cffd1ed63ccc7fc84df006201fe00e80d8809b012403480890096024400d80690b0202cc1a7878701d204d2025c0690092028402680490262064c07c804b04220f84006898d023a42e436582d70e7e1c4c81684df02a5012e7528e7d009639c2026c069009204c421a80a100fe064c00d80c700620b5c02640c794d2039c7bf40b381d23daa048cf9d0c62064a026d02d1d4a0be402640898b02022202ac6e500a902262fe826e80d301240fd804900ba04f4024808900f6096401d8091041615a43248a7d060a01a435f40918092043c07c80890c62064c07284df023a26341c08c448113012408780f90016017401d80911f523fcc80d8f7520323ce411084df003a07cc74f80b3202e09942be8af901121f6c72583570ff502ce26f829f0e82031c1f28235004641e472540918092043c05981ff01f202447fd8ff91e66049c7b5409181ca024411d832681cb40bc8168f43024e3dfa059c049021e03e4005803b1f663ec47ce8f5103263c7417c84df006209942be8af921861f6c1578e8906ae039406880eb016504f61718fa88273166c13785db039e177209acffd015e3fe2034c35100d104c61de8048821f0654024408789be043a004c57d0011012604380c90091021e024815b04f6021a093c01d0561021e043815b009103f62ce85f7000a1a3403082c4810f021c07e41118afa09ba07ec0fd05ba04d2080cd99038503f607e808784ca2e7457c8087009103f607e82e3027903f609e80490b3a00ec164865f01fa0c5c0a5837d05e63fec75382db1ca5021e2fb83170d1a04040bc87890c2617b404341018bee0c5c3468179024d0396018837e8093012416e80491f55012e00e83e900620cda024c1310b06080c133804b026203940888583042a00ec0248101018603ec1bc8139018a084c722410189b2160c55485770fce3fdc812902705f2085a024c04b01f604c40248583042a030c1bc8100809304c4072803b063201247ce413182860b8c0a181310c6205b42bb8f7910c240920b6c6310351050e0988631027904c6098824a81132be41578089004605b40a18c448263070457c82af02f6012c0ac82570aee3de42408409026205b40a141c18382092e171817a8427005c12e41c1842607041258ff88383084c0bd804b09ba07041618f7b1cfa02bc3c187870e2a1b5c1f08152842705ec18f81a9a05a03d41f4877f20a626147bf415380160be433a8153029d04be00d801d1cdd012e02582dd1f56012e097804b03520d9c2c182810076045c09cc13904260bc20d4c257025d012e13d81a9009604bc16482bf1fe63a6c00d8c971ed50afe26e82f9057e3a7c1098302857f07041618e7c849721847b541c185f2006c61a82d10e7d06a609782c920363aa41c38f7e825f06a414081018b06051c01d8fb31d1238c4009812e80933ecc2c180491f6204047d741a984f605ee0bd8277027905ee7ce8fb3027a3ea47d88a9f08fe0f942be81c0827b0d1c7d44135868e3ed2097cf5106c638c2025c27b0095049680d87b11efd040626f82f90d2e0a7c3a083e50b8208d43e58c8f0e5e05f2044c023026a04ba025c0891e76012c0728089203e3fd41bb80890592092c81140e789be07ca044c0890096051c18c81a901ce385408e84db057e3c52073c837018605ec01d8583028e04f418480e5003a136c0738e4505ce3daa073c4db003a20dc06186af0c36) (ReplayFast.packedGroup 6 0x22c0db8f3a811700ac04181fb030e3d0c38c86d718960be426f808b0ce900ae0d9802b028e020405481750055016602c8081844e2f3c0d8915d052e0a9c1b4828905460c14343402b815200aa038c59d0d1a0bd411888470b6607842f94067857a2b040af402b8102019c038822709de205458582a700f6020c0bd8e9f1dd6136c01583752186023c80b407180ce02045e781cd006601c400c86d1046a0dbc3434071902a01ec0f88e6109b60fac852824f04ee03d47524067810201c42a5843501063fcc0bd8e9f063a0094725806702ca136c0aa8153000a03f422882f30dfa425c14d871503621cf40724071810210d4019805900ce048400c80710d9e2f3437f8109205603bc7fc84350291042602c81e304ee0d6c7fd8109029104860b08e9a810304840408209202502060ce801900660c1c2778815077a0a6c03d8eed026a41cc040419d84123a82090c12100320674809912b03f60f5480d813101910676019812100321b54038819d04ee061c80f419d8242006402c80330daa1b3c37f81e306b60674084c5f70d1a00143098451053604220cec18702923fd20c3c7870ee217e40c341219d363a7c750812f225611940fd8ea51cfa0f541c58ea904ee04841d88ea7041a412422040f587d203d43bf878320a642441cc90730f69065657d8f4282fb00ac612417b825a00640a38e9e82f3157c2ef4175828e01620b6c1231c260054426415189b605420b4c0151799049e09381691c2d04fe2ae813e82d700cc8c34169824e00646f9402f804a00bc715408b8116053a043c2f920a21e043f2808682cf00546fa4135826a05120afc18d057a359a0a4c14902be3a8474f8161825e3a9413b81b71d4d057e04180191e723cec0978f3f0b3609e41bd82c6829305247548ea11d3e00cc625828b0f0e0c420a4c083029200cc18e8f3b023e408a0a4c08320363ce480984d90a960c2418c822102ca30ca077c0fd000a0bcc162814901dd054e18c8309044229020a4c6a105a9016602c8e45010604b40a4805d1c9a054c6828e510482417439f84b9062d054e72a805d1c9a04140178e22829301647228083025a392c0a9814903f639320a4c033179a42e40a4823882a701647228df11c9639540a9814b1c99054e0418e1505f20cba093c015002639ca038c3e900e20a1a08fc2f909be03ba038c3d512c9016602c807100ba3fd4012812680e3016402e80711a0a0094041812d2172052408f407180b201c402e8ff5010604b401286d50f321e1c1918ffc80e3009402c8083025a42e40a4873305c205840a9807100ba057a038c07100ba009408fc11f203d01c601e805d0af6166c1fe8c571a7e013c11a90df00e23de20b0c05d02ae057e77a81051dd9055e2a580c282a7017481781052041048e00a80131cdd01660128083025a048c0fd80591fe63fd45e68ffb030a04ec7fc83d5050d0166002846b08de07ec012815f02a60014235846f08a207ec34680250106055c36a81490f3201645e6843b09a209fc0b0902b0d4204ec1ec82c482c31a9408a4059804a000c371805882bf0014228868d004a020c8098f391aee42e43cc81490876405c26881150d4a09fa064c6d50191054e750812f179a3a9413b8ea68247048c0a5c46522560e2c1ee83d90796050e2a684bf09d6087a091c083025a00940918ffd1fe63fd45e68ffb04ee0ab47fc4123810604b401290b90292050c816901f0246405a0a1c025010604b400186e30daa1e643b8859b04f2050c0a581ab00b33cec80e80591eed052e041812d004a1b543c38799209e40820a1c0250daa1e1c3cc904f202504d637f81088237046c09a82330556156209ac469055635e2098c033005e3dd2090c2f909be29aa08dc0f908d20482072c20d03ed020e1678082815b193c1f082310ab2046c056408f84a20bcc3434083808a06cc06c808301ca0b7462883d503d60ec4239813503ae04c412b84d9011e15dc7c1864f005e3aac00d907e826340b426c8130811f00cc04741358aee393c1098f78826315dc81c89ff1f0d023e1f483cd0731020e04180e505ba19ec0988c50810702f40418117011d020e04782dd011e04d41768c5107aa095c04185770f0e1b5c81282e51d4504d6047859b18a209e4098c3d504ae020c3c190910aee409c15b8f788187030c01e857f02be08540c7412f80660b640a4412986723c32093ce9b06823912091c033023e052483484d92089047e72883411d4902f623984f303d6339462882ab02ee16bc05e40e59f56048c07281eb0762049c7d440e5828e047c1aa82ed01ca0c72047c123011e3eac7a882c31f51023e09181d71aae0c641849119036607a40478af682473efc17681291f76064c13b8122825331441ea81d71c7206e4012876e81b301ac06c412789b227fc7a84123836e3f1a06cc4f319ca036414781ec8223044414140e58296039208fc05d1f55044e2ce8c5e821f012415a40eb825e0bfa026c031009903a60c981a281c703a404440d98556048a05fc74d0111012e025808880d301a404440498092022205ec4cb05dd011e76a80d91f5602247c780e31f5203ac03f80eb028e00ac62883d5034e043c12483ed017a047c3bf86eb209602fc3d7858b008e38ca087ce3500260bb474540eb825203ac0d38147034a168c13c81a7028e31441ea82ed0372)))) (q (q (q (ReplayFast.packedGroup 6 0x12c80d411b8852353c1e5824303fa16042d7835b0c210446232838b03f6046a081c111008a07ec7988f6900ba3f8c018846522560e2c1ea83b10c9e3a64081801908ea1b5410f878720e1034e04481fd03be353c06941219ca2409479f8f7b205600540a7411183f60174088812100ba00ac2bb8fba82230444022912b07aa04a400e8f42825300cc2fc84650d8e1b548298787030504460158fb282073da47f18f311d3200c40b84101825e3f5207ec0f91f9d016e215859f0dbd00162fb80050b3a016c09d40bf807a3b72057c3eb07da3f7a04cc0e303263e4202cc06f01320164775409981460222037c0891a9e023c03787d5026501be044803f00ba02a405e807d01f6004202cc38f00de019c02c80991e023c147038eff004e0ed41f483990eda1e0405740998132022404782bb0b0202f405480670bea01bc05f800703960d74321847501fa065c16580f2817f019c05f8011003e3b14161812881fb009c70140bf811202a404c8581020502ee05d81268133022405480988177093419f80f281330e3c033805900de3bd47018eed1cc23bcc0138013065901be044803703be07f48ad82f519ca033a033c0890132073403880671ad615f4121859b03fe027432f8eeb1dde01bc7818e0b1d7a0544767406f9dda380c23f83b5017601bc76840bb82a23ad204cc099011e022204cc0890afa166c13181c506b2176c0d681af1b8a16b4303838c80e302f40444067809e022202cceeb00ea019a021c0890bee1a340388059006e077c8b980bf06d202ec021810080cf052c044859d011e17dc346836900ce026408884d1027603f409b8ee682971674044814b011e17dc346836900ce026408884d1027603f47748137841a04da0a5c47f0112023c09d806707aa134468f405b870a0f6402d40a383f60174051814a823715540a140a3877a00ac76e80071a9e046c0fe81df1272028c8954151876a0a5204ec04d013a3b1a084c21d021204ca0a7c487065504ce10e814f0d0e088c099414f84b61a1a0a4c027179903f609d83d901f905160208015019904fe0a3901a822b089c3bc8b0882170224536806882130bf40df40dd8c620222069c0a31271033e49c8bdf027e255205cc19b057a0a92055c2430091010e1b58042811f353c15e81ad03620a9c0cd404f8a96353c2cd857d080200fc06783c104aa063c11e804f04c60af4560818c811701247c6406f993a30b2030c1fb001a0a12017c02f005601740238fbf18ae11d40a38083066a023a017c147005d0036030800d005605242bd8579015601bc04581b71f4d01be006802b015601840a485791f62136c01580470066020c23f90a5040e1f8c1f287930e2602e4136806e815715dc006800f029202ac03080330af240a481384d908fe271a055c14900c202ac006808300563c7400780831e86136423f843d0f22414c84083b101ba0e22055c579001a020c0158f4d0aee3c8a030c57b05c60034015857b1f5100360a481650afa054c2bc80ab1f3211fc0238f9502be15ac2b481091e320014237868d08d6114408a806108720bcc26d87910f26414c38980d3212e38b40068e8482130b3c0af40ab8afa15e40af814902ca042c084856b0ad20b3c002846f0d1a11ac228811500c21ed417984db0eae1e4c01687130156053c74b81551e5d04261678108815715f4189814902ca11fc0a9815f0216051469283d5015632e408980fd05260c920a2c47f021615f426d843d212210142bb815107260b3c74a81451e55054623f84db00f6097c2c3843d05e61e443c990530e2627ec1cb8151003e421205cc0b90135042e2be871b07c20e3422883b11462042a0b2c57b0afa054c0b0415f82a615ec2be815f02c33f742bb8f9082bf05242be815f1fde0b0c7b1415f8292054c2be85771f360b0c7a741599fb212d47e441538afa15ec7e781530afa15e40a480d902b23fb471f8f2b004e05a20acc0d91fae38f4794847f002a0caa0a9c57b0afa3f3c2be85790292054c06c80a91fae3ca47498fd908fe06246168edd0f260a3438981d51f91054e2be80d9015205240a9847f0afa3ca474984db0fc61e4c3898c63062d054e2be85791fad05262be8fd1026b00ac166412180563edc007903a8103051c04040e382420c542c0819901c504be232912b07160f547ae83b1055104860cc8069062904260cc801d036903e6045808301f200ac0a3811d0212047e01284168213042407c800f0aee0414814410981f2022c02e82dc81f300ac045805d1f56011c04183771e3a3ebc2bd8c57028e11d47188d770f3230b410d8fb281cb020c1bb408b8056022c02380e5011600ac19440e5830205ca045c0e5011603be04180fa81cb022c07282e30056020c07780f90aee00cc0cf902481f30b742bb8277006600ac04180ef001e312c3cc80f9205e11fc0ac8dc681f332d461640ef823a09cc13e40e58056022c7d481931f5607640158fa91f660b0c7a8408f9aae371a045c3bd22560f8489583d508ca04c407c808b001e09f436a87870aee06547519029023e4052045c02b1e3a3ea4744811f000a3eca033c27f06a6310a02cc1e300cd00ae054802b0366051c02c402b8056020c79c803301160c1c1de88151e7601ec26d8eb507d642947a085f504ea03d479f408b810600ac79c8f331ce204bc79f82771e82) (ReplayFast.packedGroup 6 0x1247e94075803a00cc726801d00023f448108ff520260124505901f07d20a7c811807507aa01aa03ac01d0092077c505901f07d206b4106829f20460c6c8354033803a03e40198ff5003a00cc03d80351c9900ce01981b7006601d403d80351c9501d607c8075013209b4723407581f2019c01582e9069100ce07c81b31ca6026401a807b00ea00cc033831c80eb3f8407c900080e70074024836d080207341d88096805f00ac0178fc480db007405540678056020c075406381ae036c03b8d9680bb031c516863680ab03e47ea4053846e0222027c3d50225007e00f81671ce9007e00c80131c31006e12982610319005e07c8f8e800f3cf4000802b0aee0152000c0170522005c0008d4f009e001c00d821d0b3e089c031881500e601b4099801f021207f4340860f0c0a0bcc25d809d025a42e43f3807500a601740334075810a0a7405040678daa1dc48168125205d017626c866280a7049c85c87e72046408410b901e800f001c000404f8002005c10e85a304b618ec02781b106d60812027c227002d007e1a68000803732fc00bc0170002012402e80dd01c603a200bc001011201ec024807501bd0006000801f003602e418e4001802e00047ec8acd003e006c1c7804f01b201140498edd00ce0cf2027c0010185005e0008fd9003a006c1c7806100f10006000804f003602cc0294001816602040008017003e006c07a8e408103020411280d9008a02ce00f80b30035020600b801f003a006c1c780790b460204059c093014a3b72040c00104f2390c23f88170ecd005e00d8027009e005c00980151f1e007c00d80d91cda089407a8f2c809f041400fc01d1fa1006e7e780b3007a00e4040804f0696006c059801f063a0312059c0e30165006e00b801b1bd902ce04080b3008d0316040801d021d02060408fce818701847ec40b9803e00b476e80b380f60042003c00704f502be00382c8806b001c01a40ad800e11b2051c007185502860038d228137001c1404099800e09ca049c00701350216003844a80ff001c1384011800e004203cc049013101ce2cf811480d7018409d4067815e364a02dc0790531014e1c78084809f45440588046809715a40c54007809e012c00380f91fed001e0278067086a001c7e9804900a640541b684011aba07341d88e4f012e013c7e98053202a019c21a804906da077402d8f3c80a7019c21a804f1fa60124003806b0f2201cc8298e4f12c20ec4029406b800e293c033404b8096013c033843501de3f4a02fc0490641013e03f805f00d6019c003804f05863f6203fc57700fe017e033843500bd01fe0358f8f1f9e01ac03f804f1fb101fe003806b028e38f40118067020a01c6054826880d7019c21a815b00d615dc003806700560b0c7d9406b805622d4035802b0aee011c076808300fd01ae01580f90aee3e72034c1d101ed014e029838a80cf007407d805f01063f4202fc04901f643dc02dc06b0281014e8b981c700bd0026054812c800f00247ae80070097167c183810a800f00247ae8007001702a400e8048800f012c0048f5d000e002c029819900b6012402e80df01463c5c73f80e71f09014e00e804b00123d740298f750a96030c0374053809600247ae805301f643dc1ad817680a70124059806880130024041802b018a024a025c00900a6064c02580c901c5012e029804b0099014e00e80bd01f5013e00e815a80130024050404d9eba03e47b54009801202a4056857d0486019c0278071009a3dd40dd80b48013001c00580a1019a0e3c00480a9015a15f41218b9d15f209940ee81390bda157c10c80d101aa0f5402983e5017206ec4c687c2815b00ac7ae4009814200ac7ae8185000e002c2be8243173a099400481dd0fb603ec029858f015a157c06840cd814200ac7ae8f7504ca2be42be8243015203c2050c0a11eba0326041801d01f5028603480a100910276026809c814701747ad804b1ed9025e011817f156902360068584809b02c4016804d0042389203ac03b0111016e03a8068808b03340a2804480a70d941ab81c8808b00646f6401d80ba011423285f90206196402d805322560f5400e802b0716091c25f830902363f3c7948fc91eba00c417c8afb09be03240468c10803b025c89583d500b6040c022805d02523e3c0958f5d1f9e007401880c8812f0174025813c810b05ac0884053808a040c02d8d0b08ca17e41c683d50252040410f86590a0e13ac298877702861344029809706e6017457d87830f0e1c5436b80d3010a046c7e48f5d02b20be411a8bc901b6028a042c0851f1d034e0cc80d3010a3f3c1a78f5c810b0214044412b9e52012c79c40d38332047413e801d1602034c794412980ba00ac09880f91f3a3ccc00e80c88203040c232838d07aa016c022805d025203a40808afb02621e1c36a80f9003a3cca080c12900ba0114074821f02061194268805b0c9e04040258ff31e7207cc74f41298eee040c32c84650bf20e3410f85070286017408d802b020301740808fce80b7016c0818659012e17e42328777071a04ac687405b8cf6040c32c80970bf21194022826b0b3e04a4685838d060e016c0958c3b0c2e311c2d9412b8b3e1a4c0954129820619640b785f908ca125c31686110d22063c1ec838c822300c484d4103820607ec2fc846500ba0e2c89581110236)) (q (ReplayFast.packedGroup 5 0x24024917305be07f40ef8037002600640058bdf0232043402c4019803a01240fe81df006e006406740098012004c4c680b5003a26347768c871d89002600e80490022002200cc01d0092028c01b81df00d5004600e80bd0091003e8b58000800f0174000400383e20006001800700220004041805b04f9001e0018011000200ac023807b010600d408e400380320044000802b0006011c03d8083006a0ddc7188faf004a03b40098bcd00463ec2001c019000e004400080290026051c0be86cf0e2a053400186e30daa1e6485c873301821dbc03487e30f6a15dc28f8da71dde003c72740298032136c0038a83061d003e0328056800f004403d8001006a047c2bb801d0022167c000800f003203041f28007001a0b4c2c3825f045228742f14007803a006400880010106016c03d859f02c6003c18c84db006a00ac0d9800703d201a41b08ea28033007400c402380220004015867b0325006600881350001004600e8ff50022004c17d802b004600a476e802d07d6032c79380a9016a0064748402980520bec008801300b200b405a80a5195e02a40b6824301c2160402190108047008c014c0bd05f5008e00e82fb0056008c00680291f9a004400982fb00560fa456e8f5a8053008c00e8011002600342c08029015e00bc74e900f00320fa46078f72805f007400680110026329c7fc40299e6a329c79b4023804600a40368e4480530bec0158fc880470bec0088013004e0d140158f27015e048c18e4011803a045c008808b008e012c01e807f1f4a019c00681071c5e00940828061005d00467b580110052357401180a91bde01cc05e8e6e8047008c722402980563b7404d8e91103238ec011c0230681004601f80290056004401c80a91d2100e60158039068238ea01fc03f002302a400880b100f9012e00e811701ca022a009c01d0096004c02481608097012c07c804f0619004e0548e9f002603f402f40138152013c00982430082028c2c0803300f9004e00e8e4b0026404c18e80231ee901ae49c809503f9017e7f9804f85c60004025c02b1f5100ce03b804b0066007402f404b803a01d4019804b011a013c7eb847f00023f2465387e31a4a01543c983d500d601e2027c0331f9e012e03a80330002012c725803b03be282c80b8ff32032136c0fe8f75045a120c1b8872b1a3e013c09f404b80ea012c729801d08fe329c54f8d251ca20f941ea800d173a2be41c4821903ba10bc0f3404b9416012c81583e915ba3df2025ca0b08fe077c69283d50712090c0d7838d0c1e012a03bc0751c9e01dc0408a0b204a409c6539014810300cc7e94079810e3f6203bc01d0066) (ReplayFast.packedGroup 4 0x1c0d882a71a9e2bb400d806e800f0074003801300122bb4024800b1a9e08bc00d400b800e01bc00940078006002c01280b1000e01f40514007803a00940168019001e0034005820d0022001c0118e5701e62f32012c019001e160402c801f871e00ca003c01d000200b40248a9d219e18dc39c87b90666162400f803703be001a00cc01d001e160400680270032007436586d50f021dc467d83e9203e2f348154019803a009c020800f0b02003400580110175003e0368011001e006400581bb014d003e00c806d00160834008800900b200ec0e582350376263400740198012006457c8059002201b40058025025a325a012c01d002200c4036800b00490066000820d00120064014802f0076072c11a833103e900be00c805880530074008806d001608340048127003a00c400786c7046a1b940e581c5007607347038eb7103a3bfa00cc01d002200c4036800b0032009609380b480330004005820d0022064400c8c968047007400685811cb5002600e8009004620dc0478048804700740248009015e02f4396917b05820d5c1ac8023002600cc0208027025a0cdc1f283e901ae05e40904023803a0124004872d05820d5c8bd803b0b063574200836d042a0f04031854b05ed006682890cf01e500260058003001201f40564009803a))) (q (q (ReplayFast.packedGroup 3 0x3601580071fa1002e1c7804700120104019400980160074000800701f20022005c001000e005c015800700e100267e88e3d02923f5a003c01d0092002c009800703620a9c0048d4f0152008c006800f00b2006c086860700a5003600e8023009202a4008800b0026001c0d681db036207f400687c50036183c00c809f0716009c1ea83b10aa20482011c01d00160124004800703fa06c42fa80b7013e2d5c306815c803700740058049000e07f404e8011002602ec00e800b0092001c0fe809d0022004c0d681cd0d8e0cdc37283e900a20fac7048ebb103a3b3200cc00b0065003e01d801b0395002e00e80490012) (ReplayFast.packedGroup 2 0x1c19d804c801f02a4005400d803a0034005c00b0001001600080050017001c00b400981f20002002c0090026051c015800701b2003c7eb8e3d1e5200540028fd909b20acc7ae4005800200ac0038d0500aa001404880be8013001c005802b0012003c0088edd0056001c6578fd68023010400f400f803a)) (q (ReplayFast.packedGroup 1 0x3fc2bf800f001a001c01580d90bea01140828cbd1fb1000e000800b000e00ac002802102ae3b72000c0130002001c002800304ee0152001c003001a) (ReplayFast.packedGroup 0 0x9000e0c5400580070056001400080ff1c7a000c00080050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26948 : (runProg 6 (evenMask 217) (s26948,get4 s26948 0) p26948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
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
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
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
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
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
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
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
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  intro h9 h13 h25 h37 h50 h66 h75 h77 h89 h98 h101 h116 h118 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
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
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s26948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,Z7658,(R u1 Z3 1)⟩,⟨Z1078,Z5063,Z1078,Z1078⟩,⟨(R Z2024 u101 101),Z5715,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R u122 Z2975 122),Z6735,(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨Z258,Z4246,Z258,Z258⟩,⟨(R u32 Z1218 32),Z5223,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2204,Z5856,Z2204,Z2204⟩,⟨Z3158,(R Z6928 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z472,Z4626,Z472,Z472⟩,⟨(R (R Z1513 u77 77) u89 89),Z5381,(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,⟨(R u48 Z2363 48),Z6153,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3424,Z7154,Z3424,Z3424⟩⟩,⟨⟨Z777,Z4913,Z777,Z777⟩,⟨(R u96 Z1657 96),Z5564,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2616 113),(R (R Z6451 u25 25) u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3665,(R Z7363 u75 75),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4034,(R (R Z7716 u25 25) u89 89),(R u1 Z89 1)⟩,⟨(R u118 Z1125 118),Z5108,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u112 Z2058 112),Z5746,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3009,(R Z6766 u75 75),Z3009,Z3009⟩⟩,⟨⟨Z288,Z4310,Z288,Z288⟩,⟨Z1347,Z5255,Z1347,Z1347⟩,⟨(R Z2238 u75 75),Z5907,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3249,(R (R Z6985 u25 25) u89 89),Z3249,Z3249⟩⟩,⟨⟨(R Z510 u66 66),Z4739,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1535 32),Z5411,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2407 48),Z6226,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3456,Z7211,Z3456,Z3456⟩⟩,⟨⟨(R u50 Z898 50),Z4946,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1797,Z5588,Z1797,Z1797⟩,⟨(R u113 Z2718 113),(R (R Z6506 u25 25) u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3713,Z7505,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,Z4102,Z141,Z141⟩,⟨Z1161,Z5143,Z1161,Z1161⟩,⟨Z2113,Z5782,Z2113,Z2113⟩,⟨Z3050,Z6814,Z3050,Z3050⟩⟩,⟨⟨(R Z326 u5 5),Z4422,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5287,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2274 112),Z6024,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7055 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z616 u75 75),Z4777,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1577 32),Z5481,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2461 48),(R Z6280 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3525,(R (R Z7246 u25 25) u89 89),Z3525,Z3525⟩⟩,⟨⟨Z972,Z4996,Z972,Z972⟩,⟨(R u98 Z1846 98),Z5641,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2797,Z6596,Z2797,Z2797⟩,⟨Z3825,(R Z7553 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z176,Z4170,Z176,Z176⟩,⟨Z1191,Z5181,Z1191,Z1191⟩,⟨(R u122 Z2165 122),Z5830,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z3121,(R (R Z6890 u25 25) u89 89),Z3121,Z3121⟩⟩,⟨⟨Z374,Z4494,Z374,Z374⟩,⟨(R u96 Z1444 96),Z5306,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2327,Z6086,Z2327,Z2327⟩,⟨Z3339,(R Z7101 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z714,Z4868,Z714,Z714⟩,⟨(R u32 Z1636 32),Z5524,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2483 112),Z6402,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3616,(R Z7325 u75 75),Z3616,Z3616⟩⟩,⟨⟨Z1027,Z5037,Z1027,Z1027⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5685,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z2838,Z6700,Z2838,Z2838⟩,⟨Z3866,Z7603,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,Z7672,(R u65 Z26 65)⟩,⟨Z1093,Z5067,Z1093,Z1093⟩,⟨(R Z2029 u101 101),Z5727,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u122 Z2984 122),Z6744,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z263,Z4262,Z263,Z263⟩,⟨(R u96 Z1232 96),Z5229,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2211,Z5862,Z2211,Z2211⟩,⟨(R Z3182 u54 54),(R (R Z6948 u25 25) u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z484 u9 9),Z4650,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R (R Z1517 u77 77) u89 89),Z5393,(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,⟨(R u112 Z2378 112),Z6178,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3434,(R Z7161 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4921,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5570,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 Z2640 50),Z6466,(R u50 Z2640 50),(R u50 Z2640 50)⟩,⟨Z3675,(R (R Z7386 u75 75) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4054,(R (R (R Z7722 u25 25) u89 89) u116 116),(R u1 Z99 1)⟩,⟨(R u118 Z1130 118),Z5114,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u112 Z2067 112),Z5751,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3031,(R Z6777 u75 75),Z3031,Z3031⟩⟩,⟨⟨(R Z295 u66 66),Z4346,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u122 Z1352 122),Z5260,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2242,Z5960,Z2242,Z2242⟩,⟨Z3253,(R (R Z6991 u25 25) u89 89),Z3253,Z3253⟩⟩,⟨⟨Z519,Z4751,Z519,Z519⟩,⟨(R u96 Z1549 96),Z5417,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2411 48),(R Z6242 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3465,(R (R Z7216 u25 25) u89 89),Z3465,Z3465⟩⟩,⟨⟨(R Z904 u17 17),Z4961,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1813 u97 97),Z5606,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u118 Z2774 118),(R (R (R Z6512 u25 25) u89 89) u116 116),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3756,(R (R Z7513 u25 25) u89 89),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z154,Z4118,Z154,Z154⟩,⟨Z1167,Z5147,Z1167,Z1167⟩,⟨(R Z2131 u97 97),Z5787,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3074 u58 58),(R Z6823 u116 116),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z340,Z4442,Z340,Z340⟩,⟨Z1413,Z5291,Z1413,Z1413⟩,⟨(R u112 Z2281 112),Z6035,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3320,(R Z7061 u75 75),Z3320,Z3320⟩⟩,⟨⟨(R u13 Z628 13),Z4817,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u32 Z1581 32),Z5487,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2471 48),(R (R Z6358 u25 25) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3536,(R Z7272 u116 116),Z3536,Z3536⟩⟩,⟨⟨Z986,Z5000,Z986,Z986⟩,⟨(R u98 Z1859 98),Z5649,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2818,Z6646,Z2818,Z2818⟩,⟨Z3830,(R (R Z7567 u25 25) u89 89),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z186,Z4194,Z186,Z186⟩,⟨Z1196,Z5185,Z1196,Z1196⟩,⟨(R u122 Z2172 122),Z5834,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3135,(R Z6901 u75 75),Z3135,Z3135⟩⟩,⟨⟨Z379,Z4510,Z379,Z379⟩,⟨(R u96 Z1451 96),Z5333,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2344 u77 77),(R Z6108 u75 75),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3372,Z7116,Z3372,Z3372⟩⟩,⟨⟨(R Z721 u77 77),Z4882,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1645 96),Z5530,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2511 113),Z6414,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3620,(R Z7331 u75 75),Z3620,Z3620⟩⟩,⟨⟨(R Z1038 u116 116),Z5043,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1989 37),Z5692,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2865,(R Z6715 u75 75),Z2865,Z2865⟩,⟨Z3872,Z7617,Z3872,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3998,Z7687,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1100,Z5071,Z1100,Z1100⟩,⟨(R u48 Z2038 48),Z5733,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u122 (R Z2993 u114 114) 122),Z6751,(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩⟩,⟨⟨(R Z270 u5 5),Z4278,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1241 96),Z5236,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2218,Z5866,Z2218,Z2218⟩,⟨(R u122 (R u118 Z3201 118) 122),Z6959,(R u122 (R u118 Z3201 118) 122),(R u122 (R u118 Z3201 118) 122)⟩⟩,⟨⟨Z492,Z4682,Z492,Z492⟩,⟨(R u32 Z1521 32),Z5397,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2389 112),(R (R Z6190 u25 25) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3441,(R Z7174 u75 75),Z3441,Z3441⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4929,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,Z5576,Z1770,Z1770⟩,⟨(R u50 Z2644 50),Z6478,(R u50 Z2644 50),(R u50 Z2644 50)⟩,⟨Z3699,Z7492,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4070,(R Z7776 u116 116),(R u1 Z103 1)⟩,⟨(R u118 Z1140 118),Z5127,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2074 112),Z5768,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3035,(R (R Z6795 u25 25) u89 89),Z3035,Z3035⟩⟩,⟨⟨Z300,Z4386,Z300,Z300⟩,⟨Z1368,Z5265,Z1368,Z1368⟩,⟨(R u48 Z2249 48),Z5974,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3262,Z7039,Z3262,Z3262⟩⟩,⟨⟨(R Z538 u9 9),Z4761,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1559 96),Z5436,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z6250 u25 25) u75 75) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3501,Z7226,Z3501,Z3501⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4973,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1818,Z5626,Z1818,Z1818⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R Z6526 u25 25) u89 89),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,⟨Z3761,(R (R Z7520 u25 25) u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z160,Z4134,Z160,Z160⟩,⟨Z1178,Z5165,Z1178,Z1178⟩,⟨Z2136,Z5815,Z2136,Z2136⟩,⟨(R u122 Z3081 122),(R (R Z6835 u25 25) u89 89),(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨Z347,Z4462,Z347,Z347⟩,⟨(R u32 Z1420 32),Z5296,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2295,Z6048,Z2295,Z2295⟩,⟨Z3325,(R Z7067 u75 75),Z3325,Z3325⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4843,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u96 Z1601 96),Z5493,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2475 112),Z6374,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3569,(R (R (R Z7309 u25 25) u75 75) u89 89),Z3569,Z3569⟩⟩,⟨⟨Z992,Z5015,Z992,Z992⟩,⟨(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),Z5662,(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53)⟩,⟨Z2823,(R Z6658 u116 116),Z2823,Z2823⟩,⟨Z3854,(R (R Z7581 u25 25) u89 89),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4210,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1200,Z5192,Z1200,Z1200⟩,⟨(R u98 Z2180 98),Z5839,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3146,(R (R Z6906 u25 25) u89 89),Z3146,Z3146⟩⟩,⟨⟨Z398,Z4546,Z398,Z398⟩,⟨(R u96 Z1458 96),Z5357,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2349 48),Z6120,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3392,(R (R Z7124 u25 25) u89 89),Z3392,Z3392⟩⟩,⟨⟨(R u13 Z737 13),Z4893,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u96 Z1649 96),Z5543,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2517 113),(R Z6428 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3651,(R Z7339 u75 75),Z3651,Z3651⟩⟩,⟨⟨Z1042,Z5050,Z1042,Z1042⟩,⟨Z2002,Z5697,Z2002,Z2002⟩,⟨Z2876,(R (R Z6720 u25 25) u89 89),Z2876,Z2876⟩,⟨Z3876,Z7629,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4014,(R (R Z7703 u25 25) u89 89),(R u1 Z40 1)⟩,⟨(R Z1120 u54 54),Z5087,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨(R u48 Z2045 48),Z5742,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 (R Z2998 u114 114) 122),(R Z6758 u116 116),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z281,Z4294,Z281,Z281⟩,⟨(R u96 Z1247 96),Z5250,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2229,Z5871,Z2229,Z2229⟩,⟨Z3234,Z6970,Z3234,Z3234⟩⟩,⟨⟨Z501,Z4718,Z501,Z501⟩,⟨(R u32 Z1531 32),Z5407,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2403 48),Z6208,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3449,Z7202,Z3449,Z3449⟩⟩,⟨⟨Z883,Z4933,Z883,Z883⟩,⟨(R (R Z1788 u33 33) u51 51),Z5581,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z2648,Z6490,Z2648,Z2648⟩,⟨Z3706,Z7499,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R Z7783 u116 116),(R u65 Z118 65)⟩,⟨Z1152,Z5137,Z1152,Z1152⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5778,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3045,Z6805,Z3045,Z3045⟩⟩,⟨⟨Z310,Z4402,Z310,Z310⟩,⟨Z1395,Z5277,Z1395,Z1395⟩,⟨(R u48 Z2259 48),Z5984,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7047 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z590,Z4773,Z590,Z590⟩,⟨(R u32 Z1573 32),Z5452,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2435 112),(R Z6267 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3519,(R (R Z7239 u25 25) u89 89),Z3519,Z3519⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4985,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R Z1840 u34 34),Z5633,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6580 u116 116),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3820,Z7535,Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z165,Z4154,Z165,Z165⟩,⟨Z1186,Z5172,Z1186,Z1186⟩,⟨(R (R Z2160 u34 34) u58 58),Z5825,(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,⟨Z3105,(R Z6870 u116 116),Z3105,Z3105⟩⟩,⟨⟨Z351,Z4478,Z351,Z351⟩,⟨(R u32 Z1430 32),Z5302,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u37 Z2312 37),(R (R Z6058 u25 25) u89 89),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3331,Z7091,Z3331,Z3331⟩⟩,⟨⟨(R u13 Z678 13),Z4860,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1605 96),Z5508,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2479 112),Z6388,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3591,(R Z7318 u75 75),Z3591,Z3591⟩⟩,⟨⟨Z1014,Z5032,Z1014,Z1014⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5679,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨Z2834,(R Z6670 u116 116),Z2834,Z2834⟩,⟨Z3861,(R (R Z7587 u25 25) u89 89),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4230,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1209 32),Z5206,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2198,Z5846,Z2198,Z2198⟩,⟨Z3153,Z6915,Z3153,Z3153⟩⟩,⟨⟨(R u65 Z441 65),Z4590,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u13 Z1486 13),Z5371,(R u13 Z1486 13),(R u13 Z1486 13)⟩,⟨(R u48 Z2359 48),Z6134,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3397,(R Z7139 u116 116),Z3397,Z3397⟩⟩,⟨⟨Z749,Z4904,Z749,Z749⟩,⟨(R u96 Z1653 96),Z5559,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2612 113),Z6444,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3658,(R (R (R (R Z7347 u25 25) u75 75) u89 89) u116 116),Z3658,Z3658⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5059,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2020,Z5704,Z2020,Z2020⟩,⟨(R u122 (R u113 Z2927 113) 122),Z6729,(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩,⟨Z3880,(R (R Z7639 u25 25) u89 89),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3885,(R Z7667 u116 116),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1089,Z5064,Z1089,Z1089⟩,⟨(R Z2025 u101 101),Z5716,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u122 Z2978 122),(R (R Z6737 u25 25) u89 89),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z260,Z4250,Z260,Z260⟩,⟨(R u32 Z1219 32),Z5224,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2205,Z5857,Z2205,Z2205⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z6930 u75 75),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z475,Z4630,Z475,Z475⟩,⟨(R Z1514 u89 89),Z5389,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2364 48),Z6154,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3427,Z7156,Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4915,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),Z5565,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2617 113),(R (R Z6452 u25 25) u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3666,(R (R Z7364 u75 75) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4042,(R (R Z7717 u25 25) u89 89),(R u1 Z90 1)⟩,⟨Z1126,Z5109,Z1126,Z1126⟩,⟨(R u112 Z2061 112),Z5748,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3018,(R (R (R Z6768 u25 25) u75 75) u89 89),Z3018,Z3018⟩⟩,⟨⟨Z289,Z4314,Z289,Z289⟩,⟨(R u122 Z1348 122),Z5256,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R Z2239 u75 75),(R Z5930 u116 116),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3250,(R (R (R Z6986 u25 25) u89 89) u116 116),Z3250,Z3250⟩⟩,⟨⟨(R Z511 u66 66),Z4743,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1546 96),Z5412,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2408 48),Z6230,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3458,Z7213,Z3458,Z3458⟩⟩,⟨⟨(R u50 Z899 50),Z4950,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1798,Z5590,Z1798,Z1798⟩,⟨(R u113 Z2720 113),(R (R Z6508 u25 25) u89 89),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3715,(R Z7506 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z147,Z4106,Z147,Z147⟩,⟨Z1163,Z5144,Z1163,Z1163⟩,⟨Z2116,Z5784,Z2116,Z2116⟩,⟨Z3051,Z6816,Z3051,Z3051⟩⟩,⟨⟨Z334,Z4426,Z334,Z334⟩,⟨(R (R Z1410 u75 75) u89 89),Z5288,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u112 Z2275 112),Z6028,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7056 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z617,Z4778,Z617,Z617⟩,⟨(R u32 Z1578 32),Z5482,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2462 48),(R Z6288 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3528,(R (R Z7247 u25 25) u89 89),Z3528,Z3528⟩⟩,⟨⟨Z983,Z4997,Z983,Z983⟩,⟨(R u98 Z1848 98),Z5642,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2807,Z6600,Z2807,Z2807⟩,⟨Z3827,(R Z7555 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z177,Z4182,Z177,Z177⟩,⟨Z1192,Z5182,Z1192,Z1192⟩,⟨(R u98 Z2167 98),Z5831,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6892,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z375,Z4498,Z375,Z375⟩,⟨(R u96 Z1445 96),Z5308,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2333,Z6088,Z2333,Z2333⟩,⟨Z3351,Z7103,Z3351,Z3351⟩⟩,⟨⟨(R Z718 u77 77),Z4876,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u32 Z1642 32),Z5525,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2484 112),Z6404,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3617,(R (R Z7326 u75 75) u116 116),Z3617,Z3617⟩⟩,⟨⟨Z1029,Z5040,Z1029,Z1029⟩,⟨(R u118 Z1970 118),Z5686,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2839,Z6712,Z2839,Z2839⟩,⟨Z3868,Z7604,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3986,(R Z7674 u116 116),(R u65 Z28 65)⟩,⟨Z1094,Z5068,Z1094,Z1094⟩,⟨Z2030,Z5728,Z2030,Z2030⟩,⟨(R u122 Z2985 122),Z6746,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z264,Z4266,Z264,Z264⟩,⟨(R u96 Z1235 96),Z5230,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2212,Z5863,Z2212,Z2212⟩,⟨(R (R Z3184 u54 54) u58 58),Z6955,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z488,Z4670,Z488,Z488⟩,⟨(R (R Z1518 u77 77) u89 89),Z5394,(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,⟨(R u112 Z2385 112),Z6180,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3436,Z7168,Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4923,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5571,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 Z2641 50),Z6468,(R u50 Z2641 50),(R u50 Z2641 50)⟩,⟨Z3677,(R Z7397 u75 75),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4058,(R (R Z7728 u25 25) u89 89),(R u1 Z100 1)⟩,⟨(R u118 Z1131 118),Z5116,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u112 Z2070 112),Z5764,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3032,(R Z6778 u75 75),Z3032,Z3032⟩⟩,⟨⟨(R Z296 u66 66),Z4370,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u122 Z1353 122),Z5261,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2243 48),Z5962,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3258,(R Z7003 u116 116),Z3258,Z3258⟩⟩,⟨⟨Z522,Z4754,Z522,Z522⟩,⟨(R u96 Z1556 96),Z5425,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2428 112),(R Z6244 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3467,(R Z7221 u116 116),Z3467,Z3467⟩⟩,⟨⟨Z920,Z4964,Z920,Z920⟩,⟨(R Z1814 u97 97),Z5611,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u118 Z2775 118),(R (R Z6518 u25 25) u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3758,(R (R Z7515 u25 25) u89 89),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z156,Z4122,Z156,Z156⟩,⟨Z1170,Z5151,Z1170,Z1170⟩,⟨(R Z2133 u97 97),Z5788,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3075 u58 58),(R (R Z6830 u25 25) u89 89),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z341,Z4446,Z341,Z341⟩,⟨(R u32 Z1414 32),Z5292,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2285 112),(R Z6038 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3321,(R (R Z7062 u75 75) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u13 Z634 13),Z4818,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u32 Z1582 32),Z5488,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2472 112),(R (R Z6360 u25 25) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3543,Z7276,Z3543,Z3543⟩⟩,⟨⟨Z988,Z5001,Z988,Z988⟩,⟨(R Z1869 u116 116),Z5652,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2819,Z6648,Z2819,Z2819⟩,⟨Z3831,(R Z7572 u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z187,Z4198,Z187,Z187⟩,⟨Z1197,Z5186,Z1197,Z1197⟩,⟨(R u122 (R u98 Z2176 98) 122),Z5836,(R u122 (R u98 Z2176 98) 122),(R u122 (R u98 Z2176 98) 122)⟩,⟨Z3138,Z6903,Z3138,Z3138⟩⟩,⟨⟨Z380,Z4522,Z380,Z380⟩,⟨(R u96 Z1452 96),Z5338,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6114,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3384,(R (R Z7119 u25 25) u89 89),Z3384,Z3384⟩⟩,⟨⟨Z723,Z4888,Z723,Z723⟩,⟨(R u96 Z1646 96),Z5537,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2512 113),Z6416,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3644,(R (R (R Z7332 u25 25) u75 75) u89 89),Z3644,Z3644⟩⟩,⟨⟨(R Z1039 u116 116),Z5045,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1990 37),Z5694,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R Z2866 u54 54),Z6717,(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3873,(R Z7619 u116 116),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4002,(R (R Z7698 u25 25) u89 89),(R u1 Z36 1)⟩,⟨Z1101,Z5072,Z1101,Z1101⟩,⟨(R u48 Z2039 48),Z5736,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u122 (R Z2994 u114 114) 122),Z6752,(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩⟩,⟨⟨Z275,Z4282,Z275,Z275⟩,⟨(R u96 Z1242 96),Z5239,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2223,Z5867,Z2223,Z2223⟩,⟨(R u122 (R u118 Z3202 118) 122),(R (R Z6960 u25 25) u89 89),(R u122 (R u118 Z3202 118) 122),(R u122 (R u118 Z3202 118) 122)⟩⟩,⟨⟨Z495,Z4686,Z495,Z495⟩,⟨(R u32 Z1522 32),Z5402,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2390 112),Z6198,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3445,(R Z7175 u75 75),Z3445,Z3445⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4930,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,Z5577,Z1772,Z1772⟩,⟨Z2645,Z6480,Z2645,Z2645⟩,⟨Z3701,Z7494,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4074,Z7778,(R u1 Z104 1)⟩,⟨Z1142,Z5131,Z1142,Z1142⟩,⟨(R u112 Z2076 112),Z5774,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3038,(R Z6800 u116 116),Z3038,Z3038⟩⟩,⟨⟨Z306,Z4390,Z306,Z306⟩,⟨Z1369,Z5266,Z1369,Z1369⟩,⟨(R u48 Z2253 48),Z5978,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3264,Z7041,Z3264,Z3264⟩⟩,⟨⟨Z565,Z4762,Z565,Z565⟩,⟨(R u96 Z1560 96),Z5437,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z6252 u25 25) u75 75) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3505,(R (R Z7227 u25 25) u89 89),Z3505,Z3505⟩⟩,⟨⟨Z936,Z4974,Z936,Z936⟩,⟨Z1824,Z5630,Z1824,Z1824⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z6528 u25 25) u89 89),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,⟨Z3762,(R (R Z7521 u25 25) u89 89),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z161,Z4138,Z161,Z161⟩,⟨Z1180,Z5166,Z1180,Z1180⟩,⟨(R (R Z2157 u34 34) u58 58),Z5816,(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨(R u122 Z3082 122),(R (R Z6837 u25 25) u89 89),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨Z348,Z4466,Z348,Z348⟩,⟨(R u32 Z1424 32),Z5298,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u37 (R u13 Z2304 13) 37),Z6050,(R u37 (R u13 Z2304 13) 37),(R u37 (R u13 Z2304 13) 37)⟩,⟨Z3326,Z7082,Z3326,Z3326⟩⟩,⟨⟨Z671,Z4847,Z671,Z671⟩,⟨(R u96 Z1602 96),Z5497,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2476 112),Z6376,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3572,(R Z7311 u75 75),Z3572,Z3572⟩⟩,⟨⟨Z993,Z5019,Z993,Z993⟩,⟨(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),Z5666,(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53)⟩,⟨Z2829,(R Z6660 u116 116),Z2829,Z2829⟩,⟨Z3858,(R (R (R Z7582 u25 25) u89 89) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4214,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1201,Z5196,Z1201,Z1201⟩,⟨(R u122 (R u98 Z2182 98) 122),Z5841,(R u122 (R u98 Z2182 98) 122),(R u122 (R u98 Z2182 98) 122)⟩,⟨Z3147,Z6910,Z3147,Z3147⟩⟩,⟨⟨Z403,Z4550,Z403,Z403⟩,⟨Z1466,Z5361,Z1466,Z1466⟩,⟨(R u48 Z2350 48),Z6122,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3393,(R (R Z7126 u25 25) u89 89),Z3393,Z3393⟩⟩,⟨⟨(R u13 Z738 13),Z4897,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u96 Z1650 96),Z5547,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2519 113),Z6433,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3653,(R Z7341 u75 75),Z3653,Z3653⟩⟩,⟨⟨Z1044,Z5053,Z1044,Z1044⟩,⟨Z2009,Z5698,Z2009,Z2009⟩,⟨(R Z2891 u116 116),Z6724,(R Z2891 u116 116),(R Z2891 u116 116)⟩,⟨Z3877,(R (R Z7634 u25 25) u89 89),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4018,(R (R Z7704 u25 25) u89 89),(R u1 Z41 1)⟩,⟨(R Z1121 u54 54),Z5096,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2047 48),Z5743,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2999,Z6760,Z2999,Z2999⟩⟩,⟨⟨Z282,Z4298,Z282,Z282⟩,⟨Z1307,Z5251,Z1307,Z1307⟩,⟨Z2232,Z5872,Z2232,Z2232⟩,⟨Z3235,(R (R Z6971 u25 25) u89 89),Z3235,Z3235⟩⟩,⟨⟨Z504,Z4726,Z504,Z504⟩,⟨(R u32 Z1532 32),Z5408,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2404 48),(R Z6212 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3452,Z7203,Z3452,Z3452⟩⟩,⟨⟨Z894,Z4935,Z894,Z894⟩,⟨(R (R Z1789 u33 33) u51 51),Z5583,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6492,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3707,Z7500,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4090,(R Z7786 u116 116),(R u65 Z126 65)⟩,⟨Z1154,Z5138,Z1154,Z1154⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5779,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3046,Z6806,Z3046,Z3046⟩⟩,⟨⟨Z317,Z4406,Z317,Z317⟩,⟨Z1404,Z5280,Z1404,Z1404⟩,⟨(R u48 Z2261 48),(R Z6006 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7049,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z591,Z4774,Z591,Z591⟩,⟨(R u32 Z1574 32),Z5459,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2436 112),(R (R Z6270 u75 75) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3521,(R (R Z7241 u25 25) u89 89),Z3521,Z3521⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4989,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1843,Z5636,Z1843,Z1843⟩,⟨Z2787,Z6586,Z2787,Z2787⟩,⟨Z3821,Z7538,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z173,Z4158,Z173,Z173⟩,⟨Z1187,Z5173,Z1187,Z1187⟩,⟨(R (R Z2161 u34 34) u58 58),Z5826,(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨Z3108,Z6879,Z3108,Z3108⟩⟩,⟨⟨Z352,Z4482,Z352,Z352⟩,⟨(R u32 Z1431 32),Z5303,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u37 (R u13 Z2313 13) 37),Z6066,(R u37 (R u13 Z2313 13) 37),(R u37 (R u13 Z2313 13) 37)⟩,⟨Z3333,Z7093,Z3333,Z3333⟩⟩,⟨⟨(R u13 Z680 13),Z4862,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1606 96),Z5515,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2480 112),Z6396,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3613,(R Z7320 u75 75),Z3613,Z3613⟩⟩,⟨⟨Z1016,Z5034,Z1016,Z1016⟩,⟨(R u118 Z1966 118),Z5680,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2835,(R Z6672 u116 116),Z2835,Z2835⟩,⟨Z3862,Z7598,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4234,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1210 32),Z5211,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2201,Z5849,Z2201,Z2201⟩,⟨Z3155,(R Z6918 u75 75),Z3155,Z3155⟩⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z4598,(R (R (R Z455 u75 75) u77 77) u89 89),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨(R Z1488 u25 25),Z5372,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2360 48),Z6136,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3399,Z7141,Z3399,Z3399⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z4907,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1654 96),Z5560,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2613 113),Z6448,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3660,(R (R (R Z7349 u25 25) u75 75) u89 89),Z3660,Z3660⟩⟩,⟨⟨Z1070,Z5060,Z1070,Z1070⟩,⟨Z2021,Z5706,Z2021,Z2021⟩,⟨(R u113 Z2930 113),Z6731,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3881,(R (R Z7641 u25 25) u89 89),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3886,Z7669,(R u65 Z24 65)⟩,⟨Z1090,Z5065,Z1090,Z1090⟩,⟨(R Z2026 u101 101),Z5720,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u122 Z2979 122),Z6739,(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z261,Z4254,Z261,Z261⟩,⟨(R u32 Z1221 32),Z5227,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2208,Z5858,Z2208,Z2208⟩,⟨(R (R Z3180 u54 54) u58 58),Z6946,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z477,Z4634,Z477,Z477⟩,⟨(R (R Z1515 u77 77) u89 89),Z5390,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2375 112),Z6156,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3432,Z7157,Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4916,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1749 98),Z5566,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2626 u116 116),Z6458,(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3668,(R Z7369 u75 75),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4046,(R (R (R Z7719 u25 25) u89 89) u116 116),(R u1 Z91 1)⟩,⟨Z1127,Z5111,Z1127,Z1127⟩,⟨(R u112 Z2064 112),Z5749,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6770 u75 75),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z293,Z4322,Z293,Z293⟩,⟨Z1350,Z5257,Z1350,Z1350⟩,⟨(R Z2240 u75 75),Z5954,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3251,(R (R Z6988 u25 25) u89 89),Z3251,Z3251⟩⟩,⟨⟨Z517,Z4744,Z517,Z517⟩,⟨(R u96 Z1547 96),Z5414,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2409 48),Z6232,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3460,Z7214,Z3460,Z3460⟩⟩,⟨⟨(R u50 Z901 50),Z4951,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1799,Z5597,Z1799,Z1799⟩,⟨(R u113 Z2725 113),(R (R (R Z6510 u25 25) u89 89) u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3716,Z7508,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z152,Z4110,Z152,Z152⟩,⟨Z1164,Z5145,Z1164,Z1164⟩,⟨Z2121,Z5785,Z2121,Z2121⟩,⟨Z3052,(R (R Z6818 u25 25) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z335,Z4434,Z335,Z335⟩,⟨(R Z1411 u75 75),Z5289,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2279 112),Z6030,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3317,(R (R (R Z7057 u25 25) u75 75) u89 89),Z3317,Z3317⟩⟩,⟨⟨(R u13 Z621 13),Z4779,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1579 32),Z5484,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2463 48),Z6350,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3531,Z7258,Z3531,Z3531⟩⟩,⟨⟨Z984,Z4998,Z984,Z984⟩,⟨Z1853,Z5645,Z1853,Z1853⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6632 u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3828,Z7563,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z184,Z4186,Z184,Z184⟩,⟨Z1193,Z5183,Z1193,Z1193⟩,⟨(R u122 (R u98 Z2170 98) 122),Z5832,(R u122 (R u98 Z2170 98) 122),(R u122 (R u98 Z2170 98) 122)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6895 u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z377,Z4502,Z377,Z377⟩,⟨(R u96 Z1446 96),Z5309,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2342 u101 101),Z6098,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3352,(R (R Z7107 u25 25) u89 89),Z3352,Z3352⟩⟩,⟨⟨(R Z719 u77 77),Z4880,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u96 Z1643 96),Z5526,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2485 112),(R (R Z6406 u25 25) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3618,(R Z7328 u75 75),Z3618,Z3618⟩⟩,⟨⟨Z1036,Z5041,Z1036,Z1036⟩,⟨Z1977,Z5687,Z1977,Z1977⟩,⟨Z2840,Z6713,Z2840,Z2840⟩,⟨Z3869,(R Z7612 u116 116),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3990,(R Z7676 u116 116),(R u65 Z29 65)⟩,⟨Z1095,Z5069,Z1095,Z1095⟩,⟨(R u48 Z2032 48),Z5730,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u122 Z2988 122),(R Z6748 u75 75),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z265,Z4270,Z265,Z265⟩,⟨(R u96 Z1236 96),Z5233,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2214,Z5864,Z2214,Z2214⟩,⟨(R u122 (R u118 Z3189 118) 122),Z6957,(R u122 (R u118 Z3189 118) 122),(R u122 (R u118 Z3189 118) 122)⟩⟩,⟨⟨Z489,Z4674,Z489,Z489⟩,⟨Z1519,Z5395,Z1519,Z1519⟩,⟨(R u112 Z2387 112),Z6182,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3437,Z7169,Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4926,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5574,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 Z2642 50),(R Z6470 u116 116),(R u50 Z2642 50),(R u50 Z2642 50)⟩,⟨Z3680,Z7489,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4062,(R (R Z7729 u25 25) u89 89),(R u1 Z101 1)⟩,⟨(R u118 Z1134 118),Z5122,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u112 Z2071 112),Z5765,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3033,Z6793,Z3033,Z3033⟩⟩,⟨⟨(R Z298 u66 66),Z4374,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1354 u89 89),Z5263,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2247 48),(R Z5966 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3260,Z7018,Z3260,Z3260⟩⟩,⟨⟨Z531,Z4757,Z531,Z531⟩,⟨(R u96 Z1557 96),Z5429,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2429 112),(R Z6246 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3488,Z7223,Z3488,Z3488⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4971,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R Z1815 u97 97),Z5615,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u118 Z2776 118),(R (R Z6520 u25 25) u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3759,(R (R (R Z7516 u25 25) u89 89) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z158,Z4126,Z158,Z158⟩,⟨Z1173,Z5160,Z1173,Z1173⟩,⟨(R Z2134 u97 97),Z5810,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3077,(R (R Z6832 u25 25) u89 89),Z3077,Z3077⟩⟩,⟨⟨Z342,Z4450,Z342,Z342⟩,⟨(R u32 Z1418 32),Z5293,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2286 112),(R Z6040 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3322,(R Z7064 u75 75),Z3322,Z3322⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4819,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u96 Z1599 96),Z5489,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2473 112),Z6366,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3564,(R Z7281 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z989,Z5007,Z989,Z989⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),Z5658,(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨Z2820,Z6650,Z2820,Z2820⟩,⟨Z3832,Z7574,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4202,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1198,Z5189,Z1198,Z1198⟩,⟨(R u98 Z2177 98),Z5837,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3141,Z6904,Z3141,Z3141⟩⟩,⟨⟨Z383,Z4530,Z383,Z383⟩,⟨(R u96 Z1456 96),Z5339,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2346 u77 77) u101 101),Z6115,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3385,(R (R Z7121 u25 25) u89 89),Z3385,Z3385⟩⟩,⟨⟨Z724,Z4889,Z724,Z724⟩,⟨(R u96 Z1647 96),Z5538,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2514 113),Z6424,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3645,(R Z7334 u75 75),Z3645,Z3645⟩⟩,⟨⟨(R Z1040 u116 116),Z5046,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1993 37),Z5695,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R u118 Z2869 118),Z6718,(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z3874,(R Z7621 u116 116),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4006,(R (R (R Z7699 u25 25) u89 89) u116 116),(R u1 Z37 1)⟩,⟨Z1116,Z5082,Z1116,Z1116⟩,⟨(R u48 Z2041 48),Z5738,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u122 (R Z2996 u114 114) 122),(R (R Z6753 u25 25) u89 89),(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩⟩,⟨⟨Z276,Z4286,Z276,Z276⟩,⟨(R u96 Z1244 96),Z5242,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2226,Z5868,Z2226,Z2226⟩,⟨Z3211,(R Z6965 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z497,Z4690,Z497,Z497⟩,⟨(R u32 Z1523 32),Z5404,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2401,Z6200,Z2401,Z2401⟩,⟨Z3446,(R (R (R Z7177 u25 25) u75 75) u89 89),Z3446,Z3446⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4931,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1783,Z5579,Z1783,Z1783⟩,⟨Z2646,Z6486,Z2646,Z2646⟩,⟨Z3703,(R Z7495 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4078,Z7780,(R u65 Z115 65)⟩,⟨Z1148,Z5132,Z1148,Z1148⟩,⟨Z2083,Z5775,Z2083,Z2083⟩,⟨Z3041,Z6802,Z3041,Z3041⟩⟩,⟨⟨Z308,Z4394,Z308,Z308⟩,⟨Z1380,Z5267,Z1380,Z1380⟩,⟨(R u48 Z2254 48),Z5980,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7042 u25 25) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z567,Z4763,Z567,Z567⟩,⟨(R u96 Z1561 96),Z5438,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2433 112),(R Z6258 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3506,Z7234,Z3506,Z3506⟩⟩,⟨⟨Z941,Z4975,Z941,Z941⟩,⟨Z1828,Z5631,Z1828,Z1828⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R Z6532 u25 25) u89 89),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z3763,Z7532,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z162,Z4142,Z162,Z162⟩,⟨Z1181,Z5170,Z1181,Z1181⟩,⟨(R Z2158 u34 34),Z5817,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u122 Z3094 122),(R (R Z6838 u25 25) u89 89),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z349,Z4470,Z349,Z349⟩,⟨(R u32 Z1425 32),Z5299,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u13 Z2308 13),Z6054,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3327,(R (R Z7084 u25 25) u89 89),Z3327,Z3327⟩⟩,⟨⟨(R u13 Z676 13),Z4848,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1603 96),Z5501,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2477 112),(R Z6378 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3575,(R (R Z7314 u75 75) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z999,Z5020,Z999,Z999⟩,⟨Z1924,Z5670,Z1924,Z1924⟩,⟨Z2832,(R Z6666 u116 116),Z2832,Z2832⟩,⟨Z3859,(R (R Z7584 u25 25) u89 89),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4222,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1203 32),Z5201,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2189,Z5842,Z2189,Z2189⟩,⟨Z3151,(R Z6911 u116 116),Z3151,Z3151⟩⟩,⟨⟨Z404,Z4558,Z404,Z404⟩,⟨(R u13 Z1474 13),Z5362,(R u13 Z1474 13),(R u13 Z1474 13)⟩,⟨(R u48 Z2351 48),Z6124,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3394,(R (R Z7127 u25 25) u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u13 Z739 13),Z4900,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u96 Z1651 96),Z5550,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6434,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,⟨Z3654,(R (R (R Z7344 u25 25) u75 75) u89 89),Z3654,Z3654⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5056,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2010,Z5700,Z2010,Z2010⟩,⟨(R u122 (R u113 Z2921 113) 122),(R Z6725 u116 116),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩,⟨Z3878,(R (R Z7636 u25 25) u89 89),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4022,(R (R (R Z7712 u25 25) u89 89) u116 116),(R u1 Z43 1)⟩,⟨Z1122,Z5097,Z1122,Z1122⟩,⟨(R u48 Z2048 48),Z5744,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3005,Z6762,Z3005,Z3005⟩⟩,⟨⟨Z283,Z4302,Z283,Z283⟩,⟨(R (R Z1330 u25 25) u58 58),Z5253,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2236,Z5899,Z2236,Z2236⟩,⟨Z3236,Z6980,Z3236,Z3236⟩⟩,⟨⟨(R Z507 u66 66),Z4734,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1533 32),Z5409,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2405 48),Z6218,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3454,(R (R Z7204 u25 25) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z895,Z4936,Z895,Z895⟩,⟨(R (R Z1791 u33 33) u51 51),Z5585,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z6498 u25 25) u89 89),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3708,(R (R Z7501 u25 25) u89 89),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4094,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1155,Z5139,Z1155,Z1155⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5780,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3047,(R (R Z6807 u25 25) u89 89),Z3047,Z3047⟩⟩,⟨⟨Z320,Z4414,Z320,Z320⟩,⟨(R (R Z1407 u75 75) u89 89),Z5285,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2269 112),(R Z6008 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7051,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z612 u75 75),Z4775,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1575 32),Z5462,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2437 112),(R (R Z6272 u75 75) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3522,(R (R (R Z7242 u25 25) u89 89) u116 116),Z3522,Z3522⟩⟩,⟨⟨Z967,Z4994,Z967,Z967⟩,⟨(R Z1844 u34 34),Z5637,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2795,Z6588,Z2795,Z2795⟩,⟨Z3823,Z7548,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z174,Z4162,Z174,Z174⟩,⟨Z1189,Z5177,Z1189,Z1189⟩,⟨(R (R Z2162 u34 34) u58 58),Z5827,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3109,Z6884,Z3109,Z3109⟩⟩,⟨⟨Z353,Z4486,Z353,Z353⟩,⟨(R u32 Z1432 32),Z5304,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u13 Z2314 13),(R Z6078 u116 116),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3335,(R (R Z7096 u25 25) u89 89),Z3335,Z3335⟩⟩,⟨⟨(R u13 Z681 13),Z4864,(R u13 Z681 13),(R u13 Z681 13)⟩,⟨(R u96 Z1607 96),Z5516,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2481 112),Z6398,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3614,(R (R (R Z7321 u25 25) u75 75) u89 89),Z3614,Z3614⟩⟩,⟨⟨Z1017,Z5035,Z1017,Z1017⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5681,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2836,Z6694,Z2836,Z2836⟩,⟨Z3863,(R Z7599 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u101 101),Z4238,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨(R u32 Z1212 32),Z5217,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2202,Z5852,Z2202,Z2202⟩,⟨Z3156,(R (R (R Z6921 u25 25) u75 75) u89 89),Z3156,Z3156⟩⟩,⟨⟨Z459,Z4602,Z459,Z459⟩,⟨Z1501,Z5374,Z1501,Z1501⟩,⟨(R u48 Z2361 48),Z6142,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3412,Z7143,Z3412,Z3412⟩⟩,⟨⟨(R Z774 u77 77),Z4909,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1655 96),Z5562,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2614 113),(R (R Z6449 u25 25) u89 89),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3661,(R (R (R Z7351 u25 25) u75 75) u89 89),Z3661,Z3661⟩⟩,⟨⟨Z1071,Z5061,Z1071,Z1071⟩,⟨Z2022,Z5707,Z2022,Z2022⟩,⟨(R u113 Z2933 113),(R Z6732 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3882,(R (R Z7642 u25 25) u89 89),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3974,Z7671,(R u65 Z25 65)⟩,⟨Z1091,Z5066,Z1091,Z1091⟩,⟨(R Z2027 u101 101),Z5724,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R u122 Z2982 122),Z6741,(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z262,Z4258,Z262,Z262⟩,⟨(R u96 Z1229 96),Z5228,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2209,Z5859,Z2209,Z2209⟩,⟨(R Z3181 u58 58),Z6947,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z478,Z4646,Z478,Z478⟩,⟨(R Z1516 u77 77),Z5391,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2376 112),Z6168,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3433,(R Z7159 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4920,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5567,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u50 Z2639 50),Z6460,(R u50 Z2639 50),(R u50 Z2639 50)⟩,⟨Z3670,(R (R Z7384 u75 75) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4050,(R (R (R Z7721 u25 25) u89 89) u116 116),(R u1 Z92 1)⟩,⟨(R u118 Z1128 118),Z5113,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u112 Z2065 112),Z5750,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3030,(R Z6775 u75 75),Z3030,Z3030⟩⟩,⟨⟨(R Z294 u66 66),Z4342,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u122 Z1351 122),Z5259,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R Z2241 u75 75),Z5956,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3252,(R (R Z6990 u25 25) u89 89),Z3252,Z3252⟩⟩,⟨⟨Z518,Z4745,Z518,Z518⟩,⟨(R u96 Z1548 96),Z5416,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2410 48),(R Z6240 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3463,Z7215,Z3463,Z3463⟩⟩,⟨⟨(R u50 Z902 50),Z4960,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1801,Z5603,Z1801,Z1801⟩,⟨(R u118 Z2770 118),(R (R (R Z6511 u25 25) u89 89) u116 116),(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3719,Z7510,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z153,Z4114,Z153,Z153⟩,⟨Z1165,Z5146,Z1165,Z1165⟩,⟨(R Z2130 u97 97),Z5786,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3061,Z6820,Z3061,Z3061⟩⟩,⟨⟨Z336,Z4438,Z336,Z336⟩,⟨(R (R Z1412 u75 75) u89 89),Z5290,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u112 Z2280 112),Z6034,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3319,(R Z7059 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u13 Z622 13),Z4811,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1580 32),Z5486,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2465 48),Z6356,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3533,(R Z7259 u116 116),Z3533,Z3533⟩⟩,⟨⟨Z985,Z4999,Z985,Z985⟩,⟨(R u98 Z1857 98),Z5646,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6640,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3829,Z7566,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z185,Z4190,Z185,Z185⟩,⟨Z1195,Z5184,Z1195,Z1195⟩,⟨(R u98 Z2171 98),Z5833,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3134,Z6897,Z3134,Z3134⟩⟩,⟨⟨Z378,Z4506,Z378,Z378⟩,⟨(R u96 Z1450 96),Z5312,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2343 u77 77) u101 101),Z6100,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3359,Z7111,Z3359,Z3359⟩⟩,⟨⟨(R Z720 u77 77),Z4881,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1644 96),Z5529,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2487 112),(R (R Z6408 u25 25) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3619,(R Z7330 u75 75),Z3619,Z3619⟩⟩,⟨⟨(R Z1037 u116 116),Z5042,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1984,Z5691,Z1984,Z1984⟩,⟨(R Z2864 u54 54),Z6714,(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3871,Z7616,Z3871,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,Z7683,(R u65 Z31 65)⟩,⟨Z1096,Z5070,Z1096,Z1096⟩,⟨(R u48 Z2035 48),Z5731,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u122 Z2991 122),Z6750,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z267,Z4274,Z267,Z267⟩,⟨(R u96 Z1238 96),Z5234,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2217,Z5865,Z2217,Z2217⟩,⟨(R u122 Z3191 122),Z6958,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z491,Z4678,Z491,Z491⟩,⟨(R u32 Z1520 32),Z5396,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2388 112),Z6188,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3439,Z7172,Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4927,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z5575,Z1765,Z1765⟩,⟨(R u50 Z2643 50),(R Z6472 u116 116),(R u50 Z2643 50),(R u50 Z2643 50)⟩,⟨Z3682,(R (R Z7490 u25 25) u89 89),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4066,(R (R Z7732 u25 25) u89 89),(R u1 Z102 1)⟩,⟨(R u118 Z1139 118),Z5125,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2073 112),Z5767,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3034,Z6794,Z3034,Z3034⟩⟩,⟨⟨(R Z299 u66 66),Z4378,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1360,Z5264,Z1360,Z1360⟩,⟨(R u48 Z2248 48),(R Z5968 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3261,(R Z7023 u116 116),Z3261,Z3261⟩⟩,⟨⟨(R Z533 u9 9),Z4760,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1558 96),Z5432,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2430 112),(R Z6248 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3500,Z7225,Z3500,Z3500⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4972,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R Z1817 u97 97),Z5616,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u118 Z2780 118),(R (R Z6525 u25 25) u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3760,(R (R Z7518 u25 25) u89 89),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z159,Z4130,Z159,Z159⟩,⟨Z1175,Z5164,Z1175,Z1175⟩,⟨(R Z2135 u97 97),Z5813,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3078 u58 58),(R (R (R Z6833 u25 25) u89 89) u116 116),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z345,Z4454,Z345,Z345⟩,⟨(R u32 Z1419 32),Z5294,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2287 112),Z6046,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3323,(R Z7066 u75 75),Z3323,Z3323⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4842,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u96 Z1600 96),Z5492,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2474 112),Z6368,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3566,(R Z7307 u75 75),Z3566,Z3566⟩⟩,⟨⟨Z990,Z5010,Z990,Z990⟩,⟨(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),Z5661,(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53)⟩,⟨Z2822,Z6652,Z2822,Z2822⟩,⟨Z3852,(R (R Z7579 u25 25) u89 89),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4206,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1199,Z5191,Z1199,Z1199⟩,⟨(R u122 (R u98 Z2179 98) 122),Z5838,(R u122 (R u98 Z2179 98) 122),(R u122 (R u98 Z2179 98) 122)⟩,⟨Z3145,Z6905,Z3145,Z3145⟩⟩,⟨⟨Z386,Z4534,Z386,Z386⟩,⟨(R u96 Z1457 96),Z5356,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2347 u77 77) u101 101),Z6118,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3388,(R (R (R Z7122 u25 25) u89 89) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u13 Z735 13),Z4892,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u96 Z1648 96),Z5541,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2515 113),(R Z6426 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3649,(R Z7336 u75 75),Z3649,Z3649⟩⟩,⟨⟨(R Z1041 u116 116),Z5049,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1996,Z5696,Z1996,Z1996⟩,⟨(R u118 Z2870 118),Z6719,(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z3875,(R Z7622 u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4010,(R (R Z7701 u25 25) u89 89),(R u1 Z38 1)⟩,⟨(R Z1119 u54 54),Z5083,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u48 Z2044 48),Z5741,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 (R Z2997 u114 114) 122),Z6757,(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩⟩,⟨⟨Z277,Z4290,Z277,Z277⟩,⟨(R u96 Z1245 96),Z5247,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2227,Z5870,Z2227,Z2227⟩,⟨Z3222,Z6969,Z3222,Z3222⟩⟩,⟨⟨Z498,Z4706,Z498,Z498⟩,⟨(R u32 Z1530 32),Z5406,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2402 48),Z6206,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3447,(R Z7179 u75 75),Z3447,Z3447⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4932,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5580,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2647,Z6488,Z2647,Z2647⟩,⟨Z3704,Z7497,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4082,Z7781,(R u65 Z117 65)⟩,⟨Z1151,Z5136,Z1151,Z1151⟩,⟨Z2084,Z5777,Z2084,Z2084⟩,⟨Z3044,Z6804,Z3044,Z3044⟩⟩,⟨⟨Z309,Z4398,Z309,Z309⟩,⟨Z1385,Z5275,Z1385,Z1385⟩,⟨(R u48 Z2255 48),Z5982,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7046,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z588,Z4770,Z588,Z588⟩,⟨Z1572,Z5441,Z1572,Z1572⟩,⟨(R u112 Z2434 112),(R Z6260 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3515,Z7236,Z3515,Z3515⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4977,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R Z1839 u34 34),Z5632,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6574,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,⟨Z3764,(R Z7533 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z164,Z4146,Z164,Z164⟩,⟨Z1185,Z5171,Z1185,Z1185⟩,⟨(R Z2159 u58 58),Z5824,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3103 u116 116),Z6865,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z350,Z4474,Z350,Z350⟩,⟨(R u32 Z1426 32),Z5301,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u37 (R u13 Z2310 13) 37),Z6056,(R u37 (R u13 Z2310 13) 37),(R u37 (R u13 Z2310 13) 37)⟩,⟨Z3328,(R Z7089 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u13 Z677 13),Z4854,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1604 96),Z5505,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2478 112),(R Z6380 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3579,(R Z7316 u75 75),Z3579,Z3579⟩⟩,⟨⟨Z1005,Z5030,Z1005,Z1005⟩,⟨(R (R Z1950 u34 34) u54 54),Z5671,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2833,(R Z6668 u116 116),Z2833,Z2833⟩,⟨Z3860,(R (R Z7586 u25 25) u89 89),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4226,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1206 32),Z5202,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2193,Z5845,Z2193,Z2193⟩,⟨Z3152,Z6913,Z3152,Z3152⟩⟩,⟨⟨Z405,Z4586,Z405,Z405⟩,⟨(R u13 Z1476 13),Z5368,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R u48 Z2352 48),(R (R Z6126 u25 25) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3395,Z7138,Z3395,Z3395⟩⟩,⟨⟨(R u13 Z740 13),Z4903,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u96 Z1652 96),Z5551,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u50 (R u49 Z2526 49) 50),Z6436,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,⟨Z3656,(R (R (R Z7346 u25 25) u75 75) u89 89),Z3656,Z3656⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5058,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2013,Z5701,Z2013,Z2013⟩,⟨(R u122 (R u113 Z2924 113) 122),Z6727,(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩,⟨Z3879,(R (R (R Z7637 u25 25) u89 89) u116 116),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z4026,(R (R Z7714 u25 25) u89 89),Z88⟩,⟨Z1124,Z5107,Z1124,Z1124⟩,⟨(R u48 Z2050 48),Z5745,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3006,(R Z6765 u75 75),Z3006,Z3006⟩⟩,⟨⟨Z287,Z4306,Z287,Z287⟩,⟨(R Z1333 u58 58),Z5254,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R Z2237 u75 75),Z5903,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3248,(R (R Z6983 u25 25) u89 89),Z3248,Z3248⟩⟩,⟨⟨(R Z509 u66 66),Z4737,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1534 32),Z5410,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2406 48),Z6220,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3455,Z7208,Z3455,Z3455⟩⟩,⟨⟨(R u50 Z896 50),Z4940,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1796,Z5586,Z1796,Z1796⟩,⟨(R u118 (R u113 Z2714 113) 118),(R (R Z6500 u25 25) u89 89),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,⟨Z3710,Z7503,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4098,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,Z5141,Z1160,Z1160⟩,⟨Z2110,Z5781,Z2110,Z2110⟩,⟨Z3049,(R Z6812 u116 116),Z3049,Z3049⟩⟩,⟨⟨(R Z323 u5 5),Z4418,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R Z1408 u89 89),Z5286,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2273 112),Z6016,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7054 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z614 u75 75),Z4776,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1576 32),Z5471,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2457 48),(R Z6278 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3524,(R (R Z7244 u25 25) u89 89),Z3524,Z3524⟩⟩,⟨⟨Z968,Z4995,Z968,Z968⟩,⟨(R u98 Z1845 98),Z5638,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2796,Z6594,Z2796,Z2796⟩,⟨Z3824,Z7551,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z175,Z4166,Z175,Z175⟩,⟨Z1190,Z5178,Z1190,Z1190⟩,⟨(R u98 Z2164 98),Z5828,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3115,Z6889,Z3115,Z3115⟩⟩,⟨⟨Z354,Z4490,Z354,Z354⟩,⟨(R u96 Z1440 96),Z5305,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u37 (R u13 Z2315 13) 37),(R Z6080 u116 116),(R u37 (R u13 Z2315 13) 37),(R u37 (R u13 Z2315 13) 37)⟩,⟨Z3337,Z7098,Z3337,Z3337⟩⟩,⟨⟨Z697,Z4866,Z697,Z697⟩,⟨(R u96 Z1608 96),Z5519,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2482 112),Z6400,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3615,(R Z7323 u75 75),Z3615,Z3615⟩⟩,⟨⟨Z1018,Z5036,Z1018,Z1018⟩,⟨(R u98 Z1968 98),Z5684,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2837,Z6696,Z2837,Z2837⟩,⟨Z3864,Z7601,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z247,Z4242,Z247,Z247⟩,⟨(R u32 Z1215 32),Z5220,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2203,Z5855,Z2203,Z2203⟩,⟨Z3157,(R Z6923 u75 75),Z3157,Z3157⟩⟩,⟨⟨Z471,Z4618,Z471,Z471⟩,⟨Z1507,Z5379,Z1507,Z1507⟩,⟨(R u48 Z2362 48),(R Z6148 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3417,(R Z7152 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z775 u75 75),Z4910,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1656 96),Z5563,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2615 113),(R (R Z6450 u25 25) u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3663,(R (R (R Z7352 u25 25) u75 75) u89 89),Z3663,Z3663⟩⟩,⟨⟨Z1076,Z5062,Z1076,Z1076⟩,⟨Z2023,Z5712,Z2023,Z2023⟩,⟨(R u113 Z2936 113),Z6734,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3883,(R Z7654 u116 116),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26948 ok26948)
