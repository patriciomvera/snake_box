import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s37835 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7379454313390888255504) (lf 1106053) (lf 1106053)) (node (lf 129204227498123) (lf 9298122885732774887482) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535388921925) (lf 1157560357721391178) (lf 44535388921925) (lf 44535388921925)) (node (lf 942163) (lf 111057654333460) (lf 942163) (lf 942163))) (node (node (lf 112710479093899) (lf 9297942725255005323292) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879686313) (lf 9372062998708729348180) (lf 11879686313) (lf 11879686313)) (node (lf 63227757764691) (lf 7748398197666958622728) (lf 63227757764691) (lf 63227757764691)) (node (lf 8523767899) (lf 7231862351899992031258) (lf 8523767899) (lf 8523767899))) (node (node (lf 46732801155093) (lf 9150368779262130241576) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107771) (lf 1157540562351046668) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 9076545758776975998988) (lf 16711885001) (lf 16711885001)) (node (lf 3162407) (lf 9002956955159259398182) (lf 3162407) (lf 3162407))) (node (node (lf 160532187676709) (lf 9297996778346138517550) (lf 160532187676709) (lf 160532187676709)) (node (lf 8412670172896167502018) (lf 1157515274522755098) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2105561) (lf 7453250295785603809294) (lf 2105561) (lf 2105561)) (lf 3244399))) (node (node (node (lf 11208351879) (lf 9371846788543219826704) (lf 11208351879) (lf 11208351879)) (node (lf 97318390292621) (lf 9150512912042392404040) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432133) (lf 639585915219591176) (lf 14027432133) (lf 14027432133)) (node (lf 139104664330421) (lf 134150754304026) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7527046286980976582788) (lf 9298140883638609985564) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16443187381) (lf 9372081028500401651824) (lf 16443187381) (lf 16443187381)) (node (lf 64327135158293) (lf 9076743914961557405704) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754603131102) (lf 9076563780872066908186) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 3959676955) (lf 7896107275837910876200) (lf 3959676955) (lf 3959676955)) (node (lf 4228309039) (lf 1157532865903755278) (lf 4228309039) (lf 4228309039)) (node (lf 8191345281055680184474) (lf 7748542315054057996300) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3440961) (lf 9002920928561263624234) (lf 3440961) (lf 3440961))) (node (node (lf 1324087980348211239) (lf 9371873826633658515502) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 118210990497927) (lf 1157532867380150308) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 10334978068) (lf 16443547845) (lf 16443547845)) (lf 3252619))) (node (node (node (lf 110511187370117) (lf 7600770210677578252312) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941189349415) (lf 9298276015816687157320) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300559) (lf 1098953083653881864) (lf 114912858300559) (lf 114912858300559)) (node (lf 13798705064518622036022) (lf 11140923430) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 113811198828687) (lf 9371729702649489375262) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639465) (lf 765700456466169864) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 909804095509004300) (lf 1761367) (lf 1761367)) (node (lf 3416479) (lf 1107970178648178714) (lf 3416479) (lf 3416479))) (node (node (lf 15944730714125) (lf 8855419032465845207080) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564857) (lf 141298384551956) (lf 1564857) (lf 1564857)) (node (lf 16980353237) (lf 78072305057806) (lf 16980353237) (lf 16980353237)) (node (lf 3457353) (lf 9076897070334237114436) (lf 3457353) (lf 3457353))) (node (node (lf 1035927981128999046) (lf 9371864822732938641460) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259970569) (lf 1107976776456257574) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 945840589646282772) (lf 15772246187) (lf 15772246187)) (lf 3416479))) (node (node (node (lf 11476787339) (lf 7379409283991684235292) (lf 11476787339) (lf 11476787339)) (node (lf 792729753094504590) (lf 8855419053356566134862) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 7583965261) (lf 7231817306008113594376) (lf 7583965261) (lf 7583965261)) (node (lf 66528306077753) (lf 111063962566726) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 114908697059465) (lf 8043744273325080887326) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094124059) (lf 10805673996) (lf 4094124059) (lf 4094124059)) (node (lf 1108007568553951430) (lf 6051225687487578062860) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3490065) (lf 7305676356389798494246) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627843104910) (lf 9371873825534146887724) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630403) (lf 11409825834) (lf 1630403) (lf 1630403)) (node (lf 17114587343) (lf 7305604285601620901902) (lf 17114587343) (lf 17114587343)) (lf 3440993)) (node (node (lf 6789194545579406164104) (lf 9372026953419035902006) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486237360290627659) (lf 107762944901188) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8523751471) (lf 891806189405683732) (lf 8523751471) (lf 8523751471)) (lf 7600743184681767469072)))) (node (node (node (node (lf 1597579) (lf 7600833256674315042832) (lf 1597579) (lf 1597579)) (node (lf 1053944579064430763) (lf 9298140900131284402234) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12249052440094493458500) (lf 141303619682408) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 66528306159669) (lf 1098993765584617492) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 112709673787525) (lf 8043618171436002656284) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686377) (lf 9371927891819419615318) (lf 16174686377) (lf 16174686377)) (node (lf 6107619411) (lf 7453367386077380771848) (lf 6107619411) (lf 6107619411)) (node (lf 1702429936701030490) (lf 6272640667264605274138) (lf 1702429936701030490) (lf 1702429936701030490))) (node (node (lf 84628054252200188107194376) (lf 7379517376979811090472) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107381) (lf 1157560353560641548) (lf 12685107381) (lf 12685107381)) (node (lf 6107586635) (lf 765688909446594572) (lf 6107586635) (lf 6107586635)) (node (lf 3326247) (lf 7453367404769078444074) (lf 3326247) (lf 3326247))) (node (node (lf 99517145063557) (lf 9150485876150976970798) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172895966150788) (lf 1157533966220705818) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445732885817342951584) (lf 7453376396575170412558) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342703))) (node (node (node (lf 1122313) (lf 7896134284241535614992) (lf 1122313) (lf 1122313)) (node (lf 11611234469) (lf 9150539933640156676168) (lf 11611234469) (lf 11611234469)) (node (lf 14832738445) (lf 7453124191697502322696) (lf 14832738445) (lf 14832738445)) (node (lf 1135043461982617780) (lf 107763145932836) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 43433863553039) (lf 9372062967922403770396) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702859460773) (lf 141303619682337) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771155) (lf 78074720927756) (lf 134704738771155) (lf 134704738771155)) (node (lf 2105473) (lf 882790196339834906) (lf 2105473) (lf 2105473))) (node (node (lf 102815008792731) (lf 9298059825442386935848) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325111) (lf 1157536164438687758) (lf 12819325111) (lf 12819325111)) (node (lf 999919527894007962) (lf 945832894541742092) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3547567) (lf 1107978974741200938) (lf 3547567) (lf 3547567))) (node (node (lf 100617059377319) (lf 9150548926545760272430) (lf 100617059377319) (lf 100617059377319)) (node (lf 127007486173319) (lf 141298250874916) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781927) (lf 13153894420) (lf 16577781927) (lf 16577781927)) (lf 3408249))) (node (node (node (lf 110512261243017) (lf 7600842268271616311320) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228243499) (lf 9298086866831360507980) (lf 4228243499) (lf 4228243499)) (node (lf 122609439694991) (lf 91268592222216) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905775308983) (lf 108863060230186) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7600842271574581174410) (lf 9371783745845017919518) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8120639513) (lf 891801246032773128) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748167) (lf 1107962482066096140) (lf 119311441748167) (lf 119311441748167)) (node (lf 3383707) (lf 7453232293481722200100) (lf 3383707) (lf 3383707))) (node (node (lf 103914386186381) (lf 9150666016837537234984) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548473) (lf 141300532297748) (lf 1548473) (lf 1548473)) (node (lf 16980353181) (lf 91268994875406) (lf 16980353181) (lf 16980353181)) (node (lf 3195211) (lf 9002956972751445442630) (lf 3195211) (lf 3195211))) (node (node (lf 57727112241189) (lf 9371927873127721943092) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125765) (lf 1157533967294447658) (lf 119310502125765) (lf 119310502125765)) (node (lf 16980517069) (lf 747687700647411732) (lf 16980517069) (lf 16980517069)) (lf 1144021519950659638))) (node (node (node (lf 13624500363) (lf 9371657643955939688476) (lf 13624500363) (lf 13624500363)) (node (lf 3288719401) (lf 9150666037728258162766) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 9002704737087451774984) (lf 7583965201) (lf 7583965201)) (node (lf 136905775325369) (lf 135253218738246) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7674638256168252850316) (lf 9371927861033094037534) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107371) (lf 747674506507853836) (lf 12685107371) (lf 12685107371)) (node (lf 8120901717) (lf 7748326142271943819276) (lf 8120901717) (lf 8120901717)) (node (lf 3473689) (lf 7305793449980110340134) (lf 3473689) (lf 3473689))) (node (node (lf 270365) (lf 7600869301964008489006) (lf 270365) (lf 270365)) (node (lf 46734412161093) (lf 13288874054) (lf 46734412161093) (lf 46734412161093)) (node (lf 729169) (lf 9076491716680959082510) (lf 729169) (lf 729169)) (lf 3162467)) (node (node (lf 828759099802173576) (lf 9150485882748046737466) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 120410416455883) (lf 909835987185123398) (lf 120410416455883) (lf 120410416455883)) (node (lf 201218144714798) (lf 1098971775351734292) (lf 201218144714798) (lf 201218144714798)) (lf 6420169578360718196752)))) (node (node (node (node (lf 13221568645) (lf 7379481334988652527632) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 9372026955618059157562) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 630578715964833800) (lf 14027432139) (lf 14027432139)) (node (lf 68727329169461) (lf 90170288537626) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112710479093893) (lf 9371846795140289593372) (lf 112710479093893) (lf 112710479093893)) (node (lf 12483739828) (lf 9372081014206750490710) (lf 12483739828) (lf 12483739828)) (node (lf 120410953392339) (lf 7748524298456525225992) (lf 120410953392339) (lf 120410953392339)) (node (lf 2072701) (lf 747682207518474266) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320454280) (lf 7379535391378320605224) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058221) (lf 1157509776159227918) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439179) (lf 7453367388276404027404) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244331) (lf 9076680883258471776298) (lf 3244331) (lf 3244331))) (node (node (lf 125905692565637) (lf 9298077843139431333934) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468220762757857351) (lf 1157540563290570778) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1876163) (lf 9076689875064563744782) (lf 1876163) (lf 1876163)) (lf 3457393))) (node (node (node (lf 40134926082057) (lf 9371900831738748370960) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686309) (lf 9298122893429356281928) (lf 11879686309) (lf 11879686309)) (node (lf 5302214727) (lf 693629111150739464) (lf 5302214727) (lf 5302214727)) (node (lf 66528440377431) (lf 11006705700) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 113809185431691) (lf 7527046288075924013086) (lf 113809185431691) (lf 113809185431691)) (node (lf 16577405111) (lf 725157614459142152) (lf 16577405111) (lf 16577405111)) (node (lf 134704738771141) (lf 9002650696090946486284) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105599) (lf 7748524308352129875994) (lf 2105599) (lf 2105599))) (node (node (lf 102815008776331) (lf 9150512894450206359592) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819292335) (lf 1098966829294845966) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 1107962482066784268) (lf 8389369933) (lf 8389369933)) (node (lf 3260741) (lf 9002902928456405270596) (lf 3260741) (lf 3260741))) (node (node (lf 127005875314855) (lf 9371927869829187059758) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486430125394151096454) (lf 1157518573862993958) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 851988) (lf 66528037642281) (lf 66528037642281)) (lf 3506553))) (node (node (node (lf 7379454317793297612932) (lf 7822338305145354944536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318524510351) (lf 9372026965513663807564) (lf 97318524510351) (lf 97318524510351)) (node (lf 936862535504150670) (lf 111059801817096) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1144050661371592886) (lf 134151828045866) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 9346855575561) (lf 8043699237328807100446) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622839) (lf 88519813693448) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068499) (lf 93467883945996) (lf 135804653068499) (lf 135804653068499)) (node (lf 3178765) (lf 7453250307880231714852) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939724) (lf 9372062974519473537064) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515697) (lf 141303619682324) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 111060204470286) (lf 8523603999) (lf 8523603999)) (node (lf 3391821) (lf 9002956974950468698186) (lf 3391821) (lf 3391821))) (node (node (lf 89464347826477860678565896) (lf 9150485880549023481910) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455598217) (lf 93469293740074) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980222125) (lf 90166933094420) (lf 16980222125) (lf 16980222125)) (lf 981902379597906006))) (node (node (node (lf 42333143965709) (lf 6862963500321660567580) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703085) (lf 9372062995410194464846) (lf 7583703085) (lf 7583703085)) (node (lf 14027448465) (lf 7453232278088559411208) (lf 14027448465) (lf 14027448465)) (node (lf 1153058410315055288) (lf 135253487173706) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 679957) (lf 6862972514117985091624) (lf 679957) (lf 679957)) (node (lf 12819325083) (lf 765700456734605324) (lf 12819325083) (lf 12819325083)) (node (lf 8120901657) (lf 6125057699778824273932) (lf 8120901657) (lf 8120901657)) (node (lf 3522845) (lf 7453376409769309945894) (lf 3522845) (lf 3522845))) (node (node (lf 1319069) (lf 7896026214343152943150) (lf 1319069) (lf 1319069)) (node (lf 178126521466949) (lf 14094180434) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827025) (lf 7748371179367729233934) (lf 1827025) (lf 1827025)) (lf 3309923)) (node (node (lf 1342104577880981547) (lf 9371864826031473524794) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 120410282221707) (lf 141300532576326) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584161841) (lf 107759119400980) (lf 7584161841) (lf 7584161841)) (lf 7822122127965194256400)))) (node (node (node (node (lf 882795696314450053) (lf 9371729694952907980816) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11068316686594672508964) (lf 8855355999663247949896) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 112713566560397) (lf 7305541231908302716936) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104933028021) (lf 108861986488346) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7526974222789667537028) (lf 7822347314543632957468) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1523894) (lf 9298276025712291807322) (lf 1523894) (lf 1523894)) (node (lf 119861130453186) (lf 9002920909869565952008) (lf 119861130453186) (lf 119861130453186)) (node (lf 16980549853) (lf 7305676349792728727578) (lf 16980549853) (lf 16980549853))) (node (node (lf 32437673631771) (lf 9297996775047603634216) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091053) (lf 1157516373229092878) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066907) (lf 7748524300655548481548) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457325) (lf 9002902914162754109482) (lf 3457325) (lf 3457325))) (node (node (lf 1026919682362613892) (lf 8043708253324154880046) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 118211393167559) (lf 1157516374705487908) (lf 118211393167559) (lf 118211393167559)) (node (lf 128658297356482) (lf 9002956941965119864846) (lf 128658297356482) (lf 128658297356482)) (lf 3178869))) (node (node (node (lf 110510650499207) (lf 9372080975723843518480) (lf 110510650499207) (lf 110510650499207)) (node (lf 11611185293) (lf 9298140907827865796680) (lf 11611185293) (lf 11611185293)) (node (lf 6375989319) (lf 882780298318872584) (lf 6375989319) (lf 6375989319)) (node (lf 69826975260759) (lf 107763280150566) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 113811198713999) (lf 7600842271570151194654) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577388711) (lf 1157509775756574728) (lf 16577388711) (lf 16577388711)) (node (lf 1098999269854716114) (lf 747674506507747340) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3219847) (lf 945840591123136538) (lf 3219847) (lf 3219847))) (node (node (lf 981871590655615114) (lf 8043744278822639026216) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325167) (lf 1318932) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 765690004797292558) (lf 14832853197) (lf 14832853197)) (node (lf 3211591) (lf 9076707919149887209540) (lf 3211591) (lf 3211591))) (node (node (lf 127005875298439) (lf 9372062977818008420398) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259987013) (lf 1157540564095877158) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551554600) (lf 747682203089190932) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3277179))) (node (node (node (lf 10403029131) (lf 9372026936926361485336) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904783) (lf 8855401038958056620110) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 135249057988616) (lf 1712209) (lf 1712209)) (node (lf 66528440393833) (lf 115461874925636) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 79724190736521) (lf 8855364983772758523934) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416524441) (lf 1157560353292206088) (lf 12416524441) (lf 12416524441)) (node (lf 999917878962176198) (lf 115458116829196) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3326223) (lf 9076689887159191650340) (lf 3326223) (lf 3326223))) (node (node (lf 105014032031887) (lf 9371729710346070769708) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105521) (lf 11007172644) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 135249460641806) (lf 14967070879) (lf 14967070879)) (node (lf 3293523) (lf 9076897073632771997770) (lf 3293523) (lf 3293523))) (node (node (lf 97318121824393) (lf 9371873831031705026614) (lf 97318121824393) (lf 97318121824393)) (node (lf 972891882211803272) (lf 891820489163980868) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1135039063197843628) (lf 91266444738580) (lf 1135039063197843628) (lf 1135039063197843628)) (lf 5829855753602429288464))) (node (node (node (lf 1207006484530167821) (lf 9371720694350722990108) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11879702701) (lf 9150666041026793046100) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 9076545756577952743432) (lf 16174948553) (lf 16174948553)) (node (lf 8523849787) (lf 16375513192) (lf 8523849787) (lf 8523849787))) (node (node (lf 5704458261) (lf 7822203205952626606120) (lf 5704458261) (lf 5704458261)) (node (lf 1548349) (lf 891801246301208588) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 7453232280287582666764) (lf 14564384921) (lf 14564384921)) (node (lf 3195173) (lf 909818391173873702) (lf 3195173) (lf 3195173))) (node (node (lf 1315079681447624741) (lf 7600896323561772761134) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 125908377215173) (lf 16375881844) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810641) (lf 7305658328797149446158) (lf 1810641) (lf 1810641)) (lf 3309929)) (node (node (lf 102816082665643) (lf 9298086856935755857978) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634004080183119200394) (lf 111061479784522) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 958579) (lf 945864778902454292) (lf 958579) (lf 958579)) (lf 7379409277394614468624))))) (node (node (node (node (node (lf 1138821) (lf 8855193839290336739344) (lf 1138821) (lf 1138821)) (node (lf 102816082649227) (lf 9371909862027747311674) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458688581) (lf 141301337882706) (lf 51132458688581) (lf 51132458688581)) (node (lf 2007157) (lf 1098989367538040852) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835723) (lf 9371729701549977747484) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686289) (lf 9372081013107238862932) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 765686710423339016) (lf 5839167571) (lf 5839167571)) (node (lf 8523767867) (lf 7305649328194964455450) (lf 8523767867) (lf 8523767867))) (node (node (lf 46732801187861) (lf 9297942731852075089960) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 88520082128908) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 7231889365801174908940) (lf 14564270233) (lf 14564270233)) (node (lf 3211559) (lf 9076743931454231822374) (lf 3211559) (lf 3211559))) (node (node (lf 99517413531813) (lf 9371783754641110941742) (lf 99517413531813) (lf 99517413531813)) (node (lf 7822338331541218279556) (lf 1157516374034399258) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1777825) (lf 7748398200965493506062) (lf 1777825) (lf 1777825)) (lf 3260783))) (node (node (node (lf 13355835527) (lf 7822338300747308433424) (lf 13355835527) (lf 13355835527)) (node (lf 11879686315) (lf 9298086864632337252424) (lf 11879686315) (lf 11879686315)) (node (lf 114912724033677) (lf 78074452492296) (lf 114912724033677) (lf 114912724033677)) (node (lf 134705544077493) (lf 135250265948186) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1171471) (lf 9371927859933582409756) (lf 1171471) (lf 1171471)) (node (lf 12685058213) (lf 9372081032898448162936) (lf 12685058213) (lf 12685058213)) (node (lf 48933972254741) (lf 1107960283043528712) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754603131070) (lf 7305793443383040573466) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 6107160603) (lf 8043681228427855724584) (lf 6107160603) (lf 6107160603)) (node (lf 4228309023) (lf 891801246435426318) (lf 4228309023) (lf 4228309023)) (node (lf 999920078253867162) (lf 909804097522712588) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3473729) (lf 9076707904856236048426) (lf 3473729) (lf 3473729))) (node (node (lf 161631296618535) (lf 9150539919346505515054) (lf 161631296618535) (lf 161631296618535)) (node (lf 127007083520135) (lf 1157533966891794468) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443547813) (lf 11006148628) (lf 16443547813) (lf 16443547813)) (lf 3277175))) (node (node (node (lf 110512261111941) (lf 8043492068447412797464) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288719403) (lf 9372062992111659581512) (lf 3288719403) (lf 3288719403)) (node (lf 114912858267791) (lf 1107960283042840584) (lf 114912858267791) (lf 114912858267791)) (node (lf 13798732086116386258998) (lf 134151559610406) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 6420178585566483398790) (lf 8043591150937750011934) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3825639449) (lf 1157518571849728008) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470535) (lf 945832893064839180) (lf 52232641470535) (lf 52232641470535)) (node (lf 3449251) (lf 9076897047244492931098) (lf 3449251) (lf 3449251))) (node (node (lf 51129237069845) (lf 9150566937645734903848) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564849) (lf 93469293232148) (lf 1564849) (lf 1564849)) (node (lf 14832803997) (lf 1107963581577723918) (lf 14832803997) (lf 14832803997)) (node (lf 3490121) (lf 7748542346939895201862) (lf 3490121) (lf 3490121))) (node (node (lf 1035927981531652230) (lf 9371873829932193398836) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99135754527527676485877768) (lf 1157560355305472038) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16980467917) (lf 84669374873620) (lf 16980467917) (lf 16980467917)) (lf 3473789))) (node (node (node (lf 13624270987) (lf 7600770212876601507868) (lf 13624270987) (lf 13624270987)) (node (lf 855780697969082510) (lf 9150566958536455831630) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 5436448785) (lf 7305604282303086018568) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955258445950943288) (lf 115462009143366) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 114910844559503) (lf 8855419026968287068190) (lf 114910844559503) (lf 114910844559503)) (node (lf 4228341803) (lf 1157509776025010188) (lf 4228341803) (lf 4228341803)) (node (lf 5973401685) (lf 6125012663782550487052) (lf 5973401685) (lf 5973401685)) (node (lf 3522833) (lf 7453250308979743342630) (lf 3522833) (lf 3522833))) (node (node (lf 999903581619609742) (lf 9371927868729675431980) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1663171) (lf 17248370730) (lf 1663171) (lf 1663171)) (node (lf 14966972575) (lf 7748326143371455447054) (lf 14966972575) (lf 14966972575)) (lf 3473761)) (node (node (lf 828759099802173604) (lf 9372062982216054931510) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 181424653697099) (lf 141300398358596) (lf 181424653697099) (lf 181424653697099)) (node (lf 7583948847) (lf 909820588183601172) (lf 7583948847) (lf 7583948847)) (lf 7822104113566684741648)))) (node (node (node (node (lf 106661890015364) (lf 7822194185559232315408) (lf 106661890015364) (lf 106661890015364)) (node (lf 1053937981860438154) (lf 9371927876426256826426) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12249052440094493458444) (lf 135250735710312) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68727597867093) (lf 1108000964973576212) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95118293082253) (lf 9297996768450533867548) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686353) (lf 9150666042126304673878) (lf 16174686353) (lf 16174686353)) (node (lf 7718232147) (lf 7748515291257270468616) (lf 7718232147) (lf 7718232147)) (node (lf 1702429936701030458) (lf 7231871359099246788634) (lf 1702429936701030458) (lf 1702429936701030458))) (node (node (lf 101165808427144) (lf 8855256902879259574312) (lf 101165808427144) (lf 101165808427144)) (node (lf 12685107373) (lf 141296773791758) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 9002776796880513089548) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424553) (lf 7748515309948968140842) (lf 3424553) (lf 3424553))) (node (node (lf 125906229469349) (lf 9371846805035894243374) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 1157536165243994138) (lf 1630279) (lf 1630279)) (node (lf 2900082) (lf 7748524301755060109326) (lf 2900082) (lf 2900082)) (lf 3375473))) (node (node (node (lf 22541666230281) (lf 8855364976076177129488) (lf 22541666230281) (lf 22541666230281)) (node (lf 12684992683) (lf 8043744296414825070664) (lf 12684992683) (lf 12684992683)) (node (lf 8117504253868195217548) (lf 7748272096877392019464) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117027413064843444) (lf 108862657576996) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 43433863667727) (lf 9372080982320913285148) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098981675520925860) (lf 141303753916449) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 121510330785989) (lf 6124958620587021942796) (lf 121510330785989) (lf 121510330785989)) (node (lf 1056893) (lf 9002893898167406329882) (lf 1056893) (lf 1056893))) (node (node (lf 120407194837147) (lf 9371846801737359360040) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 1157540562485264398) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 9002956940865608237068) (lf 8389369947) (lf 8389369947)) (node (lf 3178821) (lf 9076897056040585953322) (lf 3178821) (lf 3178821))) (node (node (lf 96218610196615) (lf 9371909855430677545006) (lf 96218610196615) (lf 96218610196615)) (node (lf 127008023044231) (lf 1157559255659610148) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 13288128532) (lf 15503777959) (lf 15503777959)) (lf 3424633))) (node (node (node (lf 6198790635083801870468) (lf 9371729699350954491928) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154468879) (lf 9371873843126332932172) (lf 3154468879) (lf 3154468879)) (node (lf 122609439662223) (lf 93467615510536) (lf 122609439662223) (lf 122609439662223)) (node (lf 135805189939383) (lf 111062083518506) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7600842271574581174406) (lf 7600959365160463040542) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639157) (lf 1157533965012746248) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415315) (lf 84671790792716) (lf 135804250415315) (lf 135804250415315)) (node (lf 3178761) (lf 7748380198661611896868) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230797) (lf 9298239969427482083368) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548465) (lf 141300800765972) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 93468018163726) (lf 6376087583) (lf 6376087583)) (node (lf 3244363) (lf 9076743949046417866822) (lf 3244363) (lf 3244363))) (node (node (lf 57727112241161) (lf 9372026952319524274228) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 909820594022334506) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980517037) (lf 765702099425329172) (lf 16980517037) (lf 16980517037)) (lf 981894683016511560))) (node (node (node (lf 7453250302387237781643) (lf 6641584557038233780252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719377) (lf 9298239990318203011150) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 9076491713382424199176) (lf 14027448525) (lf 14027448525)) (node (lf 136905641107641) (lf 115462277578826) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7674638256168252850312) (lf 9298239963929923944478) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107355) (lf 747686058225090572) (lf 12685107355) (lf 12685107355)) (node (lf 5973385241) (lf 693631315408535564) (lf 5973385241) (lf 5973385241)) (node (lf 3490073) (lf 7748515307749944885286) (lf 3490073) (lf 3490073))) (node (node (lf 270361) (lf 7822230230848925761582) (lf 270361) (lf 270361)) (node (lf 1459212463857270853) (lf 17248600134) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 106390194915959185433296928) (lf 6125057700878335901710) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195235)) (node (node (lf 828759099802157192) (lf 9298059835337991585850) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 129206509478091) (lf 1157536168196784198) (lf 129206509478091) (lf 129206509478091)) (node (lf 201219084238894) (lf 1107978974740693012) (lf 201219084238894) (lf 201219084238894)) (lf 6862891436130552741904)))) (node (node (node (node (lf 11074117765) (lf 7600842263873569800208) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 9298276008120105762874) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 76974940848136) (lf 114912724082829) (lf 114912724082829)) (node (lf 13724918087124272185396) (lf 91269800181786) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 112711552835717) (lf 7822338307344378200092) (lf 112711552835717) (lf 112711552835717)) (node (lf 12483739828) (lf 9150666044325327929434) (lf 12483739828) (lf 12483739828)) (node (lf 981902380739748034) (lf 891787499989942280) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 8389566557) (lf 9002758790178584969242) (lf 8389566557) (lf 8389566557))) (node (node (lf 972878685320454280) (lf 8043618178033072422952) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058205) (lf 738678859104550926) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439131) (lf 7748515293456293724172) (lf 121510733439131) (lf 121510733439131)) (node (lf 3309867) (lf 7453376411968333201450) (lf 3309867) (lf 3309867))) (node (node (lf 810742502202318980) (lf 9371864819434403758126) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 179225630408775) (lf 141297579786266) (lf 179225630408775) (lf 179225630408775)) (node (lf 1925351) (lf 909805197034340366) (lf 1925351) (lf 1925351)) (lf 3482023))) (node (node (node (lf 1188989886728896521) (lf 9371927853336512643088) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879686285) (lf 9371909869724328706120) (lf 11879686285) (lf 11879686285)) (node (lf 43435743043599) (lf 738665108095533064) (lf 43435743043599) (lf 43435743043599)) (node (lf 69827109511255) (lf 134151425392676) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 113809185431687) (lf 7600833264370896437278) (lf 113809185431687) (lf 113809185431687)) (node (lf 135802102669479) (lf 1157503178686709768) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 9076437672385918910476) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105597) (lf 891797395594592282) (lf 2105597) (lf 2105597))) (node (node (lf 120409073901723) (lf 9298086847040151207976) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 1157559254183215118) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 9076897039547911536652) (lf 6241755165) (lf 6241755165)) (node (lf 3293509) (lf 9076689904751377694788) (lf 3293509) (lf 3293509))) (node (node (lf 127004935774343) (lf 9150666020136072118318) (lf 127004935774343) (lf 127004935774343)) (node (lf 8486466154191170060422) (lf 1157532867514368038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129453998121) (lf 16375513108) (lf 62129453998121) (lf 62129453998121)) (lf 3187075))) (node (node (node (lf 7379454317793767399558) (lf 9371864807339775852568) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318524477583) (lf 9372062994310682837068) (lf 97318524477583) (lf 97318524477583)) (node (lf 999913480378728590) (lf 115457848393736) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1117028512710705334) (lf 135251339690026) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 82209907429036952849072140) (lf 7822347315643144585246) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 141296371826696) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 107761535320076) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293453) (lf 765702103586127908) (lf 3293453) (lf 3293453))) (node (node (lf 990895282853224588) (lf 9372080988917983051816) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515681) (lf 141303753916436) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 115458251046926) (lf 14967070935) (lf 14967070935)) (node (lf 3490125) (lf 9076743951245441122378) (lf 3490125) (lf 3490125))) (node (node (lf 97318121824421) (lf 9371846809433940754486) (lf 97318121824421) (lf 97318121824421)) (node (lf 972891882211819716) (lf 141298653528106) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1135039063198040268) (lf 765703198936973332) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 1144034165206794330))) (node (node (node (lf 42334217707533) (lf 7822194192156302082076) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288670225) (lf 9372081009808703979598) (lf 3288670225) (lf 3288670225)) (node (lf 14027432137) (lf 7748380183268449107976) (lf 14027432137) (lf 14027432137)) (node (lf 1153058410180837560) (lf 14093713490) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 679963) (lf 7379481348182792060968) (lf 679963) (lf 679963)) (node (lf 105015911211163) (lf 1157518572118163468) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384981) (lf 6272640659568023879692) (lf 14564384981) (lf 14564384981)) (node (lf 3359007) (lf 7748524314949199642662) (lf 3359007) (lf 3359007))) (node (node (lf 1319065) (lf 9150404811357684154414) (lf 1319065) (lf 1319065)) (node (lf 117111747322053) (lf 17248698450) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105567) (lf 738668411193950222) (lf 2105567) (lf 2105567)) (lf 3342691)) (node (node (lf 163830319906859) (lf 7896134307331279798330) (lf 163830319906859) (lf 163830319906859)) (node (lf 129206375243915) (lf 1157559257941311558) (lf 129206375243915) (lf 129206375243915)) (node (lf 13577380161131920359472) (lf 1098986069003108372) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 9371648630159615164432)))) (node (node (node (node (lf 9597689991) (lf 7822230214356251344912) (lf 9597689991) (lf 9597689991)) (node (lf 11068316686594672508940) (lf 9371864833728054919240) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14832738507) (lf 7748263089678137262088) (lf 14832738507) (lf 14832738507)) (node (lf 136905641205941) (lf 111061009776666) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7527046280383705464964) (lf 9371873816738053865500) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 9372063002007264231514) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 9076707886164538376200) (lf 1744981) (lf 1744981)) (node (lf 16980549821) (lf 7748398207562563272730) (lf 16980549821) (lf 16980549821))) (node (node (lf 50029859676187) (lf 9371783751342576058408) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091037) (lf 765700456868823054) (lf 16980091037) (lf 16980091037)) (node (lf 122610245001371) (lf 891789699013197836) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506477) (lf 9076689890457726533674) (lf 3506477) (lf 3506477))) (node (node (lf 1026919682631049348) (lf 8855364992568851546158) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127007486189767) (lf 765702107411333156) (lf 127007486189767) (lf 127007486189767)) (node (lf 2007269) (lf 9076743918260092289038) (lf 2007269) (lf 2007269)) (lf 3195253))) (node (node (node (lf 110512261111943) (lf 8043483061248158040088) (lf 110512261111943) (lf 110512261111943)) (node (lf 12684992653) (lf 9371927884122838220872) (lf 12684992653) (lf 12684992653)) (node (lf 5302181903) (lf 891787497707831304) (lf 5302181903) (lf 5302181903)) (node (lf 69826975031351) (lf 108862791794726) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 96217938911371) (lf 7822203200455068467230) (lf 96217938911371) (lf 96217938911371)) (node (lf 1107989974287311014) (lf 1157515273314795528) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1098997070630109380) (lf 765688905285664780) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3252619) (lf 9002956948562189631514) (lf 3252619) (lf 3252619))) (node (node (lf 981886983952629915) (lf 8855401018067335692328) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 466993) (lf 2105364) (lf 466993) (lf 466993)) (node (lf 16980353243) (lf 882783596853755918) (lf 16980353243) (lf 16980353243)) (node (lf 3227975) (lf 945863680867319876) (lf 3227975) (lf 3227975))) (node (node (lf 819750800968704134) (lf 9372080992216517935150) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 40136939708425) (lf 141298385092646) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621361843598065704) (lf 765696601867108372) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3309947))) (node (node (node (lf 11476770955) (lf 9372080980121890029592) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 9150548944137946316878) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465229) (lf 6051225685288554807304) (lf 5436465229) (lf 5436465229)) (node (lf 66528440393817) (lf 13154189380) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 97316511015053) (lf 9150512888952648220702) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622825) (lf 725157614727577612) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568621101266) (lf 9396092940) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3408145) (lf 909817291662245924) (lf 3408145) (lf 3408145))) (node (node (lf 122606218076303) (lf 9371765739143089799212) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105505) (lf 17248321572) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 6051225688587089690638) (lf 14967038159) (lf 14967038159)) (node (lf 3424599) (lf 1098993765584797778) (lf 3424599) (lf 3424599))) (node (node (lf 101716168335497) (lf 9371900852629469298742) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 1157533969039278148) (lf 1663051) (lf 1663051)) (node (lf 1135035764260307116) (lf 1098969576328445972) (lf 1135035764260307116) (lf 1135035764260307116)) (lf 6346364587667236257808))) (node (node (node (lf 95117487743115) (lf 7379481341585722294300) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702697) (lf 9298239993616737894484) (lf 11879702697) (lf 11879702697)) (node (lf 14027399313) (lf 7231889363602151653384) (lf 14027399313) (lf 14027399313)) (node (lf 8389550171) (lf 16509747304) (lf 8389550171) (lf 8389550171))) (node (node (lf 5704491029) (lf 7895990182247599030312) (lf 5704491029) (lf 5704491029)) (node (lf 4094124085) (lf 1157533965281181708) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 7748380185467472363532) (lf 14564368585) (lf 14564368585)) (node (lf 3227941) (lf 9002920926362240368678) (lf 3227941) (lf 3227941))) (node (node (lf 1315079681447624741) (lf 8043618181331607306286) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111478853765) (lf 17248977012) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105565) (lf 7453232281387094294542) (lf 2105565) (lf 2105565)) (lf 3342697)) (node (node (lf 96218878664843) (lf 9371873833230728282170) (lf 96218878664843) (lf 96218878664843)) (node (lf 8634058123378647646346) (lf 141300801011786) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679251) (lf 1098987168514752532) (lf 7852679251) (lf 7852679251)) (lf 7895918111459421437968))))) (node (node (node (node (node (lf 1138823) (lf 9371702673355143708688) (lf 1138823) (lf 1138823)) (node (lf 129205167055019) (lf 8855419042361449857082) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 1157559258746617938) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867123) (lf 1107996566926999572) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 86321394720901) (lf 7822230220953321111580) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174686381) (lf 9150566962934502342742) (lf 16174686381) (lf 16174686381)) (node (lf 6107603027) (lf 9076563770976462258184) (lf 6107603027) (lf 6107603027)) (node (lf 8523571259) (lf 7748371185964799000602) (lf 8523571259) (lf 8523571259))) (node (node (lf 10330573028833030774804) (lf 9371729708147047514152) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107757) (lf 141296640262156) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 7305676342096147333132) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 1107976775717945382) (lf 3227943) (lf 3227943))) (node (node (lf 95119098552453) (lf 7600959373956556062766) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412634141899923931268) (lf 1157518573057687578) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105553) (lf 9076563774274997141518) (lf 2105553) (lf 2105553)) (lf 3285391))) (node (node (node (lf 13356032135) (lf 9371864802941729341456) (lf 13356032135) (lf 13356032135)) (node (lf 103915460059301) (lf 9371873840927309676616) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432077) (lf 6051171642093026263048) (lf 14027432077) (lf 14027432077)) (node (lf 1135043461982748884) (lf 91270471270436) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 25840603766799) (lf 9298239962830412316700) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443220149) (lf 88520082333708) (lf 16443220149) (lf 16443220149)) (node (lf 64327135043605) (lf 9076897037348888281096) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153061708849987774) (lf 7453367395972985421850) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 50031738740763) (lf 8855337967672552390696) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228243487) (lf 1157533965415399438) (lf 4228243487) (lf 4228243487)) (node (lf 999920078253801626) (lf 9002920912068589207564) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3506497) (lf 945849387216158762) (lf 3506497) (lf 3506497))) (node (node (lf 161631833489447) (lf 9298113871936450363438) (lf 161631833489447) (lf 161631833489447)) (node (lf 127008023109831) (lf 1157536165915082788) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369543845) (lf 11140382740) (lf 15369543845) (lf 15369543845)) (lf 3309943))) (node (node (node (lf 110511187435657) (lf 6641584554839210524696) (lf 110511187435657) (lf 110511187435657)) (node (lf 25841409253391) (lf 9372081006510169096264) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439695047) (lf 84671522357256) (lf 122609439695047) (lf 122609439695047)) (node (lf 140204444672215) (lf 135251071254566) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7600770206283894702214) (lf 8043600158137004769310) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8120639541) (lf 882794046778015752) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003847) (lf 76972793430028) (lf 65426781003847) (lf 65426781003847)) (node (lf 3482023) (lf 7231871364596804927524) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736280076) (lf 9298140890235679752232) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 141298653020180) (lf 1564833) (lf 1564833)) (node (lf 16980353229) (lf 84671925010446) (lf 16980353229) (lf 16980353229)) (node (lf 3539273) (lf 909835983359918150) (lf 3539273) (lf 3539273))) (node (node (lf 1384489) (lf 9150539922645040398388) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 1157532867782803498) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16980467885) (lf 1098962979258581012) (lf 16980467885) (lf 16980467885)) (lf 3383707))) (node (node (node (lf 11476885643) (lf 7822131141761518780444) (lf 11476885643) (lf 11476885643)) (node (lf 855780697969049742) (lf 9298140911126400680014) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965257) (lf 7748326140072920563720) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955258445950812216) (lf 13288407110) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 97316510998665) (lf 9150566932148176764958) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228341787) (lf 738678858970333196) (lf 4228341787) (lf 4228341787)) (node (lf 8120901719) (lf 7231817308207136849932) (lf 8120901719) (lf 8120901719)) (node (lf 3408153) (lf 7748398214159633039398) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 9372026947921477763116) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 13154656324) (lf 1728707) (lf 1728707)) (node (lf 761945) (lf 693632414920163342) (lf 761945) (lf 761945)) (lf 3514795)) (node (node (lf 792726454291169416) (lf 9372080996614564446262) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 181425459003467) (lf 1157559257807093828) (lf 181425459003467) (lf 181425459003467)) (node (lf 8523472943) (lf 945849385739436052) (lf 8523472943) (lf 8523472943)) (lf 9371630615761105649680)))) (node (node (node (node (lf 9463472261) (lf 8043555114444149587984) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578930204810) (lf 9150666026733141884986) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12249052440094493409292) (lf 141303753916520) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 68727597867061) (lf 135247849914388) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112711552868493) (lf 9371783744745506291740) (lf 112711552868493) (lf 112711552868493)) (node (lf 8855234388183685070992) (lf 9298276023513268551766) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7718264915) (lf 9076680864566774104072) (lf 7718264915) (lf 7718264915)) (node (lf 1702428836518117434) (lf 7305658335394219212826) (lf 1702428836518117434) (lf 1702428836518117434))) (node (node (lf 118757994471560) (lf 9150404808059149271080) (lf 118757994471560) (lf 118757994471560)) (node (lf 12685107357) (lf 10805690382) (lf 12685107357) (lf 12685107357)) (node (lf 6107586587) (lf 9076563773175485513740) (lf 6107586587) (lf 6107586587)) (node (lf 3162411) (lf 882798992432857130) (lf 3162411) (lf 3162411))) (node (node (lf 99517413499013) (lf 8855355985369596788782) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 945840589646340122) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892581) (lf 891790798524825614) (lf 1892581) (lf 1892581)) (lf 3408241))) (node (node (node (lf 40133852274697) (lf 9150512881256066826256) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234445) (lf 8855401035659521736776) (lf 11611234445) (lf 11611234445)) (node (lf 1695823) (lf 9076437670186895654920) (lf 1695823) (lf 1695823)) (node (lf 1135041811574325428) (lf 111061680865316) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1216014783430656015) (lf 7379454321087469649950) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1499191) (lf 725156514947497992) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 7748272099076415275020) (lf 134705007206611) (lf 134705007206611)) (node (lf 1056889) (lf 9076680874462378754074) (lf 1056889) (lf 1056889))) (node (node (lf 102814874558603) (lf 9371864816135868874792) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325087) (lf 88520216346638) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 9076743917160580661260) (lf 8389369941) (lf 8389369941)) (node (lf 3195205) (lf 7453376426261984362564) (lf 3195205) (lf 3195205))) (node (node (lf 127005338443943) (lf 8855419035764380090414) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489772093634) (lf 1157560355171254308) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 135255433986214) (lf 13556596756) (lf 135255433986214) (lf 135255433986214)) (lf 3449251))) (node (node (node (lf 7379382255801213173892) (lf 7822230218754297856024) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154436111) (lf 9371900864724097204300) (lf 3154436111) (lf 3154436111)) (node (lf 999913480378728646) (lf 107761266884616) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1144050661371723990) (lf 115460130095146) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 7600842271574514024582) (lf 8043681222930297585694) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416639145) (lf 909815644542287880) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415303) (lf 90169349013516) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293449) (lf 9076545771971115532324) (lf 3293449) (lf 3293449))) (node (node (lf 121508719730843) (lf 9372026945722454507560) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548449) (lf 141301337702420) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 107761669537806) (lf 8523604055) (lf 8523604055)) (node (lf 3293515) (lf 9076897071433748742214) (lf 3293515) (lf 3293515))) (node (node (lf 57727112224777) (lf 9372080995515052818484) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 1157536166317735978) (lf 114912455614601) (lf 114912455614601)) (node (lf 16174915757) (lf 891802890870751252) (lf 16174915757) (lf 16174915757)) (lf 1144026468625399884))) (node (node (node (lf 1155085) (lf 7379454319987958022172) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 9372026966613175435342) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 7231871349203642138632) (lf 14027448521) (lf 14027448521)) (node (lf 1153058410315284696) (lf 13556842570) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 7674638256168252833928) (lf 9372026940224896368670) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103916399583387) (lf 747674512614801420) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901705) (lf 9002704739286475030540) (lf 8120901705) (lf 8120901705)) (node (lf 3375389) (lf 9002893904764476096550) (lf 3375389) (lf 3375389))) (node (node (lf 270353) (lf 9371756733043346669614) (lf 270353) (lf 270353)) (node (lf 178125984563269) (lf 13557309514) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827037) (lf 6272631653468280750094) (lf 1827037) (lf 1827037)) (lf 3228003)) (node (node (lf 1400875) (lf 9371846811632964010042) (lf 1400875) (lf 1400875)) (node (lf 113813212455051) (lf 1157540566243360838) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974385) (lf 909834881834975252) (lf 1974385) (lf 1974385)) (lf 7379400270195359711248)))) (node (node (node (node (lf 13221601413) (lf 7822203192758487072784) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 9372062984415078187066) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849541) (lf 5682227753418909384712) (lf 121509793849541) (lf 121509793849541)) (node (lf 13724936101522781667380) (lf 93468823470106) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 112711552966797) (lf 8043699236229295472668) (lf 112711552966797) (lf 112711552966797)) (node (lf 1491124) (lf 9298239996915272777818) (lf 1491124) (lf 1491124)) (node (lf 117661972979906) (lf 9076689871766028861448) (lf 117661972979906) (lf 117661972979906)) (node (lf 8389566525) (lf 9076545766473557393434) (lf 8389566525) (lf 8389566525))) (node (node (lf 1269787) (lf 8855274917277769089064) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 1157515273717448718) (lf 16980091061) (lf 16980091061)) (node (lf 121510733373595) (lf 9002893890470824935436) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326251) (lf 7748524317148222898218) (lf 3326251) (lf 3326251))) (node (node (lf 1026919682631073957) (lf 7822347324439237607470) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 179226167279687) (lf 1157559254988521498) (lf 179226167279687) (lf 179226167279687)) (node (lf 1892547) (lf 9076707889463073259534) (lf 1892547) (lf 1892547)) (lf 3506545))) (node (node (node (lf 1188989886728962057) (lf 9372026932528314974224) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 103915460010125) (lf 8855419050058031251528) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 747672307484491784) (lf 6375989323) (lf 6375989323)) (node (lf 69827109511223) (lf 135250937036836) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 96217938927759) (lf 8043555122140730982430) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819292327) (lf 141296371138568) (lf 12819292327) (lf 12819292327)) (node (lf 9003002018649834406084) (lf 9395404812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105593) (lf 9002902905366661087258) (lf 2105593) (lf 2105593))) (node (node (lf 120409073868939) (lf 9371873823335123632168) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325175) (lf 1107974028549603342) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 9529622542) (lf 8389369885) (lf 8389369885)) (node (lf 3342661) (lf 7748542345840383574084) (lf 3342661) (lf 3342661))) (node (node (lf 100617059360903) (lf 9298239972726016966702) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466157489704943750) (lf 1157533967026012198) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500509225) (lf 16509747220) (lf 66527500509225) (lf 66527500509225)) (lf 3219847))) (node (node (node (lf 7379454317793767399556) (lf 7822347312344609701912) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 105015105904807) (lf 9372081008709192351820) (lf 105015105904807) (lf 105015105904807)) (node (lf 999913480378695822) (lf 9127657480) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1144050110474928310) (lf 108864805060676) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 82209907429036952849072136) (lf 7896134291938117009438) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 1098966828892192776) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 108861046964236) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244303) (lf 9002776810074652622884) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 7600842279266732589100) (lf 1302559) (lf 1302559)) (node (lf 2105529) (lf 10805788698) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 9530310670) (lf 14967070927) (lf 14967070927)) (node (lf 3539277) (lf 1098989367538286666) (lf 3539277) (lf 3539277))) (node (node (lf 101716168335525) (lf 7896134305132256542774) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 1157559256062263338) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1135039063198040236) (lf 882796790993436692) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 1144046259834699888))) (node (node (node (lf 42334217805837) (lf 8043555121041219354652) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703081) (lf 8855419056655101018196) (lf 7583703081) (lf 7583703081)) (node (lf 16174948557) (lf 747672311913824264) (lf 16174948557) (lf 16174948557)) (node (lf 8523849843) (lf 134154512400466) (lf 8523849843) (lf 8523849843))) (node (node (lf 1946361877) (lf 7527055300772736909352) (lf 1946361877) (lf 1946361877)) (node (lf 12550758555) (lf 882794047046451212) (lf 12550758555) (lf 12550758555)) (node (lf 14564384969) (lf 7231871351402665394188) (lf 14564384969) (lf 14564384969)) (node (lf 3473695) (lf 9076689888258703278118) (lf 3473695) (lf 3473695))) (node (node (lf 1319057) (lf 9371765740242601426990) (lf 1319057) (lf 1319057)) (node (lf 125907840344261) (lf 1319016) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826977) (lf 6272640660667535507470) (lf 1826977) (lf 1826977)) (lf 3178857)) (node (node (lf 163831125213227) (lf 8043708259921224646714) (lf 163831125213227) (lf 163831125213227)) (node (lf 8634058124478226456770) (lf 1157560357452955718) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 140753663295664) (lf 1107993268392067092) (lf 140753663295664) (lf 140753663295664)) (lf 6198817656675055681552)))) (node (node (node (node (lf 11208302727) (lf 9371765723749927010320) (lf 11208302727) (lf 11208302727)) (node (lf 11068316686594672459788) (lf 8043708267617806041160) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121509793849485) (lf 630578721601978376) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905641074869) (lf 115459056353306) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7527046286980976582794) (lf 8855419025868775440412) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64324987297813) (lf 9298276037806919712880) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 945830695518486536) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153060609204125884) (lf 765696606027989018) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6107144219) (lf 7600959370658021179432) (lf 6107144219) (lf 6107144219)) (node (lf 4228341807) (lf 1157518572252381198) (lf 4228341807) (lf 4228341807)) (node (lf 120410684874907) (lf 9002902897670079692812) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 7748542331546732412970) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 9150512897748741242926) (lf 1368103) (lf 1368103)) (node (lf 113812943986823) (lf 1157518573728776228) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876165) (lf 1107963581578412046) (lf 1876165) (lf 1876165)) (lf 3162487))) (node (node (node (lf 92918464454789) (lf 9371648634557661675544) (lf 92918464454789) (lf 92918464454789)) (node (lf 6936768500368374268044) (lf 9298239987019668127816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989263) (lf 945830694041583624) (lf 6375989263) (lf 6375989263)) (node (lf 13798732086666477846614) (lf 111061815083046) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 113810124955787) (lf 8855220868584682405918) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825655833) (lf 747686057956655112) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269653364932) (lf 882782497342128140) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3318163) (lf 9076743924857162055706) (lf 3318163) (lf 3318163))) (node (node (lf 981886983818403978) (lf 9150548923247225389096) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 96718788214909369626001440) (lf 90170758299668) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853149) (lf 909805195020632078) (lf 14832853149) (lf 14832853149)) (node (lf 3293511) (lf 9002956971651933814852) (lf 3293511) (lf 3293511))) (node (node (lf 1035927981531660455) (lf 9371765743541136310324) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259986953) (lf 1157559255793827878) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925323) (lf 882790193923571732) (lf 1925323) (lf 1925323)) (lf 3342715))) (node (node (node (lf 13624254603) (lf 6346391615862070296604) (lf 13624254603) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 9298122896727891165262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965263) (lf 6125012661583527231496) (lf 7583965263) (lf 7583965263)) (node (lf 66528440393785) (lf 134153572876356) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 114908697059469) (lf 9371873817837565493278) (lf 114908697059469) (lf 114908697059469)) (node (lf 9150418326558640242840) (lf 1157503178955145228) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1108004270019068102) (lf 134149814779916) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3440913) (lf 9076707901557701165092) (lf 3440913) (lf 3440913))) (node (node (lf 855771900802187406) (lf 9371783753541599313964) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 9445588753034933305504) (lf 11141390374) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 6125012664882062114830) (lf 17114587351) (lf 17114587351)) (node (lf 3318163) (lf 1108000964973756498) (lf 3318163) (lf 3318163))) (node (node (lf 97318121808009) (lf 9371927874227233570870) (lf 97318121808009) (lf 97318121808009)) (node (lf 50033081294923) (lf 1157536168062566468) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039062795190444) (lf 1107976775717404692) (lf 1135039062795190444) (lf 1135039062795190444)) (lf 6420151563962208682000))) (node (node (node (lf 112709673787531) (lf 7600842270470639566876) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702673) (lf 9372026969911710318676) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 7305676339897124077576) (lf 16174948497) (lf 16174948497)) (node (lf 8389550139) (lf 135256305746036) (lf 8389550139) (lf 8389550139))) (node (node (lf 29139004497941) (lf 8043564134837543878696) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124077) (lf 1157536164304470028) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 747674510937079820) (lf 16711885013) (lf 16711885013)) (node (lf 3309861) (lf 9076707902657212792870) (lf 3309861) (lf 3309861))) (node (node (lf 160531650773029) (lf 8855274920576303972398) (lf 160531650773029) (lf 160531650773029)) (node (lf 125908377247941) (lf 16510099574) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810593) (lf 7231889366900686536718) (lf 1810593) (lf 1810593)) (lf 3162479)) (node (node (lf 102815948431499) (lf 8043744288718243676218) (lf 102815948431499) (lf 102815948431499)) (node (lf 8634058124478159274122) (lf 1157559258209747018) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974963) (lf 1107994367903711252) (lf 974963) (lf 974963)) (lf 8043492064049366286352))))) (node (node (node (node (node (lf 1597575) (lf 6420241635954756255760) (lf 1597575) (lf 1597575)) (node (lf 837765199746654346) (lf 9150566947541339553850) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 51132458688525) (lf 1157560358258262098) (lf 51132458688525) (lf 51132458688525)) (node (lf 66528306159701) (lf 115455700910100) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 95117487743109) (lf 9371765730346996776988) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879653521) (lf 9298140915524447191126) (lf 11879653521) (lf 11879653521)) (node (lf 7718215763) (lf 7305793433487435923464) (lf 7718215763) (lf 7718215763)) (node (lf 7718264891) (lf 738675008263716890) (lf 7718264891) (lf 7718264891))) (node (node (lf 10330573028833030774792) (lf 7822230227550390878248) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107741) (lf 1157559254048997388) (lf 8389107741) (lf 8389107741)) (node (lf 6376087627) (lf 7748398199865981878284) (lf 6376087627) (lf 6376087627)) (node (lf 3309863) (lf 9076897053841562697766) (lf 3309863) (lf 3309863))) (node (node (lf 125905692598437) (lf 8855337970971087274030) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 1157532866709061658) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1712289) (lf 7748515294555805351950) (lf 1712289) (lf 1712289)) (lf 3309935))) (node (node (node (lf 891803995215036551) (lf 7822347307946563190800) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 95119232770189) (lf 8855392028460266979400) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758931085) (lf 6272532570977943535624) (lf 13758931085) (lf 13758931085)) (node (lf 1135043461982748852) (lf 93469494558756) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 43432789811215) (lf 9372026939125384740892) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443154597) (lf 17247830049) (lf 16443154597) (lf 16443154597)) (node (lf 119311307530437) (lf 639588114242846732) (lf 119311307530437) (lf 119311307530437)) (node (lf 140754602934462) (lf 7748515301152875118618) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 6107389979) (lf 9150485872852442087464) (lf 6107389979) (lf 6107389979)) (node (lf 8523341855) (lf 909815644944941070) (lf 8523341855) (lf 8523341855)) (node (lf 990912328639266970) (lf 9076707888363561631756) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522881) (lf 9076743933653255077930) (lf 3522881) (lf 3522881))) (node (node (lf 161631833538599) (lf 8855401021365870575662) (lf 161631833538599) (lf 161631833538599)) (node (lf 118211393151111) (lf 1157540563961659428) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 11408850964) (lf 16577781959) (lf 16577781959)) (lf 3342711))) (node (node (node (lf 110512261177481) (lf 7379454317788934766616) (lf 110512261177481) (lf 110512261177481)) (node (lf 3154468903) (lf 8043708269816829296716) (lf 3154468903) (lf 3154468903)) (node (lf 113813078204559) (lf 90169080578056) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204444672183) (lf 107763548586026) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7600842263877932630150) (lf 8043618172535514284062) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639529) (lf 1157532865501102088) (lf 8120639529) (lf 8120639529)) (node (lf 12618104422856315822162) (lf 1098955282677137420) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3547567) (lf 7305658340891777351716) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736230924) (lf 9371927866530652176424) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105535) (lf 141300398063636) (lf 2105535) (lf 2105535)) (node (lf 14832738461) (lf 90169483231246) (lf 14832738461) (lf 14832738461)) (node (lf 3162443) (lf 945864780378947654) (lf 3162443) (lf 3162443))) (node (node (lf 22542605918217) (lf 8855419039062914973748) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 891806195512819754) (lf 114912455614661) (lf 114912455614661)) (node (lf 15772262573) (lf 1107970178647539732) (lf 15772262573) (lf 15772262573)) (lf 927848737299611694))) (node (node (node (lf 13624369291) (lf 8043492070646436053020) (lf 13624369291) (lf 13624369291)) (node (lf 855780147877691534) (lf 9371927887421373104206) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436416017) (lf 693629116385280008) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955257345633878072) (lf 134153707094086) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7674566190327676371080) (lf 9298140884738121613342) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3959775259) (lf 1157515273583230988) (lf 3959775259) (lf 3959775259)) (node (lf 5973401625) (lf 7305604284502109274124) (lf 5973401625) (lf 5973401625)) (node (lf 3424537) (lf 9076563787469136674854) (lf 3424537) (lf 3424537))) (node (node (lf 270367) (lf 9372080991117006307372) (lf 270367) (lf 270367)) (node (lf 1613893) (lf 17248583748) (lf 1613893) (lf 1613893)) (node (lf 761937) (lf 9002704740385986658318) (lf 761937) (lf 761937)) (lf 3539297)) (node (node (lf 828755251310133384) (lf 8855337977568157040698) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 181425459019851) (lf 1157560357318737988) (lf 181425459019851) (lf 181425459019851)) (node (lf 201219084517422) (lf 93465468026900) (lf 201219084517422) (lf 201219084517422)) (lf 5829873768000938803216)))) (node (node (node (node (lf 11074084997) (lf 9371720687753653223440) (lf 11074084997) (lf 11074084997)) (node (lf 1053944579064422538) (lf 9298239979323086733370) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 114912724082885) (lf 1157560360539963508) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528305913909) (lf 1108019656671526932) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 95118293049477) (lf 7600959364060951412764) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550856885) (lf 9372062999808240975958) (lf 12550856885) (lf 12550856885)) (node (lf 12470512453668972429395) (lf 7453376393276635529224) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1702429936029745210) (lf 7748380193164053757978) (lf 1702429936029745210) (lf 1702429936029745210))) (node (node (lf 118759605141657) (lf 9371765736944066543656) (lf 118759605141657) (lf 118759605141657)) (node (lf 16980091067) (lf 17248141326) (lf 16980091067) (lf 16980091067)) (node (lf 6107521051) (lf 7305793435686459179020) (lf 6107521051) (lf 6107521051)) (node (lf 3195179) (lf 9002893906963499352106) (lf 3195179) (lf 3195179))) (node (node (lf 125906229502117) (lf 9150503890549486485550) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468220762757857351) (lf 945840592800858138) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1925349) (lf 9002902898769591320590) (lf 1925349) (lf 1925349)) (lf 3441009))) (node (node (node (lf 40134926016521) (lf 9371873810140984098832) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390243469) (lf 9150548940839411433544) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104534087) (lf 9126969352) (lf 52232104534087) (lf 52232104534087)) (node (lf 2023543) (lf 115459727441956) (lf 2023543) (lf 2023543))) (node (node (lf 1216014783430770703) (lf 6862963501421172195358) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639143) (lf 1157502079175065608) (lf 12416639143) (lf 12416639143)) (node (lf 134704470319301) (lf 639588119879991308) (lf 134704470319301) (lf 134704470319301)) (node (lf 1056881) (lf 7453376403172240179226) (lf 1056881) (lf 1056881))) (node (node (lf 120409073885339) (lf 8855364989270316662824) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325179) (lf 141296774479886) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 1098955282677825548) (lf 6241820701) (lf 6241820701)) (node (lf 3227973) (lf 7748524331441874059332) (lf 3227973) (lf 3227973))) (node (node (lf 100616656707719) (lf 9298140893534214635566) (lf 100616656707719) (lf 100616656707719)) (node (lf 7896134315035445444742) (lf 765703206922960934) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642313) (lf 14093533204) (lf 66528037642313) (lf 66528037642313)) (lf 3473785))) (node (node (node (lf 7379454313395251101828) (lf 9371765728147973521432) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318524510375) (lf 9371927886321861476428) (lf 97318524510375) (lf 97318524510375)) (node (lf 8191291231262545068174) (lf 108860778528776) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144050661371723958) (lf 11409358890) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1187857) (lf 9371846796239801221150) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 1157536164036034568) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631495) (lf 91268860657676) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326217) (lf 7231889378995314442276) (lf 3326217) (lf 3326217))) (node (node (lf 990895282853224602) (lf 9298275998224501112872) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105533) (lf 17247830036) (lf 2105533) (lf 2105533)) (node (lf 6375989279) (lf 108861181181966) (lf 6375989279) (lf 6375989279)) (node (lf 3342667) (lf 945866979402203210) (lf 3342667) (lf 3342667))) (node (node (lf 89464347826477860678582280) (lf 8855337975369133785142) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502125705) (lf 1157540564364312618) (lf 119310502125705) (lf 119310502125705)) (node (lf 15369609389) (lf 909817289648668692) (lf 15369609389) (lf 15369609389)) (lf 981897981551394894))) (node (node (node (lf 24740957921293) (lf 9371702679952213475356) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288702993) (lf 9298276019115222040654) (lf 3288702993) (lf 3288702993)) (node (lf 16174948559) (lf 7305658325498614562824) (lf 16174948559) (lf 16174948559)) (node (lf 9445854497302812229816) (lf 134153975529546) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 221205) (lf 9372080983420424912926) (lf 221205) (lf 221205)) (node (lf 12819325099) (lf 1157516373094875148) (lf 12819325099) (lf 12819325099)) (node (lf 5973286937) (lf 9076491715581447454732) (lf 5973286937) (lf 5973286937)) (node (lf 3391773) (lf 9076680881059448520742) (lf 3391773) (lf 3391773))) (node (node (lf 1319071) (lf 7600878309163263246382) (lf 1319071) (lf 1319071)) (node (lf 178126521434181) (lf 17248632906) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827033) (lf 7231862345302922264590) (lf 1827033) (lf 1827033)) (lf 3260771)) (node (node (lf 32438747504683) (lf 8043699252721969889338) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314784459) (lf 108862456528966) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584161873) (lf 945863679390810132) (lf 7584161873) (lf 7584161873)) (lf 7600761199080276983824)))) (node (node (node (node (lf 13221798021) (lf 8855220860888101011472) (lf 13221798021) (lf 13221798021)) (node (lf 90671650296583557193433100) (lf 9372080998813587701818) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980293) (lf 6124949611188743929864) (lf 13758980293) (lf 13758980293)) (node (lf 139104933028053) (lf 107762474844186) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6346382602072256233604) (lf 9371864809538799108124) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1523892) (lf 9372026973210245202010) (lf 1523892) (lf 1523892)) (node (lf 119860996235458) (lf 909801898499457032) (lf 119860996235458) (lf 119860996235458)) (node (lf 14020102025498824769596) (lf 7231889373497756303386) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 2080612379) (lf 9150422822457658785832) (lf 2080612379) (lf 2080612379)) (node (lf 12684992669) (lf 747686058359308302) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 9076680866765797359628) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391789) (lf 891806191687614506) (lf 3391789) (lf 3391789))) (node (node (lf 1026915284316102788) (lf 7896134300734210031662) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 179226167328839) (lf 1157560354500165658) (lf 179226167328839) (lf 179226167328839)) (node (lf 1925315) (lf 945833994053369870) (lf 1925315) (lf 1925315)) (lf 3539313))) (node (node (node (lf 92918464454791) (lf 9372062961325334003728) (lf 92918464454791) (lf 92918464454791)) (node (lf 12684992677) (lf 9150566955237920948296) (lf 12684992677) (lf 12684992677)) (node (lf 5302214671) (lf 765686706262409224) (lf 5302214671) (lf 5302214671)) (node (lf 66528440148023) (lf 93469628776486) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 113810124972175) (lf 7379481342685233922078) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577454263) (lf 10805641224) (lf 16577454263) (lf 16577454263)) (node (lf 990910679573217476) (lf 693631310173995020) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2105585) (lf 9076689881661633511450) (lf 2105585) (lf 2105585))) (node (node (lf 837756402579759242) (lf 8855392010868080934952) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819226783) (lf 1157560353694859278) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 693632409685622798) (lf 14832853205) (lf 14832853205)) (node (lf 3162439) (lf 9002920942854914785348) (lf 3162439) (lf 3162439))) (node (node (lf 127005875364007) (lf 9372026949020989390894) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 1157536166049300518) (lf 1646665) (lf 1646665)) (node (lf 1621361844068098088) (lf 738675003700232212) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3244411))) (node (node (node (lf 9597722763) (lf 9371873814539030609944) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 8043744299713359953998) (lf 96218744414351) (lf 96218744414351)) (node (lf 999912930287337614) (lf 134149546344456) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2039929) (lf 111063828348996) (lf 2039929) (lf 2039929))) (node (node (lf 82209907429036952849055752) (lf 8043708244528061857822) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 1157559253780561928) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571270) (lf 111060070252556) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293455) (lf 7305793448880598712356) (lf 3293455) (lf 3293455))) (node (node (lf 10551960982613844549658) (lf 8855220876281263800364) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1450145) (lf 17248239642) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 134149948997646) (lf 17114587355) (lf 17114587355)) (node (lf 3277139) (lf 1107996566927245386) (lf 3277139) (lf 3277139))) (node (node (lf 92919941079177) (lf 9150512902146787754038) (lf 92919941079177) (lf 92919941079177)) (node (lf 972891882211819656) (lf 1157560355573907498) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1080992568731861164) (lf 945847186716147732) (lf 1080992568731861164) (lf 1080992568731861164)) (lf 1144052856904466556))) (node (node (node (lf 1207006484530069517) (lf 9297933718055750565916) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 7583703057) (lf 9150566961834990714964) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 9002758780282980319240) (lf 14027432081) (lf 14027432081)) (node (lf 8523849819) (lf 135254024044626) (lf 8523849819) (lf 8523849819))) (node (node (lf 3556974613) (lf 7600842277067709333544) (lf 3556974613) (lf 3556974613)) (node (lf 855787295844155546) (lf 1157532865769537548) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16711885015) (lf 7305658327697637818380) (lf 16711885015) (lf 16711885015)) (node (lf 3178789) (lf 7748542329347709157414) (lf 3178789) (lf 3178789))) (node (node (lf 1351717) (lf 7379535394676855488558) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 2105448) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810649) (lf 7231871352502177021966) (lf 1810649) (lf 1810649)) (lf 3211625)) (node (node (lf 163831125229611) (lf 8855364999165921312826) (lf 163831125229611) (lf 163831125229611)) (node (lf 8043708269824413548682) (lf 1157540566511796298) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986913395) (lf 909835981346619412) (lf 7986913395) (lf 7986913395)) (lf 6346391609265000529936)))) (node (node (node (node (lf 13355786375) (lf 7600959357463881646096) (lf 13355786375) (lf 13355786375)) (node (lf 97318390292645) (lf 8855365006862502707272) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980237) (lf 9076428662987640897544) (lf 13758980237) (lf 13758980237)) (node (lf 139104664461525) (lf 10335617050) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7527046286980775231620) (lf 9150566931048665137180) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416622757) (lf 9372063014101892137072) (lf 12416622757) (lf 12416622757)) (node (lf 46734814781461) (lf 9002956938666584981512) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040503) (lf 9002776804577094483994) (lf 1040503) (lf 1040503))) (node (node (lf 50031738724379) (lf 7822320299542938452008) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 882794047180668942) (lf 4228341791) (lf 4228341791)) (node (lf 999920078253867210) (lf 9076689873965052117004) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408193) (lf 909820590197129258) (lf 3408193) (lf 3408193))) (node (node (lf 30239724216359) (lf 9298086850338686091310) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 882795697723179044) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876133) (lf 9076897040647423164430) (lf 1876133) (lf 1876133)) (lf 3211639))) (node (node (node (lf 110510650499205) (lf 6420178589958019465240) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433647) (lf 9372026963314640552008) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 74773770174472) (lf 114912858300615) (lf 114912858300615)) (node (lf 13798732086666477846582) (lf 115459861659686) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 113811198697611) (lf 9297942726354516951070) (lf 113811198697611) (lf 113811198697611)) (node (lf 8120639543) (lf 1157516372826439688) (lf 8120639543) (lf 8120639543)) (node (lf 1098999269854716100) (lf 891789696731086860) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3350935) (lf 1098962979259219994) (lf 3350935) (lf 3350935))) (node (node (lf 981886983952621706) (lf 9371909852132142661672) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564861) (lf 141298250317844) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 945833992576466958) (lf 14832804045) (lf 14832804045)) (node (lf 3342663) (lf 9076743947946906239044) (lf 3342663) (lf 3342663))) (node (node (lf 1035923583082487942) (lf 7822338320538517733428) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57730333745221) (lf 1107976775717404705) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925291) (lf 891797393312530452) (lf 1925291) (lf 1925291)) (lf 3391869))) (node (node (node (lf 10403045515) (lf 6862900449926877265948) (lf 10403045515) (lf 10403045515)) (node (lf 855780697969082534) (lf 9371909873022863589454) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 5436465169) (lf 6272586614173472079880) (lf 5436465169) (lf 5436465169)) (node (lf 66528306077785) (lf 135253084520516) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 97316511015049) (lf 8043735266125826129950) (lf 97316511015049) (lf 97316511015049)) (node (lf 1531963) (lf 141296639574028) (lf 1531963) (lf 1531963)) (node (lf 1108007568621101254) (lf 135249326424076) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3457297) (lf 7231889380094826070054) (lf 3457297) (lf 3457297))) (node (node (lf 999903581619609754) (lf 8855364991469339918380) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1614019) (lf 17248337958) (lf 1614019) (lf 1614019)) (node (lf 14967038111) (lf 7231817309306648477710) (lf 14967038111) (lf 14967038111)) (node (lf 3408225) (lf 9076897078030818508882) (lf 3408225) (lf 3408225))) (node (node (lf 101716168319113) (lf 9150666024534118629430) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486237360290627659) (lf 1157540566109143108) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8523751503) (lf 882798990016725012) (lf 8523751503) (lf 8523751503)) (lf 7379382255796850196496))) (node (node (node (lf 95118293049483) (lf 7822203199355556839452) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174686383) (lf 9298276022413756923988) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 7453250292487068925960) (lf 1728595) (lf 1728595)) (node (lf 8389353531) (lf 6272631660065350516762) (lf 8389353531) (lf 8389353531))) (node (node (lf 46731190542357) (lf 8855220874082240544808) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124061) (lf 945844441829752844) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 9002758782482003574796) (lf 14564368537) (lf 14564368537)) (node (lf 3326245) (lf 945847188192903206) (lf 3326245) (lf 3326245))) (node (node (lf 160532187643941) (lf 9150422825756193669166) (lf 160532187643941) (lf 160532187643941)) (node (lf 117111747289221) (lf 17248993398) (lf 117111747289221) (lf 117111747289221)) (node (lf 1777873) (lf 7305676343195658960910) (lf 1777873) (lf 1777873)) (lf 3211631)) (node (node (lf 129205167038635) (lf 9150548933142830039098) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 1107996569813041226) (lf 1679437) (lf 1679437)) (node (lf 7986896979) (lf 945866977925742612) (lf 7986896979) (lf 7986896979)) (lf 8855148803294062952464))))))
set_option maxRecDepth 524288 in
private def p37835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17542e986250a5a42561b983d2a12716ac2cc508b8d621adc4f086b513c616bc4e985b1121e08743e48355069e0a6414a908b0b3e0aaa845c6b70d660d641aa85d50ba6060c0f5803b0086002c0fe808320a527760a988868a5b1ad4359835906aa166431385ab0306078a138c3730c49087635886b513c61adc4f0835906aa0d1c2c985bf043a14b413885b10b5e243c4e981eb03c600ec0e18fa104c509c6296821d0b7e16f413849758076256e021800a84e30d542c786b50d66424c31286b10b0a16041ad835912ea256c2578fa1022607ac1ec8ad304e2213a4adcbfb0d6215ec2b9851f180614244ee452d8b1e1ad435985bf043a424c31285bd0d62278c35b89e10b0a15ec2b98359069e08f42ee842b20da12bc4e9851f0b5e27745fd8509180508765bb86b10d66279435a89e312b6182c4ed8603043a14b42de858f0d6e27842c285b10b5e243c84589d296a72d4c32c8b4ea117060c83685dc92b7256c840821c92b74204845452d8b1e1ac435a89e30d6627944de86270c1a0874845427193a600c4487421d8b1e01b435886b513c61adc4f086b313ca1aa42c0857b212605dc11c895b0bba09c4182821d084e1c6425f86c513b61f0c305852d0d2d424e1aa834f1f4942461b6908f8b161cac846c7b30ed1276635b86b30b0a15ec2cf80170baa17742de842a92eb1ac435b89e10b0a15cc1ac834704c6114c4ba85e313b1422e5a886b1069e15ec1ad8153110e422407a884ea11316041ad8355021d421e17a8290a10b019400550838bfa162a840c5a31fa141fe02f813ea0fb01640054fc9880a3f2283dc5850b02005400683d88d9700cc38087b30d954036384900d072941e61ac8347004a008c12e488b80be002a43bc29d030121c635b86b30b7e174a098c32d0262058217ec87106020bf443b487190e20c1444543b586c20ed283bc57308a941d61a3857302c104b6096800aa0e7016404d507182e214f4838483f8152029c41f50718aaa1622837c4fb0971418e1af846d0aaa2cfc831858907d213ec1c44af595ea2bdc1ae506d86e614fc2154b3f8a6e14e41c44b3d967e2cf41ae506b87d2113a420c841014a2122834c71f06793e062c58f8103e5418e23690630b1122de83480a9014e22da834c8cb014a2612833c35f070d41960c181eaa08b411432750638792113a830c361073a002a82fc059012d1d9e3638766a0bb1b0c3d5505b8f821c5a82cc1710a8e02540a84753860a1c6e298821d081a1c6c3b28752a0af07a401283d6973f2e845cf835c85270ad41495055856a0a62573c2810622060c572cae715ca0d72829c2810622060c11e505186220a041ae410b82e6042a827c4fb08e641361b983d8975f2ebc5d8835ca09700940054b4396862d141ae504987c63f167e281f4a08f05cc088415d82de0cb40ae50458b2a16a42d380270015410e3ae87ba9fe7162c7f981a2a08302bc39d86d58f421b5281fc3630b820ff21d6c361075940f63e086eea0770cf43c887930e4540e63d087b6a06f016c1138096a06b168c2cc50338d6e1acc3588a730bc229aa818c247049a2c72817c5f90b15245e2c2835b06b2023407449118d6e1ad448b89110b5e2452804d00907253e463ae873c8d771aec7c8502d8cb22e52815c23f03ed40a612281f6a04f3e645ca502581de2d4a811c1a3204305fc80fcfe10e01407635a85810af6180c25f84a514513fa602b8fe8a0371adc35983e107fe174a545c6b70d6a2a2a35fc6bf0e29406635f8734a02f002c007823ca02b0f9c7e281f6a0273ed41c950118d7e1c22807c709072e403635f873ea017003c0cb50098e7a1d7438350078022002a4efc6b70d6a16cc2da89de951716cc2da8a8aa00b00447ce4fcf9f9e162a801c7a10e95400635f86fe9fe31adc3598ff09fff0d8c00a841907113ff611e85d49ff70604386cfe10e193fe635b86b31ff11d663ae87588eaf1e143ab4ff9845217527fbc24703e53fd62c58ff38e061ed43b54ff1882e174a7f7c1c902fd3fb612681a69fd710c45fa4fe9802a002a7f3c10116a13f9600581fd03353f8e25786249fc31ecc37b4fdf8f661b427eec6bd07c93f6e7bf874a9fb3036400d8fd780ae031a7eac63b13713f4e31b8a709fa31ad435982a70c4d3f3e3b88fcd9f860f9a7e5c76d1f313f261f28fc79f620db27e2c7131f871d743a64fc1974a07245fd4fbf974207245f146bd8e9a162c35e87709f53091c7d48f729f7b2eac0e48c0892931adc35a86b112a225242f089009f77015c7dcc02300153ede21883e7072e3ed67c987489f670f941b88fb18e8e3ebe3d9872a9f5b1ad435884d30c993eae0e281a28d731ae438182ad034d3ea638786b90e06068a7d3c6b70d6226b44d885df07cd3e9615582949f47050403c4fa1801a165c7cfc0571f3b006c0054f9b80ae002a7ccc5f70b153e5e2c583971f2b1dac7c9c7b50e713e4638881f49f1f162c7c081f69f1b1e843884f8b8d763e263b6858a92d31ad43598969133a18344cf4f8794ce17845304f859ee63e0e2c58f818e223dfe3d0876c9efb3dcc7bdc1a71ef31c3c7bbc7b50e053dd61238b629ee7091c0fb4f71848e069a7b7c2110ba93db61238bd29ed710c41f34f698d6a1acc35886510c9a0a3c2c686269ecf0ae47b2c5a90c9d3d8e1238bb89ec30d641aa81a903c5) (ReplayFast.packedGroup 6 0x1adc35890c1147d43661ac835520c929462d88a50a1af1b9c3d687608f8b1b1436f478b8f161f1437950d580d2002a869c7b50f3d43460eb90c4a19f1ad435885a70c9d433602c9074a19701ec00550b58f5e0f0485a50c98536189a84cc05d001505e60bc909906dd431e2da894ca18b168c0cc50c3878224aa860c5b1125542fe0178ad2a17b1acc35886b515461adc55085850b020f6452285af005a2b4a85dc6b50d661ac45518637152142e635b86b306b20d3c2ec859b10e208f285bc2bb052942d61dd8bf0a15b0b243d450a98d6e1ad43588a9f10b2253451f85b500622b4a7f3c60d1fcd415e1b88fdba13205fa529c0611f391b1e36386e294a300ac5694a4f86aa07ac0f1801d149b00340054a1b9f2a162a4e0c25f04c600847cd492d8d6a1acc31348978b0a0d6c1ac80a1013e015c07548538b0a16041ac83550076415a2eec58506b60d6402380ec83a3162c7ed83e2825b1adc3598359069e176409681d10b3621c42b4d081047907462ee829b025a1acc35b85d904221ac435a8a5314aa29442c285810af60d641a785690c1629340e8823d10e216342ce84b5104a19642d78a1b07a63eb45f3909d175920965d4901917c5074635886b514a61acc52a85dd0d6e176452886a906b20d1c0bb8183045224b416382750b622f4c553869510a600a40e8870b0d861c843c7833d0be6092422e84691326292c41280b904c5214e09685dd0d6e1acc2ec86b50d62294c5288183125a16c42c2858106b60d641aa80ed15a6209401588528ad3177409686b30d6e176435886b514a629442b48183125a1f362d88c088bbb04b42ee86b30d6e176435887cd0d6a294c52a8a510b0a0d6c1ac89c12166183458385690452167c2e981990b7a293c44b81d701da2b5c41280d116662aa602f89f18042002a44bcbd50d620d641a3825f177a091c4c945698d661adc2ec821106b20d3c11e8bab10e216746048be50b5e16c4181c36d213205f2096c5dd0d661adc2ec86b10f9a1ad45298a5514a21aa42bd835b069e01b411c822d0ad200a485690a913820c0c16290b317aa302455485af0b62286c49680470076209413b846901ae1b6c36f86c10d8a1efc3918697067a14d41718897029e04b44f850b38d6a1acc2cd8626a1531acc35b85d90ad208b43588a510b0a15cc1ac83472152166c2e985bd1f42098c22989930bc6292a854c6b30d6e176411c90a8a15b1ad43588a530d6629541aa834f0c06183415589c08f231bbc3e086e48ad31ad43588a530d6629542b4860d215a27022b4c6b30d6e176411c86b106b20d540f5892d0d661adc2ec86b50d62294c52a8a510d520b1c13a85b12166022c44b8535060e1ea434b85690f8617cc3628790a1671ad43588a530d6e29442d88275058e1aa42c0835b06aa209423485f30f1e1b0c3d5866709e2214e0898852a16302cc00550ad8d660d5435b85d904720d3c855c6030555293e35886b314aa15ec2b9834f068e0bdc29289f10cfe293a2eec6b30d6e176435a86b114a62954354858106b60d541a790ab011e225c2ee800d022642b442989c109e20b243d48603215f004c15545dd8d6a1ac452986b714a216bc83d8a1a8bb317742c785d8a15b1ad43588a53058a1acc52a860d0d5216041ad83552156023c44b81130f5213c442950ab8d6a1ac452986b314aa1adc52886a90b0215ec1ad8355069e42ac007818d030a2704496811302a6183416285b110a6225c27887a8a1571ad43588a530d66295435b8a510b0a16041ac834f047a21c42cd859d215227043068c090b5e16c450d892d00860f62854c355069e0aaa853c6b70d66278e2c985d48f5f278c56547418cce0f143d787930e81429635a86b30b3618924f1cac707722b4a4f0c037001527761ac835503c607a44edc00f1f39274e0bb82aa937b3fa4075490f86e612fa443c06700151f261ca856786de08767d78736812b1ac435a89e30d6627942c0857b0f9202542ce859b1812182c25f89da812b087435886b513c61adc35985810af6174c2b3809509d213b44ed89d306e612da427c50f17ed207613b84690be50cee1818696812b159c35b86b3043a174c2ea86b10af60d6c1a7881d0676221c04a815286771f2435886b513c61adc4f086b313ca1aa42c0835b06aa14d418386970f521efc19d82c705921b04487884f0f1a044c2f9804908ca274a40ec6b10d6a278c35989e50b0215ec301860b0972276a3d4c3070a6a199c34b87a90dff1f043df45678d6e1acc10e85d30baa1f2435886b513c627844f286a90af60d6c1a786ff121e0b1c13a89bd214a199c3d487ab0d821b0c3df878f0be6159c2348697103a0c1c04689dca14b1ac435a89e30b020d6c1aa84f1021e213a4dec21d0d6e1acc2ea82110f921ac435a89e313ca0d541a786030c0a18344de82ab05323fe416f8bd321473e0c0fa50a18b0a0d6c1ac808d01d9406680c8370a13f2d1c84ec36b20331cd480081808dff1adc359821d0ba60ffc2ea82110f921ad40e290190c4a189c24d84af0536060c37f509ba03e069284cc6fd212f1d7439950198d621adc359821d0baa0d541a79097137a060c15546ff97522f8c0bd86ff20320dc284bc6b10d6a278c35987c913ca422e3068c088f93087435886b513c61adc4f087c90d6616142c085b10b5e243c4e9908b0b36)) (q (ReplayFast.packedGroup 6 0x1ac41aa845f00d207f410090812172166c215876303c61e4437387d50a4222a42d8886e8fab00e435a86b1106e16c440247918796013a290c57b0ae614841ad90750d621b9c395871b15c62c440688ab88e5700e435a86b1142a16c448d471b823e0464474420188be01a40fd820106c216ac0df871b0b42166238dc5850af610ac85c8187030624b238bcb8317621bce17381f48d931acc35889bb136219fc4c143218d920c82377c6ef0fe601d440746ef80e201cc43c46c980ce01942c2805f0d6e1acc2cd90a520da1b2422f85d48dcf15cc2bd851f0b0a0d641ad80e90d622c145fd8ad3165e300c068850910651b261b085850ae6164c22983b088bf0d641a78568887300e435a86b1148620dc85f895084e700e435a86b1115221bc3f98a51107900e635b86b10af60d6c1a782730072054c453440980be3ee219dc00f00150c8684090b8858b1cac1b842bf857e0c8419e4217869e0d6411e81478d6e1acc2ec40398d661ac435b8aa1060e14d435a8a9f0d520d541a782c50d821efc01c833b0d2e42ac4e54039858a1b043df87510d661ac435b8aa1060e14d413987d50d6a2a7c35485850b0215ec2b9835b06b2051c00782170b3e1a5c301860b14fa10e409685d30b7a12fc1b383cb089a29b485a8409081a0f740388a97106a14940748039111510e635b86b10d662a8435a8a9f060e0b1436087bf0a6a1aa434b860b14fa180c10b85810af6243a191c5a5070d085e35886b7167610e410b89cb01fa0c8a21cc6b70d621ad421c8a9e842f051c0bb82c50d821c5c35886b70306075c4b282170d6e1ac43ea86c913b9085e35986b10d6e2a8418382730b0a0d6c1ac80e9106a01bc1378aef042e2b740f6845e8d931acc35886b7154215ec2b9834f068e018402f80630d911b96031800a828f0b1436086b10d6e1c6c30186e50de609cc35886b70b0a0d641ad80ed106a1acc550853502d20b1436086ef0e36180c372814700e204b43738a7d0b024132372c6b70d621b9c53e858506b20d6c13980ed106a1d443598aa10a6a16042bd86e5097e0d9c1b9812d00e2118c206471b8d6e1ac416286c10f7e1acc55083070a6a1aa434b46e58d621adc1ad83550b02044c42c80fd139616141ac827301da20d451f90a90dca060c03789648de728fc35886b70b0a0d641ad827301da20d42c0835502262ad401688588dcf1ac435b87bf0d662a8418385350d6a2a7c354860b0d2d1b9635886b70b0a0d641ad827301da20d42c08355155e00b40898858858b1acc35886b715420c1c0b482730d6a2a7c2c2858106b60d6437282c51396422442c84f10592041c082802901fe03b453e8835005600b44a68a3f0dce05dc0c1896500de0f64137836706e604b4231871a8dcf0d641aa81ea858b1ac435a86b7153e1b941628323a1122162162c2c502d213c407e810484e71acc35886b715421ad454f806d211221640b584f105920c8c4e587910af60d6c1a7814f0d621adc37982730faa41f2191c6b10d6e0d3c2bd835b0de609cc3ea800b00b2053c453805d0dce23b40368323012a0a3c5ab8119142141de5c98659172d2d4e5a98b509ecf1ad43588f669fc70ae432747638d6a1acc7f146f380261bca373c76304e61ac435b87d500160054009908910b21acc55086b5153e16042bd8355069e41dc37346f386b20d5400681eb001a42243795077a1021d8c13990890d6e1ac43ea835906aa002c006907b03d642a2830d0e117e53f9e25b86288f23229c29a80fd028e1e44082476386b6015c86646f3a0f642a2373c4bf055629f47f389ca8d930bdc2928a110cfe2a5a22fc6b70d620d641a380a3048a09744db427384e6422422f802300360084364445f8d621ad435b8a9f0b0a0d6c1ac80eb007200dc21cd0c116ed09ce35b86b108be00741ac8347003620d40148273007628fc233835503c61b9c12e89b7003e161483b843921cd1b9e0bb86b10d6e422442c816b00da1acc55081ed044e2594182826f042e035c38b87c10db5117e13986b10d6e20d4844885908be1b9c51f802d0de62acc56586b70d6216142b98455087629b2379c0050d6e1ac43ea86ed80422772373c85304e510e613986b10d6e20d435a8a9f21122164278816b00da1acc55086a914da1b9c4db80a904d62c94069843908621b7c59486c508321d8c09685310ad51b9e1ac83470356099222fc35906aa00940f442738d621adc41a908910b2253413990a9005616142c083d7000a000435b86b10ae60d6c1a39061004629b45598163014e23b2139c6b10d6e20d44a682732112216401586b5153e0b24278816b00da006c00f845f0d87035c36e86c30dce041a22fc6b10d6e16142b9845f08aa29b2364c5850b020d641aa81e907ae42a2191c6b30d621adc55083070a6a05a42bd8573064643bc0a286ed0d921bcc0ab854b21d943be35886b70af615cc08d90ed8a4a2a5a875c7650dd543a613685f2a1cf438c87283b91edb3db45dd50e5976a091c5e450e3978a091c5d950e195ae0eec5f250df97aa091c5de49f180c627c285fc5b3217d43765f8843117f5436e4c589a1071a26aa863c6b70d6a1ac454f8a710bc626e22b2c60d058a0cec2b28666828f0c1c0a350b58d6e1ac4230845b14d90cee306833a8f5f42d43d78bdb077a2f8a860c6b70d6243042d790c6a183) (q (ReplayFast.packedGroup 6 0x422442d86b5154600e41ad85850b020d642b48a4510a60f5c4a9802314a203ac41c40318d661ac435a8aa300720d6c2c283590062422442d80450ad2198c52280ed10a620e4362ca5112a5011635986b10d6a2a8c01888ab0072007c02286678a422912022c5850b0201141e946638d621acc018908910b60004002835b0b0a16041ac82c70ad229141eb8271004603ac04c45698d621acc35a8aa3007214862d78b76858f1acc358835b0b0a16041ac83d9217a291441c87af004603aa018c6b10d6614844e686b515461f5c01c835b0b0a16041ac8355058e15a408983d910b6291485e85af0f5e20e4569804101d600c402b895303d606240054569858e1ac435988ab02d21ad455180390b0a16040148569059213c433185af0b6229144a983d3008e010441c806d04ee11a436146658bc626ea331c6b30d621ad4551856909e20b240148663115515a635986b10a570d6c2c083550cc90b1e35886b30c061ad455180390d520d6c2c0835506ce0b1c5228569005214ac1648665821e216a2b4c0390d661ac435a8aa30b5e1f5c1ad85850b020d641aa811315a6216c0168839137a03b2163c6b10d6614844e688ab0d6a2a8c3eb803906b616142c08355008a044c1eb885b00820054138889721b2254c52890cb107109c62cd86b50d6609c2022c6b30d621ad45518045058e0b244a9804910b501161e58029057e180c35986b10d6a2a8c01c86a9008a216c27886670b62254c023883904ee11a436286650dba29541b98a8301fe2d342b48b488dbb05a403886c28d8b00e423482770d661ac435a8aa309e205a43d587b10f5a1d9436e86eb01ae042403880ff14aa0dcc54146678d661ac435a8aa3008a216c27880290cc705a430186a90cce1ec43b286eb020d01161e58029057e05a42cd86030d661ac435a8aa300721aa402280491072254c13b84690b62300c5f885690cc61eac31287ad06e61b7452a807101ad15a635986b10b0215cc31784c509ae2a42295c4650b5e13b43a045218b361ad435990c889cb41f40a742018b0a15cc22941ff80721acc35885850b020d641aa81eb07ae02c64a990bf1489010602080b106c2051c10085a10d6a1acc0ff862488bb0d8400883cb070908062c2857b085616f410042bf8b421d8a10bd0bb16fd0106058836106b20d3c2cd8041057e08f2020c59b008202c41b08217057f0afc00544398796014215fc18d1259085e2cd83612172171c849836106aa0d1c17a85990532169c15d41ff86fe002a020c0b10c060d8435a86b30d6215ec1ad835906aa0d3c1a381510082085c17b908103fe16342d586270c4a078c14d828f0936025400582fd042242e40fc83ff06fe0afc21c8bbb0be6067c44142bf80721ad435986b10d5225444378953120a05a429a830704da0afc34b86ff0e3d10e601c86b50d6216c42d988a913721b9c0a0819f16810c0635b86b30b1a278a139c59b0b31085e84090b9068e0d3c020908117020bdc05883610d6a1acc1ff81ff0b1a16ac313862517062e4c14d849b0392002c1bf9057170d07fe17e81798b3607fc2cc412582f2228c446812510d105e638d88c90236282a020c2170b7e085c02080b106c21ad43598359068e0834107859b0c4a16642d582650a5a15a4840857b069e0d6c0a8858506b242e4215906d06fe422402880ed04e610e486085f28083166c10b857b0ae614942e080b10a460834107852b07d20ffc108834f06b60544301836100721ad435986b10d5216142c0835906aa189c31287630b320a6c24d84910b560ebc005822903c60edc1ec804109ca05e445488ab113621bc41e830108ba09d42d8816b17260b9429041798dce17cc3628b8117062e1c0e481788dcf0d641aa834f068e2bdc84e8ae48d8b0d641aa834f068e050484f8b3c8be72c145c98141169d139635a86b30d621aa450b8a15111a280c395891b09ca0b1c3d4452b86c20d641a390b907f2168c22385990b56099210bc217069e0d64840823d0af61adc35985730a4a17641f9c3ef0401085e2bd834f06b605443588573068e4204295821714160fcc4464217869e42042bd835b02a202c41b086b10b0a17cc451871b042e41d42b4800b214a1b061bf842a8be71acc358811f0cfe22aa295c34f06b208f435986b115c62e145c082150a5515a61b084470b7a0ff21f9c11b02be2322058c359069e01ac030856901610c862f189fa843315ec2b98524816301ac03180610af60d3c1ad832102a2000c30183610d6e1ad435986b10b0a15cc1a382010b1e164c31285d9085641b429282f70ec60ec405880bd017e1b2410c85f307e62bf45798ae3160207bc2858a0a87e700e435a86b30d621aa42c0835b06aa0fcc089806f106e20e441087e50b5e13b485645f38d661ac4295c96712c619fc4ae43f38b020d6c1aa810f009908663588879043207bc44642018d6e1acc295406b86421adc359820100d6051c1f9852b8b361752035c06b05fb1adc359859b0b7e175210cc0390d6a1acc35886a906b20d5445487f310f2223443482fd02da11a413b831f0a4221bc29587bf0f861b04362871f0f1a1c6419e85f304320b242d78177107a07ac02488908a571acc35888ab0d5215ec2b986970a56149445145218b620b1c22fd03b0be50806190835b0b0a0d64074857b069e054400180390d6a) (ReplayFast.packedGroup 6 0x2a8c3eb80390b0a16042d785b1148a254c1eb837b0076002a13ac107008a028c35986b10d6a2a8c01c835b0b0a16042bd834f00ae017c0a888ab02d20f0c2d785b1148a254c1eb8047005209d4024883910b611a416484f101aa1b7c3c986e9021203fc07e871f150627341b98183028d0f0e35986b10af6011402b834f06b615a21c3c59d070d041e02286b30d621ad455187d700720d6c2bd834f0046041c52285af07863fa4005856980be05442f988aa8787004400b83c289d3095c10744e5950603fc455410787960d5435886b30d6a2a8c01c8b770b62254c02280230786005c3eb835b0b0215ec1a78fe90016017c0a888ab0226139442d80ff01fa2a0c08389cc87871acc35886b5154600e41ac835503d6254c2d881fe820308f421585d880ff00c435986b106b616042bd8355069e0aac08986eb097e273442d810116a101161e1804500fe00c435986b10d6a2a8c01c85810af60d641aa834f055607fc4e685b112a607ac0f183cb00921d0425f885b0203040454143c3808a1acc35886b5154600e452285af03ff00c46048ba90d661ac41aa834f0e3106d65998b2f0cb22cda083c37321b2051a081c5bf0163167c7fc404580fe06d401886b30d621ad455187d700720d6c2c28359016220e407580e9001e040c52285af181207fc2d280450709040e01886b30d621ad455180390796011c0ff87cd12a502c603f80310d661ac435a8aa300720d6c2c0857b069e02c4083815311560f0c1e584bf03fe2a0c6048b51160e040c2d8806f139a254c0c1896687871acc35880b1005200e4234807f07161ad455186a9148a16bc27683c30ad21d0a083c029007211a413b816d00fe0e2c35986b10d6a2a8c03680d70dc61b7c39487930e8a1ba40838a450b5e13b41e14107805201fc01886b30d621ad455180390b0215ec1e584bf150613a40ff8c090b62254c024885b0592041a0ffc6b30d621ad455180310b0215ec25f8a8303fe12843328bdf17c619645f386c58b4e3eb20ffcb51168e2d4c24e85a71f5a2d32058c6b30d620d6c2c083550226216c058801303fe2ad401584e512a51b0e02c805d0a49139601886b30d621ad4551835906aa2d4c7b381e883ff1acc358806d03fe29141ad83550b02044c42d80cf036a00c435a8aa3007215ec27288ab01fe2a0c25f87630d8907fe35886b306b60d542c0811310b600c435a8aa3007200b438d8ad70cca2ad2058c6b10d660d6c1aa85810226216c0bb8031007215ec1a781530d8622ac07f80fd1506273425f81ff00de01c44b38a5503060dcc05841ff86ce1acc35886b5154600e41aa8347155e1c6c0158a4512a60dcc573814680ff16140ff858107ae01fc35886b30b0a0d641ad81ff01d620e435a8aa3007229142d78b2f15a6034458247918b021b9e1ea87af14891b0e56f8ab501a22c2a040c41900ba026203fc6b30d6201fc455806d0b0a0d641ad81ff01d620e435a8aa3007216041aa811310b6020436183670e3629143c8802b12a61d8c58586e716911e460ff8ab30dce2b2a38dc4f108d209dc0b685af005a035c1e286e30e521d12361c6b10d660d6c1aa85810226216c01885850af60f5425f8a45150600b407f8ab4810300c435986b10b0a160400a801307aa1bac8308a4480ff06d435986b10fae01fc0058091011e1c6c4b3407f8d661adc03f80810bb1139635986b10fae0d6c2bd834f09c907fe35986b10d6a2a8c01c802916ee16bc2d88a4512a609d4024804710b620e40b582c909e211a40ff86c28ec700c435986b106aa0d3c45580ff01fa2a0c4e683730556060c05041ff8d621acc01c86b515462ddc2d889530ec6075c0ff476380da00e435886b30d6a2a8c5bb85af148a16c44a9804910b60d641aa81e30e3e1d0601886b30d621ad45518f6716a51c7e01886b30d620d6c2bd8355069e054c15588ab01fa273238dc6b30d6e08442ec4719969e0aac14e89cc84eb00e435986b104ea09dc4a9804710711b9e35986b10b0a15cc21d86e68ccb00c435986b10b0215ec1b384a50cc907fe2c2857306b20d1c0ff46eb80621acc35886b5154616042bd8355069e0aac25f89cd0c1e2a0a373c45514e5199625f8a82836b15cc1a381b5003a007c2c2835903ff11541328664836b1acc35881b5148a0d6c2c285810ae60d641aa834701d620e40ff80250222058c42d88ef005a2acc0528265137507fe01c86b30d621ad455181b5148a16bc2c28573165e2fc40ff8bfb089e10cc53946658d661ac45398665007107fe35886b30b0a0d641ad80eb107200e435a8aa3036a29142d780010fae2cbc56981ff0f5e03442d2838508322c120dac6e70d661ac40da8a72842f1d9437041b58002001435986b100721ad42c0857306b20d1c2f189bb04ca06d400e802513ca411410b46e78b0a15cc1ce84548dbb09dc23480d28ccf0d6c2c2835901da006c07445698eca1e5440e421789be085a022c07d001500c635986b10d6a2a8c3eb803906b616042bd8355069e00c40a7815300b201142b4811310b6199c52285af15a600b441c80850015199e35986b106b601141a7857b0062054c0a780590fae198e83d800a8ad301141a7857b06b600c40a9814f00b21acc35887d71499011635986b10d6a2a8c01c8667008a1acc35886b5154600e401d89530b622dda022c6b10d66)))) (q (q (ReplayFast.packedGroup 6 0xf6c100805f089a16ac2ea871900d6164c2c686b70d6608442e983ff07c61d343ae87130f2607ca368c2e7204e2e5a190c6d10f7e018c02f8b8b0af60d3c1ad805702a21c6403586b10ae60d641a382f70a4a0c8412f80bb0f0d0c865c582e70af615cc29286b306421a7c60085a9176e091c3e1c97b0cee2602190c6b100720c8436447bf8da2164c2c686b70d662ca42ea806716220d6c83a857b069e01740a8871900d6164c2c686b70d661ac41a382110ba6105c1ff83f116420bdc173812503ea1a7c3898b370eba169c3998b2f164a1e461dc836c8da3164c2c686b70d661b442ea474183ae065a368c5930b1a1adc35986d10106174a368c2110e320f6c2c9858d0d6e1acc2c2857b06b20d3c11e85d307fe10ac3c8805f07b616142bd86b70b1a1acc2c983590e32174c21583ff042201ac1a386d1047e097c0f985a90e261c443ae87a10e9a1db41f2850f0e811b4602f8573069e1c641a382f706b61adc2c686b30b26174c1ff821100d600143d8874d0e8e1d743d987130da207d40af80cb019e01dc1738ae28f630f6c2bd85730a4a0f941f187a98f521eae2f285e300711ea635b86c90bbe1a144be4793848e1c5a3c8c71900d61ad43588359068e098c3c883e507c614242188b2b164a0afc2d585a716322cdc0da82470d3e26e23c8c71900d616343a5874d0f421d743b6871303e640c458c85a91fa22cdc7cc8b328e832e5c2848f9917220afc5ca471980d215ec03285730a4a0d6c0309075069e016c0a883590b0a03a4358834708a61c645c58b290e82080c1328787824a16a43b1c69f18011d0635b86b10e821d8c5db824d102e204c2ef88188ec71ac42d585a917d6300421d869f105d1d0635b86b10e82029c05488bd0bbe230238cc0690af601942b9852500c21c6421b87458d620d641a38b110862143c59285ab0b4e099459b869f0072178c4d8471980d215cc030858508a601a42bd80650ae6149438c47418e82029443e811b13311d0635b86b111ba23642f088b88e33016c03480650b261ad43588355069e1c64287850917221d0415f8b950e8a00c4538860d138602c415547458d661a1433b903313f2080c4cf47418a1e2b8c35985850af610ac5c38405025a19dc52447198d6e1acc3588a6114ca299c2f086791332080c4fa406b8b26163435b86b300d6174c20b83ff179a1c6458e843707c61d2c3d0876d205e1c7e5ea82bf0e372f3c0788b448e330d641a78355068e017c5c280ef16851bae2d78a628dc3162c7ca839280d701ac02b8b1d00ba2f345e98bc50d6e1ac42c285810ae60d641a3845304c610dc3708bc907a60ee4371c985144a178450f46e186b2015c1a3826306aa0d3c2d585a7175e1b845eb406b8b26163435b86b30b0a15ec035842b0ba501ae5e980050d6a1ac41ad85850af60d641aa834f068e018c03380e9163a054437586e304c610ec5e485ab0b4e2ebc5eb90310d3e26e4035865917a91bae2c9858d0d6e1acc374c3ed0ba51b8e5c28b1d06b641d45e98bc50b0a16041ac834704c61b8c5d885ab17920f4c1dc86e7916e207a371c35b20ea0d3c1a39031117221f417b811912f11b8635885850ae6017402b8bcd08a62c7481884370dbf1a7c4d040558af6160425f8355069e0aac35a8b4b17f630045ee8ba517fa0a7425286591389014e02a800100a5187e30f85988ccb0a0c07446218bd20f8c2f9cfc30f0d14ae4b98fd513510686381877f0f3e0684272c5e70b6218fa1e1c46b20d50b1e23985390b1109d623d80e884db18842a0869c82a705c40a9426b86ba0a7c11e4147859e0112089c59d070904462ce8388820f13d42ad846d0b110416082881904da20d2082c27704d626da03fc2c909e215ac86b8104808b13e408740318d621acc2958113008a044400d807f00c2041c01886b30d621f5c5a8800b001e1baa089c10700621acc358835b0b0215ec1a784bf0226054c27241118d621acc2c2835906b6044c0768839020e16041aa8111217a216a03fc107008a1acc35885850b0201fc00d80230dcd01fe0a3807f008a015c1e1411380fe011402b86b30d621f5c7ce83550d621acc2c0810706b6044c42d807f008a015c3eb82c7001501fe083800d002601fa0a3c10700621acc3588359069e051c13a800f047a1bac4b38bab160e08545ea42758af61614083827508560114031814700360f0e35986b10fae002a13ac0390d621acc52a8461028e1ad455186b706b20d3c1a385d9047a167c2e985bd04ea20e41e1804703ae291412f85af1eda26ea2b4c24717750f0e08386b30d621ad4551803912a616c41e14275828e00a402280a30d661ac435a8aa300721aa41ad857b069e05b413b80d50dc21b7c3b287930f2a1ba440e85af0b6229144a9804920a6216c4e682c909e2042407e81531155051e08386b30d621ad455180390d6e16142c08359069e09d452a8147047a167c1ec85d3148a16f42d783c397f62f8c2028b0484eb16141ac835b01da041c02286b30d621f5c2c0857b068e10ac03182750046111c063825f0b560f641d842758d621acc2c281070f2107fe80681a4820f1acc35886b515461f5c01c85850b02041c13a81ff0b5e16c4522895312ea0f5a0ffc6b10d660f0c13a8107008a1f5c2c2858103fe005c191800b00360f5a1e1cb7704ea041c35986b10d6a) (ReplayFast.packedGroup 6 0x15cc26f890f0a562dfa48ac5950a3a1262486c6b50d6200e454785b1127d23c61f485d2867706e41a7834705ee2ddc19d85ab0b52243417388f10d3e1cac0d8829891e316a417386b70d6a2cdc48a8299036e06c44bf897d0b6223c248ac5ab0d6e1ad414c81b10e56178450689150b6a20144f3491b8c02301a486c5930b1a1adc35a86b30d6216142c08359069e2e5c5c4869f0ba6175420b841f07a62e1c11e83b91fa240b452148fb935223ec2d889a686772ddc1a7834705ee01ac2ca86b70d6a0d641aa825f05320ab4486833b121f091c5af490d85ce19f45c1890b848e20e219dc97f12fa16c42d788f112ee078c0f4803b067524263d586b70d6227dc2f089fa91df0ab40d387030f6a1c3c7b781f291db01ac1ad8573068e111c01187bd82be033238ac7150d1e1c743de48bd869e0bdc1aa81309173260c2ef897c8edf1dbc2c548a78d6e1ad445389df139e16c44e848a78d6e1ad4485890d0b5e24223e6cff5034906e65b181b916dd148616f8298864316042b98355068e137c15d852a837301ac2ca835b0b0a16042b9835906aa0d1c0dc85a90b4e097c22683210f9a277440288a321ba10c45da88a705be07dc38787b50e06068c0e481cb1746148456548a78d6e1acc45385df115325f433c89b491471acc35889a1133e220e33c867720291f362d485a7064201ac2ca86b70d6a15a44ee88050f56220c2f0892f14d216d450f4711925e24c42d7891c8a5b1ad435890c112a1148600d800f021e0142190c359068e097c35986b116322c9481884311342267c33c87cc837314b40dc83210a42228c45481b705320b7c0fb87110f421db484148ab8d3e17aa454c3210b561ac42c0857309be14ac0d888050d3e268445390dc8a571ad4358852a914714842d58c0d1fd6201444681b711460a62446c6b70d6a26744cd85af130914862d586b50d62223440287ab0d3e29c401c85211449229e86090c6911b16ac6068feb100a2234451c2df0f99223681986b7053206c444185e10cf227da441c6b50d62430453846c194be178452c41b983721b04296452b8a56220c31a863312e1220e35886b50a56025431b89aa8d830d641a3825f11061b045bf8359068e097c03585950d6a1ac434f8039137216c44ee89048d8316b4011806b0b2a164c2c686b70d661ac42c2857b181a1a7c005888d1362142460185d30baa125c04986c0911b21bc446842d112f1d242f5877f8f6a1dfa441c5930b1a1adc35988830bfa1eac2c587710ba61d741ff874d07c52236282886f085a0f9a441c247178521e680781a690df01ac06681330f6114b62c9858d0d6e1ad435986b10b0a16041ac834704022cdc131869f007214b481887ab163229c42d58b2f036a16bc3128a25212a174a296c0390b2a164c2c686b70d6a1acc35889b9134210c45928b2f036a16c4482852d0ba921a62d7893c90b7137c24c4859981e301c15f8be6907b2a1c33c8a8890733fd40d348378ee6162a41ac7b510671dac2c5482197f601ac2ca8fc10396276c5674817953a252c2da8a3c900b01ac2ca85850b020f4c80283d68f9b164c2c686b70d66174c2ea83ff042241223e1c6850cfe00c23d8c355068e04c23a5c013032d1c5e2c5867d8d0619f401841b98af615cc1ac834f068e0bdc29281b90e962f345c2850f0f6216ac2d3825f0e2e2f5a3d8cbcd0d661ac42c285731792113421887638dd2299c33c8a648e9715ec2b98525069e0d1c17b86b30e962e2c1738bfb0ec61f0c364476386b20d1c12f81ad0b521d8c395474b869e0d1c17b85930b1a1adc35983590ba617541ff821103e61c4c3ae874d07c60f943d8850f04be10c42d58b888e2f1a7c36446d187fe0f920dcc57b0ae614941a7834705ee164c2c681b9179a2e1428787ab20361d2c3d0876d0e2e1b444fa47178b0a15cc22685a721062f5a368c7ab0d6240cc33c8a66837308fc1a7834705ee01ac2ca85930b1a1adc35983590f9a174c2ea83ff04221ec43a5874d0f421d743b6871303ea091c38b85a90da23f4411e8093001606e414c47cd8af615cc2928b8b05ce091c3d58bb706421ba238cc5950b1a00541c246e98d661ac44fa89fb0cee27e2098c2bb053102f633a858a80d7164c2c686b70d66175438c806b0f9a1ba403380bd0496028c100835906b6161402c80e9068e098c2c9858d0d6e1acc358857b0ae608440f985d30e1e1c4421587b50f421ce43b68805102e300434f89a110321b2405381311181205e05e871900d61f3412580a304020d641a382630d6e1ad42d38bfb17d610ec1c9899b0b5e2672402c0670af615cc28f82bf205e2ff23ebc5df102e029c45e47d592ae177c4aa46e9817a028c2c9858d0d6e1acc3ea86e904011f563ea834f0e320d1c17b80bd01460d6413186b30fae1b24402880f933e19e44bc48058d921adc3d487e58bbe26b23ebc719017a092c03547d58b26163435b86b30af615cc29283f10ba51f361808719017a01ac2c9858d0d6e1acc10885d307fe1f343dfc7bf07c51f3621b80bc8f7f1d343ae87130f27092c0f94787849607da190c5850ae616ac22640bd8f26018c02b85850af61c641a7805f06421e1c5c5835b02a202f43588573068e0bdc2928125089a1a7c2d38c008f270c843c385930b1a1adc35986e916511e1e21685930b1a1adc35985850ae6)) (q (ReplayFast.packedGroup 6 0x23c44464717900a1c5a08dc8050b2a01ac4ee86b10d6a194415685930b1a1adc3598839047e069c384871d0ee6274408d40bd817a205a41cc52d0d621ad432882ad0e2e24f42ef892e8e2f1eac38b83e913ca27d238bc58d10e1046e38b8972811716b446788050b2a01ac4ee85930b1a1adc3598499092e1304325849b05320a5414d808b13a201ac2ca859307f640fc21683470ae60d6c0af86b5069e082c82c811b17760e5c39d87a10f0220e4412c52d0bc222944a0411b869e01ac2ca859307f6082c82c903f085a1ad435983970e721cec3da87a10ed61e0441288fd0bd617a44818b93023602f44d7411b8cee220408d88be904b01ac2ca859307f60ffc0dc88218422164c2c680b11fe220920dcc52d0372229a045c8cf0b2a1264260880500d627742c28573089a022c11f882121ba14b42ef8941112319dc40b48218d660e5c39d87a10f0224fc2f5408b8b0a15cc226834706b616540af880500d627742c9820b019a03244f28667011627d4448843111fa20845db48cf8b26163435b86b3119e2ed45f88bed0c02162c2ea80b10ed208445d187b312ed233e2b9857b0a4616b42c0857309b2233a49fcf9712631a0433a8a6491d723f4481893c919f20142ca806b13ba164c35a86b10ca20ab4498903f07f610b4467820f047e2d7c5bb89df12e624ec3e185af139d233e35886b50ca20ab42c9858d0d6e1acc1478f6916be2ddc4e883470ae60d6c0af806b0b260d3c105892f20b21ad435888cf11d61784018852d1536422c4e448eb8d6e1ad43598a951282271c8458a92919f22942968b930a1a300a452c6b70d66178433b881711d6276c45248918d6e1ac44488a350bc228ea448c6b1127e14b444888cf13b7046c5c9493f8d6e1acc2f08677147924c61a3857306b6057c2c2844d16be24fc11f89db034e1c2438e87890e0e1d743a686b513be26242f485af0b6624c249fc5850ae611344f289f521ba1eac49f49f58d6e1ac437149e78d661ac452e8a5f0cee295a4f2c06b0b2a164c2c6820b019a0324000801b21420e143d749e38d661ac45198a2b0cee28c24efd009034d20f635986b1107a1f0c50186771401276e2188b6e92e325c439d49d58f421e023d8c2f50f6127460fc85d4930b1adc3588c01180e10c42848984939f16cc4a1495192a22e5a180c1f9060127362fe869f12fd272e7bb872c938b17f434f868e937b40945cb49b785ea14924d4d08f06e126265c98bfb1307143c1f3486f834201ac2c985850af615cc1ac834716322c94437826508aa2cbc10782f51622262428289a91306148a4d4c2df165e1adc35a86b10ca23da41568b330bf2162c3b5876d0f6a1e8439c87030f6e069c0d2868f0f5617841c985b514d1260e2c686b50d6612444c186250bf22cca4c4c06b0b2a164c35b86b107fa2ca4218850f130b3e1c4cc4983898201ac2c981a1041e0b7c35b86b50a0a162c3b5876d0f6a1e8439c87030f6e0e5c1ca868f0f56177c4d985b5034521be59286b10b0a15cc1ac8347166e21bc4c18b2b098a099422a869f0d821eac4d5483d8d661ac441e89fc930721bc59b85fd034201ac2ca859306b20d1c24c850504ca083c34f82df12ff1a3c7c587b692831adc35a8a35152616d44a0497d8c02162a49ec6b70d6a24f24bbc6f712eb07240be497380d6165435a89dd100a244449d85b30b6227a24b8c7a10f0217aa4abcb6b12ae2dfa4b3c06b0b2a164c282850907fa2ca24b2ca71133a178453446c18d6e1ac4360899692c7275431a8a5a92bb16ac41a81b112ba255c5b5495d8a5a23ec2f081f092af13145b941f18d6e07c241ac59500d6002c2c686b50d6616042bd835906aa0d3c14a81bb031220d24aacc0312a703cc5c9495181e6301a3dec0210f79253601187bd80d60d6c2b983470f79252e7f58c00834306845b1493b8a5a1adc35a88170cf2244450685b513cd205e35b86b50d66205a41cc8fd120617a20dcc6b70d66067c2f0894b0cee25020d0c1a10b5616a40dc81b1161e20144a6433b9f220e5a0f8c93b151628b20dcc1a10b5216ac19d81b903e2201441c81ad129b2ddc496c90f0a5b1ad43588039218214b42d98a42921f1a7c5bf486f8b0215cc26f48398b2a01ac010800b052a16a42d5858d0d6a1acc2c0857b0ae60d641aa834f0376137c0c48915106b07ac00884b70c4a0aaa0f8c1a10b5216ac19d81b900d616542c986b10b0a16042b98359068e098c59b8455164a1a7c1fe851d1656135c262852b0f56297a0d0c33b03720d641a3825f03e2169c4378b2f16322cdc41c82470bfa1a7c1568835034121be2d3806b0b2a164c223802310de0ff241cc5a70d6a1ac45978b19166e091c34f852b007226e41cf85af131507c61ac834704be0cec0dc806b0b2a24b458789dd100a07c4156864b122a243c5bb893f176a2fb43008838927f23ec35b86b116be24bc216838d21b6177c4c3492f834e1c1c384875d0e3a1cf43c483930bd216bc2d9894891f71adc35a88fa83e320142ca806b13ba0d641a3825f0b261adc35a86b10b0215cc328829909820b7c26c851d07fa10b448788fd03e2240c49789b2920716c42d9898883e3164c2c686b70d662fc41cb87390f6a1c3c7b781f091fb1acc3588905120619dc47e493d936623fc497c5b5130d24b61a3835505760d641a3825f0b02) (q (ReplayFast.packedGroup 6 0x199e04580a30b560d1c1ac82650b4e1ac44d588fb0d3e30321d5c08b014607c42d5834706b2099403585950b2616341aa820b041e0eac0f181e90306061400f8fe487570eac216806b0b26022c05181f10b560d1c1ac82650b2a22041cf87ab086e23c45fd83fd03e216ac33348818756022c05181f10b560d1c1ac82650d6e1ac43d58880875701ac0f885ab06b216541aa83ab1247078c0f4800f0d83007c00543ab8116028c0f885ab068e0d6413285a70b0215cc1d584db0d810eae04580a30b560d1c1ac82650b4e1ac41cd83a5036a2eec606824d0d3e26aa0f8c1f10b52255c1ac81f1068e022c05183ab04c616042b985a909ae161422a86c1124606c4496c7ab087614ac5fa49238ae6164c2ca85850116028c0f8845500d616042d484d706b20d1c1d582630d820c041fc8829036a0f5c48188d5803a002a452c819014e23023fdc06b0b2616542b985850116028c22a83f90b1a1adc35989d10ff520a621d8bf08ff7022c051806b0b26082c45289170ff6235405288289243258c52f49038b0a16041bb83d28ff702a405587fa875707c40358593075615cc2c2808b0146115403585930b1a1adc359857b05ea148c81f83011206274435986b11342267c33b8998920715cc2bd85230d6e1ac43258f8691e31ad447847118d6e1ad438848ed8f7a2f5a41ac835178523ae5f88c0d098a300a407c6b511d507c62c0857309b2022c0f888ed10d2028c1a3835904ca15cc2c284550d6a1ac432882ad16be069c38487030e3a1ed43b9870f1206203c21d897d17d9203e35986b1101e2682481c08b0ae6161405184550d621ad432882df1ed20a3c4818969087640a45e44903a0522f52476c08b0ae61614051845500d615ec2c9834706b2099410782f50a4640fc18088ed049a2d7a480c5730af6148c476c64b133107c604580a30b0a15cc1ac834703e22fd45e18c0711da097422a843b0d66022c5eb8245133e1ac44d086010cf23e0c81448f1927a240c48085af11e523b60f88bf50116028c03585930b0a15ec2b98359068e1154132820f05ea148c81f898491d72504467c9430b5e248a45fc6b30d6215ec2b98a5f14ba279c33c852305ea27ca452c6b70d62265c440c9a70bbe26aa434c24d04962ec241acbb5098a2ee23decbcf098a2f220dac6b5036a20d23cfc3971f261c3a0f8c5810ae6135c0f8808a860310dc21d8bea83e3028c1a3835904ca0d5415d8b5f049a14aa0dac6b503e22a2c43441a18d6e04b42f08a188117022c2d481a10b26163435b86b50d660c0459b85fd0d3e17540588211162a20142c5829b0ed6189c14a87b5036a0ab43cf863e8603022c2d581a100d6164c2c685850ae6095c10782f50f7a113418083e910e120d60f88a2f0b622482180c08b0ae616ac2ca83010b52160442d480583021d162c5908d0ded0c0604581a100d6164c2bd85730602148c17a83ab841e06dc14c4301811616a42d585810ae6135c358858506022c9422a8b371656259c34f84c515110c0604585a90b56068412b8021106a20140d88301125a3032180c5a90b5616042b984d712ba2dda045c881075615ec2b981a101161d1429285a706aa0d1c1808b3691030eac2bd85730342022c3a285250a0a01ac2c98359068e17f434f888116320994597820b041e084416f868f01621edc58a87a103921bec0be48818e8a169c1aa8347060323b415d830105311d162d387b08ccf169c2bd85730f62148a1d5c08b0b4e0684035859506aa0d1c3d8866709320eac00582bb05320a543a2808b0b2a12641cf85a7074a06842c6886f166e25340fc90a690df1a7c427c52d16ed1d161ac83550312078a333c1a10116169c3d8806b0d6a1ac4333903f0736111c5978b3716562c4434f850d00722a6c2d78a3a8ccf068404585a70f62254434f806b0b2a192c3a289dd0cce06e460147458d6216142b9845316521d1453346678d3e01ac2ca89dd0372254a325c64b109e2e42325c50d0a122e2a0dcc6b50d6200e454d85b1128d046e35b86b300722a5433c8a048117068403585950b261acc2c2857310de022c17a820f13ba201408d8bf10a5a25cc49d86790bbe06e422680c1110204fa08dc1a110de16b40458b7705ea0a6432588050b2a01ac4ee8593041e1acc2c285730a5a25cc49d86790bbe06e422680c1023604fa0dcc9330b66288a045c1a110de16b40358595119e2774402808b176a2fc437581b911020d6c2b983470ccd2206402859500d627745f8852d176a164c2c686b70d6625cc49d86790bbe174c05883e91746072449941b997e220142ca85930b1a1adc35984990c960a640dc89d10d6a23aa375c52d17121ad42c2857b0ae614942268beb0a1e25042ef86eb143920e61cb85e90e2f275439d408b834221bc46785ad06b615ec2b983470116149438b864b0532199e0af86669043005c0cb466780d6164c2c686b70d66174c2ea822d07d207e4333471780d616542c9835b0ae60d1c24a849b02be046c38b8301041a0a5c14d85930b1a1adc35985d307fe208238bc06b0b26163435b86b30416174c11683e90ccf033433380c8823720142ca806b13ba14b408d8717060224ec2ef88050b2a01ac4ee852d0b26163435b86b312e619e42e98ff107d22ecc1dc8a228e2f20142ca806b13ba14b42c9858d0d6e1acc38b893d0bbe) (ReplayFast.packedGroup 6 0x24c435b86b50d62299c5318a610b6217847f946e98dd21f0c3b146df8dbe00ec35a86b10b0215cc32684d906ca1f462df85988f9f00e435b86b30f9d1ec629685df12751d8e35986b10ec51b7e36f819d0f611f3e4fb867914d51b7e36f8365007616042bd85730b3217043e5c52510b51ee603080cc8dbf16fc0ce85850b021b641af83d306aa0d1c4a9857b0ae60d8c28f86b10dbe2fd434f864b0fa51b7e2bd857306c6147c2c2844d0b02135c32587cb0f9e0e343e846d98076166236bc00d20f90ea61dc83a3893a0dba0bdc1c9034e407c0bd437980761ad4358864f0c9a0ab4260887886431c7436c42018eba1b5a0f8c35906aa062c0f141b18b0a16041bc83d281170ea4296406b8b0a16041ba83d28077080403585950b26163435b86b306b20d541a7803b036606c40058295031207ac006808b1ff906b65e48bd307722f12045c355069e08042ca806b007606cc00581b1052a06241ac81eb0556003400882990ae6161404580a30b5611540d685a906b616042bd82f5217241d421584df0ff624b404a8b7e80770804035859506b20d5449181f10116028c03585950b2616142b98455064200ec1808915074500ee35985930b1a1adc2ea8321011621a42b98585014600ea190c93d0642022c051806b0b260d1c1ac8265041615cc2c2803b88aa022c051834706b20994100806b0b2a16341aa81e303d23f440c1818512d2002c604803b11190c863d5835b0116028c0358593068e0d64132820f05ea41d410585730b0a115410085950d6e1ad41aa81e303d2089c0c280e900160c8401d86df049a2eea36fc6df014a207c2d7882a8dbf23642d788ca8c672374052882e8643236c052882c812b1ad435883211fa60252190c6330c76275a100c20112ba0d6419083470116028c13185ab0ae6161422a85a90d621ee447888290dbe30323dcc32101161ee41258bd28f7308044ae85ab0ae6161404580a308aa199e3d58710840308041908359068e022c051825d0b26163435b86b30cce169c4348bbb17a63034477893487e730044518bd68747022c1f9834f068e0bdc1d182e708762e221f9c43b17910e8e4348359068e028c12e86b70d6222e2100c20106b20d1c190808b014609740f8806b0b2a164c2c285810af60d3c33385a710d223c41d1839b073e002c4a88499092a41ec1bd843707b2300400783f9097e08f41f9466786b20d1c190808b014609744348946840318bc1ac83470642022c051825d03e201ac2ca85810af6080443485ad11e225441d1839f0016199c24a907b06f612fc4a6804084030d641a383210116028c12e82010f720e6c43488f08f7307c431785810ae61ee43ff48a78d6a1acc5208677146d1ffe1a3832111791fd61ad858506b203ac00680e886430c842d585730b0a022c05184550b5225743fa8c0d17ea10ec38847f596ee0c844ae85ab0ae616a42c0852d0fea06dc453863b09be06d23fac35b0116028c2c9859500d607c419085ab0ae6161422a87110602245483a83f90d6e082c4788917015202ac3ff87f90b661fd24aec5ab00d616542c2858107a60f5c00e90068643022c0518359068e0994190495385ea04c249fc6590c811c4635b8711127e16d42d88a1e927f1adc35a8a690b662882440c52d0b0215cc1aa834709be0aec1d4c3a903690c860f8808b014601ac2ca85930d6e1ad4358835b04160c8444085a71786303412688f10736254421b8c0107f2245448b90750fae24fa440c881128f15cc2c2808b0146115449e895116ed24f6045843b16d51e8e0e581a486431e8c19089350c5e250249ac52b073e21ba48ac51d07f90c863d1862f0641220648a8b5e8f4718bc04587a3122a24d41cd8880922b093404547b989be24523d1c62f0b591e163c287a287571e143dc43a98c76229a0f8c08b01460d641a381f10b56169c13283ab09820ea4434893d038a251c2958bc3180e068c384871d0ee625f24a3c1f10b4e16ac4a0c355068e0aea49ec93d011607c42d583a910d2028c1a3835904ca169c03585950b26163435b86b30b0a16041a78941128e303447883a312a210dc60083f9001641ec1bb83d9001e3ff24a8c6b70d6a23dc4ce85b11335251e49e808b03e216ac1d4886907561304051834706b2099435a86b10a560ab47f687090e3a1dcc4a3894d137218c42c5494d8d6e1ad431985df1365251e35a86b1134218cc4ce49418d6a1ac45dd8bc30d3e24fe01c89b90b62241249ec08b03e216ac1d4886907561304051834706b209942d3842d073623c45dd8c0d0a560ab40d387090e3a1e2445543a98116028c0f885ab068e0d64132806b0b2a164c1aa820b0752078c0f481850d8124d635a86b10f5609345dd8bc30d3e240601c8a710b6224d21d4c3a900d6164c04580a303e216ac1a3835904ca083c2d3857b0ae60bd4291903f12660934480843717f6300434f864b037124ce5dd8bc317722edc284869f03710ea603585930116028c0f885ab068e0d64132820f041616542c6835507360ea449981e3030606147f2493380d6164c04580a303e216ac1a3835904ca083c1d584c10b4e163435a86b3110209344788c0d0a560ab414781a70c4e1c24604871d125f1dcc817488197762f0c34f852c875707c42d5835900d616541aa8923011607c42d583ab10d2169c2c0857309b6))))) (q (q (q (ReplayFast.packedGroup 6 0x125a1fac36307e90ff61b183fc821b05cc086410f82e6043a1fbc36307ed0fee1b183fa8ecf16f47f846738d6a19ca338c6b50ce119be35a866e8cdb1ad4336416182de0582353c6b10d4d1a9635886a48d471ac435146a18d621a8234ec6b30d391ce602d8738828f05cc0a3472180d240fa385c06b1791073e0e7833d0e421eb43854727867a15ac3b387268edb0cf439487268ed3008c1da473380ae036404d445783920692228c58b1efe1e02133c4570ae21142130c2610686099a37bc49b06dd14ae1b285810af615cc1aa834f097e0aac24b89b7052d12661558296812b02543d5852a86b70e4c180cf930df104c6098820e817b17f448d40b1980213145fb406b8b7e01ac05e8bb51ece01ac1ad8b250ae6161422a849906ca2fc42c08bf50bfa1a7c0588ba30e660c0403483f907fa105c28283d30a5a162c0e2876d0ed21e843d987b70dee1a3c0be82df04220832399cbf10d6a1ac42c2858114e21d3432c873307a50d6e05e806b06b62ed23b5c74502f91cf63b4858a8e670afc5f9449980d62fb405e8bb50b0a15cc7b38bf50c021a7c2df858b0ee21d74399849908aa2c9439e836300d20fe41ff841717b60dc424f8b488e7b2fb4358857b0ae62fac28f83010a12299a24cc06b017a2ed42df835b86b616142b983470932095c01084e9089a1ee417a815e89d30184274406b80d602f47b38b5e8e07019436fc2f5041d12662e0806906c600ec39e859886fb1af41f385050dbe0b161b2849882f700441eb4095812a1ad4358892080d70b1438185c100d205ec1b2803b0b0a15cc2cc873d08aa0fe40358b7706fa243c3a6c6b50d6200e453885af14491cf601d82570042083c0df82f5030d1c0e2e080bd0b0a16041ac835517762f0c34f80b103c614b41e9859d1fe1159e34790430e990b1605e817b0b0a15cc226870306ca0d6c2c0857b069e0d1c16284df09321494032856702c604dc0a987398b7e08b41064709860210c459447038d6a1ac42c2858117762f0c5db869f086200e453886590b5e2ef451282bf07a51b7e2608f968c4708741ca418786b615cc1ac8355068e095c010820b0016061c0af81eb007a030a2b3c03b06b616141ac82570042031c10381bf0016021c01e80ec858b0d942c0857b0ae60bd43e541919f6a0f9a0bdc17b0b8206420bdc957007605ec0c883630b3201a42c0857309ae1614162820f04ae115445f837d88762c3a162c06906c616142bd857305ea148c81f83fb08aa095c2e7820a836b095c01081c2832316042b984d70b0a11344ab857b0ae6147c35889e7107a10c417a8c010c961a7c544417b8b0215cc26b80bd06b20d545dd8bc3106a1a7c0bd890d0cb2078c8408bbc82f71ad435986b10af615cc5468a8f0cf219dc4ff8a8502630bd429140bd8d6a1b7c01d86b102f604c432782ad17e202f403481910e121c743b9858b0bf2166c5f941918b22163c0d381a51fda08fc0e481cb164a082c5d18acb03223e720bdc0bd00d21b7c2c8858f02f606d4106820f047e0de421685cf07f106d62c086df0d6a1ac401d817b0c9a15cc32784d909820ab405e86b3051e06d416284910c5230242fc858b0ed61ed439c8703072e1eac0d342c58d6a1ac401d864d098201a42c8858f207e0fec24b842d07fe0df424d839717c61cdc0f8c7b3058906d635a86df00761ac40bd864f051e0bd42c0864d0ae6136426082ad0b1e1acc0da81f1092218a42b38397072a1eac1dc81a70e121c743b9858b0bf216745f245678e721cf43da875d0ed61c1c2c581a50bf202c47de41f1868e05ec36f857306b6057c05e80690b22163c0ce8585069e40fc1fd842d08aa0de44ee823f104a416410541b58b0a16042ce83d28363159c1c9417b82f61b7c2c8819d0b0215cc1aa834709be0aec24a8295093606c40f88623036a1bae4378c0c836b220460785f90b161dc42ce875d17ce1ccc1dc836e82f706741aa834712a616042b984d7017a01a436f85910b1e15ec291903f07f610b4035895512ae05ea0c7c21d06d905ee1cb89e30e7e40442c7819d06b20d5454581b50346078c11f8187041502f635a86df00761ac405e81310c9e0ab43268bf10b1e06742c0857309b21bac14b829b03e21ec4032820d041e08440c7823f02f62e8a375c5810dbe1ad4358803b017a04c4326857309b22fc42c8858f033a15ec1ac835505ea149424b81b10dd602c40f1413197e21b7c2c7819d0b0a16041ac835517ea1a7c058859d03c60f4c29640bd8dbe1ad4358803b02621934260864f055a163c0ce80bd00ca0bd41078297047e07c41bc81a721ba1c1c384875d0e3a1cf43b983950b160edc33e893b0ec716cc48840bd8b021b7c35a86b1007604c432685730c9e136426082ad0b0a11342c8819d0af6149424b81b10ff60c0486e87ab0862069c594870900c2277438e852d0ee6177c05e4131833a0d541a3876302611ec62c28573089a1b7c2c8857b0a4a1ba424b90dd03621ec23b1c5850ae6113436f8591033a15ec17a85250ec6125c24c81b109821fec18090dd08623004594869f00c2277429647fb833a0e5c39c873d0f6a1d743a4870713121c440e281f1034a1f4e15682948ec7067436f85910af615cc292864b0ec60c0486e843118022ca434f806113ba06e23b1c5810ae6135c2c2844d0d661ac445f8a6711d6) (ReplayFast.packedGroup 6 0x28d603585bd0ae6161422a858107a624ac55d840b007606fc21681a1146a2f4c5f8856913752aee35b86b306b20d3c2ec85d30b3e08f455d8a4e93772f4c21686b30d620fa41bc8c0d0d3e22ac4dd89b10f1219fc35f81f6946b16042c283d300d623c43cc90e30e86063e0c78392834300ec49581bf0b0216141e9840b0d6e2ecc5dd8bb511e214b41dc81a10bc20fa44488a34925716042c283d30ae611542de836300d600ec010801b0f5e24ac56b8af38b3e1662495c6b70d622afc479892b15bf1784492440b8ae6161422a80630b7a0d8c03586b70d6616041ac834f07fe17642e9859f0b3a08f41e9840b0dba2aec527802100362afc56b4a4f807606fc56b8a4f157d2b5e5cc8ba9173a091c4784abb8076036405981bf157e2aec5cc81cb17512afe56b8ad303922afa56bc1c7039a2eea205c06b0d6e1acc1ff85d906b20d3c1b183db00c616f42e9859f047a1b7420580872161102e03685810b0a0f4c051840b0f5e006c527c00d009d1b761ac8a4e88171adc35989251252200423085310dba102c3a886da957330241b081770d6e1acc1ff85d900760d641a781c51f7a07345de8ad7004a06fc55c8adf017e095c526823c95bf00ec01281bf02ee1adc35983ff0bb20d641aa834f068e098c0fc84989573071401d81771f7a2ef401281bf06c21adc35983ff0bb20d641a383b115be2b9c5fe8ab9160e08b41314ae78d6e1acc2ec8359068e16f41fc81fb04c52b7e1ff8adf17fa018c571c5bd07f12b7e0bb8ab9160e2b2e02b866295731adc35983ff0bb20d641a7806d080a08f45f2859d10e12ad61688670955f001400180e901ce0a1c0284aa38a6e1492550c01707092a7e01281c2953b0984131802504f6070254bc4fb09e60eb254acb1f164216222dbc6590b6d2a4e14b829515230b7c1568f7c951f03340628a8d84fa03b2545c4c5072d2a2621883e2950f2ddc5ba835c950b3f0c1f14a8381e603c469b4a018936280252ac24514a929f62608a7389361252536c49b092529ae216839694d30d9483e4a6786ca222a532c15f0199298e188827906b9297e66184a51a5529765808aff06b9296e32c85ba94b314141f24a57854e066a52acf8910663e347bb8a5183e60844524cfab032d29161e581e8947b12746ed4a3789fe043a519cf890b16400c7c886fa94630ef41c94a2f842207d2516c3bb18cd28ae2628394944b11bc1d84a2385a607a2510c2a70529287e26083b4943b004c7cd4a19876e13041d94a17804a008c6b54985930a1d3a508c58d0761283635f8788940b13044ae40a18142000c04e4a0387ce280628284968fff12b424b4303876e071418146fb88661ffa35dc6bb0df51ffe3ff839293f3162c84b89f893ff08fc0d349fd9f12162c801909707ca27ee28289f9892e126c1b849f78b4212bc1c44829876e20a24f9c4c113b1279627a849493bf00541c249dd8956125a4edc4af0929276628282c492433e242c59003212e24824ebc48506e1274606d8096939f0edc1d849c981e63a024e3c0f31d0526ae7c88394934f04e40b8814b0b11266e0788c38932f03c46ea49858d7e07ca4bec0110796419a4bbc2c90e4d25ce1e383b092d33e247c68ff692cf071c0be49639436257621883968f833e247c681f505be1f024abc245034d254e50d8394929b1c340f949479f620f8a49ec1cb1fe524d61db849b20cd24c60e38ff2925b0b7c491c2ad053124861b8848507c9246e12281f2922f0ef41ca491587b215c426d49118782318a486c6590c251ede3db81d7055206fc0e0833106b923be1db839491db10b40e8481d8b4a2072475c5490636054a46ec2df03e9236e0e981be91b30ccc0b148cb81a201da45fc29b0c5522f61dd8394905320a41d848b9839a05f2440c0f31d0d21e60fa818110df0b7c3da485b838a06fa420c1f30e1a05f241fc6bf02fa07cc0e2823f037d20f61af800a8c83196441990d30c8120d60798e8c905b16941c4482b8b4a005c1c44829885a0f8a40ec01703351ffe1f183b707fe0e123fdc3cb003e01323ebc0f31d211f0614b829b10091ef616582ba8f6b0a6c14b47b388660e5a3d4c5050f5109ae188826a8f5b17943eb438786be0e1a0bcc03b02f101fe0b5807e8f3301ac87345658d5a15923bbc83f108106b603581ac8eeb019c48a476580d623b23aec06b0f7910e600884388e8701ac87247298d5e43a20b4c2d320a105160b4814481af05b406b40d382da034a084c16b02111a5e35586968de31ca4378471d8eca1d0a367c71d0d9d1b4e3ae86d28d9b1d74366475b8f5a1d6a3a8c7c10ea11dc63da87768ec31ecc3cc475f8f661dd22c5c7710b1515ae3b0856a8e4b1d7c2b5433d8e4a0cf2391c7230679059e1af8fe882af059c0ab40d582da03521e1c555078509b6359826c8ccb05d4332427582ea09d2040c015010101160b980448647005c191411386be044a088c35f02211b760b686dc8f971abc40e47b7801e43423d8c01313b11e861af8b3e8f03004c81b47738f5640ca076c17501d9039e0ba80e681d705d4075414f82e2053a1c2c35f070903a60ba80e882a305c40a843f986c60fe20b1c16f02c5057e0b7815e8beb1adc2fa438386be0e0a1c4c35f071112561b2849489270d94249438186be0e021d9c36107650ebe1b083ae87630d841d8449786ca)) (q (ReplayFast.packedGroup 6 0x2414522898a8f2b19e44d7478f8b0a16041ac8355034208a40f083d90f1a2eec1268b2e8f1b1adc35a852d0bc229e449b85b5144d1db63a88c05093e2d423a8c49d094a2d322eec03b00c6111c06385dd07611d0e01d8a9f06b20d540f1472993462694306896a8e3b1a7c60341a186b20d541a78347206206845d747098d3e2f5a36dc6b70f561ea43f286c88c6f003c1ec4631a13605f22b2c8330ee216ea232c573068e031c06583c580be057a1b9d01307c50c165ea85f90dc10686125824716310416010816680931adc3588958808f08440f9404380761e641af859d0b3201ac3cc804903420c1457e8bcd0b3a16142b9844d00760f142e380430496091c4af8b29176e07bc10a802112122e940e18017051e066a021c1a100d601245e68bfb0b0a15cc22686b70d66010c3048adf1119010e0d085850ae611343cc859d00d601241828afd078a171c2328bcd06be16041eb804306e6214c0238105214a031c5fe805f0bf22e2c7c482e7136511960358bcd17f600ec35b86b10b0a160431883d71206199c0cb8bb7174a091c10a87d4878b0684035879900922f341828bfb17d616742c28573089a00ec35b86b50d661ac42c08359069e1764108823d15420edc1eb83c50cce2edc123895103e626343878f931eee0e540d384c10c6e193460043c5869e0d6435b86b30bb208f45e681c520a6075c8598bb717fa091c2fc8ff2820b01ac5e68beb020a2fea182c1a100d61e640248bcd17d62fec2ce835f0b0a15cc2268581002a109c1c283d71fb20416594870904961592024c79906be06842c28573089a1604182860907ae004402484370f5610c4592801b00161c2c0d0806b0af615cc1a7834700be2e2429282f70a1e0b9c4bd40d583ae199a024c3c50f3216142c0857303421134182860907ae00441af806b00761ad435880d517a601243338869163a006c2328900809318243588573068e214c023804908ca041405181630c65041635b86b1020a1dcc014834f068e2c747ec80c70e3a017c18e82f7121111963b986b7069e0d1c2f086770f9e119453040d5878a16142b981a1089a1dcc2c083050c120f5c3cc803b0d6a1ac406a86670ad22bec48040d58496090c12485850ae60684226877300520d9c358804700922bec01c882f0e3a11a4036842701aa04b436d85310ea2103238ec6b50d621aa42bd834f007229c4417885702da11a406a82c9042e0cf4183815311350f163cc85850b0215cc0d0844d060a18241eb801106be01ac1e2856592a2214c276c6b3133e1ac44d0834f068e19e433b89791332119617b813500150f162c285730342113403583c4860b06842c28573089a01ac1db874308620c1444683c591462f4a182c74308621e641b385850ae60684226806b00762bfc5e9856904962cbc01081bf160201ac5e9824304922a9c3b986b50d621aa42c0835508ca17843948a710f2a1e5c3c6878f09da1c7437f905d078a159401489c321b2411c4b08857060a0b243b64b0180721a7c7b38c0c95ff16142b981a1089a1dcc3a18431076e1d3457dc67515eb19dc7e74743876e16142b981a1089a2fc457a888d0e9a1d0c34f8f6717e92bd638586b70d661eac56fc98d0b5e00e44da86750cf23e3a4d9cf8d03ed26363d586b70d6a1ac44d985df13711e662c28573034211342c083d30c121e64495cbfb17d60ee45ee4799931a2bd4218879912562f8a3ccc5810b0a0f4c2b981a1089a18243d7806b0c6222343cc8adf15f52bd62c0858507a615cc0d0844d0c121ebc5f88bdb15ea2234202843713ea3f645924afb8b0216141e985730342113430481ad0af6092c57a8a9507722cba56bc59f0ba526362c0858507a615cc0d0844d0c1206b43d786b70af62b5c4958af5114610dc5928fd9085604b42ef898c95eb16042c283d30ae606842268bf10c6218240d687af00d6092c3cc8b2515bf075c56f492b8b0216141e985730342113430481ad0f5e01ac21883b9114615a4495824b03ae2cbc56fcfd902012b5e2c0858507a62f6c5f18431111a1d341f18773200619d47c4467b8cf61a0401841018d6e1acc2c2857b06b20d3c08041a18ece06843b5859f13760d3c0358359047a16042c283d30d6e1ac430481ad13ea28d410a895992be1f563ea8958946b0d641aa834f068e2ea45cf83b9174527d61ac8355069e0d1c5828afb07722bd24afc7ab0d6e1ac44af85e112c126ee2de805d083e0fe2495c03b0f5e199c3cc476b8b7a1bb61b186d88ccf00740df46318cce23c2304c6b70d6227d43d589870bbe262a205c06b1f12162c7c6909703e62f140d6836c834315cc2c28455085a1d9c035840b03420714376859f0b3618c43048afb17461c2c4958bf28c1318245e98b05175224ac60446dd842a1daa304c35906aa0d3c1a386dd1376182457a49bb8c122f145f2892b842a23d62fc876a8dbb0d641aa834f068e18245cf463180c60d8c36e4609877200ec35a86b106da1cb47c98771071e16ec260864d0c1218c4848460986da1cd48008bad181e4244304817e8ddb1d9c0d085730b0a115403185bd06c601ac35b86b306b20d3c2ea85d3083e08f40c286ed00151d9e2ce87668343102c035803b125606fc51a81a115ae2f4c5f88569137623d256bc5810b0a0f4c35b88f10a5a1e6456f418f8772063a55dc21d0725) (q (ReplayFast.packedGroup 6 0x10dc47b4091848e068a047c0430d6e1acc2c2857b0ae60d1c047869f0c120244011802508a60b8c0b181a1012a177c3d689b5166e19dc362851f13590256359857b0ae60fcc4cf86c50cee147c4cc40918c12024404a81a11ece04b204ac043011e16142b986090122114c31982e30d3e1adc359857b012a177c4da8677135a147c09986c50f5a2cda04ac043007616142b986090122114c1d8824306c213b404a84648c671a7c2bd85730c66192c2ef86e907e61b1428f464b8d6e1acc45446338f5617843e74609811e1adc359834f068e0bdc10c86090f8619dc50785e113011826359811b0bc2196c4bd45f1831a0a5a048c24300860d8401d86b70d6a1acc35885850af6017c0058091018e04b436290cf0c9a0ae415683990c1210ac08085d9210206145bb85f121be23c2304c57b0ae6147c1218091011e0d641aa8013001a07845bb8a4f11e2203c2f08890825b243c04740918b0a0d64319408f8486010c2c28359069e0d1c04782f7012204b40118a670c1218ce3198101001e03b2319c6b70d661c7a304c347069e023c17b804304860244096802300be1b142c0857b0186031c09982c5092e0e6430490b3097d182602185810af60a3c25f90810e8614b4375412d868e0d3c17b85850ae6114c0b182e3025a2c3a171c3610b0a0d6407480eb0fea0164360412d8d6204b445289a0825b1ac43d5863281230d1c1a7808f05ee010c01d86b50d6216142c0857306b20d54048828f025a008c00f802508a6058c82380eb0576068432689a11182212c40c83a1014e18240168ab2825b15ec2b9851f0486010c1b0803b025a017c00582e3076618de83d84658b0a160431b810085c7010c1b0805f001616042b9835906aa136c15c82e307321194009800d03c2213a232c2430d6e1acc2c2857b085604042ec8185109d0b8e021836100be002c01d858506b20ec42328095007e03b2096c0310486010c01d86b10b0a16042bd857308a6197c1d883b509b60ae40d08095136225b44d0842b0082183409683dd17f902462b9803b0d6a1ac42c0864f09b60d1c1a7808f05ee0a5435a803b0d62193c0218a9f04860d8435b86b30b0a15ec04880230766025402f800b085604040c685d8812b0d8402c8662812315ec2b9851f0d62161422981a1012a26c46008509180d023e14c82e30486010c1b0803b0d6e1acc2c285810af615cc34a86a9004a06fc048851f09b60ed4229864b00be0a5c005813d011e1e52325c57b0ae6147c358864b14160b9c5ab40918d5200ec0218025037e090c1b086b70d6616142b98347052e1e54048821902be1b243d586e908a6015c061800b0e3f021c04485d88123090c01d8043004a06fc3ca86b70d6629a438f808f811e02442ec471f848600ec0218025037e1e5402c8573068e04f409b871f02c51e5635b86b30b0a15ec21590530bb11c7e2bd85730a4a00ec0218025037e090c1ac835514ce0624080800d03d51c6e02f8137010a030a354c9410d2b0b8c021857b0ae61b1415c851f0d921eac1238f63176e180428342e380860b8c349c6c50e350b8e14c8bd70bfa090c5e280390d6a1acc15682e317aa166c312849b0ede162c3c290970c7e0dbc2d78bd285c70ab45e682e317a5198624d865da11e0dba32dc5e10f2911867e6871284870d641aa834f068e2a1c021803b08c22a7c35a86b10c9e1adc359824318022f5c5e182470f2e196c60785f90a0e20dc2ef86bf136a19e40fb465b978615ec2b9835906aa0afc840851f0cba2eb2121c0430076118454f82430d3e1e5a121c461048600ec0218a9f06b20d541a783470f56068434f865b176e2ebc2fe85068cb7008c1238bd502ce0102121c6b500761ac43278043153e19642fb898d0486196c0118661106626343bf88ab21a61dc401d869f033e18f450c85ba8cc30d641aa834f068e2edc2838bae8cbf263435b86b50d62259232dc98d0d6a16142b9845303422672230c0430b3a118436282b9055a2ddc2f8857b0ae6147c32d8bcd17fa2fdc5db8247210218047e08ff28cb7196c1ac8355180a2ee45e790811ec62e9c32ec1e3039223f232dc6b50d6614245af8b7b1eea189c3cb89af051e19e44bd45f18af615cc28f85f1179a2edc2fc890a8be317e441b858b20223f0c2f88bb91ee22f3a2f8c5091f4e3dd45af4461855a167435a86b30af615cc121846118122fec5e98c0d0c4e0afc2fe869f051e147c28387ab0d911186021859d055a090c23083670d6a1acc2bd85730be2303c42c8bd70c4e0afc30085090a0e0a3c28f811b0f56177c36445f18e3e1a7c2fe80430076141c3b7842d0f561e143cb8643004a287a230c6b50d6615ec2b98bcd18022ff42fe869f0c4e0afc840829b051e147c5d286c90496201459482150046059c57e42438086090c171846118010b8e35b86b30bf211845558bd7106e1afc28387ab131a10d40fb86610cbe0b8c2f886790bbe26d22f8c6a9007200c42f885ef0d261a5439345078b163f0c41b86bf0d6e1acc0e883e707fe1f0c51785d888c317e432c869f0c7e09263c2876e848700ec3548aa717f62f4c60685fd0d3e1dbc01c80310f0a1a4c34a863f0c86197432d84c1048610b421b83b500462cba121c5fd1f1227542c58fc303a20f9c45584610a0e092412187268f2f1ad435889b900720d641aa85b10b5e) (ReplayFast.packedGroup 6 0x9940ce85e10422173c1fd8505006200ec2c581fd07e500c601d86b50d62162c0fe8ba71806301c38e8659100a00c43088a808bc30d641a38043088e099404585b70bf2023c35b86b30bb20ffc7b3908f007616042b9836d076e136c1d945b786f21814021808b047e17842db46058d6e1acc116841f0bb117862fc8451088e10b436280690ae60d1c0b185e1115626f22f0c57b069e14740a981388bbb22ac5d645b78b7a0de4034808b0086023c01d83b107f20edc1ff836d0ad3425c2fc858a86f31dac2cf808b008616f4047876706c608fc01d85850b0215cc1ac834704c6018c22389bb07620ed41fc83fd076e0f6426083ff0a0a0db439787311f1a1d5c09683790eea057c00584ed807e03121bcc35906aa0d3c1a38ba714ba2f3c0d0c21503e5061e2de836300762bca045c08b00860d641a3818706f2111c13281a1085a08fc7c489d511563d9c6074379830e10b43b3808b17ca2fcc60483b9008608fc37085fd0342303c1bc8bbc830f16f402184ed000a023c1fc83ff030d13b6045876717ca010c01d8359068e13b4132826315ce068403583ff07620edc848452b842205f2276c08b0b7a1d9c5f2803b00c60fe41ff818707620edc1b690970b1617f43008c0f0d8a301210cc71503ed068601d86b50d6217f47f18c0e830f022c3b38be5008608fc0358bf317aa30241dc836d0e5e425c7c6858b026319f40fb408f86b20d1c011802504c9022e2de859b0dd901261ff836c8087061c021859b16f5010e5bb8043009217e4045808f0d262f5a047c1310086023c3b3804916ce00ec39e8fe11f5e068440288b902fa0a6c0e281c904322b643338bc28433180c2c0857b0d8a12d41f9849d04320dbc1db878c87e73d9c5dc41a18262010c047876700922d9c35b86b306b20d541a78347042208542ec83ff083e0dc4584849d0d8a2972024c5f70116023c021803b0e7a1dbc3af878500920fcc32c865f088e06840128a9f037e0ab40e2863f0bc216da1f9c08b011e010c01d8bd3049615a45978025037e111c4dd85dc809317dc0988f8913aa00ec0218361011e16f4579808b06b20d3c1f98bd309da26ec11e8b05042a0122276c42d11550fce2fb8f8913aa19644c688aa85c7092c4554187811e16f402183610db104c601d804306c2023c2de8af316b5022e04785bd00860d8401d857b0ae6040c03485990416173c1fd808b030e2eb43628130830f1414034820f02f30b7c4e6408b811e01a42de804306c2082c107817916f60d6405e85850086023c2de806906c200ec2cc820b0b9e0fe422380e90422040c3b385810af615cc0458be3152a2bdc0c3801f07e605f437c8f770ee2434c12182e317660ecc54f84c1055a119415c8be688cb17dc49f43f3807607147df866717650b8e01d86b50d620edc1cc85bb0c9a19645f34243849a068a0c3cbe30d6e16142c0835906aa07ac1ec8ac70a5a23c40e680d10bc2200a045c359017a1614021808f0b7a01a41b0803b0b32082c2e783f9088e03a4108820f02f2040c3b3858106aa0d3c1a381870d8a0b8c1f981eb07b2090c01283a705762a1c0458b7e848716040218361011e16f401d85990ece16141ec835506b2040c0f580690416173c1fd81bf07662afc248824287e716042bd8355069e0aac25f8295092a051c1cc8053038a23d2171c4a51675061e04780690b7a010c1b0803b0b32082c2e7818707f5090e1ac810306aa0784021808f0b7a01a41b0803b0b32082c2e783f9088e1d9c3c788f884331ad4359872883fb1d6484b849d025a28641b741878af615cc098412d8bf612742474095803e0eca047c6b70d66010c1b0808f0b7e00ec2cc859d0b0a15ec05e842b0bb2040c2b98095025a01940fe80610432114c36d86e8825b0d541ac803b004a06fc0f586df007600940df83610b3216142b9812d030e114a096c3610076256c1d840bd8b7e08b402d820a812b02543d5808f0206010c1b085bf007616642cd859d0d6e1acc2c285810af615cc21585d9042202f4229865f0ee61c0c096824d16522a545888add0a4a143c2028a46825b2e645de860d0c0a201205ec7ab00c2090c36f803b0d621ad4326857b0ae61494162857b0ae61494096835906aa078c49980bd0e7a162c7f08fc302fa07244c4424380c2008c1ac85850ae60d1c12180ed0186057c03086de8487018412186df004600ec1d8835906aa078c2bd8573069e054415582950a5614944aa8147104a02dc029424380c2008c1b085850b020f641cc82e3018d02560218361011e16fc01d85990b361674081858506b202540118061041608442e7822d048610b406383b101da0b8e01f800a84870d641aa81e30d6a1acc1218bfb17c63024582840503a22644302898e848700ec35a86b111e225441db83990c9a23ec096824318022edc5fe865903922522121c2e31fc2090c4ba8bb285c71df439e85eb0c7217e460742439fc23ebc0be836d03921014577412d86b20d541a78347173e2e945d58ae5175a10142fb81d0812b0d641aa81e3007616142b98453012a007c1d883b7025a2e9458a8ba9086e2542096c12d0cbe1acc1218951133e2f8c604860b0c0a1972121c24303922edc21b8b1884872fec21b8b2e825b1adc358890511fe177c47b409586b20d540f185850b020f644788bfb17762b4c5978ba9038e)))) (q (q (ReplayFast.packedGroup 6 0x1d3434f8ad88bbb010c1ac834700d6098c02084271f421eba283c041076e2c143a686830a0d0dde02083b7008608fc01d86b50d622ea42ee83770e2106b62f0806b00820edc021823f0d6a1acc0d68bd30a560ffc3a686210b5e29bc33a81d08bc300c42c285730899022e035808a8b6f005c00545b1853a05fa020c04116ed135e4558c0c87e7085443b43df8bee17ec60686c5180507ee2ea81fb0ba50dd60188bfb008608fc108823903e62c14389840515090bf62fb858a857f16fc01886b70d6616142bd859b05fa174c101c22d085502ee0188bfb0d6e1acc1ff84050bb208b458240418062010c01d86b50d6201041ba810307be080c3278f61017506ae081806b0062010c01d85850ae60d641aa81e303d6095c0d583cb057d080e1ba85bf008201ac3628103008600ec35b86b50d661ac42c0857b03f20bf42ea859d0c9e12d47b0820307e61db45f2875117be12845a343f38d6e1ad4514891f0b62289a1efc06b0d8a15ec2b9851e86ef06a4327437580820c167b3808a857f114c1d84271a0221dea08dc36504e502c6156804985360a52020c0490162010408d82df06ce061c7c18151a056010a08dc367030e00c40a8840b1802196434f811a83f70ffc10881b9930a0f8a0a8c367030e00c4021823f106e102c35f8bfd008e1adc35982710bb1046e35a86b1142a19f408d86b50d62285433e883321a6248c31f411b8062046a020c0b10082012208dc40b180102ee08d81b8808307b42c0858507a6022c02181fb20f20d841ec80310af615cc1ac834f068e002c131805700be02ec08082f70a4a05440eb811b0081022e045804283f700c431b40b1809200c402185850af60d541a780b100d616fc08182030e720afc0fd830506ea10ac85c849886eb16741bb8870860b0d84047800a83731cac3e181b8857f00c435b86b30b0a15ec2ec85d506ea10aa101c06b06c216fc01880430d6e1acc2c285810af6080c0fc85d90baa0dd41ec842b003e293208dc6b70d6a1acc08d87c30cee283c50985b11231046e359811b057e16c44a2867912250afe35a86b3153219e450341878bf21782020c041057e1ac409d812520ee2e52058c0490062010c1ac8347179a2f5c0588bd504c6097c0108709030e0d845658040857f1ad43588a9b0f8628520c3c5850b0215ec2b983d30e16113415f84310a3e135c3ae89e6816317f434f865900861dbc41987850ee218fc2dd82ad038a00ec1ac834704c6097c01081c0809302c418285f90062010c35b86b50d661ac41ef818717ba30045e686591482290c33c89e90b1607e484b80490bb1061e05883050d6a1ac41f9818717cd0fce1ef80b1060a0d641aa834f068e0fcc5eb8659203a2d0a1f9c3050bf200c435a86b30d6215ec2b983f30cb229045218679114e26dc4f443f38d6e1acc2c5909706da0ffc20285d9045a2c221efc60506090dae01886b70d6616142bd842b15ae0402058c031060a1674058836b0076010c83c83b3076210b41ef85f90d6a1ac428383f28a57167435b86b306b20d3c2ec8aa10226005411e43df8bf21ad435986b10af615cc5e68bd70cb23e245208a432006229c33b83df0a3e12441ff838086d716741b0860c860b02c401885b717fa303c2fe840b0c122f5441b8f890e7a40048018faf060a0dac5f2859d0da221c21b5c6b70d660db41ff8ab90a561762182c5bf00622ff402186b70d661414182850903f230142ec85d507fe167424b836b17c916de05883610062010c01d86b50d660d641aa83470b36184483c8633057e189c2cc826304be16dc182828f210207040808fa103d516de05883610c66166c01d80430c2241e41d986b50d66189424882bf0d6228ec51c86750b6e1c22319c03b0162010c1b0861120f20ecc2c0857309b50c163e186b30d620c12308c59b0c1b00ec3e8460b8b7e2bca304cbab02062f52182c9ed0cee27aa058c06b060a1ad435880b10c12061c5eb4609860a02c4302c5f900621ad4358840b07e7061c60040b186ce00c42c0857b0ae60fcc2f0840b17fa0afc28f84d70162278a2f0c5fd0c022162205c58b106e3f0c35f840a816302c45f543f380d616042bd857317aa0afc28f84d70eca278a182c06b060a0fcc2fe85b7178a2f542cd86b50d66198431245b78062010c11f873d0b1620dc7d78fc30d7e102c5ee8bfd008e1adc35985d9214a0ffc1b5c49b06d5102e021823f0d6e1acc0f981f704221f0c36885d887e701ac0188043047e30045eb83f30a0e19f433d901487e700c44a5430580d600c42fc830518022f5c7f58506860b1ad435881878cb21a7c521408b86b20d1c12f4031811617e43b380310b7a010c11f86b70d66061c2cf85d30baa0ffc108840a830f022c2fc81870ece00c4021823f0d6e1acc18285d907fe107c1f9873d1f5e0db44fa8a35042a102a1f9c1ad21210c1604585f90ece00c4035860300860d641a7823d137610b41f9870b035a0c121f9c21106f308fc7c041fd87721b820c3c767006201ac0458043047e1adc3598bc5030e176410885f91f01061e0c38767174200c40358bc50116010c11f83ff083e2bdc10a85f9081500c63b38b67008616f4047808b00760de403485f900620ec41fc83b707fe4242018c57b0ece160404586030b6e12d43b5859f06f216f42fc80690086023c1ac8347088e) (q (ReplayFast.packedGroup 6 0x212e114859f0bad21162e08339065e04c2417c5c106620ca4098482d866a1a92412c1070ab60c8c27985889033005c2d2882d07f62a8427d85550a6e11b42c447e58b821e3c39083b1076a1d762a9875c8f5f10141b642278452167c2ed408b8026089c04587af0fca066a40bc06504191fd611f820a8f870014000820d0416065c0cd87c306121fd23f2c3090fc9203e202894706e1200e2e0818704161fd619587e584f60d723eac54702a51f3e2a181528f87066c16981968f6f003c0ef81988f630f041b647af844e004c04582d303351eb6162849709e6137a36fc0250dbd1eae06880328f5311e42fa4799862a1b6a3cac00f03ae1e523cbc53f0b111e560cb831103311b6601283b4844b167c2df822506960834001819b062a1b623c7c06907f11e3602081d70f0716340e0477d88d6114a3b9c4f70ce515862b086a68edb0eec1b6476b803a076c0dd47678b562a7a374c6e90b751d962aa855b05891d8e107830b04151d7627a82c68ea310dc1f3474d8f0a1e0a3a5c539085502761168739013a04be186812f029d1d0e03485c10b56009409881bf04160ca43a0c2cd0e511cce107872904151cc6199855f02c51cae1968162830f17040c3472985020c2c1ae468f8a1e1a3a38fc4a506dd1c2e010870a8e3b2d6455b871182ea05cc00e800f0e211c560b7817105ea04da388c1d700951c2e12b80c28e1317542eb83150a8a1a72376c6eb08de17d422682670516158c06146eb88de09fc2fa46e99f221de236fc5ab07611b6e2c9858d0db3176c2ea86c988ea17d2362c4f30d6f156c2c446b5865a1564099815e8d670c5c0a7435581da039c13e83548d6313dc33846a986220c2c14b421b8a6a40f482d814505ce086a1e2c0cb018e157c19983c48d2b105c5714271839616ec13881a48d270a94148467d908a241c07f886a8cf7109c4ef467780b6082c195820c8ceb150c24b46638a7214fc24b4661813e026414180ea806300c4531465f80621eda32dc031134d0b1e01882c6820f00c4083426b806209aa325c03120c51906018907082d300c40b44589806216221aec03106b90e3e262838e8c7f17d413f863d8446082a31cc031041606fc0e18223059a0d7231bc3ff0c6710b41fc44d789ae239a310c5c10b3118460c1829488a311442f5460d8d760602304cfdb06dd181621683928bc3111c1fe45dd912a234408c89ee823f217445a811f115d16de05380a5037116ce2848fdc8b5f072c0d14585885a3f3a2c0c00d14d115ee17381f68ae70d7c2db452d876e0e4a295cf771fd9141e2fe858a89af282408c88a0896b019409f440b8a4a125a1efc50f05ce40521bcc05b01350dde006873286eb3f0c37e436b8e8a05fa1acc40503a10d56030820a869f22ac2fe8450849300940e0403b8bfa092401d43478ebe1cf2182d09706dd0afe7fa8fec83f7006c53341ad80ce14741fd41ab8cee23220c3c0690419054604480ec826301a4107410380ba10641fc410189820e3a047c0250765022e113874a80d717dc32040558efe17a2021c01d0085011e00d81668087003c0eb80508083003c3a0403b8d3e18f201cc7610e7900c635b86b30b0a15ec021803100820edc01d8bfb008e16fc01c85d30baa08b40fc842b035614b40fd893b0cf21d8a01cc03b00622fec02086b50d661ac42c0857b0b3a166c5ee8bfd00aa2fdc25a849d00d600e42d78a7f0cee2a0201cc6b70d6600e433b8a7a80d700ec018859d17ba166c5fe805517ee12742bd8581096a15cc28f8bfb00821adc35a8a770b5e29d202ac04700d600c401d859d0206166c3628054808f011c018803b0bfa0c146004047806200ec5e68043047e1adc3598f891f1a022c02385d8811700c401d8bcd1f123e34021823f0b0a15ec1ac83470116040416f82e7171607cc047842b15fa167410a8ba5002e0a6412f81a9032d023e018803b17f60104021842700b224ac5ee836120f20f040474101806200ec0a88bcc811f2934567408b842200c401d8bcd06f2010a01dc08b035a10b402083b7008608fc0478367007614ac1ff8101030e0f8c3a786bf0261061e30081870d8a2f3a080c08f00820edc01d852b07fe022c47681ac8077022c1b0803b011e02ee2ce87d0811f022c0478041076e040c1ac83550b0a06b4018857308a6010c12b81e3017614b40fd86750086022c0478585035a00c42b9845304ae02ec020810306b20d540f181fb076e14b42168af4817f07240d140bb857e022c0d6842d17c6302405d83df03a1023e021808b011e06b42c280310ae6114c05f836106b20d54005836b020200340f5834f16ed0dae04581ad085a003c3d88185069e2f4c1ba8be2869f022c0d6842d00820edc021823f0a5a07ec4418bc507822b0a0fdc3b70d6a1acc40b85b30b5e253a0d6c041076e010c01d808f0761022e020804306b20d1c035808b0b1e16442ce87af06d600344e0408b81161c2c205806b0bfa0c145fa408b8862010c11f86b70d6606b40fd81ad0116010c1ac834700d61784131802100820edc11f834f0b2e0ddc10885c703e614ac38987af1f860f9c28286e905ee3e8402f901686ef06b404585e1008200c4021823f00761adc35a86b30d6216142bd85d907fe06e41f187490e9e1dfc35f81f70bba10ac283821506ee005c0cb81d70352193c26b83b7077a) (ReplayFast.packedGroup 6 0x91c549416b82d61efa0b6c16d08bd1c6e19488f88e2b169c452470b80021c6a32fc01d0cbd196e02c865a82c3167c0b0404383ae010a36cc90716051ab62d187408d571694412467b80d2200a04ec05b0139022e195808a8c8f20641fc46458bee243203fc6ad00fd086e235821a8c870b344574621882e243a30cc5930c7d0d564ad83548c2f1d0c3b342098b7e08222eec02112d5079e2de895483cb079c1a881e48b9708a43e1456b80c623fa2a6c05d123d14ce02e8858859f0b3c087452f803a1e32294c0610e1512d617a84b48a4f0d943ba4439803e10e2161c5c10585047e2cf811e822f0cbc08b44f186662582275c4fd12bd139e031890089af16ac36c40cb8b3e032a047c5ab011d119e032871488c7167433d41318b8204c221ec5a515410cf61b1862082c316fc11481950336000c007820b02c20a5217fc3c106dd0b9616c810e858701a41fd42bd86c2424a154c5a305520652137c8fb0529086e2bc857f08da0e141c185a10971085e1748932835717f432141658a5215b429341438a761a72093c27904b904961448944823f004c11c8196823b36342188d928233164c2c6840f070a11b41fc41178aae1a9a084c58306a6161c1ab81e90db20f5a037c97700de049c0378977023a25dc037816f02e2048c42f406f82e201bc444897702de15aa037c977022e042408c82e500dd04660ba816f12ee045c08c87fd02e21abc355889d11ce17242e588d1014201c455241098aea0d14353817502de25dc08b81190ffa09dc44e817104de047c2e581ab09ad01be0b78977022e046441d8171069a15f403784e709d613c447088df1086191409289850c2e1a72037c16f12ee045c08c883b02e201bc15e82c90586231442188c30c8e04944c2834d0afa186434e406f82ea05bc4bb811702321ff417f883b0b0605940b8858720d20cf48758217119a086c037843d0e4e14cc0a1852f0bba042446f8029209910f64bb8117023205bc46680a302de25dc08b81190aea05c42c38345087a235c22a839911c21534353812480df059408b82ff20d2086c39187c502ea05bc4bb81190ffa15d40b8834501a601bc038811f0bba174423384d6843705d40b78977022e04643fe82ff02e2118c23485dd113a17242e684d7023e01bc10d411792ee05bc08b88c688bf09dc234845e913b05bc0b8889d0232238a421c9771086281a26bc97702de05c426b420984520822421c16f02e2210a43ac05d07f5201610a8804901b05d40b8880d00e221d24bbc16f02e204ec5aa48e983923fca472c4d30589227e50685ea90cf0d5c1a282628f7f13c44bb46438d3e190a3adc5bd00ba107c1fd467f895e125a277c4370f7d119e35381ab835619fc33c88e8835706ac4634217a1d6085c27784668c8b15d41a286450d49191e2ba83450c8e1a92233c02d08ce04240a080d68ad7048443344c78ad61d6c2634843913e0464472483b82de05c40b98843023220ea4c2c16f02e21a1433c84d6930314f40a746b38a7a1aca4bdc2eb052d25e61ec847908e617624bac21502f9215e4a8885692db0ee44a9496b84ae06fa4b2c24b0bd125862af815e8f1f17043c7495f85ae1874339495b850603b24acc4b1096616224aac41707f525461d9846d0769253e1fd846b07f9252e34e830f12930a8c14b49478ee21be24a2c46f0be925061b28af2812b0f2c04a493f85ea061a49dc00f14a524de28e82c492670964128835c9257189416b862c92470a5c1658298923f10641fb49198ade15c41ec83ae8f8716fc2cf87c28e830ca40cd874121891b162358663058a1b1424b432386be0c8a489c00d1f3d243e34a855507f5242615390c4920f0d4c0ba835702e60edc1dc83c115f22ab436f801f00a6013400781e2920b05d40b78357068a0324062802104bd24060ba816f11ff008c22380c490f7407c0be47ed877600aa3efcfc507c900ae47f8ae1002600340158b3902ea05cc3ef81710fda0d4c1a68357068a2d6455b8b6510f62402015cb3915c200ac009800d06a60d5c5ac8ab703d60d4c1a68357068a05cc423887b839a2a1a430c5830aea16a42d584de805723fc5b2800300022b84009800d10c200ac55b486196b20d4c0b88357120221b40f0886103520a5414d80f90c1121860b8816f10c205d4061887b014a2c32481c17502e6071401580531559240607f80fd0c1123fe00a8ae091fb0f041dc8ac891f70b4c16581c08ef30f0432c836f0ef216ea065c0130472066a064c0c9000a032a47cc2eb06b923d609b88f18a7a054a476c04b00a211ec33248c9852a22d61848298915f0b2c2cf819889c3014402584f508f6162226ec4e10ade13720b0c2cd04f606a40f4415d82c2057414c416186661cc40b08559058922a620c8718914f13ec27983b2914b195432784cd0ce5228e2b6857908a508d611b823106b908be117823506b909b618a826c914316f45794779a12e1de244dc063088e0fe2412c36107322094550853f064522563d48a250be922462d580250dbe0ed427a83d8911b09fc37587a90dbd220e2d485988cdb13dc336487188f603aa435c47110d3155422a48598026107c11c809a8f0716940cc42758e760e4a021c01d001e010c16a82cf0f060662021c04b04ea010a42bc3d9076506260008189037d214e1058003000a213e0df858d032d))) (q (ReplayFast.packedGroup 6 0x167c0cb4b578b1a164c2e949b9866226e25a9c47708552d46141823c969f16940cb4b4d84fa082a5a5c21f03ba065a356c2a70d592d262d580d4968f0c4c0a94b4582762d0e18987ce890f121c419491f8596247a524c0011491236e12988da9683071c8114b3f967e14342878f34967f3a9c2848ea4967b0ad40af4b3b8b8201a41778255041d1e0e00b8782966f0ad40dd4af590322bd2113c5bf044d2cce001820a965f01a42e0820a96570a7c3914b298a721492592c59f0ba92c8615385a303292c46588816490a7093c4294b1f857216a432a47bd85321ef414b4b1d8e922c663bf88aa941b01945068136947b28f47758eed0942375251ecb19147a375a58cc4a5093e3c0258ac42d0d29137626e84db09ea0ec2588c5230a721e3a587c13716170ccc14c485383a6214a50ac0c3142a031a584c5bf041d2c1e23e85f49577150c0a74853843e214c2c9858f15752c1617a8065040d214e10f824f10a52c0e00082a7052a1ab635682969603125400085a10eb92bfe198827f06b9198604c84710166198257ec5d70ba62bee18c8af78a821a72362c5930d892bd627986b695df14dc27985530b111d763ae906695cf10141f24ae585960b44313475d87121d7424b4ae38aae0b1256fc5550b111e5e833838509e61e5a56ec41907092b661268ede8feb071c4b387f503450ace2d482b2955b004c5564a7588da29d2540c0671501197e2d1865e82db1abc0b640d5803a0352021c351008513362d384cc8c4316f431047fb80221fea553c065154d013e00680d90036013a56bc36300461b9219bc33704c905560aa813695a702bc28282df02aa04fa567c36321a92b2e1b08fba959300f44f44ac78b360af2561c9cb05fd2afe6e6800f18752aee0ca8189032d2ae6007819893e30184106474180c6111c011874093df0d8c4f84769888e1da24f5c3b913d63e4484b89ee83ff0ee40e481fe956716fc2de8ed0955b06640cd81d5045d1bfe2df85bd1e251a5e37f869693d71bf438389ea955740444f546898d3e1a22553c5bf04560bb410640eb88e20a1c0754aa58aba1a82540c5bd15012a8634f8218953f0a9c0654a9b88f60f6254cc4a50c8929ee3168627103229ea54ac28703c52a4e10885d68a5714ac3964a858b7e09ca540c43f088a162420d8a7f8a2a0fea4f6c29b13da18aa53dc4fd096d29e655a862a948718045214a778aba1a9a3a0c3b10e820ed219ac3350c9922fe32b88be8f0b1dbc3c281aa94eb15e42b884730a460fda06ac71101a929c61ff83f68e83139c2238741113529be11f82df026129461238a5081ab1e5406a81d7008207040cc8279066223ec1ae4a6388e62242530c8fb00612976316862505ae1ac2527c8190925291e2fe8e76948b17f475e4a438bfa3c9a32fc04101aa09e432f4a41853a191251dc4a505fd1bde1db86f6947301c44424429884a10a251ac59b1e012646252829d1321112e22584430b1120a637e84a3a12e3f0c414836c877f0efc251836e945f10dc7e742b3849e0aca4f5c1c913d50ace12a82b29453036404c487b8392091c43d44cd899a0f3c1d943358ca60cd42b04a2785a219ca512c32d02bd064621981910f65287e2cd8e788c0b18147ec4a19894a16d250ac56302bd09a67ad85a11e75073e13481ce942707244ba4a0f839221ee43d80be93eb27d439e4a0d862e0832503c49f140d282e24f849d198d28262ce8cd2940f12746f449f59f5e1e423b6c3bb0ed918ce1ff8633072527be1c986370f2120e6125843b107127b632b85ba93d705f43fa80be812f036404b476d95761db24f4c1bf03860b340f549e7839216c23c6c1cd0f19278e1dd839286070134181804a93bf0eec38f49c3893e0dba4e0c4f902190b96172804e937b06a4085c10b009526e613e835c936f0ae43294503866e057a085c10b021e140c02749b589e612da4d9c56d0aee13624d8c0970136151c0a74429885216224d7c555154526b626084d6934f0edc21686de934b0edc260808e93471cc409b499f8b1e0bbc14c8331041d0ff61fe83f90aa614e4291499985ae19ca4c8c5b50e7918261e08608931f423c17f4609839a18224c6c17102ea025a4c4c497058a261627984be92ef0fe42aa8522837b0ae40de496b8776308a4b0c89d1aa5257e21684d692ab15fc26f491f86520d7220ec4130839243e22284cf1231241e1948906921b163447f490786561d9a42dd001047e216c0bf49018af2228c44848ff8992229c24a48f9861e1a72473c1cd0ef1237e2878fdc8d6f0ff44a786b685670d7415988de91c715b42b784be91c315e42bf84be91bf076c0e048dd9b0210c46bf4581803a160246bc69d0bb123466c886591b19233619b8162918f09f407548c5892a0b1429b84be91870ce4353423b847608cc1ae48af876e023a452c2df0e7116d67f08faf0ec205fc1b785b50c2522760788d3485b70b6c339488985720a5242fc0f31ab5216612380be90870b9c7b9483b85be0a5a412c3bb06dd206629b853f07f51b1636283fa90070ee41ca421d86de087451547f584221fd2362c6c507f91ff627e84948f8714dc2c447bf906e0ab480881a4897b0bd414b44bb897a15dc25d478d82fe183c2dd477591ba0a5a3a1c3b90cb9107620e85888e831d741fe4727885a26ea391c2b1052918e62df863888bf) (q (ReplayFast.packedGroup 6 0x14145868b6d16fa2de421985f71f9d0c1e4a68b6c835f0d94016812712120a9c14b8295035e0c1c005452d8e22160c2c38357068a005c1ea82630212024c586410982121fe45ec43ed97f20b262c185750b0e0e2c1de844f07ae024a0b5c05f00dd04263fc8be1077a2b12016c16b021208440ba816f0aea161c2268357068a097c06483ed05922d845b4824b000a000c0ba817303e62124409870f1f260e4c1db802d009a2ada230c91b07e33de44ab43ed82ea05bc2ba8587089a0d5c1a2825f01922c32183c13500dd06e60b7817110fa0294431416b8212049c108857506a605d40b8834d0b0e0d5c1a2844d04be241411c816b17962ebc58d8af10406093443e881300e20c1a0b5c127047215d42c38109089a24141088b6d03720d5c1a2825f02ea05c4101816b162e2b6c123887d00e2204a0b5c357068a097c0ba817102e605ac0f9887d1092204c38780711f263ddc5758af9034614b448141b9837213bc591430797422f2a037c575069a15f41a282f70a4a01ba084c3070212017c0c1410982122c32183c109060e0d5c1a2825f02ea05bc0618b0c860f008c5864109860e169c2ba85870146114c1b0812702de05c42be83450d4e1b9c26983ad076a195416280050002007c29283ed026e163c147810903310fb65798126860f0d142ba86a502d6161c051845306ae097c093858306a60aec19289a112de2df431a899d144219ba0b5c353069a0d5c1a28306824f05d40b8834d06ae08f4093802b002a05aa192c43716d90c1e125824d175d0b2621d820317d100ae0938357069a08f40ba8171005605ae04c805902d5080e2188437164506ce23081f280570d5c1a6823d001a2d9403685830b0e0f6401581b307822ada0d9c353069a0d5c1a28a86831b3e343ba416b8aea15f4292865a824f049c1ab834d047a109c5b24127824e05ac034816f02e2063409c8182831b049c0b585c107d21b9c2938183916e2ce20b6c43b072d05ae09383670b0e15f4101412786ce05bc0b8834d0b0e15f41a280830856049c1f483ed0649049e0b6834d06ae020c2e885cf0b8e15f42c38367085608f40938183000606341b3834d068a29ec29382f70be1049e0b6817502de06cc00180c506ae0d34041823d11ee171c2be858706ce10ac1ff8583024e0c1c43385ab0b520f643fc809316622cb45918b350bee27d2093c357069a020c11e857d0b0e0d9c21583630b8e2bcc0b6817502de06cc00180c5068a049c041857d0b0e0d9c21588f70b9a174410883ff0b060d4c1ec867302d61fe436c85a707e20f041648b2c87e32b0455e8ad50bf225a2164c3c11196302c3698506836705b42be858706ce020c215818386c60d341a2800b110e0fc417b806e82d70d4c1ab81e9059205aa0b6c8f706ae0d34041823d0ba2173c2e3857d0b0e0d9c215818302da0c1c43081b2860f0d8c579416d91ee0c1c0b6432580de04e417b4307956e2dd40e58b5c85930d140938093162e2cb40e58ab0812705d40b7809283670d9c2c1881082db020c2e7835311ee15f42c383670856171c2e885cd0306160c33981b302da1b9a0d9c35306ae07a41b385830b0e0f641a284e70ff2097c0b5416d869a0d5c04185cf06a623dc0f4857d0b0e0d9c21585c70ba217340c185830ce60f641b18345024e05ac3fc816d0a4e0bdc3de85a70b3105b61f483a7058905ae0ba816f02e205cc4928847115a21b44948927100223cc3578277059214d41838469064a05ac0b6854b0a9e233c1f4891c830700041b18357069a08f41b389090b060d4c2be835703d2060c0d98883128219c47f348f78afa161c1b3808308560d341ab823d001e0d8c2e3858302ea161c2be817315a2013400588f707e212dc1e98941073e0b12568c345001e1b942e385830aea05d41a6858702e6007c373845507a6149c02982f712cf060c14b48fd85ee0a5a47bc00f06c6002c1f884970dcd1b961b186e4916f03bc5aa465b80de160c2ba816f069a161c1a2865a90232314373c6e716711fe647e8ad107762fba373c0f116e1024e45b8093102202ac3fc409382ea05bc37340838106107c5b6408386ce08441ff85870afa0f6c215822d0126020c47b8b9f07b615d42c3844d120a25365b084ef1619196e32d82f691ef15f42c3836707b610ac0418093045a08e41ff83db0aea05d40b7858706ae0d1412f88f701860324011844c91ef08441a98357129a2e8c0f088f6929b2e6c2778b1291ef15d42c383db08a60d5c1a2825f06a60d344a68ac1175e2c6c21b824d038e23da4a6c4ef15622c5c123894d12cd2e8e1088303003e006c5d0cba1164613bc5e34ba196c206e62778b17048e10c40dc430382ea05cc1814b9f86c2412a5cec0f31cfd1b9600d86e497330a7c14a4b978af20f5a5cac55b09b52e4e15385a30c552e461dc87c8961710147d9432d865a2c2a5c5c2f100be2c3a5c4cb77021d22d615c88b511112e1e28e8496837b16a40de4b85858a125c279855b09bd2e0e26f88c48ffb018c06647738d62222427582a70ee61252358c6710d621ff25c0c1c104f6070a5bfc1d904a6199a5bdc2d505292dde27c84ff0929213e141884e96e73d9458f899989ee26625b7c28701d92dae6bd84311af1150627985410b112d9e18a869c96c72d7c757850d1e852d7e284850f1d61221e1b1888696b7) (ReplayFast.packedGroup 6 0x3141cc844c81ff05bc0b881f50de60b7c09b8b5480ef01dc5b680fd81fe060a03bc3db012600b45b0807116f205bc0b8806f00ee196c57081390006042404983db00de01dc29a830680ef024c1ed806f16c200b42ba817502de05c42be81730a0a0f943a3874f1fbe1afc09381370eea000c00286c3161a2b8407e821503e6232c03b8ab70b6e02a418188b111662d943fd83c281fb01c407e8b78824f01c45bc806f005a2d840ba816f05be04d40fa81f7047e092c58680c3000226345708109842a03f65ac85a314ad024e23381828107141428781e116a901d600b8a5680e30d4c0ba8171069a180c038807515c2020c3c082aa810701d4570860300e2024c04180590305024e1a9834d215d020e0ba817106e626343578b6481030b7c306407580ea2c342ba858701062d640c1805f08ce1b9c1f98081002e299c011844d120902060c18075161a1b9c1f98b390c06160c2be84bf0101020e038860306a60d344e9407583061b9c03a80fd064901d604180750c0615f42c184b9014617e40c1810901fa2db40e885750b0e114c049407580e2180c1a9834d055601d40c1810988ce00b407fc0fd0dcd01d6041817502e205cc59c80750fde1f8407f882680eb020c03a8b3902ea05cc093810901ea1f8a093c08302ea05c43f88109967212842528b7116ca12541cc832280eb020c051817502e2049c03a87f1167212842528b7116ca125c1e1882a80eb020c0ba817300ea1f6c084880a80eb161c0518575089e020c0ba816f02e201d459c814116aa03f40338b71027212841e18822824f020c0ba817102e61fbc3f08827021303fc59c408381a22adc05180710c06160c2ba835302ea0d342c3857d06ae0d140b982ab0e222d7404184bf09721fec5b4818308ce03f45b0802d04ba2db4227854f086604241f140fd82de05c43f3408381a22adc301835300e20d341558b3902ea05cc04187fb10562da41ff80fd09422dc424b84950a0a13040dc820316d903f65b48b39014615d40b8858702e6080c5b6844f0866226407a885481072ce4101808196ca129403681710b0e15f40b98b6d0856101444980f510a101c6301858302de05c42be8357068a02040938083161a03f41ea8ae109ce05dc2cf87e9033608a425f86d900e20344432871d014a097443f46d98b0615f459c84bf0db11fa62c1857d001e2ce425f8ab701a21b62273cb5907aa2b8407e81270102180c2c181710afa2ce425f829d14721b621eac08101fa139c0938b650c06160c0b8857d02e6017459c84bf07aa1fa2273c3ff16ca05d40b88b6d080a2b8405080cb005708b401540fd824e0204301858302e2161c2be817309ce2ce425f80fd0856032c3f4cb59053a1fb2273c6030b0615f404084bf04072ce445b8b870dcd020e09380810c06160c2c3857d010601b459c84bf040603f4215818307e61b9a07ec17102e626fc44980fd10a1080e301808116ca049c0418b390b0615f425f86d902e20d341a2840500e201cc5b6888510e60a745ac822901e22dc41f988fc824f02045b284a51671020e0408b6502ea05c4570805716720f545ac829d024e139c5b4808315c22d940068203156d0f560098372824f2db40408b650c062ce425285830afa12fc0ba8171024e196c016850507aa0282093c0cb16b2015c0ba816f0a5208b45ae898d001a049c55b477582de05c43f443f38a3a14d2040c08103062b843ba8b71052e0b7c59c846716c20fcc5ac85a5002e066c016851d00ce079a1f9c3f3042a1aea040cb3902ea05c40408015116e119c016905e8fdb221407a884c8fd3017c09b47e78a3a019c09c477581e22ce236cc17502e205cc40d87f101fa1f8a357c08100591a961148b5a8cfb169c542466f849a0d3a308c1c702fd173e80681a68a6b05bc0b8853487e30fc481445cd842a18322e3c50507ca0f9c21681088a9f1d243a78f7709df1afc1f6c957125a40a21f0c59d0bb50f561ff8fb28407160c2c3838b04050dce0ba817101072634041809885933e0c379420387aa1fb20f0c16f02e2019409c41b988661ecc7da83e0835f105c089416b86fe125a093c35302e20d5c0b9819d038e078433e410982ea05bc084812702d601d43fb80ab100d05ae0ba816f02e21fa405587e6824f05bc0b88073014e01c442e4109812601c40dc409382ea05c440480750fdd00b60d7800106ae0d142ba85870a9e11340b58263024e00b438882110b060f5c1018093059204242d2838507fe13bc56683ed17d1080e2c18127005a1c442c3854f07ae15d4226816b02ea05c45938ab1165a2c8c10183bd04720dcc40f888f00e22b6a0d7c357068a15d42c3854f089a05ac131802d035e16a415c81c285930d5c1a285750b0e153c226816b04c6049c016871115822f1c1648bd082d700b40ba816f004205ac062454f805a00940d785a9024e0ae430881c0835f00b40ba816f02e206bc010806f00be030c0628137027208fc21682df0a0a153c80a8b608a9f05bc0b881af00de017c09c8505026e0b7c016802102ea030c11f8bcb17fe17f4550454b8aea05bc0b8857d00de147c29ac05f027114b6125834e835f00b40d785ab004a049c5868b6d16c22df4296870f0efe0b8e21b82e28a5b08440f981f5047e0b7c4b381be835f1b9c5b481270b0600b42ba84df058a161c227852d035e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17dc01c8644910b221414a46b381321acc04d495b91f60c0a4acc4af002a16842e549518b1a18aa4a6c46d08f603124a3c88905720a6408b8b7290270ee44098802928311041fc493387662e541d840c18ac60304466416b8b4212bc1c0816b20cd0e461dd839107ce13042828a6d06dd24a67ff841900ba249e2c783f890e311c443843f1852e0a5416f82ad07e124962a98524805b107c016491f877228aa48ec4770bad246e02b89d092330aec0e9830292230d0c15a81e8921b18042fe8f5e921317e43008f3c86730ce448485a90d45242619c88cf0d4e29dc351856f057226dc51086728e2f1c5c1cb490581e23682481c0f31cc523f64a4830291ef03bc6ef48f381e603bc6d748cf855e2e6244bc8970ea1232e13c89bb0479178603185e0918f000445bc5a709a622ce162849511630ed44a885550a6e229c18348ad89a623123ccc3030b1a08d43cc819a8c7b16fc31e4535861214d2449c6a10aae1574249488f8ab61622442c32903360664166835690ff094c0dd44ff971213fc1678b7a90fb0a5c417829890e7125c24a851109960c1a186c51d0832103c20a8067094e0c1c18687d58abe24da186c13f02720c343ea48718172231a436c75b1376155420f8015035e167410d811109f61e8418345658bee19642b24867886e10141f1482f859604c40c3882f006109262d5824880ff00d403f85ba90c7314c410c3bd10410d6e1de835b1171218652a8d5287871b7c047846b0785217623e84770bb1215642a83b9145921564888eb280a30144025847b07a5214684d817e909b10144fe472b82721cac09e48499046162a423c43306f920ae1e081cd02fe251c2dd48239f22425c1ca8813898229cc1b742f38982188a176c065041a082c17982ed1025208621886e08c6f3e4484b83930c6e0db2319c3b910410c1641989f51f2618ca138c7a304e21c1c307830490430f04648481f84963e3a2c1c51d0b060b1240dc0dd0131204e127830290233e4c4ae46138072184a0f0c1e10589203673884d31cc1188e1dc86230f21160e2c7851d00ce160a405c4950a22041a404c2c50b07160c24b4807852e248c018480184fa21c23e2c289059a0c0a06bc7c501ad0ace00e82b28f0313d41cc87808ff30cfc1a582628fef155422947ef87ea0fdc2c78003071105ee1c4817b07011fb627a8306805700ac51047e985121ea23f3c53f08e60c1a046c47701190c5e006805706ee0c5c04c47e589a20b123f1c30906560c0a2d9c6010b651f6e30085091f9d1e0e00b80250b5606fc1248783169e0cc42e347c38d2a16740f38323035d1e5e2538306873b0e743c0c46d07ad1dd6218824720291d762ff8a1b145515d625785748e6711c45b747298a0211b4183471d9b92072c6e8471b839230d2388c1c7185d1b9e27d89e48db30cc401846c58aaa2462361c5ab09ae25442aa83068d7708540c046b78ab2157c16246af85ea0a622a4c2ed1419081e110824f040d0c6e21b8b1d07cd08662fe869f05ce091c10c41db83b2076c181414f8a920c6c0a746ad8ab60e1423585888d5712544d782c48cf729e414a465f895e172a32dc6011489172e2e584948c97403c0d1464785320a544838309060518e60e587788203040424a402b80561ab230bc02b1605172e015875c8b8f00ac53045b7805626e22c4c02b0f2d150601585408b0f00ac57f458380562bd22bec02b0d6d15d60158b008a9f00ac362454b80562bba29ac02b123d147e0158aac885300ac21444e780562a02270c02b0cbd0ace01582b2889700ac225441d8056107211dc02b047512de0158958842f00ac10b422f805608ba233c02b0e3508d60158234889f00ac2e543f3805613821eac02b12650f0e01586aa86e700ac399435d805619ea1abc02b0e51022e015808a86a700ac3f2434d8056185a1a2c02b0c8d0c960158638806300ac01842c780560b1a083c02b020d09ae015826a864700ac3254169805605a2183c02b0b110c0e015835c840712747d941e1805616341da855512a2125448687c28307103c0c181b980060fe20c1c3c7081e0fe41c28005142105d601584170b3a04441c0800307920f1c31081e70b1214ec2e985db050a1ea2046c08d12b505ce1188289169d05c64ea8f8d0876092c4b281f30bda2a4a0b7c0630c41050602f815b151d04d601585a70a6e12dc269895115be0ed2093c0e90cca2d32084c5a70c9903fe2d2882081fb167420b869500060e12049c0110dc9020e002804c80ef10c44c14075882e16f42e94071842a1aec4ba406f9ff6246a016c5bd0bb500ae049807116f200ac2d080fd00ee0ffc0ba817116c200b40508ae100de085403a8b5880df01c45bc807707fe00ac2d080fd005a2db40ba817101422b842ba857d00de000c1c484af16e2147c284880c80df03f403b83ff005600b45b6817502e20284570806f01062c345b0816f06ae0d1407f81390e263f0c13185c6805703f45b6807707fe05d40b88b65080a2b8405082390055020e07e8b6d00e22de42d08109024e0844041817502de14a45ae806100ee0ffc1a9834d06ae0d141148b59150e07240be86fd1fc23f0c39e83e70c0210b45b880c5095e00041c4412780ee0ffc2c383570b7e17d42eb410980e22de42d0807707fe15d40ba816f0b0e01bc2a5805f095e276c1c483810002) (ReplayFast.packedGroup 6 0x3f84303873c928f127466f82b916da0a5400e8946976f335450484570b360ee466e8cd9043b127410e44578b36337422b8cdf1412336c66a83b910460bf2374c1cd077a1ba448b4457941207fc22b8bb1803a2baa22bc45703fe22244a3c29b19b6182460945bb8922045c58f4457893607fc24b859b128d07fe6678cdb176207fc2dd84568c1f0ba4030863d060516ee2cd8d1d1eee2eda0ffccdb1762115c3838f91212e07fc4098cdb1762115c3808fe103922e9c2d8859d197907fe66d8bb11412115c380875f1fc21c1c84b90110392166c1dc81ff02fe0dbc2dd860f1a56120441b4bb980d220225dbc5f910652ec65d88cda96e72dcc39f4bb1976233dc2cd859d19fe33d42fc896d0e86130424d849d092a33ea5d9c6370b152ec615681c917622edc5dc8bb30df201240bf4bb98d62339c0778cbe976f0ab414a81c9053605fc37c8f77176621646824bb58bf21cf25d9cf7703461dc47c983b90726178c2dc4bb1974e17e415681c9052a2ebe14d836a975b17e44b647c989361f225d5c1c916e61cb45d4c73f10252e9e2cd859d1a292e960ec887e974713043c24ba18046299a5cfc497052e2d0c09e479f88761e7c3c34b9b81e233125ccc9db0cfe13042828190968b0a6414b873116892e5626981e095232a4414b4b87847e068243cc21510f12df637e87070fe920a6202882912e92de60068b6496eb071411f8a8096e740448008aa096e302c40d246b18b1e01944cf8ade8c53125414a862905a219243584b6d8b1a26da3e9c05f01990b4e16682d3052909c614d87d304e12da62fe883689b313d426c4b3986862ce2046c08d0191199e0ed866692af3fd44ab4b6586c642623d5c3c10f552d863f0829496bb10dc125901481333f5c0648001144a04a404c4b2d8b1a2cb2137c025170209bc3234b5b855e0c0a5acc94f07f6106c1834b55903213ec5a7c449060d2d3625484cb09252d2e1738ac487930f2426483b29693072c0484b39850e285256cc34103d5027e20f809e8a17142c5174aaba0022aaa422c8450d4d0fce1f9824b15b12ad628883068c4f189c31684fd15692cd62fc88de9663169c596c025164f222447dc2b911f5229e65682151ae11b0e29b88a70d8522164428296911f00942d58011012a0f2c10d888f0761086e10d8972964707340bf461b8c362662243c3b9090d24661668918912f10dc44b41418ae2050258ec2b916e519860028660960f2c1c40e491186822442361c0250d852c3e1788b0e8ee7233c3b947e185a61f824f0c36313c10546239815090ff008443f420780b6081a58dc00f16912c662278ace82eb16f40ba40758b3a01d20b9c01702e5212e2df884a91b7008446d4add802a2b7258bc00f16952526174894881ab003c06a47e789f61f9a47cc53b11f1133600f84cc8f0b17f43c2455d8ca615743274b13884e08e458380ca961b093c31e4ac1958220da446c88d15012c1e07f8017022210f413687e90bb11b2e36581a2951f005c547843c8a9728442a5467784c209f433b826494af07ac0f282cd0ecd28b6008800d0fb903a6074804c884b109404d491d848e192a23ec47d1239265627a847b060d0fce6bb82471af903a618384f901d2039c14383f291a7072438b48bb838e1c5e10a8716906334d40778d448e231c446d14827865600c23f0c28120c91c760778e1e8e371c6c52b871c8fbb15dc2bf842a8fb30a142fa47c78a72154c183477788ea28b2054c24d0f8d02963bb80a911a602944ca40a9814e02a445d4777904e20c440a40ab8eee1f843ec80ab0fb92c0e0778e16960303bc70e4aff9bae37946fc87751bfd2be621d852c95eb10ec7cb4af18b4e134c1d649ab9356141a577c96f0a320c1a575c889057216a447d49bf852a0b1424a84eb137d2b862a984df0aee149256fc06505ea1c0c403820c95b70a84152830295ab003456546898bfa1a22568c4170b3a06bc27d8388949f169c03485c109a60cd45668511149d2b36222843f060e13f44394ac58f0e092c58c870e946f0b5451b4ac18d7e1e4a182c3b906092af670980ef1b49278602e8013023e27842994193860608bc0ee81928117167c39c808b0179080e20282028e470a843914ab786ca38fc558c0f11b492ab617a887c8e5b1cd4800872d1eee2a860d28a93816205fa547c5bf0d4a1fa44254a8784f60cc40d4825e950300942d581be94f7147403383f7088a10fc24b82c50e5613cc2a183068e2f02447bc8ff684eb1c5c45541718876000c2de81af082e0edc0b8827494f31a042f54a6d8d0a17aa243c39303623e4c2434503818a140c0634a618006197e2d0865e94af071c0e68dd8948b36ac5228db4894312846d98e5d093e39d2250c4a11b5e129472c44a1894212746d44a45898a36ba041c003010528e61458b068e3730fc38d8c32945b0a242fa48318bca20c2515c247049a352a0a8c03f02a128462b8857f09b128360838384902320443a449fd8886008c1e383ae93cb103c18349d387721c7a4e8c1c910a126fe14c81170ca1155600080030aaa156406649b98c021cf24dbc29511f723ec14c49af8b7a149a4d0c517133b16f44044183887e060a0b7c16f00c612dc2208694931b194c327832f14ed23ee5c081c311f61f8a4adc309004a16ac4838b8112b525be162849712cf133c25583068073)) (q (ReplayFast.packedGroup 6 0xece0118c050765258e26285ff12c5020614a829905360202166c2cd0529230e12385218a423e3a38ac1c70f99194e2d282350e122072327c76706721c522aec3bd0eb90f0e1e1843c89b3233c11a8b2087eb16a432786530aba230c0e18a1109b20fd24f6c8370e7a1974800875f093627b40bf4c1f8bda175a4d6c297052a189c16f86910d1516265408249047e0ab41a78785085a26b2272cadb052d13560e28a81049208fc15684e4843700442d383cb003e086a024c1c7106e1f3480082ad00922c8a10dc3b3043613542c44c17802e00aa107c031041d183e10b82ef0c1d303e21d824d0c950b3614d8fee83c70b340f14c0d838e20cc39e8f771fc2302e0d280b10c2130262d182a714420a5c31383290d36058417b4c07a11e277a600c00f005522fe37488bf0601209e6008a5c8a5f075c00e852f104e06ea600cc01092d2a3626984cf099216842578bdb151a0c1a561cac30f45272e12682ff85fe272c2d74c0597f20ec2601c8e31545216e1a7885b106d18b62d084af0cfe276c3168553180314ec2924911854e168c510862712222464187c30f052d1b061b086c092e32574218897097ff09347f945bb858a16ec24a42e58862091c5f9404d85ca01324dac4911369047608e843b086e3d125fec5090ee91fb62a987ec97f710c41ac4bf98992112a5fbc21513e12fd62ad830697e70ef480485ae944f0f34183410d96ee043232ac64d144e19525f8c7d90bb50f862de83e0941b16842588ffe83070f1c21f818317d62832375c6eb0bb121ce4398517092d1ace00a86b297df11bc23c80fc97db168425789db020e0e02493c59d0b7a01d40f38bed0bad15f62ce8afc8707017425583830afa2f0c359847b08e2249c1c2457d894e12ac162857d0a9a041c506c58f07090e0e28e8583058a28342a6425187060e24236825095fb16f457e4b4f88822d3a5f6c31902852fae000800307f2164c1d84945928a03f24cac0670a3a26541fb4be9802a01743e149dd8a2227725ebc4ab156a0c1c5eb82c48f2f39c473686591cdd14fe29f879697cf0b1424a85190f2d2f9600881fa97c70cb40af4be180460eba5eec01f075d2f0e2538ab4959b169c5668334907b004441e43d388e60f4a3f7c4c908390fd60008588874f132426784150fde0e9c2c783f48fdf132421f896717850fd626784c9082a0e9c2c983f5078e2f744b943f5899e132420a8967156a1fba1d3c183156a0fd21d0c05d002a002c1d383a10206163c56e49b39366106400a810310ea041c2a5838296cb00545b24bdf80c62ad4183866307ed29ee0098b6486af0d5c43e4995888e29ea1aec0630046140c4ca83b086af0b4c17482ef06ae0d721e8c01100360f44070804c97bb00041c24bdb8b42297429d867e870f00441e58386951b0f1c8338381000211ac4b94a658e261b4c7d149e58a0603b4546834314c9105620a89e497b30b7c3c34b7b977a16f45ac8b7b07f1139e033841b0b7a019c27383f8883716f420d84110f8e15f25bdc43f15690b3e1678b7b021d2f5e2a9855b07e92506031894083730e041c4846d0371226e21083d10022044a29cc89b0a7217825eac22910392a2624d85ca9023204454442718b56125413882c497a716a447284d304e21252277d01109dd2f46033851d0a9d2f3e38385ae979b03c46da4bcb9c722f2662681cb1cb52f1e0788da8978b272c3d84bc3892e2ad628b8ab4977b106c2088306974f03bc7534b9591e637025b8c0f3196d2cb60788dc6961337d40778eac95e703cc70b4a59848a16ba4f8c2471ef63fda4dec33106522c220eac1d303aa0c0a4d2c2af137920fe10a9001107d0c5e06c83168973018c20b8ad103ce0e243d0816f09711cbe2b289a500d506361b890190e5e0a6c0c648fb8302406437e849b1f86296424b480b800a23ea3b2c423002a41ca12cc5f7121909462c78765089a0944405849684a3206427d83068063094412c80310fc627c2512c6b714490d5601f83548f4f03cc482479d86a20aaa3bcc1c90bfa251a361c1c90f9918e62fc85fd1a65182612785b585d20c0a138c0250d8507860f08ccc83ff07842c8858d0b1e2bcc66641e18c12167466981ff19b6078459685b5199e33645ca84d3003e1254609849b04e116d65968ccf039212742fd873d106e16d48088b7083c307840788cb483c3078466c436b8ebe3f841e081cd0f1a1de20f0ccdb03c2337c260836b039218e40ff859b19b61e142c682ad04de0a5466e829b0bee2ed450c8cb88c7307fc2ce8cdb0b1a2e9c31c8cf488cb01ac66e436b99be166c23282ad052a0a6c66e85f706d511965de81e119b6337c260859b19ba11943ce87a71fc240442d881a519712ef62c681ff04de078466f8bbb89822ede1568784941317e44a3c73d106e3f848088aa091cf0b9c7e7897f0bca3e3a31cc26f055a01aa304c59b19b90116022805283c307fc2ce859b19b6078424a8025003e126c3048cff19ea34044738c168c1307fc00f859d0b36336c31c8d171a66307c138c3c104e2182231cc1ff003e166c66e8cdb0b3a334c31c8c1285970a5c14c87bd05960cfc15546078a2e14443cb849488af07241228ff283ff115c0ff8b9b1a5107fe0ff8a0886032c8c180891683ff166c66e8bb708ae07fc4a38d2d05722db414a801d0536306c3048b231056) (q (ReplayFast.packedGroup 6 0x126c44f43f5842a25a216dcbf7042a0202159cea10bee3a7a148c3bb107908161af82b90ef600745b681c30382220c1fa825505660814349829105b62c742b786a68ef70ae4593829505321cb4002800105ae13ac1778609037a0dcc2c78529a0ce0e24239850107ad016e02d88d4859b1b7c499855b0afe114a0dac5dd036a110c5b784f10a5107ae7c881e19f861bea024c1e1017601240f5877b15262cb41668e1a9527388c3bd80491aee384470d8e15183e00845494c1f8bfa388470c8da1053a307a6bbc77b03c238742578cca8ef7388c2fe87a703c216743568e1100921dec7108837200235dc6328dc11d7207342d84d77804a09c44db84c1055a388c70f806b1c412416593800711050c962df802104ae01840da8763137a0c920f0c90503c135c621b87da83c3078470e41eb85722bac45a8299003a07ac17b49998bf2211a0f0c1e106ca012415c888915d622d44df8299003a07ac17b872d150a26620f5c34106860cac0f581bc9a6727cc1f341e19c3a07847114b8f906e1afc419877f04961e1c517843714d92b26294825700c217741438ac9001507860f08e168f1b133c41341e19c3601247088365171e332c24d8d330bfa2a143e8884d0cba1e340f08855149b016c5264d339c36387c2fe88330e8634cc3bf82e31d3134ce1b2884d0cba1d0c1e08cbc9a2f1a6c17b482399de244c6b443c5899e1324183802517f2094c07183c48f1b007442a8833106e162c411865d0ee240047598eb50f1a318a670c0dd0a05307e218885a952717f4419877f15252e8e41b8f8f20020b7c0bf829b05212e3e0248b8d943e09ba437c405042a3e0c0fa886f11f52a4e1718d44943f0ab45d18270940709c44dccbbb136d159e2b383e6926b10c43ed437d88620df241ec39303621cec24d90031405012670987a700911e462ba8a61107910be2bb856f0a4a2d320b2c3690f21012621781651c2226e450f893502ca10bc02480110b3a226c2e584ab094e0c1c26887e50aaf155c32a40499c3610bc05d8048928717e460640499a2e01244a1824716e624c463140499526012462f4a1f9c3a27fe2d0865f0cfe276c008816b09a2132c1eb85790a4926e60b2842f1c221dec3c8893599c23ae23c8c4d311ca125425386550aae2a8a3bdc3691c391cb64c68298885f1e9c217467d8a12138e2c590970eb20e8c7e7838d025910be21781651d02138c7518ea90392386c7538365128e17e47558a850be63a5a271c8b11d4d131e2fc8e20833f067c0bf442f82ca18bc70d84c709c63a145c68b8f1d7219f4758842f1652166c1dc81c90b7e2a1439680090f222aac1ff84050ef633a42dc822d183d1d5e7f08fee8e2b072438a467d9d720d8433e8ce089c705944588e1106ca1f445428a1f1c36251c41981c91f263acc4ae89ff09820ab44df44c782ca26e449a8756885f27d43a1896d03fa100420184e3085e131a50fcb73175617e450f47579c361d5c68bce9d0be63aca49ac8b1126933865948a10926b24d474d4b738bf23ad2594c5f91d752a4e2fc8e9e9373386c7428e7f137222c626982c5092a1aac55188b115e22a5c2b8801f07b126e62f98e8292af07247f780b10f9924d649a8eb892870724123843110b2192c38384c11f860b1428283e68eaf1d5c49ac1c910b21c047d48fe105be1ed47f7475783923a6438ac3b90d0310c45b983928c6b2aec24b448f9d2a3a445b49001039a16c46dc41659c26388c4a18e1b02ca0b364b18e1882cb384470d82cd1286123c0b28b69200226e41e5801f0d0105967088e1b059a250c247802903ca071c23f81650bfe386c5b485090e2a4004156863502fd123e5948a930a12255c00885ff0ede1d5c2d08ce1098a26ac49a848e99c328447594b298b421ab44ab8a938bfe3032546c34303d5255e0788c30928738444a1895693cf36fc2d88eb49373319c63489e71861255e2fe88372002387c71089e71b41250e1668e11124a196c5088eb882d712bc0b589db0702154c59449398bfa303205dc35f0175249625789db0cfe2f6c4924081855a0202356c011003e02541e586ad07611c363868ff6913f125c24a863b8a0a13047db4369951a276a166c2cd1d5a3a2c2fe8e811d5207245b487cd20022a4a166c2cd165a384c166863b1c3611fc32d80f11b7e1dbc3ab8509098a1d7424783690b651a1619482f706920aea31dce11059a11fc32d8e1b01e226e47d78361181a311400f8681076e0e8c31d8a851b8918ee5b486bf202218ea340c681076118ee284858b1f862b9c5088e9d19d60fb456a8d648c6b0a6c14882df12fe18d431d89430cda24e2251c40509451a0621687da859b0b3471145f3848e10c422886810d061a1c2f585f307cd1a0621882470eea07dc340889e88a3091c7c78fcf0d0a1142166c2cd1c251b0e1b28913109a338a166c957059a0ab46708e850cb61b0c75c4ce19c3617f415689ff90663ddc1b2884d0fa207fc4ff80bc9997125c57084948d8300343604c059a8a332c4898c4492af386c7098957139f17f46024957859a0ab47428e871cfe0d942fe8b6912ae1cf48088d5b1f5e1e8c62d89130036338420281d113ea0db421689cf1d050b3670885fd106e40041668e1e9a0b23246824309852a0a641848d0585ee0d041554cbd9ac2318c4898ce6980b387c508c1c9128d) (ReplayFast.packedGroup 6 0x18045234119802a04624dac53713690f8620b83e087430d841d0480b8b52202a12cc62f04b12ee61b2800a8a9717045dc453d86ca40d2248c4910a95060e2078182825f14f409741718b3a05c256fc6af15be0cc438146b186ca1ac43e84e878a1e17f45174e859c6e3a0e17a8065137b1abc4de87bc9d03236409b4e7f8f0a3562577caef1c81020e21b8083125a2b1252bc50f12f30b9c4e648d785763e923a6c74d0ff2098c13c88d68e9b2a0452b834b0502235a354c5410cc60f642ec45418d5208ec11e82790ccd0f6629d8541092d0b8e1ec85790e9a2a0452b828106960b8a3a6c3d90af21fe4131827905c71a744bc408383561d341714045808a0a5c5a38b89010604da022c2b5055e0bac0ed80449cf30ad401285ab1cf20a5c5b385d90b8e05a45404aef804a2f4c2d589b7055a09c426087851cf525ce13884c9004a16ac4b989a595de144c4b74479856a00942d583d90af211cc23c8e79052e2d9c4bc85c70fc22a0213ec5ab004a26dc15a82af04e21cc426784c9079a0c1c28984970a8604ec39582eb08ce000c333827d134939e615782eb08ce1a742ec828104f206fa249c3070a26124c2a1872a8fff144c3ff46758a2619d4395452d886e14b270ec0590ada052c289872a9bb73f1c1f14dd1888625ca681cd03122631ea6e6ccc5122630fa4bec42712f9011e6838f0b008e320254dc6e71536133c2814dc987a20c1a691cd231226325a6ddccd51226313a6dcc05f18bd20ee14d883b1f0935ee7c4873d1f1a3f8443c4d7981e236aa089c3ff0225192e12384310c9535de0788c2e891320cc7e78f9309120e5a6b4c0f11b4d34de00d810a99df03c46d64a65842a29940d04a738e261bf443c48a991523e4484b8a73117922a60e388a8833f0ab414c829505be0a6c0cf8f8e98bb3354500c18d1402317265ec24708bd31ae6068c5098bf0d7c8024c5d95ce1d1c3a78fe10d7e21e2618cc37003e378260fca0f1b2d305647a813e836708540d94c0f81e237aa5bec0f11bc529ce2608a73104920f61dd843110792d7e0778d3496ab35546ac806b1aad090e1218c0f0e0e13047e182c50a0a1d423fbc4d311ca22b424a857f0fee2a5a596c0ef1b5504d66d58db5026a134c2d38094899b03bc6d44135803e239426984cd026a1252593cf7704852a560778dac95133f341464a4d8b3a0e02520c24503920fc405f829b204127fe12289e690cf0ab414d88508d7b1af443349ed8e0e024219dc43b06760a324f3c6311681200e26088028f57072c3d549cf877618da1f6c247121624b47c7428d8e0e1c4c1f6422181b6088414646b380ba1064081887502ce02cc359497d8476026a454c6fd0e0e302a089c3b70225208e1dd863716f9203e260849b1721020604084608feb0b7c3cf47c381de369a3dfc2471fe50c8e00887c2823304642c688a9002a1064081832310e9046602e858d11523ffc081811916a9117e22f8b408e1b091c49846fb803e2de222fc29b08bd18c614d83f08b5f08543868180891f0854318405b80b6123c49a8e1a856710c47e7405b9c32012402d85ab1c25016e2478e1b009a012470885af0c5e169c1598b5f0c021cf47f088331eee162c7e18a2f1ac216542c9805b00c21fd46318cbd14a600445738ea28b5f06742d6865b0df60acc2848a2f1ad2008c39e8fe110663ddc2c58fc30b2a164c2d78ea100c21fd40058c6b001a00446778ae71d5916be4198f770392091c36e85af14811bee70f865b0df60b7c28489cc8e2b0b7c37dc1c90f7e0a62361c24d0635123e0268e1c85673acc2d38ec080b7072412185951d32091c36e85af19790136024804d0b52384c02d804d0092169c15989ff098d0ace70b8e1f1c2201340248e1b0e2a169c70c405b809a386c02485a70b52387c7088a1106fa3a32026ce1b0092273c70f804d00b616ac1598eb70bf210c4761892502023ab2159c5fd009904061dc883c80b717f474a404d9c36013402d837d1d6d016e02689cf1c3e38440248e1b0e7a3e244198fe10ec23e348018f9300b6385c492810113ce20842c688331f263e24801873d0ec23f842ca848f1046004436e85cb0df60acc24d8a53164d123e61885b118d104064928e111c3e012470d81cd0b1a165462280110b96126c08088230df62c9c5298879056504066df8eb5053a00e202dc73d0b1a0404746805b078207341b589ec80b721346738595101e318c5c7800d00b63a62026c9cf1c22387c024858d1c3616ac74a86c31d1624940268e93091e3172361c73d0b5616343618c5d078207341b58a888d8716ac00f86c3149a35745c78e88809b007c4be83cb0022129c27f804d08720b4c54a49cf9c46273c7084a4d8b2a21345268ce293f710144fd8ae693db27b475a4a8993da3a4a520ccef15aa31aa411c58d0b2a2a2400885cb0df6126c4118b27122632dc5208cec964f34dc5208d66951316346348c6b1862305414e8015151200e2159c58d1d423a5c74f82b31b760a7439e80391fc2126c59185cb0022317a080c3b90b161d0c2188f91093604020c6c215080a06323dac50505be2d723abc0bf0eae1c02308c247038e16bc3808fa91fc20b7c3da8610952717e41be469388621a4a107c0610c1e083c14b463b93b618ec33f480f8b2a203a4b4c5fd06f9203e4268cbc8ef713bc41b4693901e)))) (q (q (ReplayFast.packedGroup 6 0x1de441988370efe1afc2fe824b158222ac2bd8215085a26ec671492f8bfa1de471b8a111c9d1a865528ae30d41106e28e899500ce0b14264841a91cf1474033880887e71de427083f311ce0b1c72f48e79c8e14ac71c43f38ef2138441f83f30bfa239c41b84ef1c71239e76f88e91e1920fe43e854b0f870b7c28289cc8ef313840128aeb04e2132426787790e9a3a4c15e80250b560d8475085bd16f6166402e81ff0b3620fc4978ec28ef300942d589b7055e21f4304834c89c300d471680351aa21f0c3bc84e1006a39c471e88b7049a007c6288b4113fe0a6c25e8e4a8fcf16ac50144e1806a38b401a87790f8613846ca85a702c9138672b84e10b4e39c2270c38b1ce220342708e3c8f871de401a85fd1c7a251c0e48e6c8ef300d41c582710e9a20323bbc0351aa11d362d58b8c8b072edc4db43eb869a0d4c11f842d069d0af62c189950a3a09c415e8497099e0fac3f386de8d4f16f42cc46a38a3a26541ff89f88d0b35d46ae8cab075b085416442c78b4e134c4728a4f092a145c3c783ad152e0b1a32acb8104922b6454e44938b5600944db8783056a075209dc13b0531102e2bc88e1081511be2cf8b1a82771cc409d43c78d0a341414a431b858a300c24a40f78b4e05942d384d313b622dc4728495000a146425384930caa0f1c57886a7066a0d04339403588de0f6c22e80f7006a11bc6ac8d35063635342d280170b9600ac442849b1aae0a6c01c8d548637356434f819d0b3e0c6c6ab8a21054e2a7c14b8ca90652101435182bb06a20b4c5728265164208a42e88a2b13250c6e2cf84a516d2141c80886bf212e0dc42028ca9011608e46a58a2b1492210c18d8d448d8717f42fc8d9e8d7b1c1c3898a508d4b1f0c70a456181de388207bc46f07b603dc22ec8c70056158207bc46f006a03dc51082a7052e0ca40158017001e168c0ce82bb05a60b44590862b04521af424d83f10b0103de23780f70b4a005c2e5888504da0a6c24d845d0e9a1a9401c80831c9d1a960418e5088bb005c2df8229151e1a943bb8b2480fb0d8400f83cb08ba1fec005847700fa2aba07bc03508de03dc35ece5f0d86020c2878e471162385a228c5bf0ef103de07b8e7d086e17e422886bd1ca6022c66f48a3960636a23fbc5f91e811de61148b330d491bde2d2801714a911be1ed846f0b4e134c47284950dee059428c81091a8e22dc00f80351aaa308c3088d4a8def11bc472850509a612542d3803507b6059428c81090dee10dc5448e268def11bc26983db0ac2276c24a88e50b4e059428c8035021222dc00f86f71c8e396c3088c4c8def134c24a849b116e007c2c08a410cdf27fc62a45819c9e272c625456189a6169c0b284950fee3a2c25383350caa19cc1a085608a57290472d44e1937e1aac156852b0ded11be2378d4708de356423780350ef23552237c03508de13842a0ce531c6a290473d44e188de00d41ed84e1033a3a0a270ce9300990f061e08e7c88df03dc01a43cd89de2da21e0ce7b03922822171c5fd1d3509f62fe85f91e5503de21b866e806b3a142d5802517a626dc15a82af05c600d4022c4e11222136201ace8505c60f6c01a8271099216ac5e982cf004a26dc15782b5099e0d842cd8a850a82011441384ad060e0f3436f877d08e211bc2ec80530d36076a022c271004a16ac4db8731055e133c26487ff0b0209f418386df08e2011201ace850b560b8c1b48bd3004a26dc156827109820d845428aef1cfe1e1472f8e3518b2394c6da83c1171e073412587390d9e400401a80f716451ce621b874f0f1229e43a8460b81de368a171ce85004a16ac4db82ad04e213045e983610c160b8a1b6c11f01960a8c0ea42e385c63a1401285ab136e0ab413884c117a60f6c026836d11461e146cf8d850a1e17e4473436d9d0a16ac13884c1004a26dc1568aef055e2f4c1b080bb0fa21ce40ff806b0f0a3a6c1b647398e72182405e42e39d0a00942d589b7055a09c42608bd307b60d84171860b8c162d54451c7850e9b39f472985f9171d0b8e13880250b5626dc26782e304fa1b7c229877d114611bc73c42e3804a16ac13889b70d620ad426784c90e9a1b7c4b982e28e9b114c3be88a308de1d3274ec85312920c0a47ac2f500ca12d44a488f49d3717e473e4e9381de36d2035ce5f00d63972742c3db1d0a169c0b284d3092a239428c81090a0a352471b84370ea2092c5ae87491f861dfc2c586830bd53a3621083809d0b2af47228d4901063a12745c2c5092a0eb429b8519152e0c1c1e388c48def125437b83ac916316fc56f416582ca22c2719c3ff11bd2f5e2fe8ee694b717e42fe8f0693b317f47664109897a1abc27582b70d4e04224dec5fd1ddd26ce2fe8d00934f0bd44de436d880a1cf47d781d1134e0db2457ce331ca220fc66e44d59f96275432c85fd0d3e00ec26a84c1115e296a18dc01314d1020e041824b0982276418d464f8572193a33ac4a717ad026602b80988adb15b433a497d802a25f20b5c5a102d50e0e00a838287430e844d9457d882e15f25edc4af17b5249e20b892694330a7450c4b3984f62ce21ecc56d07b112e62ce84b8965316fc10749058c022ca2207c5a9120906e620781b88c130954304435588f60d524b3c4a712cd25163d4894484df16ac1374b598b7a2d62362c5530d8919860008660948f) (ReplayFast.packedGroup 6 0x674342868f006a008c35184c1058a125428286c50a6e2a8c02f8a67003219ec0bc82ca8d4731542fe81c9048e1e141568ba28d1f0b2413c8e271272312a342c0350046243c56b83f300320dac49b87ef1329174e305804c878f20dc8088b491c61053602f851305d6053409e427984f21d34712436b878e0b2a13cc2c90ba61d3413c8a5b0e7a1a14720836b1c851a1639e8c7518ee286461a42798ba61d34164803500462af402f8a670ffe006433d87ff04f119ee01a8023058a125436284a9060e112c06e80c5065a1ad43de4279806a017c01184c9099e2fe418380dd018e031419687bd04be04cc0948279092e028424d83ff0bfa26a2337c035004616ac4db82b5055e09c426784c900ae160c214823b06ba102c44a83d90bb10f1601a80230b5626dc15a82af04e21ffc1e2860788ce1392084c5ab0211124e01a80230b5626dc15a827100ae160c1ae857907b2124a2e9c74d1c7111962328cda8b0700d402b80230992133c5fc8ce1060d160601a802315350d76011825316722a0215ec0350046243c22385ab04e20af4448857906b9151e36788368a8b16ac2c142c9859215142a385fd006a2b5466683cf109a38b22a3c03515aa151c2fe83cf106e40042c08a13109a39b22c0ccdb10763fba2a3c5fd079e00d456a8cd1109a392a1e7c3cf00691516164803515aa391c71485fd07ea334a293c5fd09a71e140588804859300d416483cf80c616f41e742c989c200d456a82c91dc633e4764839b842a17f43e042c989c20b241cd84d30b020636202818d042a21bc24d88fb14b6125414d859b099219ea1cdcedf1d8a08544de87c0859300d416484e115aa008c67981ff19e233d467e8cb913661cf43b78a570d3e3f8450c83ab009a33fc4d687ff05360a841528b47024605fc5c48b0f038a1ef418182df01be3e3c029823f0736031a164c4e1006a017c0268527059215142a3858193b221322a3c18d10de126c52d84950b361e322a2c4e1006a017c026852709a60b2676f8ec5042a26f41644527806a017c02684e115aa295c67944e1806a008c2d58271136e2dfc44a8123099e0abc15a85790d51134e5eb884c89272b6c256862888372f143d143f388360fca1e7c0350046111c29383ce88bb1ccc061441b8ffe00d45e8851d132a048c1d9904f092d0fce20d83f2889f1a7c347444583ba402a091c0350046048a20dc593006a008c0318447079f17841fc85170a0611dc55a84c9075e0f3c4dd89e487e700d403184470e821da42c784cf06ba144425683f70a8a2972091c123116508662de874082bb008c6e84123899e132401a8a2707650426202882916ea299203ec40511bd00d60ae8123006a01f443e854b04320b7c28289cd1c4501f60ae81091a8a01f4084812302ba384c70a83cd1c4501f60ae81230b56009413889b700fa130415687851c4505760ae8123806a0afc09185a709a6231c4728495005614445668a97115905765af803502ba21f42a582df0a0a03bc4e68db482bb0454352815d0d7e03bc5b48db4858f0b9c7c24219806a01a42e081230a3a26545e88527129e11143958547060e113c47f4109806a24dc1f9803481ef175c2e98237028501f615e80358eee048c01a8109002e169432f888501ee172c737829b054628dc738849b092601f47368e3d18a219140e58b270f3505960778e1a821300d41c582c7101a086420d85a711ca059424a851902110866163838b006a203410c841b1cae39b47258245116e125400f849b05fe314220dc2c7006a39c21cfca951c350b1e2fe803502460b1c41b873d20221d841cf82ad052a288414d8e6f1cda2a646d6439f9fda0862163c0351cad086610c8123006a0b1c22e8efc858f00d45e98e70808b233c022412382460afc01a8d5102460afc16380351c590b1e09182bf058e048c01a80f7073e3d5c1b481c91eb217e45ff439f806a0e7c16343a784da2d5a1cfce6d0bfa093447443698b420da425789db17b61324267839f1d1a0c1a163c123057e00d41c5821901ee3bf44068270857f060c1d386070589086601a874d1c79057617387868247138415f81231ab2169c26988b711ca125400285110a2e2b3454b8b7a8247138415f815d0c5e0b1c20d86a1043220fc34f819d1ada098412381231181086627082bf058e17f43518d6e8247356c091821888370afc1638a170fce35aa163c4e1057e0b1c20d883f0bfa0d846068f891f1a352c1fa884318090b1e27082bf107e106c16385fd0b02273428282c509821e1415682950532256c3ad86848b030b7c1738299143e3572163c74d1ae90afe1638581057e093471a8581058e134c45b84951c52007c718849b05fe311a15fc4e1058e160412685fd057e20dc1a782ad09de10b414c8e270f861c820aec15d065a1f540b14581858e389416385ab004a09c44db84c1055a1e140128aeb1c69150617385fd103d139e7498e228837106c27043f38992139a163c4e10ef222ac1f9887d058e0bbc7228e930b822b7c760824d017e283c38082111fc22cbc7f7826505360d4485b43f39156138449783f30a3a23942a043f3915624bc1f98a410a8222dc00f866e87e70fcc455892f128e134c45b8495003e126c2c049479d4203bc6f5492f8ef2138420d8abc9157138441f892f0bfa1dec2fe84e107e61a8c49785fd09c2)) (q (ReplayFast.packedGroup 6 0x1f4738803b057e01ac2d280170b9601f4442829b0936197c73680391cdd01f601d806b002e00d45d084e7007601ac2d280170b96221414d849b006a197c5d0813501de01f209ace210072387a03ecda714ae3682035c035004600ec0b3806b00fa0da426489a50af2110c0ae897305960bac178869d11ae0d4411e86da824738b46358e3c821330bc6068da280fb00d424a89fd094e2692035c06b00760da41b5406b809200d4011803b02ce16ac13883c902ba133c4d2896f12ce1f1c0118111149a000c1cc89e4809300d4011803b070e0f2c25584a709fe112c1e88967075d01162fc8405094a26a201dc03b009201140ce8e8309cd01160358049079e01f4022803b0212048c722410980fa09e47668a5b1bba3bbc78289911e0d01ae024803b0cf60f3c01a802300c22ee4007804d071603bc09a4049808a00ec01a802306c2012450e81091cbe06347388cdf080a39ec62c806b1cf906d60778e22831b13b41408402821300d4011836100922874022803b001e2e8456b8b091ce2337c2028e7d166a388a024c045007601241e08e3480e317e4707406b8ad21ec2024c06b00920af43424049809200ec7228e5300e238d466f8a011ce101c613884cf099200d401185ab136e0ad4157806b008a10a4337823b08f21b7c1d9844302960f640508a390bb101ae02284e10076012401a8ad500d60b2c16f8e531c6a39ec66f81c900e101ae7668ee71a0228041e78efc809300ec72f4045806a008c1f9806b008a018403e8bb9009209e400c81e50cf6160c2bc84ad07b22974314858f133e0a8456d863f00620882024c3c7008b01ac01d8049054e288414b82ad0652011415d82d11c8a2e4c24d8e5f1cf62b0c62c4045854e0a5c51083290b560112024c06b007601247228e531c6a39ec3088c5880930fcc01d8035004616ac1e2818d009238d472f8e531ce2337c0848db4831b0f14249406b87e600ec01a8ad5180201ac03e867b1cbe39c41f9804d099e337c202850f1f66126c2cd882680d7300401d803515aa0fcc270806b1ca638d473d88d319bd01ae7738eef1dfa3b340c68d00807700ec035826f033a3a0c1e7807d099e13240da406b881601ac0ed84ed073e0efc2fe873d1f5e31447368dad147639ba1dfc40b007600d41b08023143a09bc03585fd106e40444268cd118262d2466d439f807600d40ed805f0ffe008c1b08a1d08162884137819d054e0a5c19482bb05a22e4c254844b02822eec20041db881601ac01d81db08061304140839f03b60efa205c06b006a00ec0078ba100562b5c20184c1073e0efe01a802306c228742fe884d19b632d466e8465094a02c401c426f80760efc1e7807d0992133c0918e83036b0f1c205830707b2198c1134123899e00d41b0893b004628742d5825704de048c0da8b3d0f710efe01a803b077e048c23784ed1c7911be01d803500460efc0918361143a01ac2378a5b109a333a237c03500460d8401d8a1d077e299c007812300be0a9c51087ff052e25ec156832905be246415d8b2105a208445c984a90896050420084c11c6e07d438790d303550efe01d846f077e1d340ed84031c7a0a0626784c9006a008c031844715ae2f7c140850308ee2faa1dfc03b07b60efc2608abd006a008c2a2446f807611bc55e44ed926e133c2648035088e0fcc5ef851d11c2125a201c3cf0635076e1538a210b460a5c31383291a2d01ae035819d03b6228c7418e47179617f43df4401892a0b1401a8023054e12a414b844b060e1ad44a683ae878f0a9c0b043bf98120c6a170c35104bd076e01a803b001e2e844514179919e0ad474e4123804616ac46789b711b6119c15a88fc80d700ec01a80231cb638e42d58271136e130415682b5008a01aa01dc179079e00ec03ec035004601845dc82c5092a22cc29b859315be1aac29283af0d6e13b4362403b82f20f3c0ed807d0cf6013401d8123079e174a091c3cf024617f463541238bfa30347c4884d2072304c452844e807705e41e7803500fa19ec02681db15aa00ec71685fd109a333201dc03509820f3c091878500760ab43cb8b2905420a52091c03515aa17f47c4884d2072336c38a844e80fb05e41e781db00fa09e4712803502f201841e781db00fa09e433d828103ca1a840918ef90d3e31c40e690c285030e642c0412382f20f3c01a802303b601f413c867b009a133c03085fd0a1e237c4268fcf07fe10b4281858114720ec42c68593199e08b42eb407d879e00d40308ad50246269c02682811d92276403e8cf0850300d426083cf05023be43c2803b055a196414a8efb05422ca2140c03515aa17f428788df0b163e2439e884d1f9e100c2009097207233f465c8ae915da10d41df844f0d12286439282e10d2d076e01a802302f2076c1e384c1050219ee56f85930d61076e0ed819d006a008c0bc80611772269c33d82c5092a1aac55183af0d6e13b233dc4c102f2076c0ce803500c2269c140c04d1cae17f4287869f0f0a24b44bf41db879e00d40bc802303b60a041e3c2c5092a22cc3628aa30593164c56f428183b605e471c8279806a008c1b085ab04ae09bc2ee8ac913d213c41408b0483b7076c1388e3883b705e471c8123806a008c1b085ab04de17745648123056a076c0a684f082f30b2413c868f02f2311c2fe83c682f309e449c82c904f2) (q (ReplayFast.packedGroup 6 0xedc394862b0c4a0a6c348838f07261cdc39d8f931fc240e42788b23106614362fe8ca089e31a247ae438f8d2a10b45238bcd14360e3a26dc0f109b513862fc890c89b730bc6d48db5148a1382258c5fd1a5910562d0841483b32d4411e81d900a511262fa8b56882b12c41c0414180c605042248b4f082a29fa0a0c063028210541fc435d87720eec64b435386a6261c4c585df0dc50d4e11f86e30bca178c51f434d806a1512127c117079e054601a8e2a818300942d5834d0b822cec49f8353049e171c06090870a922d6a091c50d12f102160128aeb0b562b5c3b4844700c61b7c4db84f509e2136c1ae856b0aa605441fb403f804a2bac02f8361111616ac3b484470dbe048c27a803f09b6146c0ad8141010a04e2337c2df138919ae08b8e2a851300942d5888d05122252159c5fd0565174e28c8e80822f045c1ed83cf0ba622c415e46598bf20aca08bc38b022e072a326c4fd0c9918ee2a585170a220afc1df8b288c5317e4232440f85721aba08bce2d079e0af42e0854b10fa141416f81170c5216a415c8889163e103c30d872c8bbb095c56f86af097a2c142c982b502d21772314c9cd1c69104e209894085d3170417446118a321132305c2cb0ad10e0e2df82cb0705160e1dd8bb2845b17043ad822d083e02f433b809c88db11b4029457796221c821bcc015084e118c11680bd10020de22b4c6950c42249c5f78454867f1704034833f069609943b143918e7e1d3c39a8390857b0af47134465877621221b5c40513e90af62bb82bd079e0dac2b484651c4a0cee26789f3067515a66a38e290b062ec42b44583810638d22c0c9f3099d15de15e83cf06d615dc1b289131c5210c46668405031e38c22bbce290ad320f4623444b8d3e17f4287844a857b38b41e782710579159e0108aea8abf0dc41cb83ff085a0fda2aaca6b07ed151628e8497058a13cc26f855b135d140e189813689f313043e444ed88762b12270c3bb1355137656d829484e716f413944c99436278a256c003000215545f180cc86d70dac713447789a22f9a232c5f31ad50dae1e7836b0ba60f3c2328477113e18ec26e8505058a130426484ad00be016416f8b4489bb3894267c43107ce1d247bb8775125a3dc2264c89f0716130424884ad05be0a5c4918b9f027a052415544ad92ba1cec7c681f7048e3892249c49109be157c09c4477879e119431d8493111222d42d482b908ed124e71a846512d20f3a23ccaeb111222d42d482b90aea11de396846f85ae0aaa232c36b1c5907967c6900303c9112e1738566888703c46d1440b8a122d72201c43b049609d2200c2cb082e1a540f3892717de2f0c526878109290fce03381e7124e14545f789450fb20d2c34e83e087a3147433f42c78bf20b1a1b5c36b079f368c0788e2e879310ec5a5436b87160dac15e43c588762a2a1e0c43b12c90a164a282850696050c1f042cb882e29844ee82ca84a30174128436b80ce1474137836a877f166c150866b095218aa1d7c497101e0b121cfc9bb017a107c11686ea8733105c0f386210a4615dc2bc881902f50e0e034892717de18fa1b4c8f90dd50b2e5f6869484f30ee4165896c83970da40e580f11b9d072e1b4839911020e641b489c7073238941b4827903960e0c3008f890b163e3484b89c910860ee44e18db68707024c1c1817110bd072e3008f890f7e3e340e5884318b509e6712839906d209e41cf83af0b82018c30083be873f18041cf80690b820efe18289c884f309e40498b9d076701a4191427984f218041d983bf085a0ed21dfc0630d290ed61de86e084f30ecc13c885e876703cc62d43999c4a0e641b443b181e22afa1d7cecf1b960ee430083a5893e19721cfcecf1ada10ec2434399870e2ab471343878c020fb21c1c323048e0e0c6128b1517e50e0e123843b17e603c4619436986d238b21bdc24705fe2d2424d8707092a3e444014369857a38947178e2b0a3a0b1426084970936019c404854b06d20dec1c18d7306763b4a1c1c38306762aca1c1cb911add0dee033851d06d70b1424b8251061a2e7c1fb82eb0ab61f3c39543699c6209bc28e82c50982125c24d8b911c5109be28e8497058a13cc03384ab061a09ba128c419002a0e0c128892885d312bc2d081b910e50b2e53e865c857f16f40318b4f177a0fe215ec60b1c210a0600080050d2a2b441ce81ae84f310ec1268bf284e3019c28e899c84df2d3c1fb422181e6016a0f2c751086e092c569878683b73e244198f8d1eee29420c6c405124101f600883cb003e00d404a83b10ab624cc2bf807c82bb08545604135842a07d2024c8370dba1afc0e280488247017c01a83b5018a03a60ad84dc80fb13e42bb80e880d714344e64049970e2a0201dc2450af500d601a8023116e00d4011803b057e0124035806117720da400b807d026a048c76e8c9b1eb2250c77e41238bfa048a09ac049007601ac01a802300c22ee400b807d06d204d47228e3518b2250c73e4135807600d4011806b00c22ee400b804900fa3a0c1b482cb05d20bbc46b8351144a17f40ae858d0b2604d425584a706f6112c1d787b9018a259c0fc847c82bb00d40118167079205744b780ed0a0a1614062413580760afc0358049006a008c0308bb9002e01f47418167092a125c26783a50a4a15e44f2407d84f209c2035c03b057e) (ReplayFast.packedGroup 6 0x39ac575829907be001400082df00b607943c3873b03c21c4a0dcce4d15f239da03ac0331aa600cc060807d06be16742de8883082e0e2c21d8e4d02e2188434a845517de06e403a85d704da084414b835b05be13b2060c03300fa16fc56f838b01820e2c10280d180b6291c2c58fc300ee39aa019c03300fa2ec406881cd064203440e689631aa103465d881cd002216741cc85ff01a10e66519858b1f220f120e6cbb10022007444381af076e03cc3ae8e22806701f40e6803286f3364c3748c28839b16a415c838b11122bac39684eb00021674294408588760e4a019c07d006602140e64321926a3652042c44b01090b361258839015a02bc2f587cb0aa20c9c0aac78b02ad00ce019807d059a35645f4860106f207bc4758837064216f41c5824b0876207c0b880af05be05541cc43799e523214521843b07690b3644e844b00f900ce03e838b040a00ca0e6cd5901a313e4738408581e21452019c07d059a12340198c2d1b3a36543008820806718041bc808519be034473d83bd039a151c019448d80fa112c246855d12c630a2246c4f11b25112e2ff84c515e90b3603e838b018108162d48204810b35c464d407d810a353c0428d4d010a2cc4269807d1aa6112c1568b311aaa35643008c230d3e20dc7c481cd091a400481c817f1aae0a6c2d089ac80fb00942d5807d079602545b282cc89a7354c2e38a8285db0a6416f8e610a122d747244281849617f4560834f042a10b44dd8d18810b021417685a905720a042a0820509aa3d0c78a824b171e1ce435f8bd905310a06176808509a616247978bb105022baa2c4ce550c022fa466a815d1c91134e2d482051ca90bb604284d305da15067968d711e5d0bb6269808505da13547a18f150a5a3d2a26acd711cc10bb6269808505da3d0c7a585fd086e28bc1a78b63047e16fc38142ed89a60bb41af801d0022421411042ed810a18042698837200235c40f68f45191e22e459180f304220a6c02d86ff210e0abc17644d3810a395473480c109a60074008888709aa3c542a08eb089ab007400888870c022fa426a80f319ce085474c44d595823922269c0c117d2134a060c5c100d22cec2b48399161a0bd42724085804a2bac0608589010a135479a8f3f0a5a3c2a26ac5df0bfe391c5c78e56810b02147268e6b148e2e3a042c5b10bfe1cf44198f891fc21d7c86990390b3a223c6b88e6d010a1a7c26a829b135a39ba2c4c0c10bba178c79a8f3f0bfa162441b8437145e0714800834f167e05f411f8211160917962e382208bc735c472b45df9ae23ce22eec5ab0175171e2df80250b560bd40328aa70e06083458682550b8e0c0c15790868b6335c473844d78e4e0d3a060c0250b56135c59880c11e7e17f41f585890d3e20cc78581c50efe1b7412585eb0e4e344a060c4d70182397c300824b069e057421689bb19a5030626b8e470182136c0798eac89af0a242d584d68a17142c730454991ee3a5a0f7c07517de07ba28dc7351751145669e89631a85079636a81e48913095c24444f984ae10cc24444f192c6365a1e2c3c51ce113a650d84e28243092c21d879f072e048482044e38876278a08cc5930231136e2d5802507d5135e1b085bd0b3a105c0ba80750c3e2bf2246c1cd0e5d112e01285ab0caa1d9a14ec5f905391076031841c88870b1427c8496883b14743ff8b4d0fca2d3c20e83f687e7018c62f840087bb423c3d843ab81b626c21adcf4b1eba0d6c650432595d639da18bcf1f060231fa10ec3b9043909ce17e84e3212e12241ee89d684af122c2468fb6829f053c51c80a083df0f843ec8074838303bc75d4123976e0702074ce5712c6397a01fc03f0093018412b80210bba0c942c984e904161d8c1778a1505060c0c157876b16c206ea01fc0491b5e012472681230092093c0108aeb148e0084575803f1cee16ac34f88370b1207043b79001038a0ab41d5817d0f0a084426084d7011e10b43f481d1069e0ffc0f7868b0d22176201fc03f00422bac7a9869f106e16243b79001038a0eac2d8817f1ea20a6c2cd89ac8093048c01f82210246110c0788da7007e36b4284860100420d844458aeb0b5636d42c489cd0fb601240e081a905be10b465a870b01d2135a042cc51164639b201fc03f0109048e09182731cc50a7614e880484e735e4091c56704e63934091831704e6016c7358e7706b310c422543178246008413983f315d639ac02f8c5f0042291c73b8e5908620d640e8834f19b20ffc11f891301b20c5c2ca80c302b2199a1f9c273024600847358aeb148e218c739427380422bac09180f11b6a258c6d641c38f0a349a091c567024505061b18272824705040e1866b02463c547588f4b0bfa1a7c173883712fe1afc28286f3042a1d6c68c41239c92048c4818eb68247048c70c41c38386136c031802107e5070e0a0806309e107060e181c1047e07145d144f18b7a0e662ce839889b705043d3405580aa20ca269ce491cca291c66a8c4f039a1b721c7cdab01e2398a0a0c1411cc635e40a0c02100c6045c0a0838f07e72bac1f944158bfa3d721f9c5bd148e39641828e72871f008457581170282136c5bc802115d618041c78e5f1b6a39ec24f8742871f13140788cb509a6369a0a0c5bd00422bac03181051b7216740f38621082e1a541f981410a0a1454216816f082a))))) (q (q (q (ReplayFast.packedGroup 6 0x35e5d8803506f23622068c33d1afe309c45e8d7c815b0abc26e407580ca3564019806500ea02b44b48d50815f0d4413540ad80ca00cc03ec0351a9d01d60328033069a20c2035c5f91eb10196032803300d601d40c8811500fa02b426082c50a0a092c0578b5d06fa1a0c44b40af95f239c2056c24b087620e43cf816d05be1cec14b86d51f1a275414d80ad015e1e4c2f5846904ee15441938157042a0b3437a830101ad01f601a813e80cb00cc035807502aa019415c86af011e392a032c075006601ac0aa80d109820b1428280651c960acc7294065858a146424a853705ea1abc25e806502ba0ad446c8adb00fa04da0aec2f50d5e12f4032892311b2140c15540d182da3e447c981cd106603440f0415591ce14742e082c5098203a40b68f91039901ae019806b02e2130415c829911120a6c2d488b500ea1cb416b815d02430cac30482f680d700cc03a81b902aa00cc03a81e503fa10ec09084c1092a126c0d883bb079201aa0f2c1e503fb2be471141e581060f2472f4155806601d40aa81b980b606e407785fd1b6907862fe8e708373211c54a41558066055426082c50a0a1a9443e82df139a139a0aac03300ea06e40b687371f223ebc0aa81cd8a0e394a0aac43b02aa141c711806b98b203bc03541558a96145c01a882502aa1db20dcc075006605b439d8f91207206e40e685071e2107362a5887d1cbe141433741b9810600ca0c8c2b902e20a6426087f4827f019c28e82c50f5a130435b87f5027d05c615c85bb0531023e44485a905721cb416b88b5011e227a0aec1bd038a05fc37c8f9302d903a6444880b0b5200d428e856d0fca03a43958251168d05561ff849b0f1e12544aa845481a31abc0e6819081770b2405d4083806a0b2c2de860b0b3a105c001811115fa2fbc33a4075806605c404180d103720d9c03a83db086e092c1ef804d02ba05520b8c08300ea00cc0b8843703c105c601a817083c300cc1ed8035009a260c3a38fe11cd222245d8829b189e2c8c73241cd8a0a0b1439884b4837300cc041813d08f205520b8c40f1cd104f601a8e54810701d4019813d006a020c724413d806604f403a83db00663a1c026415d911216a415c880b05321ed4074413d80ca0bd435784bd0ada248c15a815d0ba604f20aec313060601f61038b4680eb00cc01a80751cc201f401a8155111216a415c8bb10e5a0a6c6278657105639920aac0351cd101f601a883f1c9217f403e40e9858a125c279856d11120ae4396861d097d01d6019803501d2398472a8033006a01d473440e9806600d47308033006a20fc0688e55006600d41288cd50bfa0572068c0351c91023e30e82aa80eb22245d8880b080101562ba846e806701d46a9808f00ea015401980d1057239ac479805b11121abc5d8880b1c9a314c0f2873b09c5034603a8e77011e01d4068408f80ea398c0128aeb00ea39dc03a8e6300aa01d4735808f0a5a3932047c5ab06c22a142e3805500ea39ac02d82590a1e28ba03ac89d011e24d4047803300aa01d45d88c510c0213a203ac07500aa39c2047c05501d207b404782b915d60094176408f979a01d62258055011e01d426a40e9811e03a4724802515d6394a074c08f00aa03a473482b901e61abc02d40e9804a2bac5e6408f811e16ac72485ab0bfe0154164850b00b5023e07485ff011e392400e803300aa0d84725858b01e6128c02d86d719a103a602a8033011e17fc7258e4f189610dc7e78485131d023e02a84d50bca015602a8d5300aa023c0748af91cee16a415c824b0a420504091c5f91ce903a607480551cee05c472640e9811e0154068c033087618bc52381fd1ce5023e02a808f1cc601540128324811f0154047805501a2015472640d189b6398a047c28100eb092c01285ab0bfa03a4091406b976236d202ac03300d6023c02a80750b520ae439682b9052a0a6c5d88657184620ac6aa407580d600cc04780551ab218044198f93123e355202ac05505720a6416f807480ab10ec03a80f3090e291c125843b0b162bd402a8201098602b405787cb063e0552047c89d00d600cc0478171176210ec62586010991023e03580f301e2023c5218af5098a37aa047c43b01a2196c04740d18b821c0c11f834f1b69023e57a84c51b8d01d63cf848b103d01ae0358aeb004a353c15c829905be0a545758025000a16a439682d700ea392412586011f1d01d659d85c101a101ae44e80751cd201d4300806b00fb092c560821509ae3352035c0751c92170456f887d1c320b7c0354075979a00cc03e8075011d03a6260895f069d023e0f685ff004a16ac12588370b16425c07483a3076e023c260812281d300942d584d7115d01f603a80250b5600cc03e8507212e0e8c1db89b9011d01f601285ab07d6394203ac5bd158d00ce0198e590066353403e807500660ae457986af05320b7c72b840b1c8d01f603e803301d201d60198e590066353403a82b90b52222439688c905ae05041554171857216a40348b3b0b821cb414a829905ae03463048373037901d603e803301e237d421d80f3098a09d46de8403047e377c17a8130806701f401980751aa62ec42ce801101a239ac5238a3281a3034419181711c990346008801d06be0e2c842820507660342060c5f9193d01d6019807d018201d46a9859d0372393415c843b0496) (ReplayFast.packedGroup 6 0x9c67380650326318c0078c011d6a2c640228e1a832700c401a81551d4601940ee8e1b06ae3acc0c983c71d69064e6df84a503260bfa0eec031006a0554751802719ce1014759841b07ba0ab45108b7280630554032802706ca00c40078a531802077458c82f31c360ebc1dc89991ac907766af814b108e2c6470d403185660c6c13f859f00ca21f417789490b820d5c0138155006a067419e85ad16560c0c10f8b21165e06540188c6919da3afc0ee8d6684ff167c032831b0b8200d4301887d05de25241ab819d067a16b45958303043e2cbc0ca827f0e110c6e01a82b302aa21540138065075e0f1c179ce1b19da0c6c75f840505e50ebe70d8603063613041ca87371f5e1c7c3d78cb6856705540328c611d520ef415983c71d550ace0aa80650c0617e415984291c350ace1ed82b3063505560aa84c8844f09fc3f1415582aa019407783c71b65064e11f845082ab01940c9800f1632009c113860309a603bc0aa422780ca064c1b2800f14a603bc69d85f9108e2c646f64193804e01941e284d30c0603bc0aa81930c0630fc25f827882ab0194700831b075e13042a986230a4a0ffc0aa822689a70f6c30180ef0636130426984d5880a2cd2269cbad19890f163018065078a03bc6f6842980d2152c2e08949028608a42cf8227081f1754208863e878b0f6c301831b098203bc61c8df1122e17e450d419380d217042fc858280cb1a940c98c01001e00d403283c5081e386c3728d61006a2dcc3bd440f806a3a8c6008eb51b7e12940138ce7080a0dc484b8b730b150f160c98c0100ca38840c980651c2e17cc70d800f0dca17e43bd884907723592032c4c90326019460080ef1b650aa61818235088901960c9800f004e133403280ef0bf22ed42c588490ef63ebc7e183b91a8227ec3728e0080cb03bc0328cc4845f1d4c3464193832608bc01a8e18845f064c26441df848e28841538a908327064c11782a9033a077c71042a98c523112117ce1703270674266819301de36cc0efca21054e0a5c19482f706960d2418581e90551064e2fc819283bb146c36787aa832703bc2328c2e831717e4685414b8bf23aaa028c3c51c8d00de78c8f1b00723c5a013c027006a02ca013c01300560d9458980271226014402c86d71c3a2624282814b023e032c11c81c503ba077c01b82a30606026c17883ff05320ab40d287071f860f9403587cc8297004c0158365122638744c48059006a2cac5c480a1045e052c14b82a3081e0c0c0c580e50136134c029414b85d604bc18180e520bd028615b840a80a32c4c009802b090e009c5898013005600d45958b890636132c268859f019608e421482a300a2122c0a580a10b2628e43844051845e004c0c9840f0606062c0728051000a26c2269c6e707a5132601a8b2c898717e46d944bf8bf2310225ac0ef098d12362fc8c568917260431a448788f200d4570831a88f3125c471816c804f167c013446f936a193425f4425806a2e0a0a5c31b006a0d040a58ae1056e132c237414b8682125c47184f308f205b2013c02700ae2c4c009802b006a2214151829f0916121c1178303032e036c48d827b029610944c4812b0c220322243c013110a0a7c0ce84868917004c442829f0546009c0ce83ab090f0d0c0f4811e8757015c009822f07560c0a23cc2b708df19cc39640278b3e00d458980130056067444282a3023e08e4511828708de00d40ce802708f111be24b84950aa6009c292898108dd11e618d8abb130a11be33180a088d300e46c84027804e29a2225c5fd1949108e361833b00d5103e181822f08890f362d288850536172c24d802b006a103c7a683cd1b1d103e2fc8a5511a2184a205c2f10531100e65781fb19d5100600b811287d7295469f43458b7a105c1a243e3802e197a1efc51d088507c65da84a503e1046e2de8bd102350dce1dc837287b317e478743b38766066a1e4c24712790f162c5909710663e4c232881319050ed617785b487671c242fa86c90af22d9c11343998ade154c2ab43799846263c6aa43738776320a1adc50916150d363828f8d1ee50b36235844c81670b3453d89bb016614ca1a3cd031af90c9e6918d92864b10c4784432386fa3c22190c36108110c7e20281fe85db08bc0cb42cd937614cc435875a8593015c211881a856713044a942818bf23c8213bc5f91a3909d62fc8f4884d7009c56742078c02081a12cc3470b710946565891307ad086e2fc8d2a840f17e47a842058bf23d6a100c5f91b31044e2d286bd08623e447e183e302260e4a0feca551b15079672788211895073601a8daa8373233c32741b183ae24420c8c035126501ae2fe806a80e317f40384171806a09420b6c0350f59057602b8a2882af00d45c241558af20f6209fc0350435010e0218054824300fc765403382ee00ca01fc03f00a903a62fe885a81af180433e40d18b421ab2047c1750afa25140f7834b15ed01de2198fce80eb1f9439540658bf209e202ac24f006700cc03280351a9e00cc0328075176205c426082b900aa16a414c898d0cae03a4047837880ab01d415c829911122ec42d488b5131a0b5c09081bd00aa07b454682f680ab01d42d482b900660a644c6888902e222d416b8121037a186c0e28bb100ca2bac02a865709820a6c01a817f0df21bf47c98fc301a2013406b80771a9d)) (q (ReplayFast.packedGroup 6 0x4b4013808f1cb104b6065802702aa04b46f74155804e032c06b8107025a0acc79e412d8b3e005c0d7841715a20f5c1c4857920dd041e0778c6481af009c0658067068a3962065c0cb1ad2087c065c1df019633bc08380d7019605540788db300262b2c2fd858b0eb220dc24e85090fb604b421684c10cba0edc5ee84ef06f1055608380d7019607940788027121237c4284801300da0d840bb8f8903b616cc3ed8f8d207230e422d801f0dae36f417381550af5076e49e8245159634ea083c1070196076c0788db3093a0d6c65a41db819607945e340d78196035c00986010b3e076a06bc0cb03ca035c083cdad01e2032a06bcbc701e2035c66386010319035e24e85091616035c65f40cb83fa041c00980270196090401dce071f1220dc7c690110076370456580591a7e1b0452c8c3c807700ec5658d3e819707940fe810701960bfa186c84318c9032e1b080270196007c36b81fb038212940138013106e26a435f83ff0b3e08e452a83771086358a065c0270246032c179cf5b0792327a065c027094a032c4c78e728197004c1b08027033a167c08f80cb14aa288c151829f18560d0c20483aa820f041c103c0271ce9041e08381e503fa009c1b082ff040e330c1208e07080a0f7459a8c3d1b82003c204859f07d5081e01384a5040e003c0918361004e26a418f840514aa32b420482c719d1081e252812313521014694898f183507f601381e505e607f479a8f43040e3d446ff84a50cba0ee47a741fd804e07f4186431b853e1eda0fec02703fa17cc7a441fd85fe009c18d80130bf207c45da83ff1f5e0c8c4e9859f04720ddc0fe43238026167c11c8a5506ee365a18dc5f9094a1974319827f19390bce01382f31cd50c362f98df885ff009c72c42f3804e079417f8df9198637bc12082f285ff009c17f8f3d1e9234ac7ad8405024627d217fc02705fe34a40228f3a85ff009c5da8faf1cb207c44e984051a310bce1b58e0685672ed40778faf1d62277c753427f9e8e301c79d41e584fe07946b4427f843e07960f282b304fd0aee0788db0856703c430080170b4a0d7c3d3840914aa34d20f2c1e51af209fe00b802b04fd0aa60778eb084ff0794013827d002e0d7c13f8df90dee34fc2048b9484ff09f40138e631602005c2d2835f004e1024430427d804e048a120c5f91c11087e0138e4c83f7009c0f5c0ef120907960f28da701e2009c72681e5880236b40788401020f009c735405181de33a201bc1eb051900c665680f1194d009e0138031022600dc17a88f512460cb435b8303043e2c141ea8162806f00c4138803700a200d47248107054e00c414b82f105be044c01387ff02a600ac0018a21006a06740f282bb12320b441df8b211726084424982c50a0a395473087df080a33520f2c031054e0a5c17882df14420ab45958235164207141a681a48277167c1544107806a399c01a8027027a17e4730858b1f86425c01a89fb19a900de018824100a200d42d28017110a0a6c2e5849b005600dc01885a5002e172c12084ab020e2c1c210813b17cd041e01882410226009c2d280170b961f3c442829f046a041c587413b806a00c408980270b4a005c2e587cf094e124c083c05f0799014601880510b4a005c2e584ab02761474033830d058a0e1408383f6827701442d28017110a0a7c0188113004e172c3e784ab03ca226c5f3827f027507960288017005607ec018824104fa079472542418b4a005c442829f0b9612ac0508235160e108423b853e83f701440fd824084ff0bc415442418062169400b85cb110a0a7c255824117ce10845838211046a0bc414c82ad13e109060138017005600c408985a50b961f3c2538885006a04ec249828f00be108c46141fb80a2169400b8885053e00ac2e5803102260284181823502e62c1c32984210b26090429f413b806a12445cf805f02750146018827100a101ae2f6827e80a301440188113004e00d40ce806b05660bcc0158a210b460a9c3ff800302a62c3c0fd42f3806a3cac7878f211a161014350889f0862204434f88e111c6130422688c50fba292a159c06b00a200c459580a11ca2288460082ad046a2c840e281a50e0e40447c88e4706e6146c1c984311e3d01ae0ef806a83f716b4313853d0b8a2464590406b83f6009c02882b305e601ac1f642f386fa1a4c31c42b38be63cda0fdc05103f6077c018811301422cac181859f046a11142f98f5506f632620fdc05103be3972028c03104e2180c01381fb00a209f4159832280a307ec2cf803102262cac0508303046a11142fc805083f70bcc2fc81fa85e717e41be8e56856721241dc8de71a12011478f41fb80620454013858b0ef6425c7e182f3001e07ec42483b905650bce2c58fc3212e119442483b906ba27ec60e42b3880627ec6c9427f848e17a20eec2ad1ee1044e151897a806300c401a8e1900621322032cd1b0072347a018c03103ba00c400b85a50b9600ac11780650062005c0158e1b1526005c089424187321f92089c1131d3d019601885a5002e172c0158065045f005c2be81af02e61ea2032c03100ca077600b85a5110a00ac11485bf151e1c240b986c880cb00c400b802b00ca077407781131bd107760778e02832708445834155848208bc379406581de01941638de280cb143c32c4031806a05540188dbf1d46) (q (ReplayFast.packedGroup 6 0x144048886d06be244c6bc8d77038e03c46da84c50c9636b2048c35f122621b41c78c53038e091c04887070e0a3f0c7c689d51cd610c40fb8a6d07cd014602880c9071e18041fa809300c603c46088cc9038e131434a842d1239032604981f080a301440648db901e218046bd8b70819301440648cb50c02009c0ce871b0db90326078805183e236e40f6819d00a237fc6e0850f05ce2bfa028c06b1af60142035c0ef0cb5011602681de80770d7c02681ed004e0114031813d019e005401d85a1141a3ffc56e84b3169e153412882c914ea03743b281490256232c064403b8832059c08c80930076163c35983a10826040c43a8661066a052409786410cd2126201dc419023200541af8fff0b3200ec03585430cc21532067c09303e2024c013819d01e232d438d87168133079c1428926808b0d7c026809903be042402b8913019e03c46d68045185d033e3918463076e314c0e382471f521b2c16f80cf05320adc4be4109871e04240f88cef01e2091c2188509036632d20f8cc53038e076e38b8cd8821336e40754099809a076c0ef835f1226009c04c80f10c0204220efc027079d076e0ed80eb8f4e03aa0edcdb9027a0264078860103b50266629812318190136026809903be07c42a288a283e7018c15f851116b107c60fe836503e2244c0f98f331272321a0f9c36503e2244c0fe81f3048e1a7c72b858112e107ce6468f39038e07ea0f8c1fd19a60e6c72f41df833a276c33f85530b4212bc0a5c3650b5a29742cc85c3149a1b9c26f41118bfa347a050c5fd1db1013604c804d01420fb2026c04d013204f4013809303da09bc18482ad02e2242c0888639038e123a026c09906ca01340fe814b1226028410183f51a1d052e0fe81df0142091c49881f0814317f43fb404d81320284013804d03da0c24156814b1215076e6bd8cb4829703bc03840e18bf217f47a640a1827a02840708db900da0d946dd85f318a104462fc844a81c304f46dc80a105c630bc0f9829d18ad02861718c0c8133052c39180990222018c1b2813d03b6244c4d08b891146006c03187ff0a3a02845cf8b4d05d62d3c183830307ee038423980c704f6014a0edc1db083a228a0edc11b1792133438b8ce482970264088814b03fa009c1b2891303da091c1388309055a069c7bb883317ee076a0a5c099022204f42668c4d0e1a09c40a541fd804e07b40e041118596024c1378171004e07b418482ad0cd62fdc088413d804e19aa04cc09903fa0d940f680270382244c09e820385b617cc68841fd81322f2472b813d03f7133c4f9864a83bf321c0ef8c0c83e317cc64441c1857a3b5a04cc0990f2207040f5c015004e19ac0f582150e2e21ec0e38c5483d7304c66a8cd705ca336a0e0c5a10aea12bc4fb906714ce11cc21783d68133026400a8011048e009c3358111042a16bc7fb829b0e1e1ae414a4111804e07c433540998382009c0ce81ed084e044423184fb00ae2ee404c804d01de0b1c6d9409980ae317c231842701420f5c1ce857101ba1d944be82331246097c04c41c183d6009c2ce866b0b96070426887e5137e14141568bf719aa133c66b41f183e207ce3868c1283e332f424641eb87da07c40f58cd683e3009c33588bb091907ae2f9827683cb17e466341df8bf23cc20edc5f91a29070627f84ab094e37220b9c4330e7e1d3c69987b282c338744c4409780ae025a0aac27b04c902ce4f080b2805f00bc64e412d853e190c14a410780260bb2075cb011729022e73183211aa501166d582e51b6100be7ad8f5d1c0e17dc13f4027805e0f1c01782290b7e009c597818702c2167c14f82270e11009e017812d045216fc075808b004e041c02280f31c3603c46e28cb701cf1424101404581ce386c6748dc1008a3aea096c59f0b7e08a40078b170765041e083802f045216fc07587a6820f009c017819d1cb2167c2df822917aa03fc3848173144503ae17a881681cf03bc6ff8e0909aa330a06bc57f021d02ce00980b30a66047c4dd8acb01d500be06b80f1005e369a06bc02f043d032e00786e48183169420b81ef07122bec583407386c62282017c387005d01ae1f787a100770e148378388805f077c06b80cb005e004c01380b3024600ec05986fb01660d8c0138123040e009c2528f891f1a01cc0098106805f009c065802f001e01ac00f888701823e247c680e7025a0b1c6e0412d804e032c035802f001e007c44380c102a9039e4218eba805f009c0178241187a091c49e8e06805f009c065806b01ae048c01781c1094a3e247c68073861a263c0778eb8805f009c1b384bb025a0bcc0ce84a503e23e2432e83ff1f1a0edc5f58447087e098412380e71fe620540178c1b00e607ca096c363020f1024083406b819601ac13e812c82ab003c01380ef0dca1dec6b1412d801e1b94083c0270ef6354a035c0d7019601ac013812d020e37040aa82e700c63e3c1228d3e820f009c15480270382301c083412d804e03060f5824080d7009c06580d700ce0554060859f0b7a04b47a481f11f120ffc4ea83f907f610b403580f6825b009c06580d700ce04b4060c275018216f44e78247179e08120aac241187a37e42de8582825b16f42c18c5281af04b400780cb004e035c6f782410b4a12e41f540d7804e035c0968ba703f620dc35f90110b4a003c528412d8196) (ReplayFast.packedGroup 6 0x8406181a900a5035e2cc80d71472049402940d796ae175c18c81d881a3042c47680d70cc9033e2978298817b167c4678235008102de29a852e813f167c06a409d8092015204ac05f018d02462ff85fb1e0d023e00a8f10811717f47a54045808a290a040c0f31d2901d61fd886907f1019e4bb83fa80a33e4450289da806f02f41cf841f0eb626ec29d809d045a036443840318306023c31084b702e9008e2fc8ed4803f1a0c3438896802b014400a8037004600c4300877b003e1804033870d0df6308a033c60107ea32a200fc6010ef60d84013806700ea007c36b822080eb18046068c2280cf180441b901100ce21646574067831a3542018c3ed0046014401b803100ea1bec03340758046014401b8035048e01d452084ef011501d601a8d5280cf00d4123806707e20a6c5a0807480cf117c61540318046014401b8035048e336410a8067010207246cb402380a200dc01180310c0230341b089131aed00c601b802300a22b5465e807480470e1c00a83ed006e01440118091042a00c410c4091806a040c10d85a70281008e01b802300a200d466c821514e600c42518e6a806300d42d3887b0829005601b801500622f1c1b080270122007c36b8b650441024630080f10f7e009c3884031806e014400a80950122334c01880958c0235ea018c095006a18045cd845700610256008809306c21024013822081230244300870c812300d404f8d7b1825005601b8051006a07b400a8091016e3cec00f83610dae00d41e5809516ca3ae42d387191e9e105471940b7803e0d8404886d7006a02dc75388430e1e3ddc42c40b78796118a048c0350122344c10a887b1e75024601a809101a202dc6cb86310b5d024601a801106c2009c049840900b6024443d8e72812300d410a81ff1a4204fc52b8d2c802b00dc0288035019e091c04880151916279c6c34015806a091c00a8075038e3fcc0d1901110da00d4045cd970e723d3a00ac035002a0e2c05f87051f1a29040458108812300d404880d18392076a067c037006a396401b802300a203440b3809181221c340e380350e2e033a068c03700a2008c0b381c9006a076a04ac01f06c21b5c013819d01a2025418481470ff610e407281e2816f00d46944091806a327203ac03518a500de01b83ec80cf08544204037808a00dc1c7404d8c0209d201bc045006e0144026806702360322033c06700ea353c730824509de1ce203ac365122632f46274067816e024466a821500ce020441840678a3a15140338497173e01d417587ce812302dc0268cd514e6425c04880c99b5603bc70c40b798ba3982028c027049d011601d804500a101be5058a5e80bb18041004045806e00ec064804500de02dc02e41098af6358a02ec05d0e0e0a343008247017e365a02ec60100ba39cc1dc85bd0c6d02de01b80c9007601140378363122602dc37e8707013e071c60540b780de0d8c489805d013e16f44e7409f8c02314a037cbab016e22a4084811b10620fc414d82a500de122c108809f01de36c204fc05d18ce003404f4109816e01b41b18913023622a45d583631b9a03bc63340b782321c1c1b380b7021214740b040b7804e0d8c0f6891302460c2415681a5038e02da091c51d08860eec24641198232042601381ed06120ab412381a70e0a3e342bd84c6816f12d425f4045806e00ec064804505b602dc16d8bab0211046684b8f9100ce147416284970982126c2af4109998a03bc08d8cea8207180425840cf8c0234a205bc0b70c02330a05bc0f119b1024603187ff0a8a147424b8b4d09362d3c5388370808b0d9c05b8091008a3e4408182db019d040e033810281231bf4389828d10f20242067c4b503c902de02280cf00c6009c1b381ed0212046438389ed038a02dc0ee8308816f018c1b3851d07be125c4c483b709fe198c2a1805307ee02dc09c41199f22040c25a410985b60792081c51d058a262426086630aa9033e24681c713da3e4484b88bd104a12040e389ed1f2222f42609097104a126c24a80eb038e27b47c888bd098224dc09140c98be633bc2f9803b006e39ac5d58e6c812317e4658405190663ddc7b8873d1fc2067a022c045009f1804120404581e2048a01dc027022d00de01d80371a9a009c295824e806f00dc013803b049e011402780510122115c7324091948218047a34051804e093c27783f10f120a6c2de84170b3a01bc10885d70bda0f02027c5bd07e227740f680270596239c5b38309055a118410883e0808b020c0228027049e1cf46bd8fe112ae21b46574045804e093c300824710da229c60f4037806e395c2f98e54806f00ec01b838f1a9e1dec013824f07e20a6c0228959009b17e47334045848a2d04037821518321e4413b40378076011401b877b12c100de013824f0c0217e40278015009a290413480371cd5013e3008027049e01341f8829b00de08542f98d20809b18046a9404587da01144ac85f91aae0cec7374045804e093c2fc804d06760fc414d80450b5e3492026cd57008b197c3c881ea8077013401d80451caa013c72c83630192244c3008090809f395c02880cf04ae013c16f8bfc819f2ff416f8299055a2fdc669404f85320ab40278090819318046bd8cd2812330344cd404f90661f347c98f77038a069c027823f076e1812028c5f31e6900ee026803b008a)))) (q (q (ReplayFast.packedGroup 6 0xef46284049823a0a6c257849509820f8c3c8803501420b2c02480ab039501260508b9900fa0474257849712b20a944788a61059602945878adb0ffe012424a85530f2215d408680c709960c1c21080e3149a2fb41db80a6818f12bc24b84950aa6168401a814a815738f400a8316814f2c3c24b84950982029c06380c5047e04cc14c82ad0b9e227c71e40a7892e12542a9807d02c6098405580f901ea21943f880a71131028601a80a107a20322050c0a1014b12bc24b84950aa61e4401a892502d614942178b96814300d406c8049095e125c4ac811d054a23c414d84950aa60f8c3c88a610aea1ffc58780a109960544086830714ee10845268bed08f6044415682990266253403e82610149044601a8111002a38ea088cf1713a23b82050c4af092e256408e82a511e2298458787bd095e12542d08a5d0d22047414d84970a0a154c1f18959006a0b7c26f86e707020ffc050868d0f763f0c1f240a18bfa028408885cd1e35029605580f90149036671e80151e25012602480d8823b12bc24a85a10c560a5427b82d10c9219c206cc79112b230441f18c330aea0364575809d18860e6c61b40d987c61e446198035187630d438d8015023a30da024c3e3006a01240e6866b07c61e4438d84af092a13042d088bf1bb2005408e8de6809312bc24a84c107c625642ba803515d60154024866b01b232fc6fe85271bc103962fe844e81b312bc24b84950aa613041f185a10aea00d457584df0dce0e041ff82cb0cd622fc4088e00811b023459740d587721d72054c51902b641fa04dc5bd082e06b455e40979bb203bc74840098012244a006c00d0012002a023c43b086e3bc2004c00906ca03aa004c36501aa002455b402985620c0a004c0150012165c56f836106c600a4023843708763c4a023c01506c20d8c46e40298b2e2b7c00a800906ca0d841b180291b0235fc2448d8280530024072836106c6099c054400981ca001c1b0800906c6003406c8fd90186158c094809706a2001c072800901b2030c0ac8fd9085a165c56f836501aa0d7c1b0800d00da00a414b8d3702d2026c1ff8047027e050400a8e4c82833bac77983b91dfd011e2cb8adf06ca0d7c1b08363008e04fe55b80151ad1011e09f8015008e3c540c78f24827f3bac6ed8ef6812f001c072800901b2030c0ac800d027e0a5c491830302920c4404b413f800e039400480d901863f642b1836106c60034094c129059a0572072c59715be0d9406a813f05c204fc2cb8adf06ca035400680e504ba0c0c1758149100e025a072c007001a09ec072810a827f0cc420540d58b22165406a803e816b02d446640cf85460a9c58e8141053102de467800f003a075c05b82a30216033c08fc8cf056a16dc4278302816f167c09f409f90ae24540c8405d920200942d5889108a615bc5fa88568087017402a80431aae0004575807f82aa288202ec05502f2010e03e80550086005c30180c11aa201fc301805d013e24d461588211b2d027e02a80431626167c068404380aa167c0c1800f03ae027c09f8041023e08c40218799016e41520c1cd4d0c0601fc02e858b212e060c6158c071a7d060e4b583a280ff01546a785ab00e6180c03f8d4f051201542cf8b1b030624040c28189031a04f448382928313167c5408249032e066432186d8830b015403f8d4f0c0616ac2cf8b1b0512060c480819f150206240c285d9061e1a720cfc05510961fe434e85d90462061413182b5049106365b387e10bb1060e01285ab03061df42ad856f10ad01fe6a780550f0607141e183b7002e180c0608b13006a01742cf8b1b1aaa00d430180550aca06e46168d9b1966365412c858b106616cc07887db0bde1b343b88407086a01fa0c1ca630dbd05e60158d5682eb0c0c57284dc828f0ad411a411d93b60b2c260811d053621440bf82ad0df21abc7c988ef02d5047625e862c80fb01f46a48027049e04740e48d54823b01f46a4811d031a20c208ec17500fb01543b9807d0b520ae4396407d80aa01f400b85a5110a0a6c2e5849b02f2355c01a811d08d2363208ec05500fa005c2d288850b96126c14d803502f2355c361873d0306051c1db843d035e0ffc6c9811d03a1060e02a807d002e169444285cb09360a6c01a81791aae1b0c39e88331f26051c117811d0725051e3b086451ab101f60cf8d4900aa233c0bc8d5700fa060c14a8299119214bc6a6896b028e1b0c232865d094a30820c1cd4d1aaa067c6a4817905721b0c03e873d1f5e355c4e98d3482f301540c181791441067e01a8d4f1a9a009c1278bab1aa90636013824f0d5e219c25e418792b216844ed8a61095e297449288eb0d5e0bd44d1418382ce05d66a480151a95059e02a816194420ae40aac2b5036213620a3cb1d02830ce419781d5037904fe0eb8ab88207233c0818853076904f62cf8199033608dc0ea410390a6040c104413186560552097c2d505b20662095c809024e049655a83570dce2ddc0294123882e129c526411b84460cdc60a411980c214e422385e1155a0ff42918be10ab20d542b541098212183c11583d5026104265978217030d040e12a822506050346021800f03ae0074068804081af00fc00789ee817300fc02a80631012144428b82bf16ee1b9c0108b7911ce2ee41b183e901ae16345b68b3d020600f405c81be8207) (q (ReplayFast.packedGroup 6 0x5440558055006a033c070803d0cd6041402b81c505a6036406381a91191036604f84790a320f6c01a844d019a1ad45d7829681930a5c0278295056a0bdc18580cf00fe2074243403d82a200d401e80c880cb03643ce86da807b043c1ed804f01420014055803d06a20d2415784dd047a26dc14a80d90db500f608783db000a015405583651552017c06780df069625ec15288c9029a0bac188831506260a6c5cf80a9026e141441680ff007a02d401a866b01c2013c41b8fdd20020ffc2ec85f500f6125424d80650d761bbc34f8f1a80cb019468e403d812a21740768307007a28b422481be81ff00d4070858481bf001402a80ab00be028406780350606031c07f8297023a1f4c06181570506037c28c80e3015606fc2c6859308fa113208ec6b70d6a05b207fc00500aa02ac07f805f019e0a3c5cf80a90a2604740df858d0b26049404a82830516175c384804916a5049601a86ed089a01ec23583a7092904760028055015603fc067828f01520284027803520a61f141438095089a046e01a807b08d6125413685d881ff017c0678299174a21fc14380e3012a1ad40ab4005800a02861789054800b00140b081130b3e233c067823503aa065407f80d908f2027c28980a10856164c2ec89b70b0e06fa002c1130b3e233c0028001004215b40a98b0f023308d40ea8196819f2bac15c8889019e02aa087c035006204361388e6081ef16f40318809013215fc288851713de159c010859f00fe003c4a589e507d22fc407b410995f23232083c0030002033203dc57112a9012e0ea81068027075c009801d06ca2354020807b009604bc5c440e388ba0332063c25304b60c0a058c0351bed026628b81f2811b008450e4075999e0024624406b806a2b840ab40698d6e057a033c04f006a38f40e580151e122eac78f404f8052013a029c6fd0e0e2a82027c04f013a009c026c0ef016100c601a80c880530274013824f009e014c01485c106c600c40a5863b0a9621f44738505144a019c034821103f201ac21684ad009901a6033813307fe01a2033c5f90bfa019a035c037021a019a034cb03135212942b0406781de3b0a026ca53011900c60298109069201a41c181e70b3a00c40a181ee806f1d1443b402980a600dc03480290c42211403580988053014c0148723021100a60298037005201340148837200201a42e08109155a21f41588067052a18fc14d82d703022634108858d0e1100a603485c106c6202428b884503e615fc26580c710e61f4427e813f0ca2088c11580e3005101ae03486950882167420b85c106c62a140b78619070205ec2eb84f50a02088c4a880e30ca100de04e819d006e170401a811915ad014e04e819d067e00dc03485c102360574092859b10fa0bbc08e803100ce01d409381590ade04ac597806b02621c8c1e9809d004e0674087805302c504ae2cd82230ba205d2035c15d024a047408d804f00d604940ae811d02b5019e2bc841100cd047604e819d006e009c0248163013a067401b80690b8205ac095404d80d2170404e804d121227ac08e415b813a046c02780690b8220dc07780f115563ae2092c169013a067401b80690b8205ac09381710e4204940ad417182ba01a408d816902d611544d080ea82d715fc208878f06ae0b3c238846c82d30274034815d0ad2067401b802702c70064135415d806a056e075811b813a067419f803700d2170449f82f502361c0a0acc4550aed0556078804e82972ab4075410381e6387a027c04f1b6102c6458805a80e3002403e404f813a009c12781c9009e214414d84bd01d6040c04e8027049e072402788510536069480884bd006a032428d84c3009236a2027c09d004e093c08180b1055a0a6414a8757049a01c402782a10c1e180469f4071813a009c12780b10eae093408182ad05320bbc14a823f006a01f403085f900e2052c6fd407182060274013824f055a0724058817f20021d5c126807d00c217e414c82ef052a08fc28d8071029718f456d407180e237cc4df8c5f09820c046204103813a009c508824e80bb16ac02e409f8ae215fc212409d813a040c0a5405d80ba15fc01a809e813b02740a54151806a38ea0a5c8b1157905260048d00828312a431584f7092900a643e82ef00520a52099c133058504fe03485c1041a153c09988f9081d04ce3c780690b82082c1b4820c818f14442c6857f018d00c655680690b8200c420b81e700ce15e429b869900ea24ac107404588fe0112060c01701810236046878e81070fcc0414047808e2daa094c0ab13d10476300820481d305c44364033806603a2088c5fb04e503de2cf80f6821b0d3c53789cc81f310c42f440f58b820c12045c5c10116208c28640e38a6a20ba06cc26d0286125a063c46f10e502ee7af8f3f1942301c7054033804200ca055c02100a9029e0138c48814b31d401c8c788143176c2ea84750e9501461ff81928093012402882e901760292028c049023a0a841658b29030d012625784970a0a12542a985a10aea00d40248aeb0596137c373838107fe01447308e690bfa3f72028c4af092a15d40248aeb023a0a942d08a5d0596029424b8a610aa600d41f1879109be15fc226805512b223c45878adb04a603340998299055a1b9c1c085c9112619ac26080a100a21e940d58c59117e39ea050c3531cda) (ReplayFast.packedGroup 6 0x33f2002c60d0d0e10c40c0837507cd000600080cf002600540028e3d1c8617e401e40058002033c011400185c60014029803901b200c402782bd0002010c00e873d106e3f8435f803b007a344201dc879002500e600e80010026005471c40058002014c0098015008600e401d8365000a015400c8aa880bf01ac35540398002010c243403386820d2417b89228003019c0298043002600c4000849b0066001406480d90536017c032806d007238041ac8dc280db383462188211c090196021805300ce000424d8033000a032414d805f036a00e438e405f8ac236ca019c06700a6010c0098031009e0af403282af00660a5c16f803700b63e248519039042a335c0728cde806f25ec06f403380ce010c0298065055e00c4027800100260a6c13682ab06960c4436d803700b60af440280ef006500de033804300a6019415782ab0696000413683110db60be45a1828f053601540518031009e0af425584a709361a8400e801306ca0454554805f17ca02a409b837f173e04a418380b50bb2141411f84590bda01b4041880500661cf401b876104261854298840d0eaa1bc4363814501a61fac33c87f280db20147c4900313aa0f9403685e680cb02ac027829511920a6418489b701be0bc40578064800300d4033859d00a6010c0098031009e172c24a84970002005c008866d00f627042828ae10a261fb415e838107fe01c406f835105a60abc16e823d00ca26da038c4c1119225ec156829b00e1020e4028cdc80e320147c4900307ca070a036c69f1a4d00ce6608cc9086200ca033c0530b3a019c00b88850b962d0c24d8013002a3694151829b025a010c71e8e43002600547208013002a00c4410806d02760292036c013002a00c4423807d01de2e2c74a80391d21019e009801500a6333c00980151af63892029c043002600540298b130076041402a4053803a010c01e8e568087010c041801d19a6020c009801500a638e2021c0430106007472d4043802601b413885bd003a013c01a8043076e01c403188090132048c03380f71af60702038c03100860ef4036801d002601f403380550182036408440678026005404d8e38808700c44198f930086021403e404384e216f400e8063101202643738123114500760188279003900ee01e8e3c804709c400980151579007600980230b7a09c401d804300a634c4675801d05ce015403189cd0a0a2022029c2710166036a021c013002a390201dc02304e2004c00a809700621194011806d04e2004c0188d7b022e03dc06c804315f2328a011c013002a00c40118e3d1eae119464b803b00da35ec06c8eda8077004c018836515f20c9a011c013002a00c4426802319fa1194423807118e9008e42680310046119466d805500123152011c367003a021c1b6401d8b3e00c46978cc500ce301c60e40138046013c71b80bd003a01542cf801301b10076018804f016200ec00e859b00a603b201dc0bd0012013c01880b104e203b4068862f0076013c06e401d817a002401d804f01a218bc07482b500d2007407f80dd81c2037207fc031009e02c4076c2791c9d007600480d9003a013c1b285bd017216640db87fc81d3002406c801d009e00d414a88c905322e944db823d023a0bdc19585930db609b466580b90ff903662cf806681a3013c06880cf1e52033c0278deb016200c406780bd0076013c13c805302ce002407080ef01ba09c475040d1809e008c71b40bd8046013c71b80d1019e00ec018804f017a31ec06c8279190502f62fe80bc81a3013c0678e52817b00c423280b18076013c7234067817a03440eb801d04b62cda01dc04900a6020c018804f06fa392a011c0b100461cf47f08957007600c2011c0b1009e008c02980491c8e00c4013819d006a2eac1dc8443039614147e44053809e17e472840238162009c018804f00a6019c1ec8bab0045019e033804f00a6062c0588031004e118c1db82bd03921a02033c04f00a6062c0588027033a00c401a81cb05022eac07483d880a702c4013819d0062013c01a804900a6072c0338bab04e21522029c049016200c4013804f06ca0f6c15e8bab03920c9402982431f2228c41a340e18062013c2fe8d0d0d263c4206ec5fd1e4503662fe8c848163013c727403d86fa00c601a804f006200547244031806a00c4086803102a200f406c80550012036c04f82af056a08ec0168165016100b62cd85bd083e00b40a785d681b70154055810500ae033c0278487061211e420f89bb055e0ad4288823b01b617643758a391429036e5b388f9052d036601e8151019e01fc0598b13090d00c60a8803d019e0f6c018807f06da2c4c043c0a1090d00c61ed8151007a033c02a80ab010e00c4066c0a101b20bac08e80cd04a602b406340cd80ae00d406180cd01ba18440ab40d98142015c0678035052e248c05484e50476036c1298fd7089a1bb408d409f81560154027829511920a6415080c705ee2a340dd408782a200f402a810507b6033c243836502a202ac01e805500ae002c08283db019e00d423c809f0a32113406c8923055e04745b689b7018a164c04380ec81b303640a880cf015600f41b28055020a027c23c851907b600d422685050142038402b800b047603fc12980c712f60c542fa8f890bb2400c36840ff837e02542c6859301db022451c85d681b3))) (q (ReplayFast.packedGroup 6 0x6a400180e28037233c0a34007800e023200acbc700023962009c8cf027a0a8c2cf81188023093c008824f004e2ac2008c001004e38fa006c0150019003e0008d7718a500360278d6900023932005cab1000238fa003c5950b22001c00582b5136d002e467851f0546012a004c0010016002401f8ab10021002600680110016003c0048c4918020244721858b212e004c00d8db90101006e04e83a90065004e6008e43043a03c40798dd51b72384a004c0230016003c71e801118de002400f8db91069003e009800f189d004e0118013001e3142009c00f18b2258c008400d8026003c0098011001600346dc87d6801b008c0058e3d001a004c0048011003e00a400e801b1ddd00a66008e430222265a00fccf71dd2006e60080e71c850036000801300120044005809d007e003477a8ee119ee00a4763400d802600440068db9020500360008023001600fc71e809d0022006c7738ecd17822efc00e8eef080a003400f401b800200fc00880230016258c71e40138022008c6498c5912c63142008c0010016008c629800100120274008800f1e0638f47728cfb1dd610140098121042a29cc369909700f20dc407d8dd6802700047758c011c8617dc51e89a8801f000401f859f001e006a008c0010022138460b803f1c7d004600080111b72002404e80130b4a3e247c6801b1c7a3b9474788df00a21bca00dc31b0036075c3ca810b018e047c0dd40138002027401f81211c263b941d68cfa8017000401180150016004c78a8c810012290c0168f0b1b721a92016c0011a0e2fec78e40138016008c009802d0002314a016c00100c2317c72c40138002398c009802d0002291a016c027009a000461e800100122fec6614013800239aa005c023005a055400a801316fa00541b385ff01e2002a009c015189600540ce80f3002636e4723402d82aa0054607402b80020e3a014c5ff1af5008e011802b005a00c401a803718f200540148c84806f0f6c0e58037002a072400080390052320201cc5ff106e40047f9823f02fa08445978c4a806f31bc636800118e617fc2c58f91098a1d741cb83b7085a03f201ac0010062008c0158063006a00dc63780d518e500de0008063004600ac0188035002a00dc63e8c8106e61d7201bc00100c6008c015803107b600b40e580350b8200dc648808b060900de06a8c4e806b000464a8ca118f20054642860101e900c6000802300560f6c01681cb0b5a024c0148031006a00dc78180151e4d00de011802b07b600b40e58093006200a42d68035006e0ee401c8ddd003a3b9c24f836f212e29ca01cc015008a0e946f540379dea005478d4035800200d400a8a43142100d60008363006a3bcc6eb8005146a1a9a01ac0d51c7500c60148033000200d400a80311dd500d6000802900623c2a019c08f1ddd00c62ff8837200240444cb8015039202fc0be823f04222cbc723402d8196029a015c00100c600fc01089ef0ae6003c0158c3d19423244645800502c2327a015c001007e003c0bb83b118b217fc2c58f91123e266a011c0230052393a011c0150002390406b8c54803f1c4c37e89750d7604d40d082c105f60c740e7400da12e3f0c1b8848515cd002e00f802700161a946e58c0d1f1230dc284900315ce32ec02c800d001230c403b8d38803f391c000800b1ba600fc00c8a0706b632ec11c859f0082379c4c78c36803300040b0803e80273a24013805a801700046f2400587720bf484b871e800300c40098001000a033c03f81170032008c0058a0103c235ea005c001000a00c4067807f0016006400f805b002600ac005801919ad00ae1ac8cde8047000400280cf00fe006400f805b0092133200fc0050002028400f83510159007e00c800b000a000406f82a5006d00660058005019e000403f804f02ce166c02485bd04e227bc03188090066006404c80b9028212b415280c68017002c000804f000a059c00480cf00fe09c4019802d013e0ad411d400b8062008c00280cf000201fc027816700120d940108057001601240098035003e00cc02f8ccb013e126c15682b500d208ec08380c5047e094c063808909ca1a6c16f85d903ee17b438787130efe425c72b85e906de20941c687851935008e00280cf000201fc027816700120d9401080570016004c01883db003e00cc02f809f056a01a411d8107018a08fc12980c70112139434d82df03ee176438785ed0efe03e200fc005019e00040b3802101990016002807d002600540118e3d0062092c0b986bf0f0e007c4234005802600540118e3d000201240028e25006238e4500883d00e900760a48c78800b000451082a7052e0ca40278023000a2c8454382d30c2e30040098015006a07a41a5828705ee00742168095008d0076002800116420b4c60082a703d20a1c0118031052e0b7c510804f150e00ac0018a9f0092185c00980151c7a38e400e86bf0f0e01f406186b5058a13044088405199d007600980150062146c1c88c74800b004c00a80231c7a00042cd8031009e084400282390056288411b82310be2000c16f832903ea08d40ba82f70e261c8c4758fc3023a04e42828f6a800b08440098015004638f400080490062013c7128abd1c7210c4500810105220df42fe800505360a5c4bd82df05e207d435f801d02e60d44391807d047a002463c401d8476) (q (ReplayFast.packedGroup 3 0x4400180050002033c51084e0800b004412780150006233c00285ab11b6191a002c011049e00540018007016e033c000802b144200241dd88330e7a19747c98faf00de0e543d78483005e02ec00e8f51000a37fa00ec5bd00c60c12001c003054e000400188cf019e0ad415180c703aa2a042708001001200ac00dc3bb09421972001c0010036001c4678021016e0074199801f032a066c0e981a90006008c067860709c2003c01480010942263a014c001057639ca011c15f142a15c45b7401f803a0ccc467858d11b60c0c000811301d50076000801b000e233c05b801d0b1a236c14b846701d5007601081950336) (ReplayFast.packedGroup 2 0x1a002c0018001007d000e0bb8003049e009c0028ab10002009c71f8005800200fc0028017000200fc075840b00250016000803f002e0ad40094003849e004400a8003000200ac05b8019000a006c00740058002006406784e08007093c0088003004a02dc067805d0b5601ca001c015049e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37835 : (runProg 6 (evenMask 217) (s37835,get4 s37835 0) p37835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h9 h11 h50 h51 h55 h61 h74 h75 h89 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u61 (R u55 (R u49 Z2692 49) 55) 61)
  have u54 := (R u118 Z2734 118)
  have u125 := (R u61 Z3105 61)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s37835 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4789,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1078,Z5741,Z1078,Z1078⟩,⟨Z1925,Z6624,Z1925,Z1925⟩,⟨(R u61 (R u49 Z2910 49) 61),(R (R Z7266 u74 74) u116 116),(R u61 (R u49 Z2910 49) 61),(R u61 (R u49 Z2910 49) 61)⟩⟩,⟨⟨Z282,Z5113,Z282,Z282⟩,⟨(R u96 Z1238 96),Z5851,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2086,Z6822,Z2086,Z2086⟩,⟨(R u61 Z3117 61),Z7401,(R u61 Z3117 61),(R u61 Z3117 61)⟩⟩,⟨⟨Z475,Z5337,Z475,Z475⟩,⟨(R u32 Z1523 32),Z6076,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z6969,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3498,Z7615,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5540,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1759,Z6296,Z1759,Z1759⟩,⟨(R u112 Z2482 112),Z7110,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4867,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1124,Z5765,Z1124,Z1124⟩,⟨(R u118 Z1962 118),(R Z6731 u74 74),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2991,(R (R Z7304 u11 11) u75 75),Z2991,Z2991⟩⟩,⟨⟨Z299,Z5185,Z299,Z299⟩,⟨(R u89 Z1337 89),Z5871,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2146,Z6867,Z2146,Z2146⟩,⟨(R (R Z3258 u119 119) u125 125),Z7432,(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨(R u9 Z630 9),Z5376,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1577 32),Z6132,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2343,Z7009,Z2343,Z2343⟩,⟨Z3616,Z7664,Z3616,Z3616⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5565,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1800,Z6364,Z1800,Z1800⟩,⟨(R u113 Z2556 113),(R (R (R Z7173 u11 11) u74 74) u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3854⟩⟩,⟨⟨⟨Z182,Z4929,Z182,Z182⟩,⟨Z1149,Z5786,Z1149,Z1149⟩,⟨Z2007,(R Z6761 u74 74),Z2007,Z2007⟩,⟨(R Z3023 u51 51),(R (R (R Z7326 u11 11) u75 75) u116 116),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z346,Z5234,Z346,Z346⟩,⟨(R u32 Z1424 32),Z5982,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2189,(R Z6909 u74 74),Z2189,Z2189⟩,⟨Z3331,(R Z7477 u116 116),Z3331,Z3331⟩⟩,⟨⟨Z676,Z5408,Z676,Z676⟩,⟨(R u96 Z1644 96),(R Z6184 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2386 112),(R (R Z7047 u74 74) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3656,Z7766,Z3656,Z3656⟩⟩,⟨⟨(R Z986 u81 81),Z5624,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1834,Z6443,Z1834,Z1834⟩,⟨(R u113 Z2726 113),(R Z7195 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5063,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1197 u119 119),Z5828,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u48 Z2044 48),Z6783,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3067,(R (R Z7362 u11 11) u75 75),Z3067,Z3067⟩⟩,⟨⟨Z386,Z5298,Z386,Z386⟩,⟨(R u61 Z1476 61),(R (R Z6038 u11 11) u75 75),(R u61 Z1476 61),(R u61 Z1476 61)⟩,⟨(R Z2241 u75 75),Z6932,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3397,Z7569,Z3397,Z3397⟩⟩,⟨⟨Z774,Z5487,Z774,Z774⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6246 u11 11) u75 75),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2435 112),Z7073,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3760⟩,⟨⟨Z1036,Z5704,Z1036,Z1036⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6546 u116 116),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u55 Z2796 55),(R Z7229 u74 74),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z4743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4805,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1090 u81 81),Z5745,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1945 u54 54),(R Z6664 u116 116),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2950,(R Z7275 u74 74),Z2950,Z2950⟩⟩,⟨⟨Z286,Z5143,Z286,Z286⟩,⟨(R u96 Z1245 96),Z5856,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u9 Z2096 9),Z6840,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u61 (R Z3126 u53 53) 61),Z7411,(R u61 (R Z3126 u53 53) 61),(R u61 (R Z3126 u53 53) 61)⟩⟩,⟨⟨Z591,Z5353,Z591,Z591⟩,⟨(R u96 Z1546 96),Z6096,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u61 Z2312 61),(R Z6976 u116 116),(R u61 Z2312 61),(R u61 Z2312 61)⟩,⟨Z3506,Z7644,Z3506,Z3506⟩⟩,⟨⟨Z923,Z5548,Z923,Z923⟩,⟨Z1763,Z6316,Z1763,Z1763⟩,⟨(R u112 Z2487 112),Z7137,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3825⟩⟩,⟨⟨⟨Z141,Z4877,Z141,Z141⟩,⟨(R u118 Z1128 118),Z5771,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1970 118),Z6740,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R Z2995 u121 121),(R (R Z7310 u11 11) u75 75),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z310,Z5191,Z310,Z310⟩,⟨Z1351,Z5942,Z1351,Z1351⟩,⟨Z2165,(R (R Z6885 u11 11) u75 75),Z2165,Z2165⟩,⟨Z3264,(R Z7447 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z647,Z5380,Z647,Z647⟩,⟨(R u96 Z1599 96),Z6140,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2347 u125 125),(R Z7016 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3620,(R Z7676 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z967,Z5574,Z967,Z967⟩,⟨Z1810,(R Z6380 u116 116),Z1810,Z1810⟩,⟨(R u113 Z2616 113),(R (R (R Z7178 u11 11) u74 74) u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3859⟩⟩,⟨⟨⟨Z187,Z4971,Z187,Z187⟩,⟨(R u55 Z1163 55),Z5794,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨Z2018,(R (R Z6766 u11 11) u75 75),Z2018,Z2018⟩,⟨Z3035,(R (R Z7334 u11 11) u75 75),Z3035,Z3035⟩⟩,⟨⟨Z350,Z5267,Z350,Z350⟩,⟨(R u32 Z1432 32),Z5994,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2217,(R Z6915 u74 74),Z2217,Z2217⟩,⟨Z3341,Z7493,Z3341,Z3341⟩⟩,⟨⟨Z705,Z5412,Z705,Z705⟩,⟨(R u96 Z1648 96),(R Z6200 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2390 112),(R (R Z7055 u11 11) u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3663,Z7779,Z3663,Z3663⟩⟩,⟨⟨Z993,Z5646,Z993,Z993⟩,⟨Z1846,Z6460,Z1846,Z1846⟩,⟨(R u118 Z2774 118),(R Z7202 u74 74),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z4512⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5072,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1206 32),Z5832,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),Z6790,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3088,(R (R Z7368 u11 11) u75 75),Z3088,Z3088⟩⟩,⟨⟨Z403,Z5306,Z403,Z403⟩,⟨(R u89 Z1497 89),Z6049,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2254 48),Z6939,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3436,Z7588,Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5513,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1723,(R (R Z6258 u11 11) u75 75),Z1723,Z1723⟩,⟨(R u48 Z2465 48),Z7080,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3765⟩,⟨⟨(R Z1040 u116 116),Z5714,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1899,Z6570,Z1899,Z1899⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z7235 u74 74),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,Z4754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4816,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z5749,Z1095,Z1095⟩,⟨(R u118 Z1953 118),(R Z6714 u74 74),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2965,(R (R Z7293 u11 11) u75 75),Z2965,Z2965⟩⟩,⟨⟨Z291,Z5156,Z291,Z291⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5862,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2110,Z6849,Z2110,Z2110⟩,⟨Z3158,(R Z7417 u116 116),Z3158,Z3158⟩⟩,⟨⟨(R Z616 u75 75),Z5363,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1556 96),Z6112,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2326,Z6993,Z2326,Z2326⟩,⟨Z3521,Z7650,Z3521,Z3521⟩⟩,⟨⟨Z928,Z5557,Z928,Z928⟩,⟨(R (R Z1787 u3 3) u33 33),Z6324,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2509 113),Z7143,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3829⟩⟩,⟨⟨⟨Z161,Z4888,Z161,Z161⟩,⟨(R u118 Z1134 118),Z5777,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u55 Z1989 55),(R Z6749 u74 74),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z3002,(R (R (R Z7314 u11 11) u75 75) u116 116),Z3002,Z3002⟩⟩,⟨⟨Z330,Z5213,Z330,Z330⟩,⟨(R u89 Z1390 89),Z5958,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2176,Z6898,Z2176,Z2176⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7454,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z658,Z5394,Z658,Z658⟩,⟨(R u96 Z1603 96),Z6158,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R Z7025 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3637,Z7738,Z3637,Z3637⟩⟩,⟨⟨Z971,Z5580,Z971,Z971⟩,⟨Z1814,Z6404,Z1814,Z1814⟩,⟨Z2646,(R (R (R (R Z7182 u11 11) u74 74) u75 75) u116 116),Z2646,Z2646⟩,Z3863⟩⟩,⟨⟨⟨Z191,Z5022,Z191,Z191⟩,⟨Z1177,Z5813,Z1177,Z1177⟩,⟨(R Z2026 u119 119),(R (R Z6771 u11 11) u75 75),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z3048 u121 121),(R (R Z7340 u11 11) u75 75),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z354,Z5280,Z354,Z354⟩,⟨(R u96 Z1446 96),(R Z6006 u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2227,(R (R Z6920 u11 11) u75 75),Z2227,Z2227⟩,⟨Z3372,Z7504,Z3372,Z3372⟩⟩,⟨⟨Z721,Z5416,Z721,Z721⟩,⟨(R u96 Z1652 96),(R Z6224 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),(R (R Z7060 u11 11) u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3672,Z7800,Z3672,Z3672⟩⟩,⟨⟨Z1015,Z5669,Z1015,Z1015⟩,⟨Z1857,(R Z6470 u116 116),Z1857,Z1857⟩,⟨(R u118 Z2780 118),(R (R Z7209 u74 74) u116 116),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z4676⟩⟩,⟨⟨⟨Z262,Z5091,Z262,Z262⟩,⟨(R u32 Z1216 32),Z5836,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2065 112),Z6810,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3103 u116 116),(R (R Z7375 u11 11) u75 75),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5329,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u89 Z1504 89),Z6054,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2261 48),Z6946,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3458,Z7597,Z3458,Z3458⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5526,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6266 u11 11) u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z7088,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3773⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5724,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1906,(R Z6580 u116 116),Z1906,Z1906⟩,⟨(R u55 Z2847 55),(R (R Z7251 u74 74) u116 116),(R u55 Z2847 55),(R u55 Z2847 55)⟩,Z4761⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4825,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1117 u54 54),Z5757,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1957,Z6722,Z1957,Z1957⟩,⟨Z2985,(R (R Z7298 u11 11) u75 75),Z2985,Z2985⟩⟩,⟨⟨Z295,Z5165,Z295,Z295⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5866,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6860,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u118 Z3201 118),Z7425,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z621,Z5371,Z621,Z621⟩,⟨(R u96 Z1560 96),Z6120,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2334,Z7002,Z2334,Z2334⟩,⟨Z3531,Z7657,Z3531,Z3531⟩⟩,⟨⟨(R Z933 u81 81),Z5561,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1796,Z6352,Z1796,Z1796⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7155,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3842⟩⟩,⟨⟨⟨Z174,Z4903,Z174,Z174⟩,⟨(R u118 Z1140 118),Z5781,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u55 Z1994 55),(R Z6754 u74 74),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z3011,(R (R Z7322 u11 11) u75 75),Z3011,Z3011⟩⟩,⟨⟨Z336,Z5227,Z336,Z336⟩,⟨(R u89 Z1401 89),Z5972,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2185 u74 74),(R Z6904 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3320,(R Z7468 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z666 u73 73),Z5403,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1607 96),(R (R (R Z6170 u11 11) u74 74) u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2376 112),(R Z7041 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3644,Z7746,Z3644,Z3644⟩⟩,⟨⟨Z982,Z5585,Z982,Z982⟩,⟨Z1821,Z6424,Z1821,Z1821⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7189 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3870⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5053,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1188,Z5824,Z1188,Z1188⟩,⟨Z2030,(R (R Z6777 u11 11) u75 75),Z2030,Z2030⟩,⟨Z3054,(R (R Z7355 u11 11) u75 75),Z3054,Z3054⟩⟩,⟨⟨Z380,Z5288,Z380,Z380⟩,⟨(R u96 Z1456 96),Z6024,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2237 u75 75),(R (R Z6925 u11 11) u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3390,Z7537,Z3390,Z3390⟩⟩,⟨⟨Z764,Z5430,Z764,Z764⟩,⟨(R u96 Z1656 96),(R (R Z6238 u11 11) u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),(R (R Z7066 u11 11) u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3704,Z7815,Z3704,Z3704⟩⟩,⟨⟨Z1021,Z5686,Z1021,Z1021⟩,⟨(R Z1870 u116 116),Z6534,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u118 Z2784 118),(R (R Z7221 u74 74) u116 116),(R u118 Z2784 118),(R u118 Z2784 118)⟩,Z4734⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5101,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1229 96),Z5847,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2073 112),Z6816,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u61 Z3109 61),(R (R (R Z7385 u11 11) u75 75) u116 116),(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨(R u9 Z463 9),Z5333,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨Z1519,Z6066,Z1519,Z1519⟩,⟨(R u112 Z2275 112),Z6963,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3489,(R Z7606 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5534,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1752,(R (R Z6282 u11 11) u75 75),Z1752,Z1752⟩,⟨(R u112 Z2478 112),Z7098,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3799⟩,⟨⟨Z1070,Z5730,Z1070,Z1070⟩,⟨Z1920,(R Z6606 u116 116),Z1920,Z1920⟩,⟨(R u61 (R u49 Z2898 49) 61),(R Z7258 u74 74),(R u61 (R u49 Z2898 49) 61),(R u61 (R u49 Z2898 49) 61)⟩,Z4774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,Z5742,Z1082,Z1082⟩,⟨Z1929,(R Z6632 u116 116),Z1929,Z1929⟩,⟨Z2946,(R Z7269 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z283,Z5114,Z283,Z283⟩,⟨(R u96 Z1241 96),Z5852,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u9 Z2087 9),(R Z6823 u116 116),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u61 Z3118 61),Z7402,(R u61 Z3118 61),(R u61 Z3118 61)⟩⟩,⟨⟨Z478,Z5338,Z478,Z478⟩,⟨(R u32 Z1532 32),(R Z6078 u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),Z6972,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3500,Z7616,Z3500,Z3500⟩⟩,⟨⟨Z920,Z5541,Z920,Z920⟩,⟨Z1760,Z6300,Z1760,Z1760⟩,⟨(R u112 Z2483 112),Z7111,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4869,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u118 Z1125 118),Z5766,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1963,(R (R Z6732 u11 11) u75 75),Z1963,Z1963⟩,⟨Z2992,(R (R Z7305 u11 11) u75 75),Z2992,Z2992⟩⟩,⟨⟨Z300,Z5186,Z300,Z300⟩,⟨(R u89 Z1338 89),Z5872,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2151,(R Z6872 u116 116),Z2151,Z2151⟩,⟨(R (R Z3259 u119 119) u125 125),Z7444,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨(R u9 Z631 9),Z5377,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1578 32),Z6134,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2344 u125 125),(R Z7010 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3617,Z7665,Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5569,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1801,Z6368,Z1801,Z1801⟩,⟨(R u113 Z2557 113),(R (R (R Z7174 u11 11) u74 74) u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3855⟩⟩,⟨⟨⟨Z183,Z4932,Z183,Z183⟩,⟨(R u55 Z1152 55),Z5787,(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨Z2010,(R Z6762 u74 74),Z2010,Z2010⟩,⟨(R Z3025 u51 51),(R (R Z7329 u11 11) u75 75),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z347,Z5242,Z347,Z347⟩,⟨(R u32 Z1425 32),Z5984,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2200,(R Z6910 u74 74),Z2200,Z2200⟩,⟨Z3333,Z7486,Z3333,Z3333⟩⟩,⟨⟨Z678,Z5409,Z678,Z678⟩,⟨(R u96 Z1645 96),(R Z6186 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2387 112),(R Z7051 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3658,Z7769,Z3658,Z3658⟩⟩,⟨⟨(R Z988 u81 81),Z5631,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1843,Z6444,Z1843,Z1843⟩,⟨(R u118 Z2768 118),(R (R Z7196 u74 74) u116 116),(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5065,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1198 u119 119),Z5829,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u48 Z2045 48),Z6784,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3074,(R (R Z7363 u11 11) u75 75),Z3074,Z3074⟩⟩,⟨⟨Z389,Z5303,Z389,Z389⟩,⟨(R u61 Z1481 61),Z6044,(R u61 Z1481 61),(R u61 Z1481 61)⟩,⟨(R u48 Z2243 48),Z6933,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3399,Z7570,Z3399,Z3399⟩⟩,⟨⟨(R Z775 u75 75),Z5502,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6248 u11 11) u75 75),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2436 112),Z7075,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3761⟩,⟨⟨(R Z1037 u116 116),Z5706,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6548 u116 116),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u55 Z2797 55),(R Z7230 u74 74),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z4744⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4806,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R Z1091 u81 81),Z5746,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1948 u54 54),(R Z6666 u116 116),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2958,(R Z7276 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z287,Z5146,Z287,Z287⟩,⟨(R u96 Z1247 96),Z5857,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u9 Z2099 9),Z6841,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R u61 (R Z3127 u53 53) 61),Z7413,(R u61 (R Z3127 u53 53) 61),(R u61 (R Z3127 u53 53) 61)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5359,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1547 96),(R Z6104 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2313,Z6979,Z2313,Z2313⟩,⟨Z3510,Z7645,Z3510,Z3510⟩⟩,⟨⟨Z924,Z5550,Z924,Z924⟩,⟨Z1765,Z6320,Z1765,Z1765⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z7138,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3826⟩⟩,⟨⟨⟨Z158,Z4879,Z158,Z158⟩,⟨(R u118 Z1130 118),Z5774,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1972,Z6741,Z1972,Z1972⟩,⟨(R Z2996 u121 121),(R (R Z7311 u11 11) u75 75),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z320,Z5192,Z320,Z320⟩,⟨(R Z1359 u74 74),Z5946,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2167,Z6888,Z2167,Z2167⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7450,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z648,Z5381,Z648,Z648⟩,⟨(R u96 Z1600 96),Z6144,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),Z7019,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3632,Z7685,Z3632,Z3632⟩⟩,⟨⟨Z968,Z5576,Z968,Z968⟩,⟨Z1811,Z6392,Z1811,Z1811⟩,⟨(R u113 Z2617 113),(R (R (R Z7179 u11 11) u74 74) u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3860⟩⟩,⟨⟨⟨Z188,Z4978,Z188,Z188⟩,⟨(R u55 Z1164 55),Z5795,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z2021,(R (R Z6767 u11 11) u75 75),Z2021,Z2021⟩,⟨Z3045,(R (R Z7335 u11 11) u75 75),Z3045,Z3045⟩⟩,⟨⟨Z351,Z5269,Z351,Z351⟩,⟨(R u96 Z1440 96),Z5996,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2218,(R (R Z6917 u11 11) u75 75),Z2218,Z2218⟩,⟨Z3351,Z7494,Z3351,Z3351⟩⟩,⟨⟨Z706,Z5413,Z706,Z706⟩,⟨(R u96 Z1649 96),(R Z6204 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),(R (R Z7056 u11 11) u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3665,Z7780,Z3665,Z3665⟩⟩,⟨⟨Z999,Z5649,Z999,Z999⟩,⟨Z1848,Z6462,Z1848,Z1848⟩,⟨(R u118 Z2775 118),(R Z7203 u74 74),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z4572⟩⟩,⟨⟨⟨Z244,Z5075,Z244,Z244⟩,⟨(R u32 Z1209 32),Z5833,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),Z6791,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3094,(R (R Z7370 u11 11) u75 75),Z3094,Z3094⟩⟩,⟨⟨Z404,Z5308,Z404,Z404⟩,⟨(R u89 Z1498 89),Z6050,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2255 48),(R Z6940 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3437,Z7590,Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5514,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6260 u11 11) u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z7082,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3767⟩,⟨⟨(R Z1041 u116 116),Z5715,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1900,Z6572,Z1900,Z1900⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R Z7236 u74 74),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1096,Z5750,Z1096,Z1096⟩,⟨Z1954,(R (R Z6715 u11 11) u75 75),Z1954,Z1954⟩,⟨(R Z2970 u50 50),(R (R Z7294 u11 11) u75 75),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z292,Z5158,Z292,Z292⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5863,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R Z2130 u121 121),(R Z6850 u116 116),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u61 Z3164 61),Z7420,(R u61 Z3164 61),(R u61 Z3164 61)⟩⟩,⟨⟨(R Z617 u74 74),Z5368,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1557 96),Z6114,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2328,Z6994,Z2328,Z2328⟩,⟨Z3524,Z7652,Z3524,Z3524⟩⟩,⟨⟨(R Z930 u81 81),Z5558,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6328 u116 116),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2511 113),(R Z7146 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4897,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u118 Z1137 118),Z5778,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1990,(R Z6750 u74 74),Z1990,Z1990⟩,⟨Z3005,(R (R Z7317 u11 11) u75 75),Z3005,Z3005⟩⟩,⟨⟨Z333,Z5214,Z333,Z333⟩,⟨Z1395,Z5960,Z1395,Z1395⟩,⟨Z2179,Z6899,Z2179,Z2179⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7455 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z660,Z5395,Z660,Z660⟩,⟨(R u96 Z1604 96),Z6160,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),Z7034,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3639,Z7739,Z3639,Z3639⟩⟩,⟨⟨Z972,Z5581,Z972,Z972⟩,⟨Z1815,Z6412,Z1815,Z1815⟩,⟨Z2647,(R (R (R Z7185 u11 11) u74 74) u75 75),Z2647,Z2647⟩,Z3866⟩⟩,⟨⟨⟨Z192,Z5028,Z192,Z192⟩,⟨Z1180,Z5815,Z1180,Z1180⟩,⟨(R Z2027 u119 119),(R (R Z6772 u11 11) u75 75),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z3049 u121 121),(R (R Z7341 u11 11) u75 75),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z377,Z5285,Z377,Z377⟩,⟨(R u96 Z1450 96),(R Z6008 u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,(R (R Z6922 u11 11) u75 75),Z2229,Z2229⟩,⟨Z3378,(R Z7506 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z723 u74 74),Z5417,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1653 96),(R Z6228 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),(R (R Z7061 u11 11) u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3677,Z7801,Z3677,Z3677⟩⟩,⟨⟨Z1016,Z5671,Z1016,Z1016⟩,⟨(R Z1865 u116 116),(R Z6472 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u118 Z2781 118),(R Z7215 u74 74),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z4708⟩⟩,⟨⟨⟨Z263,Z5095,Z263,Z263⟩,⟨(R u32 Z1218 32),Z5837,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2067 112),Z6811,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3104 u116 116),(R (R (R Z7377 u11 11) u75 75) u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5330,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1506,Z6056,Z1506,Z1506⟩,⟨(R u112 Z2269 112),Z6959,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3460,Z7598,Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5529,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1749,(R (R Z6268 u11 11) u75 75),Z1749,Z1749⟩,⟨(R u112 Z2475 112),(R Z7089 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3774⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5726,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1907,Z6592,Z1907,Z1907⟩,⟨(R Z2866 u54 54),(R Z7254 u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z4767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1119 u54 54),Z5760,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u118 Z1958 118),Z6724,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2987,(R (R Z7299 u11 11) u75 75),Z2987,Z2987⟩⟩,⟨⟨Z296,Z5171,Z296,Z296⟩,⟨Z1307,Z5867,Z1307,Z1307⟩,⟨Z2136,Z6861,Z2136,Z2136⟩,⟨(R u118 Z3202 118),Z7427,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z622,Z5372,Z622,Z622⟩,⟨(R u96 Z1561 96),Z6122,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2336,(R Z7003 u116 116),Z2336,Z2336⟩,⟨Z3533,Z7658,Z3533,Z3533⟩⟩,⟨⟨(R Z934 u81 81),Z5562,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1797,Z6354,Z1797,Z1797⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7156,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3843⟩⟩,⟨⟨⟨Z177,Z4916,Z177,Z177⟩,⟨(R u118 Z1141 118),Z5782,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u55 Z1996 55),(R Z6755 u74 74),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z3018,(R (R Z7323 u11 11) u75 75),Z3018,Z3018⟩⟩,⟨⟨Z340,Z5228,Z340,Z340⟩,⟨(R Z1411 u75 75),Z5976,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2186 u74 74),(R Z6905 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3322,Z7471,Z3322,Z3322⟩⟩,⟨⟨(R Z667 u73 73),Z5404,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1636 32),(R (R (R Z6172 u11 11) u74 74) u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2377 112),(R Z7043 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3645,(R Z7748 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R Z983 u81 81),Z5586,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1822,(R Z6428 u116 116),Z1822,Z1822⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7190 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3871⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5056,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1191,Z5825,Z1191,Z1191⟩,⟨(R u48 Z2032 48),Z6779,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3055,(R (R (R Z7356 u11 11) u75 75) u116 116),Z3055,Z3055⟩⟩,⟨⟨Z382,Z5289,Z382,Z382⟩,⟨(R u96 Z1457 96),Z6030,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2238 u75 75),(R (R (R Z6926 u11 11) u75 75) u116 116),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3393,(R Z7540 u116 116),Z3393,Z3393⟩⟩,⟨⟨Z765,Z5453,Z765,Z765⟩,⟨(R u96 Z1657 96),(R (R Z6240 u11 11) u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),Z7068,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3719,(R Z7820 u116 116),Z3719,Z3719⟩⟩,⟨⟨Z1023,Z5692,Z1023,Z1023⟩,⟨Z1871,Z6536,Z1871,Z1871⟩,⟨(R u118 Z2785 118),(R Z7224 u74 74),(R u118 Z2785 118),(R u118 Z2785 118)⟩,Z4736⟩⟩,⟨⟨⟨Z276,Z5105,Z276,Z276⟩,⟨(R u96 Z1232 96),Z5848,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2074 112),Z6819,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u61 Z3111 61),(R (R (R Z7386 u11 11) u75 75) u116 116),(R u61 Z3111 61),(R u61 Z3111 61)⟩⟩,⟨⟨(R u9 Z466 9),Z5334,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1520 32),Z6068,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),Z6964,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3491,Z7609,Z3491,Z3491⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5537,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1753,(R (R Z6284 u11 11) u75 75),Z1753,Z1753⟩,⟨(R u112 Z2479 112),Z7099,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3800⟩,⟨⟨Z1071,Z5731,Z1071,Z1071⟩,⟨Z1922,(R Z6608 u116 116),Z1922,Z1922⟩,⟨(R u49 Z2901 49),(R Z7262 u74 74),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z4778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4798,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1083,Z5743,Z1083,Z1083⟩,⟨Z1931,Z6644,Z1931,Z1931⟩,⟨Z2947,(R Z7270 u74 74),Z2947,Z2947⟩⟩,⟨⟨Z284,Z5120,Z284,Z284⟩,⟨(R u96 Z1242 96),Z5854,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u9 Z2090 9),Z6827,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u61 Z3121 61),Z7404,(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨(R Z588 u11 11),Z5339,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1534 32),(R Z6080 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z6973,Z2295,Z2295⟩,⟨Z3501,(R Z7621 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z921,Z5543,Z921,Z921⟩,⟨Z1761,Z6304,Z1761,Z1761⟩,⟨(R u112 Z2484 112),Z7116,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1126,Z5767,Z1126,Z1126⟩,⟨(R u118 Z1966 118),Z6734,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z2993 u121 121),(R (R Z7307 u11 11) u75 75),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z308,Z5188,Z308,Z308⟩,⟨(R u89 Z1340 89),Z5879,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2156,Z6881,Z2156,Z2156⟩,⟨(R Z3260 u125 125),Z7445,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z634,Z5378,Z634,Z634⟩,⟨(R u32 Z1580 32),Z6136,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2345 u125 125),Z7013,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3618,(R Z7667 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5570,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1808,Z6372,Z1808,Z1808⟩,⟨(R u113 Z2558 113),(R (R (R Z7175 u11 11) u74 74) u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3856⟩⟩,⟨⟨⟨Z185,Z4939,Z185,Z185⟩,⟨Z1160,Z5788,Z1160,Z1160⟩,⟨Z2014,(R (R Z6764 u11 11) u75 75),Z2014,Z2014⟩,⟨Z3031,(R (R Z7330 u11 11) u75 75),Z3031,Z3031⟩⟩,⟨⟨Z348,Z5253,Z348,Z348⟩,⟨(R u32 Z1426 32),Z5990,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2203,(R (R Z6911 u74 74) u116 116),Z2203,Z2203⟩,⟨Z3335,Z7491,Z3335,Z3335⟩⟩,⟨⟨Z695,Z5410,Z695,Z695⟩,⟨(R u96 Z1646 96),(R Z6188 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2388 112),(R (R Z7053 u11 11) u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3660,(R Z7770 u116 116),Z3660,Z3660⟩⟩,⟨⟨Z989,Z5635,Z989,Z989⟩,⟨Z1844,Z6456,Z1844,Z1844⟩,⟨(R u118 Z2769 118),(R Z7199 u74 74),(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5066,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1199 u119 119),Z5830,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2047 48),Z6786,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3075,(R (R (R Z7364 u11 11) u75 75) u116 116),Z3075,Z3075⟩⟩,⟨⟨Z391,Z5304,Z391,Z391⟩,⟨(R u61 Z1482 61),Z6046,(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨(R u48 Z2248 48),Z6936,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3433,Z7571,Z3433,Z3433⟩⟩,⟨⟨Z777,Z5505,Z777,Z777⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6254 u11 11) u75 75),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2461 48),(R Z7076 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3763⟩,⟨⟨(R Z1038 u116 116),Z5707,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6560,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u55 Z2807 55),(R Z7231 u74 74),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z4750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4808,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1093 u81 81),Z5747,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1950 u54 54),(R Z6668 u116 116),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2959,(R (R Z7281 u74 74) u116 116),Z2959,Z2959⟩⟩,⟨⟨Z289,Z5147,Z289,Z289⟩,⟨Z1250,Z5860,Z1250,Z1250⟩,⟨(R u9 Z2102 9),Z6846,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R u61 (R Z3130 u53 53) 61),Z7414,(R u61 (R Z3130 u53 53) 61),(R u61 (R Z3130 u53 53) 61)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5360,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1548 96),(R (R Z6106 u11 11) u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u61 Z2314 61),Z6980,(R u61 Z2314 61),(R u61 Z2314 61)⟩,⟨Z3517,(R Z7646 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z926,Z5555,Z926,Z926⟩,⟨Z1770,Z6321,Z1770,Z1770⟩,⟨(R u113 Z2506 113),(R Z7139 u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3827⟩⟩,⟨⟨⟨Z159,Z4880,Z159,Z159⟩,⟨(R u118 Z1131 118),Z5775,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1977,Z6746,Z1977,Z1977⟩,⟨(R Z2997 u121 121),(R (R Z7312 u11 11) u75 75),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5198,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1360,Z5954,Z1360,Z1360⟩,⟨Z2168,Z6894,Z2168,Z2168⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7451,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z652,Z5389,Z652,Z652⟩,⟨(R u96 Z1601 96),(R Z6146 u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),Z7020,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3633,Z7733,Z3633,Z3633⟩⟩,⟨⟨Z969,Z5577,Z969,Z969⟩,⟨Z1812,Z6396,Z1812,Z1812⟩,⟨(R (R Z2626 u116 116) u119 119),(R (R (R Z7180 u11 11) u74 74) u75 75),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,Z3861⟩⟩,⟨⟨⟨Z189,Z4984,Z189,Z189⟩,⟨(R u55 Z1167 55),Z5801,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2024 u119 119),(R (R Z6769 u11 11) u75 75),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z3046 u121 121),(R (R Z7336 u11 11) u75 75),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z352,Z5272,Z352,Z352⟩,⟨(R u96 Z1444 96),Z5998,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2223,(R (R Z6918 u11 11) u75 75),Z2223,Z2223⟩,⟨Z3357,Z7499,Z3357,Z3357⟩⟩,⟨⟨Z707,Z5414,Z707,Z707⟩,⟨(R u96 Z1650 96),(R Z6208 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),(R (R Z7058 u11 11) u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3668,Z7794,Z3668,Z3668⟩⟩,⟨⟨Z1005,Z5652,Z1005,Z1005⟩,⟨Z1851,Z6464,Z1851,Z1851⟩,⟨(R u118 Z2776 118),(R Z7206 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z4620⟩⟩,⟨⟨⟨Z247,Z5078,Z247,Z247⟩,⟨(R u32 Z1210 32),Z5834,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),Z6808,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3099 u116 116),(R (R (R Z7371 u11 11) u75 75) u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z405,Z5309,Z405,Z405⟩,⟨Z1500,Z6051,Z1500,Z1500⟩,⟨(R u48 Z2259 48),Z6943,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3451,Z7594,Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5520,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6262 u11 11) u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z7083,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3769⟩,⟨⟨Z1042,Z5716,Z1042,Z1042⟩,⟨Z1901,Z6576,Z1901,Z1901⟩,⟨Z2840,(R Z7249 u74 74),Z2840,Z2840⟩,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4819,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1101,Z5751,Z1101,Z1101⟩,⟨Z1955,Z6716,Z1955,Z1955⟩,⟨(R Z2971 u50 50),(R (R Z7295 u11 11) u75 75),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z293,Z5160,Z293,Z293⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5864,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6854,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u61 Z3165 61),Z7421,(R u61 Z3165 61),(R u61 Z3165 61)⟩⟩,⟨⟨Z618,Z5369,Z618,Z618⟩,⟨(R u96 Z1558 96),Z6116,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2330,Z6998,Z2330,Z2330⟩,⟨Z3525,Z7653,Z3525,Z3525⟩⟩,⟨⟨(R Z931 u81 81),Z5559,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6340,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2513 113),Z7150,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4900,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1138,Z5779,Z1138,Z1138⟩,⟨(R u55 Z1991 55),(R Z6751 u74 74),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z3006,(R (R Z7318 u11 11) u75 75),Z3006,Z3006⟩⟩,⟨⟨Z334,Z5217,Z334,Z334⟩,⟨(R u89 Z1397 89),(R Z5964 u74 74),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2183,(R (R (R Z6901 u11 11) u74 74) u75 75),Z2183,Z2183⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7458,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z664,Z5396,Z664,Z664⟩,⟨(R u96 Z1605 96),Z6162,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z7037 u11 11) u74 74) u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3641,Z7741,Z3641,Z3641⟩⟩,⟨⟨Z979,Z5582,Z979,Z979⟩,⟨Z1817,Z6416,Z1817,Z1817⟩,⟨Z2648,(R (R (R Z7186 u11 11) u74 74) u75 75),Z2648,Z2648⟩,Z3868⟩⟩,⟨⟨⟨Z193,Z5029,Z193,Z193⟩,⟨Z1185,Z5816,Z1185,Z1185⟩,⟨(R Z2028 u119 119),(R (R (R Z6773 u11 11) u75 75) u116 116),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z3051 u121 121),(R (R Z7353 u11 11) u75 75),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z378,Z5286,Z378,Z378⟩,⟨(R u96 Z1451 96),Z6018,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2232,(R (R Z6923 u11 11) u75 75),Z2232,Z2232⟩,⟨Z3385,Z7509,Z3385,Z3385⟩⟩,⟨⟨Z724,Z5423,Z724,Z724⟩,⟨(R u96 Z1654 96),(R (R Z6234 u11 11) u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z7062 u11 11) u75 75) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3679,(R Z7805 u116 116),Z3679,Z3679⟩⟩,⟨⟨Z1017,Z5681,Z1017,Z1017⟩,⟨Z1866,Z6484,Z1866,Z1866⟩,⟨(R u118 Z2782 118),(R Z7217 u74 74),(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z4720⟩⟩,⟨⟨⟨Z267,Z5097,Z267,Z267⟩,⟨(R u32 Z1219 32),Z5843,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2070 112),(R Z6812 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u61 Z3106 61),(R (R Z7380 u11 11) u75 75),(R u61 Z3106 61),(R u61 Z3106 61)⟩⟩,⟨⟨(R u9 Z460 9),Z5331,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u89 Z1509 89),Z6062,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2273 112),Z6961,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3464,Z7603,Z3464,Z3464⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5531,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1750,(R (R (R Z6270 u11 11) u75 75) u116 116),Z1750,Z1750⟩,⟨(R u112 Z2476 112),Z7095,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3793⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5727,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1918,Z6596,Z1918,Z1918⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7255 u74 74),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4848,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1121 u54 54),Z5763,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1959,(R Z6725 u116 116),Z1959,Z1959⟩,⟨Z2988,(R (R Z7300 u11 11) u75 75),Z2988,Z2988⟩⟩,⟨⟨Z297,Z5183,Z297,Z297⟩,⟨Z1327,Z5869,Z1327,Z1327⟩,⟨Z2144,(R Z6863 u116 116),Z2144,Z2144⟩,⟨(R Z3207 u125 125),(R Z7428 u116 116),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u9 Z625 9),Z5374,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1574 32),Z6124,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2339,Z7006,Z2339,Z2339⟩,⟨Z3613,Z7660,Z3613,Z3613⟩⟩,⟨⟨Z936,Z5563,Z936,Z936⟩,⟨Z1798,Z6356,Z1798,Z1798⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7161 u116 116),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3850⟩⟩,⟨⟨⟨Z179,Z4920,Z179,Z179⟩,⟨Z1142,Z5784,Z1142,Z1142⟩,⟨(R u55 Z1997 55),(R Z6757 u74 74),(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R Z3020 u51 51),(R (R Z7324 u11 11) u75 75),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z341,Z5231,Z341,Z341⟩,⟨(R u32 Z1419 32),Z5978,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2187 u74 74),(R Z6907 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3326,Z7472,Z3326,Z3326⟩⟩,⟨⟨(R Z669 u73 73),Z5405,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1642 32),(R Z6178 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2378 112),(R Z7045 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3649,Z7751,Z3649,Z3649⟩⟩,⟨⟨(R Z984 u81 81),Z5597,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1828,Z6440,Z1828,Z1828⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7192 u74 74),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3872⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5058,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1195,Z5826,Z1195,Z1195⟩,⟨(R u48 Z2038 48),Z6780,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3056,(R (R Z7359 u11 11) u75 75),Z3056,Z3056⟩⟩,⟨⟨Z383,Z5291,Z383,Z383⟩,⟨Z1463,Z6032,Z1463,Z1463⟩,⟨(R Z2239 u75 75),(R (R Z6929 u11 11) u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3394,Z7544,Z3394,Z3394⟩⟩,⟨⟨(R Z771 u75 75),Z5463,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1658 96),(R (R Z6242 u11 11) u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),Z7069,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3756,(R Z7821 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z1027,Z5701,Z1027,Z1027⟩,⟨Z1873,Z6540,Z1873,Z1873⟩,⟨(R u118 Z2786 118),(R Z7225 u74 74),(R u118 Z2786 118),(R u118 Z2786 118)⟩,Z4737⟩⟩,⟨⟨⟨Z277,Z5107,Z277,Z277⟩,⟨(R u96 Z1235 96),Z5849,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),Z6820,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u61 Z3112 61),(R (R Z7395 u11 11) u75 75),(R u61 Z3112 61),(R u61 Z3112 61)⟩⟩,⟨⟨Z471,Z5335,Z471,Z471⟩,⟨(R u32 Z1521 32),Z6072,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),(R Z6965 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3495,Z7610,Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5538,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1755,(R (R Z6286 u11 11) u75 75),Z1755,Z1755⟩,⟨(R u112 Z2480 112),Z7108,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3818⟩,⟨⟨Z1076,Z5738,Z1076,Z1076⟩,⟨Z1923,Z6620,Z1923,Z1923⟩,⟨(R u61 (R u49 Z2904 49) 61),(R Z7263 u74 74),(R u61 (R u49 Z2904 49) 61),(R u61 (R u49 Z2904 49) 61)⟩,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1089 u81 81),Z5744,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1933,Z6648,Z1933,Z1933⟩,⟨Z2949,(R (R Z7272 u74 74) u116 116),Z2949,Z2949⟩⟩,⟨⟨Z285,Z5137,Z285,Z285⟩,⟨(R u96 Z1244 96),Z5855,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u9 Z2093 9),Z6839,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R u61 Z3124 61),(R Z7405 u116 116),(R u61 Z3124 61),(R u61 Z3124 61)⟩⟩,⟨⟨(R Z590 u11 11),Z5345,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1535 32),Z6092,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u61 Z2309 61),Z6975,(R u61 Z2309 61),(R u61 Z2309 61)⟩,⟨Z3505,Z7630,Z3505,Z3505⟩⟩,⟨⟨Z922,Z5547,Z922,Z922⟩,⟨Z1762,Z6312,Z1762,Z1762⟩,⟨(R u112 Z2485 112),Z7130,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3824⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4876,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1127,Z5770,Z1127,Z1127⟩,⟨(R u118 Z1969 118),Z6736,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2994 u121 121),(R (R Z7308 u11 11) u75 75),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z309,Z5189,Z309,Z309⟩,⟨(R u89 Z1342 89),(R Z5930 u116 116),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2164,(R Z6884 u74 74),Z2164,Z2164⟩,⟨(R (R Z3261 u119 119) u125 125),Z7446,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨(R u9 Z637 9),Z5379,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1582 32),Z6138,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2346 u125 125),Z7014,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3619,Z7671,Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5573,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1809,Z6376,Z1809,Z1809⟩,⟨(R u113 Z2615 113),(R (R (R Z7176 u11 11) u74 74) u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3857⟩⟩,⟨⟨⟨Z186,Z4942,Z186,Z186⟩,⟨(R u55 Z1161 55),Z5791,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z2016,(R (R Z6765 u11 11) u75 75),Z2016,Z2016⟩,⟨Z3032,(R (R Z7333 u11 11) u75 75),Z3032,Z3032⟩⟩,⟨⟨Z349,Z5263,Z349,Z349⟩,⟨(R u32 Z1431 32),Z5992,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2212 u11 11),(R Z6914 u74 74),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3339,Z7492,Z3339,Z3339⟩⟩,⟨⟨Z697,Z5411,Z697,Z697⟩,⟨(R u96 Z1647 96),(R Z6196 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2389 112),(R (R Z7054 u11 11) u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3661,(R Z7776 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z992,Z5643,Z992,Z992⟩,⟨Z1845,Z6458,Z1845,Z1845⟩,⟨(R u118 Z2770 118),(R Z7200 u74 74),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5068,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1200 u119 119),Z5831,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u48 Z2048 48),(R Z6787 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3078,(R (R Z7367 u11 11) u75 75),Z3078,Z3078⟩⟩,⟨⟨Z401,Z5305,Z401,Z401⟩,⟨(R u61 Z1486 61),Z6048,(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R u48 Z2249 48),Z6937,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3434,Z7576,Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5508,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,(R (R Z6256 u11 11) u75 75),Z1712,Z1712⟩,⟨(R u48 Z2462 48),Z7079,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3764⟩,⟨⟨(R Z1039 u116 116),Z5713,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6564,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R (R Z7232 u74 74) u116 116),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4812,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1094 u81 81),Z5748,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1951,Z6704,Z1951,Z1951⟩,⟨Z2962,(R Z7290 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z290,Z5149,Z290,Z290⟩,⟨(R u89 Z1281 89),Z5861,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2104 u33 33),Z6848,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u61 (R Z3131 u53 53) 61),Z7416,(R u61 (R Z3131 u53 53) 61),(R u61 (R Z3131 u53 53) 61)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5362,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1549 96),(R (R Z6108 u11 11) u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u61 Z2315 61),Z6992,(R u61 Z2315 61),(R u61 Z2315 61)⟩,⟨Z3519,Z7649,Z3519,Z3519⟩⟩,⟨⟨Z927,Z5556,Z927,Z927⟩,⟨(R (R Z1786 u33 33) u51 51),Z6323,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2507 113),Z7142,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3828⟩⟩,⟨⟨⟨Z160,Z4882,Z160,Z160⟩,⟨Z1133,Z5776,Z1133,Z1133⟩,⟨Z1988,(R (R (R Z6748 u11 11) u74 74) u75 75),Z1988,Z1988⟩,⟨Z2999,(R (R Z7313 u11 11) u75 75),Z2999,Z2999⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5211,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1388 89),Z5956,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2170,(R Z6895 u116 116),Z2170,Z2170⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7453,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z654,Z5393,Z654,Z654⟩,⟨(R u96 Z1602 96),(R Z6148 u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),(R Z7024 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3635,Z7734,Z3635,Z3635⟩⟩,⟨⟨Z970,Z5579,Z970,Z970⟩,⟨Z1813,Z6402,Z1813,Z1813⟩,⟨Z2645,(R (R (R Z7181 u11 11) u74 74) u75 75),Z2645,Z2645⟩,Z3862⟩⟩,⟨⟨⟨Z190,Z5001,Z190,Z190⟩,⟨Z1175,Z5810,Z1175,Z1175⟩,⟨Z2025,(R (R Z6770 u11 11) u75 75),Z2025,Z2025⟩,⟨(R Z3047 u121 121),(R (R (R Z7337 u11 11) u75 75) u116 116),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z353,Z5276,Z353,Z353⟩,⟨(R u96 Z1445 96),Z6000,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2226,(R (R Z6919 u11 11) u75 75),Z2226,Z2226⟩,⟨Z3359,Z7502,Z3359,Z3359⟩⟩,⟨⟨(R Z720 u74 74),Z5415,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1651 96),(R (R Z6212 u74 74) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2410 48),(R (R Z7059 u11 11) u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3670,(R Z7797 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z1014,Z5668,Z1014,Z1014⟩,⟨Z1853,Z6468,Z1853,Z1853⟩,⟨(R u118 Z2779 118),(R Z7207 u74 74),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z4632⟩⟩,⟨⟨⟨Z261,Z5087,Z261,Z261⟩,⟨(R u32 Z1215 32),Z5835,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2064 112),Z6809,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3101,(R (R Z7374 u11 11) u75 75),Z3101,Z3101⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5312,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u89 Z1503 89),Z6052,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2260 48),Z6944,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3452,Z7595,Z3452,Z3452⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5524,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6264 u11 11) u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z7085,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3771⟩,⟨⟨Z1044,Z5720,Z1044,Z1044⟩,⟨Z1905,(R Z6578 u116 116),Z1905,Z1905⟩,⟨(R u55 Z2846 55),(R Z7250 u74 74),(R u55 Z2846 55),(R u55 Z2846 55)⟩,Z4760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4822,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1116,Z5752,Z1116,Z1116⟩,⟨(R u118 Z1956 118),Z6718,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2984,(R (R Z7297 u11 11) u75 75),Z2984,Z2984⟩⟩,⟨⟨Z294,Z5164,Z294,Z294⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5865,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6857 u116 116),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z3184 u54 54),Z7424,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u9 Z619 9),Z5370,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1559 96),Z6118,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2332,Z6999,Z2332,Z2332⟩,⟨Z3528,(R Z7654 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R Z932 u81 81),Z5560,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6344,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2516 113),(R Z7152 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3832⟩⟩,⟨⟨⟨Z173,Z4902,Z173,Z173⟩,⟨(R u118 Z1139 118),Z5780,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u55 Z1993 55),(R Z6752 u74 74),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z3009,(R (R Z7320 u11 11) u75 75),Z3009,Z3009⟩⟩,⟨⟨Z335,Z5225,Z335,Z335⟩,⟨(R u89 Z1399 89),(R (R Z5966 u11 11) u75 75),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2184 u74 74),(R Z6902 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7459,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z665 u73 73),Z5399,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1606 96),Z6164,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),(R Z7038 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3642,Z7745,Z3642,Z3642⟩⟩,⟨⟨Z980,Z5583,Z980,Z980⟩,⟨Z1818,Z6420,Z1818,Z1818⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7188 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3869⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5035,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1186,Z5823,Z1186,Z1186⟩,⟨(R Z2029 u119 119),(R (R Z6776 u11 11) u75 75),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3052,(R (R Z7354 u11 11) u75 75),Z3052,Z3052⟩⟩,⟨⟨Z379,Z5287,Z379,Z379⟩,⟨(R u96 Z1452 96),Z6020,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2236,(R (R Z6924 u11 11) u75 75),Z2236,Z2236⟩,⟨Z3388,Z7522,Z3388,Z3388⟩⟩,⟨⟨(R Z747 u11 11),Z5427,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1655 96),(R (R Z6236 u11 11) u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),(R (R Z7065 u11 11) u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3703,(R Z7806 u116 116),Z3703,Z3703⟩⟩,⟨⟨Z1018,Z5684,Z1018,Z1018⟩,⟨(R Z1869 u116 116),Z6488,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u118 Z2783 118),(R Z7220 u74 74),(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z4732⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5100,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1221 32),Z5844,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2071 112),Z6815,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u61 Z3108 61),(R (R Z7381 u11 11) u75 75),(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨(R u9 Z462 9),Z5332,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R Z1516 u125 125),Z6064,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u112 Z2274 112),Z6962,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3488,Z7605,Z3488,Z3488⟩⟩,⟨⟨Z883,Z5532,Z883,Z883⟩,⟨Z1751,(R (R (R Z6272 u11 11) u75 75) u116 116),Z1751,Z1751⟩,⟨(R u112 Z2477 112),Z7097,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3794⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5728,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1919,Z6604,Z1919,Z1919⟩,⟨(R u49 Z2895 49),(R Z7257 u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1122,Z5764,Z1122,Z1122⟩,⟨(R u118 Z1960 118),Z6729,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2989,(R (R (R Z7301 u11 11) u75 75) u116 116),Z2989,Z2989⟩⟩,⟨⟨Z298,Z5184,Z298,Z298⟩,⟨(R u89 Z1335 89),Z5870,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2145,Z6866,Z2145,Z2145⟩,⟨(R u61 (R u55 Z3222 55) 61),Z7431,(R u61 (R u55 Z3222 55) 61),(R u61 (R u55 Z3222 55) 61)⟩⟩,⟨⟨Z628,Z5375,Z628,Z628⟩,⟨(R u32 Z1575 32),Z6130,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2342 u125 125),Z7007,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3615,(R Z7661 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z941,Z5564,Z941,Z941⟩,⟨Z1799,Z6362,Z1799,Z1799⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7170,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3852⟩⟩,⟨⟨⟨Z180,Z4923,Z180,Z180⟩,⟨Z1148,Z5785,Z1148,Z1148⟩,⟨Z2004,(R (R Z6758 u74 74) u116 116),Z2004,Z2004⟩,⟨(R Z3021 u51 51),(R (R Z7325 u11 11) u75 75),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z342,Z5233,Z342,Z342⟩,⟨(R u32 Z1420 32),Z5980,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2188 u74 74),(R Z6908 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3328,(R Z7476 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z670 u73 73),Z5407,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1643 96),(R Z6180 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2385 112),(R Z7046 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3651,Z7752,Z3651,Z3651⟩⟩,⟨⟨(R Z985 u81 81),Z5618,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1832,Z6441,Z1832,Z1832⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7193 u74 74),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5062,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1196 u119 119),Z5827,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u48 Z2039 48),Z6781,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3066,(R (R Z7360 u11 11) u75 75),Z3066,Z3066⟩⟩,⟨⟨Z385,Z5293,Z385,Z385⟩,⟨Z1466,(R Z6036 u74 74),Z1466,Z1466⟩,⟨(R Z2240 u75 75),(R (R Z6930 u11 11) u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3395,Z7568,Z3395,Z3395⟩⟩,⟨⟨(R Z773 u75 75),Z5484,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6244 u11 11) u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2434 112),Z7072,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3759,Z7830,Z3759,Z3759⟩⟩,⟨⟨Z1029,Z5702,Z1029,Z1029⟩,⟨(R (R Z1892 u33 33) u53 53),Z6544,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u55 Z2795 55),(R Z7228 u74 74),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z4741⟩⟩,⟨⟨⟨Z281,Z5108,Z281,Z281⟩,⟨(R u96 Z1236 96),Z5850,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,Z6821,Z2083,Z2083⟩,⟨(R u61 Z3115 61),Z7399,(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨Z472,Z5336,Z472,Z472⟩,⟨(R u32 Z1522 32),Z6074,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z6968,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3496,(R Z7612 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5539,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1756,(R (R Z6288 u11 11) u75 75),Z1756,Z1756⟩,⟨(R u112 Z2481 112),Z7109,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3820⟩,⟨⟨Z1077,Z5740,Z1077,Z1077⟩,⟨Z1924,Z6622,Z1924,Z1924⟩,⟨(R u49 Z2907 49),(R Z7265 u74 74),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z4780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37835 ok37835)
