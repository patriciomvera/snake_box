import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s36501 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457357) (lf 90117) (lf 90117)) (node (lf 1425580) (lf 6125012663782550487052) (lf 1425580) (lf 1425580)) (node (lf 99135754527527676485877768) (lf 9076743924857162055706) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1892547)) (node (node (lf 24740152582155) (lf 3539327) (lf 24740152582155) (lf 24740152582155)) (node (lf 133602810945683) (lf 9224470992137856385036) (lf 133602810945683) (lf 133602810945683)) (node (lf 12322848423588720590862) (lf 7748542329347709157414) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 16846332147)) (node (node (lf 14161436819) (lf 7231754255613330292744) (lf 14161436819) (lf 14161436819)) (node (lf 16711622809) (lf 9076707889463073259534) (lf 16711622809) (lf 16711622809)) (node (lf 14295916741) (lf 127556503011396) (lf 14295916741) (lf 14295916741)) (lf 140204713140467)) (node (node (lf 29140078370853) (lf 9224173752363426136072) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564849) (lf 135253084520516) (lf 1564849) (lf 1564849)) (lf 122610245066955) (lf 3326235))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 9076536751577721241612) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 7453286336677250744356) (lf 128107668906121) (lf 128107668906121)) (lf 1892519)) (node (node (lf 918828891648401540) (lf 1134992876326117404) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702591025331) (lf 6125012664882062114830) (lf 134702591025331) (lf 134702591025331)) (node (lf 8191291231262545068174) (lf 8560172053591711318066) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1675407238955171892)) (node (node (lf 1253401) (lf 7748272096877392019464) (lf 1253401) (lf 1253401)) (node (lf 138001528610995) (lf 90170288537626) (lf 138001528610995) (lf 138001528610995)) (node (lf 119311441748167) (lf 9002956972751445442630) (lf 119311441748167) (lf 119311441748167)) (lf 139105067245757)) (node (node (lf 10846928735012546469922) (lf 7748542312855034740744) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 42336097181701) (lf 1720402) (lf 42336097181701) (lf 42336097181701)) (lf 1810525) (lf 3309863))) (node (node (node (lf 13355835527) (lf 3506539) (lf 13355835527) (lf 13355835527)) (node (lf 1433743) (lf 9076599801972504543244) (lf 1433743) (lf 1433743)) (node (lf 99740291233317385855918146) (lf 9002920925262728740900) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 128108474212521)) (node (node (lf 113810124972175) (lf 981883680853491747) (lf 113810124972175) (lf 113810124972175)) (node (lf 65424767508519) (lf 7305658328797149446158) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432081) (lf 9076707909254282559538) (lf 14027432081) (lf 14027432081)) (lf 136905775538391)) (node (node (lf 102815008776339) (lf 134149546344456) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389107741) (lf 111061680865316) (lf 8389107741) (lf 8389107741)) (node (lf 5973385289) (lf 9224317903835385970762) (lf 5973385289) (lf 5973385289)) (lf 1148555360443547838)) (node (node (lf 57727649128487) (lf 135249057988616) (lf 57727649128487) (lf 57727649128487)) (node (lf 7822338331541218279556) (lf 7453223280784909303834) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 6376087631) (lf 3326259))) (node (node (node (lf 92919001391241) (lf 3375481) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702697) (lf 7748542315054057996300) (lf 11879702697) (lf 11879702697)) (node (lf 121509793849541) (lf 8560090982201348735014) (lf 121509793849541) (lf 121509793849541)) (lf 17114652879)) (node (node (lf 79724190736521) (lf 981902379597906006) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 7748515294555805351950) (lf 3825655861) (lf 3825655861)) (node (lf 8929206032956583854226) (lf 7748524331441874059332) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 136905775456473)) (node (node (lf 14832345229) (lf 7748371176069194350600) (lf 14832345229) (lf 14832345229)) (node (lf 4228243487) (lf 137450094542886) (lf 4228243487) (lf 4228243487)) (node (lf 1794139) (lf 9224480037820018114642) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 97318121808009) (lf 9076437672385918910476) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466157489772093634) (lf 9076599809669085937690) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9371950412022486253726) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 7748326142271943819276) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 137449289236506) (lf 128106595147973) (lf 128106595147973)) (lf 15638241477)) (node (node (lf 42334217707533) (lf 810727101253836816) (lf 42334217707533) (lf 42334217707533)) (node (lf 1089973376620331187) (lf 91268994875406) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448519) (lf 9224281855247157641254) (lf 14027448519) (lf 14027448519)) (lf 16577880275)) (node (node (lf 12147990675) (lf 8559919828922833928200) (lf 12147990675) (lf 12147990675)) (node (lf 67624059232307) (lf 9002956941965119864846) (lf 67624059232307) (lf 67624059232307)) (node (lf 16443449557) (lf 134153572876356) (lf 16443449557) (lf 16443449557)) (lf 140204578857147)) (node (node (lf 10773132748219717271556) (lf 8560172030501967134728) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 104466222612656) (lf 127556637229126) (lf 104466222612656) (lf 104466222612656)) (lf 122610245001371) (lf 3490079))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 1360113478899384334) (lf 7305658327697637818380) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 8560262138234951729288) (lf 7453367401470543560740) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1908841)) (node (node (lf 25840603766799) (lf 900812289283219496) (lf 25840603766799) (lf 25840603766799)) (node (lf 12148170917) (lf 8559982882616152113166) (lf 12148170917) (lf 12148170917)) (node (lf 5436465169) (lf 9224254840246463135794) (lf 5436465169) (lf 5436465169)) (lf 9298276040563618513076)) (node (node (lf 14564139161) (lf 9076437670186895654920) (lf 14564139161) (lf 14564139161)) (node (lf 16845856947) (lf 108861986488346) (lf 16845856947) (lf 16845856947)) (node (lf 135804653068499) (lf 9076843028238220197958) (lf 135804653068499) (lf 135804653068499)) (lf 139104597278908)) (node (node (lf 100617059377319) (lf 9076707886164538376200) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953832472922519257092) (lf 1900648) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 8389369885) (lf 3391789))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 22541666230281) (lf 22541666230281)) (node (lf 1450033) (lf 7748515293456293724172) (lf 1450033) (lf 1450033)) (node (lf 99740291233317385788735498) (lf 115459727441956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 136904835670185)) (node (node (lf 113811198697607) (lf 981891933365026870) (lf 113811198697607) (lf 113811198697607)) (node (lf 101717107957927) (lf 9076545759876487626766) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 9002956961756329164850) (lf 1728595) (lf 1728595)) (lf 9372063017957968363734)) (node (node (lf 981886983952629915) (lf 7231817306008113594376) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091067) (lf 134151425392676) (lf 16980091067) (lf 16980091067)) (node (lf 5973286937) (lf 9224416983027188301898) (lf 5973286937) (lf 5973286937)) (lf 3219847)) (node (node (lf 89462576903014139050622984) (lf 78074720927756) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1630279) (lf 7231871359099246788634) (lf 1630279) (lf 1630279)) (lf 8523604047) (lf 3391803))) (node (node (node (lf 7379382255801213173892) (lf 3506553) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686289) (lf 9076707888363561631756) (lf 11879686289) (lf 11879686289)) (node (lf 121509793800333) (lf 7748515307749944885286) (lf 121509793800333) (lf 121509793800333)) (lf 139654084739278)) (node (node (lf 114908697059465) (lf 1144034160575987747) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639541) (lf 9076680867865308987406) (lf 8120639541) (lf 8120639541)) (node (lf 64327403610195) (lf 9224263857341322543172) (lf 64327403610195) (lf 64327403610195)) (lf 136905641238713)) (node (node (lf 1288081174635470862) (lf 7748380183268449107976) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12819325087) (lf 115460666966066) (lf 12819325087) (lf 12819325087)) (node (lf 67626341195851) (lf 9224480049914646020200) (lf 67626341195851) (lf 67626341195851)) (lf 3326217)) (node (node (lf 128104447385737) (lf 91268860657676) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486466157489704943750) (lf 107762474844186) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1827025) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3293523) (lf 1597575) (lf 1597575)) (node (lf 11879686309) (lf 9224065668171392303116) (lf 11879686309) (lf 11879686309)) (node (lf 128107668906183) (lf 7305658340891777351716) (lf 128107668906183) (lf 128107668906183)) (lf 15369543845)) (node (node (lf 81000834017453136196747268) (lf 1080943082922860560) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1482805) (lf 111060204470286) (lf 1482805) (lf 1482805)) (node (lf 113813078204559) (lf 9224317884044176670758) (lf 113813078204559) (lf 113813078204559)) (lf 16309182643)) (node (node (lf 14295474309) (lf 9224002615577585745928) (lf 14295474309) (lf 14295474309)) (node (lf 11585104751533025091610) (lf 9003056021156922195982) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16443416773) (lf 9224480030123436720196) (lf 16443416773) (lf 16443416773)) (lf 1144052860663513274)) (node (node (lf 125905692598437) (lf 9224254817156718952456) (lf 125905692598437) (lf 125905692598437)) (node (lf 614467) (lf 137452242026566) (lf 614467) (lf 614467)) (lf 138003407855771) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3228003) (lf 13221601413) (lf 13221601413)) (node (lf 11879702671) (lf 9076545758776975998988) (lf 11879702671) (lf 11879702671)) (node (lf 58829174317131) (lf 9224254832549881741348) (lf 58829174317131) (lf 58829174317131)) (lf 66527500509225)) (node (node (lf 43433863536651) (lf 1116985074618228776) (lf 43433863536651) (lf 43433863536651)) (node (lf 134702591025317) (lf 9224065669270903930894) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436416017) (lf 108863597101106) (lf 5436416017) (lf 5436416017)) (lf 9298276040562678857908)) (node (node (lf 32437673631771) (lf 91268592222216) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124085) (lf 1261594) (lf 4094124085) (lf 4094124085)) (node (lf 999917878962176198) (lf 137452242026566) (lf 999917878962176198) (lf 999917878962176198)) (lf 17114816759)) (node (node (lf 1035927981531660455) (lf 9002956938666584981512) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 125907840344261) (lf 1998964) (lf 125907840344261) (lf 125907840344261)) (lf 14832853149) (lf 3440943))) (node (node (node (lf 9740205152083120300036) (lf 3277173) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7583703087) (lf 9224254819355742208012) (lf 7583703087) (lf 7583703087)) (node (lf 119860459299010) (lf 9076843009546522525732) (lf 119860459299010) (lf 119860459299010)) (lf 9150634525732254580904)) (node (node (lf 927837190414786694) (lf 1117002666804314147) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 135801968418983) (lf 7453286324582622838798) (lf 135801968418983) (lf 135801968418983)) (node (lf 1522266157712302146) (lf 9076843017243103920178) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 9372063017957162926262)) (node (node (lf 1279072875734867994) (lf 9002704737087451774984) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 12684992669) (lf 107763280150566) (lf 12684992669) (lf 12684992669)) (node (lf 14564384921) (lf 127557442535506) (lf 14564384921) (lf 14564384921)) (lf 3293443)) (node (node (lf 101716168335525) (lf 6567680478356856487948) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468220762355195970) (lf 91269800181786) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 17114587355) (lf 3375425))) (node (node (node (lf 7379454317793767399556) (lf 3244411) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16174686353) (lf 9002956940865608237068) (lf 16174686353) (lf 16174686353)) (node (lf 990906280989769868) (lf 9076680881059448520742) (lf 990906280989769868) (lf 990906280989769868)) (lf 139653413453998)) (node (node (lf 936845489248256140) (lf 7895990176750040891422) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12416639145) (lf 8560181040999756775438) (lf 12416639145) (lf 12416639145)) (node (lf 12544308438262711230532) (lf 9002920942854914785348) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1121530463204868280)) (node (node (lf 122056462254222) (lf 7231925392399170682888) (lf 122056462254222) (lf 122056462254222)) (node (lf 17114325175) (lf 135251876560946) (lf 17114325175) (lf 17114325175)) (lf 67626072629275) (lf 3244303)) (node (node (lf 8560118009301034123428) (lf 111060070252556) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259987013) (lf 8560181047596826542106) (lf 57729259987013) (lf 57729259987013)) (lf 122060556402896) (lf 3342663)))) (node (node (node (node (lf 872488965) (lf 3473751) (lf 872488965) (lf 872488965)) (node (lf 12684992653) (lf 7305649320498383061004) (lf 12684992653) (lf 12684992653)) (node (lf 114912455598217) (lf 9076545771971115532324) (lf 114912455598217) (lf 114912455598217)) (lf 15638257863)) (node (node (lf 112711552868493) (lf 981868287690563608) (lf 112711552868493) (lf 112711552868493)) (node (lf 11363464596172608782372) (lf 134149948997646) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14966972615) (lf 137450094542886) (lf 14966972615) (lf 14966972615)) (lf 68727597867061)) (node (node (lf 954862087519273106) (lf 6567680476157833232392) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12685107355) (lf 135249460641806) (lf 12685107355) (lf 12685107355)) (node (lf 52232641470535) (lf 9002920943954426413126) (lf 52232641470535) (lf 52232641470535)) (lf 2072701)) (node (node (lf 1026915284316102788) (lf 108860778528776) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1663171) (lf 134153975529546) (lf 1663171) (lf 1663171)) (lf 9224371956933029675162) (lf 3162407))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 7748434228663000907788) (lf 11745419407) (lf 11745419407)) (node (lf 58829040082955) (lf 9002902910864219226148) (lf 58829040082955) (lf 58829040082955)) (lf 128108608430249)) (node (node (lf 87420906365063) (lf 1116987273641295907) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443154597) (lf 9076536752677232869390) (lf 16443154597) (lf 16443154597)) (node (lf 16174948559) (lf 7748542335944778924082) (lf 16174948559) (lf 16174948559)) (lf 1684415537923154006)) (node (node (lf 102815008792731) (lf 111059801817096) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074909) (lf 91270471270436) (lf 4094074909) (lf 4094074909)) (node (lf 1108007568553951430) (lf 8560235117180634153034) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140204578693311)) (node (node (lf 1384489) (lf 9003056017858387312648) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 137455329034356) (lf 125908377247941) (lf 125908377247941)) (lf 16980353229) (lf 3195187))) (node (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288670225) (lf 108861046964236) (lf 3288670225) (lf 3288670225)) (node (lf 12249052440094493458444) (lf 7231925408891845099558) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 199019792785482)) (node (node (lf 26939175854093) (lf 1135019264605519907) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107986675685277862) (lf 9002812826777043746830) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 133605361377491) (lf 137450899849266) (lf 133605361377491) (lf 133605361377491)) (lf 13872496543863466033208)) (node (node (lf 14832345243) (lf 6567779555349635563528) (lf 14832345243) (lf 14832345243)) (node (lf 4228341807) (lf 127554489745446) (lf 4228341807) (lf 4228341807)) (node (lf 16711885001) (lf 135254024044626) (lf 16711885001) (lf 16711885001)) (lf 3449251)) (node (node (lf 128104984289447) (lf 7748272099076415275020) (lf 128104984289447) (lf 128104984289447)) (node (lf 127008023060679) (lf 7748434236359582302234) (lf 127008023060679) (lf 127008023060679)) (lf 14967038111) (lf 3506497))) (node (node (node (lf 1812062219) (lf 3539325) (lf 1812062219) (lf 1812062219)) (node (lf 1378133375302656034) (lf 134149814779916) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 44535523139655) (lf 8560181054193896308774) (lf 44535523139655) (lf 44535523139655)) (lf 16175145137)) (node (node (lf 1466515) (lf 5682227753418909384712) (lf 1466515) (lf 1466515)) (node (lf 12416622745) (lf 7748542316153569624078) (lf 12416622745) (lf 12416622745)) (node (lf 121510330785989) (lf 115461874925636) (lf 121510330785989) (lf 121510330785989)) (lf 68727731871803)) (node (node (lf 303139) (lf 8560090965708674318344) (lf 303139) (lf 303139)) (node (lf 9371806279240076607646) (lf 115461874925636) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 121510733439131) (lf 3473689)) (node (node (lf 8560118009301034107016) (lf 134149814779916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259986953) (lf 9224263834251578359834) (lf 57729259986953) (lf 57729259986953)) (lf 1892581) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 286725) (lf 286725)) (node (lf 1523884) (lf 6567734521552385032204) (lf 1523884) (lf 1523884)) (node (lf 99135754527527676485861384) (lf 127553684439066) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1990851)) (node (node (lf 42334217674763) (lf 119859854393379) (lf 42334217674763) (lf 42334217674763)) (node (lf 133603213631667) (lf 9224479999337111142412) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858300615) (lf 8560199068592405823526) (lf 114912858300615) (lf 114912858300615)) (lf 16443662547)) (node (node (lf 10537345171) (lf 7305541231908302716936) (lf 10537345171) (lf 10537345171)) (node (lf 9150418326558640242840) (lf 9224281842053018107918) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16443416787) (lf 9003056050843736145988) (lf 16443416787) (lf 16443416787)) (lf 140204713140411)) (node (node (lf 29139809902597) (lf 7305793433487435923464) (lf 29139809902597) (lf 29139809902597)) (node (lf 1548473) (lf 137452107808836) (lf 1548473) (lf 1548473)) (lf 138003676356819) (lf 3490077))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 26941189316623) (lf 9224110704167666089996) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443769540) (lf 7748434241857140441124) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16577781959)) (node (node (lf 918828892453707908) (lf 783713199668355102) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915996995749) (lf 6567734522651896659982) (lf 103915996995749) (lf 103915996995749)) (node (lf 1712209) (lf 107764085456946) (lf 1712209) (lf 1712209)) (lf 139104933028069)) (node (node (lf 153937533927449) (lf 8559928836122088685576) (lf 153937533927449) (lf 153937533927449)) (node (lf 12819325083) (lf 91269800181786) (lf 12819325083) (lf 12819325083)) (node (lf 135804250415315) (lf 9076743949046417866822) (lf 135804250415315) (lf 135804250415315)) (lf 139105000128700)) (node (node (lf 1324083581899038754) (lf 8560199052099731406856) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 46734412128261) (lf 134154512400466) (lf 46734412128261) (lf 46734412128261)) (lf 6241869909) (lf 3326247))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 105015105872015) (lf 9224173754562449391628) (lf 105015105872015) (lf 105015105872015)) (node (lf 99739700883462732043010058) (lf 9076707901557701165092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 136905372803273)) (node (node (lf 113811198713999) (lf 981891933230809140) (lf 113811198713999) (lf 113811198713999)) (node (lf 34638307680295) (lf 7453232281387094294542) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948553) (lf 9224281861844227407922) (lf 16174948553) (lf 16174948553)) (lf 136905775308983)) (node (node (lf 120409073901723) (lf 135249057988616) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107381) (lf 115459727441956) (lf 12685107381) (lf 12685107381)) (node (lf 8120901717) (lf 127556905664586) (lf 8120901717) (lf 8120901717)) (lf 3162371)) (node (node (lf 57728185999399) (lf 137448081276936) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 7748371185964799000602) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 6376054863) (lf 3391797))) (node (node (node (lf 110511187435657) (lf 3424633) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702673) (lf 8560199054298754662412) (lf 11879702673) (lf 11879702673)) (node (lf 112713566560397) (lf 97867675353126) (lf 112713566560397) (lf 112713566560397)) (lf 17114652847)) (node (node (lf 97316511015053) (lf 1080983764853276707) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655833) (lf 8560172033800502018062) (lf 3825655833) (lf 3825655833)) (node (lf 8929206034056095482002) (lf 108864805060676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136905775456441)) (node (node (lf 990895282651873420) (lf 9076536749378697986056) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341871) (lf 107764085456946) (lf 8523341871) (lf 8523341871)) (node (lf 67626206978123) (lf 135255500439656) (lf 67626206978123) (lf 67626206978123)) (lf 3178761)) (node (node (lf 128104984289445) (lf 9224011624975863758860) (lf 128104984289445) (lf 128104984289445)) (node (lf 7896134315035445444742) (lf 7305793443383040573466) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1585318752055656528) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 1204357) (lf 1204357)) (node (lf 11068316686594672459788) (lf 8559982881516640485388) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 110514274869385) (lf 9076897047244492931098) (lf 110514274869385) (lf 110514274869385)) (lf 15638241445)) (node (node (lf 42334217805837) (lf 900799095143424016) (lf 42334217805837) (lf 42334217805837)) (node (lf 1089971177462849682) (lf 97866064740366) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 114912858267791) (lf 8560235097389424853030) (lf 114912858267791) (lf 114912858267791)) (lf 16577880243)) (node (node (lf 12147990681) (lf 76974940848136) (lf 12147990681) (lf 12147990681)) (node (lf 34638576115739) (lf 9076743918260092289038) (lf 34638576115739) (lf 34638576115739)) (node (lf 134705007206597) (lf 135253084520516) (lf 134705007206597) (lf 134705007206597)) (lf 140204578660539)) (node (node (lf 10773132750418740527108) (lf 107761266884616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1597507) (lf 1622086) (lf 1597507) (lf 1597507)) (lf 138003676356763) (lf 3522847))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 1360121175547961358) (lf 7748380185467472363532) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 8560262142083443769480) (lf 8560172045895129923620) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 66528037642313)) (node (node (lf 43432789811215) (lf 981877083783626787) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322573477) (lf 84671925010446) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448841) (lf 7453376416366379712562) (lf 5436448841) (lf 5436448841)) (lf 9298276040563618382004)) (node (node (lf 119309428007049) (lf 9224011622776840503304) (lf 119309428007049) (lf 119309428007049)) (node (lf 138001260109979) (lf 111061009776666) (lf 138001260109979) (lf 138001260109979)) (node (lf 135804116164807) (lf 9224416980828165046342) (lf 135804116164807) (lf 135804116164807)) (lf 2089087)) (node (node (lf 96218610196615) (lf 9224281838754483224584) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953868501719538221060) (lf 134155988795496) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 14832853205) (lf 3522861))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719405) (lf 8560172032700990390284) (lf 3288719405) (lf 3288719405)) (node (lf 120410416455883) (lf 9002956954059747770404) (lf 120410416455883) (lf 120410416455883)) (lf 9150666052579048063176)) (node (node (lf 113811198828687) (lf 981886979388424227) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802102669491) (lf 9224119712466432475150) (lf 135802102669491) (lf 135802102669491)) (node (lf 50033618231379) (lf 9076743938051301589042) (lf 50033618231379) (lf 50033618231379)) (lf 9372063017957968363702)) (node (node (lf 981886983818403986) (lf 7305604282303086018568) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685058221) (lf 135250937036836) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 134153975529546) (lf 14564384981) (lf 14564384981)) (lf 3227907)) (node (node (lf 89464347826477860678582308) (lf 5682236762817187397644) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 47834058006599) (lf 7305658335394219212826) (lf 47834058006599) (lf 47834058006599)) (lf 8523603999) (lf 3473723))) (node (node (node (lf 7379454313395251101828) (lf 3539321) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16174686381) (lf 9224281840953506480140) (lf 16174686381) (lf 16174686381)) (node (lf 990906280989769924) (lf 8560172046994641551398) (lf 990906280989769924) (lf 990906280989769924)) (lf 139654084739246)) (node (node (lf 97316510998665) (lf 1144034165206794330) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639529) (lf 9224254820455253835790) (lf 8120639529) (lf 8120639529)) (node (lf 51132995625029) (lf 7748542345840383574084) (lf 51132995625029) (lf 51132995625029)) (lf 1121531563521933528)) (node (node (lf 105014032031887) (lf 91268592222216) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 127555295051826) (lf 17114325179) (lf 17114325179)) (node (lf 67626072694859) (lf 135256305746036) (lf 67626072694859) (lf 67626072694859)) (lf 3178765)) (node (node (lf 128104984289417) (lf 97865930522636) (lf 128104984289417) (lf 128104984289417)) (node (lf 1646665) (lf 9224254827052323602458) (lf 1646665) (lf 1646665)) (lf 1810649) (lf 3211591)))) (node (node (node (node (lf 1597587) (lf 3342675) (lf 1597587) (lf 1597587)) (node (lf 11879686285) (lf 6125057699778824273932) (lf 11879686285) (lf 11879686285)) (node (lf 119310502125705) (lf 7453232293481722200100) (lf 119310502125705) (lf 119310502125705)) (lf 1099005867796758692)) (node (node (lf 95117487743109) (lf 1116971880478433296) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579237) (lf 115458251046926) (lf 31339638579237) (lf 31339638579237)) (node (lf 14966972619) (lf 127554489745446) (lf 14966972619) (lf 14966972619)) (lf 9224480056519836713138)) (node (node (lf 14295670941) (lf 78074452492296) (lf 14295670941) (lf 14295670941)) (node (lf 12685107379) (lf 9076842997451894620174) (lf 12685107379) (lf 12685107379)) (node (lf 9003002018649834406084) (lf 7748542346939895201862) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1144052860663316666)) (node (node (lf 125906229502117) (lf 7453376393276635529224) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 115462277578826) (lf 680003) (lf 680003)) (lf 138003407790235) (lf 3260709))) (node (node (node (lf 1351813) (lf 3260771) (lf 1351813) (lf 1351813)) (node (lf 1450159) (lf 7231925394598193938444) (lf 1450159) (lf 1450159)) (node (lf 43435877294091) (lf 7453376408669798318116) (lf 43435877294091) (lf 43435877294091)) (lf 1621361844068098088)) (node (node (lf 43433863667727) (lf 810742494416699427) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443187381) (lf 6125057700878335901710) (lf 16443187381) (lf 16443187381)) (node (lf 7583965201) (lf 9002902918560800620594) (lf 7583965201) (lf 7583965201)) (lf 2023543)) (node (node (lf 50031738707979) (lf 97865662087176) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094124061) (lf 134150754304026) (lf 4094124061) (lf 4094124061)) (node (lf 1108007568621101266) (lf 9076897071433748742214) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 140204578889919)) (node (node (lf 1035923583082487942) (lf 9076743914961557405704) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 112713432342661) (lf 2015350) (lf 112713432342661) (lf 112713432342661)) (lf 14832804045) (lf 3457327))) (node (node (node (lf 9740205152083657170948) (lf 3309941) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3288703017) (lf 7453376395475658784780) (lf 3288703017) (lf 3288703017)) (node (lf 119860593516738) (lf 137449960325156) (lf 119860593516738) (lf 119860593516738)) (lf 9150666052579047833768)) (node (node (lf 927837191354318991) (lf 1117002666804314179) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135802505322663) (lf 7748434229762512535566) (lf 135802505322663) (lf 135802505322663)) (node (lf 1522266157846519874) (lf 9224416969833048768562) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 9372058511608756486326)) (node (node (lf 1279072875734867980) (lf 9076491713382424199176) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 16980091053) (lf 108862791794726) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 9003056058540317540434) (lf 14564368585) (lf 14564368585)) (lf 3318163)) (node (node (lf 92919941079177) (lf 7231763265011608305676) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468220762757849154) (lf 9224119719063502241818) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 14967070879) (lf 3408193))) (node (node (node (lf 1006739467) (lf 3277179) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 9076743917160580661260) (lf 1466419) (lf 1466419)) (node (lf 990904631520952460) (lf 9224254833649393369126) (lf 990904631520952460) (lf 990904631520952460)) (lf 1974385)) (node (node (lf 936845489248256136) (lf 9150566937645734903848) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12416639129) (lf 108861181181966) (lf 12416639129) (lf 12416639129)) (node (lf 119311307530437) (lf 9076707919149887209540) (lf 119311307530437) (lf 119311307530437)) (lf 2056315)) (node (node (lf 122058542669978) (lf 7305712368694143107080) (lf 122058542669978) (lf 122058542669978)) (node (lf 12819226783) (lf 137450899849266) (lf 12819226783) (lf 12819226783)) (lf 104576584825608357357895706) (lf 3457297)) (node (node (lf 8560081976655523119240) (lf 115458116829196) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 40136939708425) (lf 108861986488346) (lf 40136939708425) (lf 40136939708425)) (lf 876611) (lf 3424585)))) (node (node (node (node (lf 2483101701) (lf 3539287) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 7453223273088327909388) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906181) (lf 9224119724561060380708) (lf 128107668906181) (lf 128107668906181)) (lf 15638257831)) (node (node (lf 112711552966797) (lf 810733698323603484) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363716797751741530148) (lf 135249460641806) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122609439662223) (lf 7305793456577180106802) (lf 122609439662223) (lf 122609439662223)) (lf 66528305913909)) (node (node (lf 954862087250788484) (lf 7231763262812585050120) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 16845873339) (lf 137448483930126) (lf 16845873339) (lf 16845873339)) (node (lf 65426781003847) (lf 9076707920249398837318) (lf 65426781003847) (lf 65426781003847)) (lf 1711436586065559612)) (node (node (lf 1026919682362613892) (lf 9002902895471056437256) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1728707) (lf 135253487173706) (lf 1728707) (lf 1728707)) (lf 9224371956933029609626) (lf 3211559))) (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (node (lf 1433767) (lf 8560090967907697573900) (lf 1433767) (lf 1433767)) (node (lf 58829979639883) (lf 9076689887159191650340) (lf 58829979639883) (lf 58829979639883)) (lf 132506789388489)) (node (node (lf 96216999387271) (lf 1135001672419213347) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424759972) (lf 9224110705267177717774) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448465) (lf 8560199075189475590194) (lf 14027448465) (lf 14027448465)) (lf 1684415537923153974)) (node (node (lf 102814874558611) (lf 115457848393736) (lf 102814874558611) (lf 102814874558611)) (node (lf 8389107765) (lf 97867541135396) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 115462277578826) (lf 5973401685) (lf 5973401685)) (lf 17114783967)) (node (node (lf 26940786663461) (lf 9076842994153359736840) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747289221) (lf 137455463252086) (lf 117111747289221) (lf 117111747289221)) (lf 14832738461) (lf 3227955))) (node (node (node (lf 92919001325703) (lf 3277175) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583703081) (lf 9002902897670079692812) (lf 7583703081) (lf 7583703081)) (node (lf 12249052440094493409292) (lf 7305712385186817523750) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 17114734799)) (node (node (lf 44531361898509) (lf 981897974504865827) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107989974287311014) (lf 9076599803072016171022) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8929206034056162730178) (lf 9224471013028577312818) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 136905775554793)) (node (node (lf 103914386186381) (lf 7231862342004387381256) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341791) (lf 1359910) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 137453047332946) (lf 14564270233) (lf 14564270233)) (lf 3482023)) (node (node (lf 101716168335497) (lf 8559928838321111941132) (lf 101716168335497) (lf 101716168335497)) (node (lf 118210990497927) (lf 8560090975604278968346) (lf 118210990497927) (lf 118210990497927)) (lf 17114587343) (lf 3522881))) (node (node (node (lf 5033287691) (lf 3359103) (lf 5033287691) (lf 5033287691)) (node (lf 1378133375436873762) (lf 135249326424076) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 52232104534087) (lf 108862791794726) (lf 52232104534087) (lf 52232104534087)) (lf 16174948529)) (node (node (lf 1728659) (lf 6051162634893771505672) (lf 1728659) (lf 1728659)) (node (lf 16711622837) (lf 8560199055398266290190) (lf 16711622837) (lf 16711622837)) (node (lf 134705007206611) (lf 9002956971651933814852) (lf 134705007206611) (lf 134705007206611)) (lf 69827243499579)) (node (node (lf 319523) (lf 97865662087176) (lf 319523) (lf 319523)) (node (lf 1441185969646010416) (lf 127556503011396) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 138003542139083) (lf 3490073)) (node (node (lf 12550791341) (lf 135249326424076) (lf 12550791341) (lf 12550791341)) (node (lf 57729259970569) (lf 8560235090792355086362) (lf 57729259970569) (lf 57729259970569)) (lf 1990885) (lf 3244363))))) (node (node (node (node (node (lf 286731) (lf 3539277) (lf 286731) (lf 286731)) (node (lf 1523886) (lf 7231817308207136849932) (lf 1523886) (lf 1523886)) (node (lf 114912455614661) (lf 9076843004048964386842) (lf 114912455614661) (lf 114912455614661)) (lf 133056343867586)) (node (node (lf 24740957921293) (lf 684626310546522128) (lf 24740957921293) (lf 24740957921293)) (node (lf 133602945163411) (lf 84671925010446) (lf 133602945163411) (lf 133602945163411)) (node (lf 14027448523) (lf 111061815083046) (lf 14027448523) (lf 14027448523)) (lf 16443662515)) (node (node (lf 12147957907) (lf 7453115184498247565320) (lf 12147957907) (lf 12147957907)) (node (lf 1531963) (lf 8560235084195285319694) (lf 1531963) (lf 1531963)) (node (lf 134704738771141) (lf 9076843027138708570180) (lf 134704738771141) (lf 134704738771141)) (lf 139105067032763)) (node (node (lf 10773132750418941878306) (lf 7453367386077380771848) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1548465) (lf 111063962566726) (lf 1548465) (lf 1548465)) (lf 122610245066907) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3473761) (lf 9463472261) (lf 9463472261)) (node (lf 11142112670088899641358) (lf 6567788564747913576460) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7969930299079227113608) (lf 97867541135396) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16577781927)) (node (node (lf 1171471) (lf 981871586225446942) (lf 1171471) (lf 1171471)) (node (lf 12685058227) (lf 7305604285601620901902) (lf 12685058227) (lf 12685058227)) (node (lf 5436465229) (lf 9002893911361545863218) (lf 5436465229) (lf 5436465229)) (lf 136905641205973)) (node (node (lf 12416393353) (lf 78074452492296) (lf 12416393353) (lf 12416393353)) (node (lf 16845889723) (lf 97866870046746) (lf 16845889723) (lf 16845889723)) (node (lf 135804250415303) (lf 9224317901636362715206) (lf 135804250415303) (lf 135804250415303)) (lf 1139548161054572732)) (node (node (lf 1324087979945549858) (lf 111059801817096) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 11953868503918762827842) (lf 135254024044626) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 8389369947) (lf 3424553))) (node (node (node (lf 891803995215036551) (lf 3375473) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 12819226791) (lf 7305793435686459179020) (lf 12819226791) (lf 12819226791)) (node (lf 99740291179273090748661770) (lf 9224281854147646013476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 136905372803241)) (node (node (lf 96217938911367) (lf 963877534855512118) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633258023) (lf 7748380186566983991310) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027399313) (lf 8560235103986494619698) (lf 14027399313) (lf 14027399313)) (lf 140204310421687)) (node (node (lf 837756402579759250) (lf 137448081276936) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12685107373) (lf 127554355527716) (lf 12685107373) (lf 12685107373)) (node (lf 5973385241) (lf 9003056054142271029322) (lf 5973385241) (lf 5973385241)) (lf 3187075)) (node (node (lf 57727112241161) (lf 9076897037348888281096) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 9224110711864247484442) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8523604055) (lf 3424565))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686383) (lf 111060070252556) (lf 16174686383) (lf 16174686383)) (node (lf 121509793849485) (lf 9076599816266155704358) (lf 121509793849485) (lf 121509793849485)) (lf 15503843503)) (node (node (lf 114908697059469) (lf 1117012562409111587) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825639465) (lf 107761669537806) (lf 3825639465) (lf 3825639465)) (node (lf 1744981) (lf 9002902928456405270596) (lf 1744981) (lf 1744981)) (lf 136905775325369)) (node (node (lf 1302559) (lf 6567788562548890320904) (lf 1302559) (lf 1302559)) (node (lf 12819325111) (lf 108863597101106) (lf 12819325111) (lf 12819325111)) (node (lf 52232909905995) (lf 137454523727976) (lf 52232909905995) (lf 52232909905995)) (lf 3211529)) (node (node (lf 101716168319113) (lf 84671790792716) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486430125394151096454) (lf 7453367395972985421850) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1827037) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3227987) (lf 1597573) (lf 1597573)) (node (lf 1351112876781576228) (lf 84671790792716) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 128107132035271) (lf 9224470999834437779482) (lf 128107132035271) (lf 128107132035271)) (lf 16443547845)) (node (node (lf 81000833945388945089052676) (lf 900799095143686160) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1089973376486105234) (lf 107761669537806) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 122609439695047) (lf 115459861659686) (lf 122609439695047) (lf 122609439695047)) (lf 16846315731)) (node (node (lf 14295474329) (lf 9002641686692668473352) (lf 14295474329) (lf 14295474329)) (node (lf 67623924949019) (lf 9224317870850037137422) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832804037) (lf 137452107808836) (lf 14832804037) (lf 14832804037)) (lf 138005018534075)) (node (node (lf 99517413531813) (lf 9002893888271801679880) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 134153707094086) (lf 565315) (lf 565315)) (lf 138003407855819) (lf 3178789))) (node (node (node (lf 1155205) (lf 3162467) (lf 1155205) (lf 1155205)) (node (lf 1360121175480778766) (lf 8560036924712169029644) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 8560262142083443753096) (lf 107763145932836) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 66528037642281)) (node (node (lf 43433863553039) (lf 981891932425502760) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443154611) (lf 9002704740385986658318) (lf 16443154611) (lf 16443154611)) (node (lf 7583965261) (lf 7748524321546269409330) (lf 7583965261) (lf 7583965261)) (lf 9150688575524852891828)) (node (node (lf 118759605084296) (lf 84671522357256) (lf 118759605084296) (lf 118759605084296)) (node (lf 16845856923) (lf 115459056353306) (lf 16845856923) (lf 16845856923)) (node (lf 135804653068487) (lf 134153707094086) (lf 135804653068487) (lf 135804653068487)) (lf 1720444884831944766)) (node (node (lf 127005338443943) (lf 8560235080896750436360) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953868503918561476612) (lf 135255500439656) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 14832853197) (lf 3359023))) (node (node (node (lf 40134926082057) (lf 3539313) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719401) (lf 107761535320076) (lf 3288719401) (lf 3288719401)) (node (lf 981897982156300482) (lf 9224317882944665042980) (lf 981897982156300482) (lf 981897982156300482)) (lf 9150666052579048063144)) (node (node (lf 783713206245908614) (lf 981894675969933347) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802102669479) (lf 7231925395697705566222) (lf 135802102669479) (lf 135802102669479)) (node (lf 12470404365078758056002) (lf 9224317890641246437426) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 9372063017957968232630)) (node (node (lf 981886983952621714) (lf 8559982879317617229832) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685058205) (lf 137449960325156) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 135253487173706) (lf 14564384969) (lf 14564384969)) (lf 3252619)) (node (node (lf 89464347790445215167578120) (lf 6051171644292049518604) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 12027664488512367419458) (lf 7453232287984164061210) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 14967070935) (lf 3522875))) (node (node (node (lf 7379454317793297612932) (lf 3187075) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879653521) (lf 8560235083095773691916) (lf 11879653521) (lf 11879653521)) (node (lf 8117504253868195217548) (lf 107763280150566) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 131956832059566)) (node (node (lf 114908697043081) (lf 1117024657037197379) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639513) (lf 7453376396575170412558) (lf 8120639513) (lf 8120639513)) (node (lf 64327672045651) (lf 8560199085085080240196) (lf 64327672045651) (lf 64327672045651)) (lf 1121531563521802424)) (node (node (lf 122606218076303) (lf 9002758780282980319240) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292335) (lf 1458226) (lf 12819292335) (lf 12819292335)) (node (lf 50033349713947) (lf 137455329034356) (lf 50033349713947) (lf 50033349713947)) (lf 3244301)) (node (node (lf 128105521160329) (lf 107761535320076) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453701) (lf 7453376403172240179226) (lf 44535120453701) (lf 44535120453701)) (lf 1810641) (lf 3260743)))) (node (node (node (node (lf 106662426886276) (lf 3391829) (lf 106662426886276) (lf 106662426886276)) (node (lf 12684992677) (lf 6567779557548658819084) (lf 12684992677) (lf 12684992677)) (node (lf 128106595147913) (lf 7748380198661611896868) (lf 128106595147913) (lf 128106595147913)) (lf 1908967)) (node (node (lf 95118293082253) (lf 1116971880478695440) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538661834789) (lf 127552879132686) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609439694991) (lf 134151559610406) (lf 122609439694991) (lf 122609439694991)) (lf 2007157)) (node (node (lf 810733705035399300) (lf 5682236760618164142088) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 103916399648923) (lf 9224416950041839468558) (lf 103916399648923) (lf 103916399648923)) (node (lf 1761367) (lf 8560199086184591867974) (lf 1761367) (lf 1761367)) (lf 1135045111048782010)) (node (node (lf 810742502202318980) (lf 7748524298456525225992) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1614019) (lf 127556905664586) (lf 1614019) (lf 1614019)) (lf 9224371956933029675210) (lf 3309861))) (node (node (node (lf 1613957) (lf 3309923) (lf 1613957) (lf 1613957)) (node (lf 11879702695) (lf 7305712370893166362636) (lf 11879702695) (lf 11879702695)) (node (lf 58829979623499) (lf 7748524313849688014884) (lf 58829979623499) (lf 58829979623499)) (lf 1621357445551554600)) (node (node (lf 9961593105863934074890) (lf 981879282806915107) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12685058213) (lf 7231862345302922264590) (lf 12685058213) (lf 12685058213)) (node (lf 14027448525) (lf 9076689894855773044786) (lf 14027448525) (lf 14027448525)) (lf 69827109511223)) (node (node (lf 10404369013426366930954) (lf 107761266884616) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8389107771) (lf 135250265948186) (lf 8389107771) (lf 8389107771)) (node (lf 1108004270019068102) (lf 9224471024023693590598) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 17114816735)) (node (node (lf 1035927981128999046) (lf 9224317867551502254088) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125908377215173) (lf 2048122) (lf 125908377215173) (lf 125908377215173)) (lf 16980353237) (lf 3506479))) (node (node (node (lf 84122371432583) (lf 3342709) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288702993) (lf 7748524300655548481548) (lf 3288702993) (lf 3288702993)) (node (lf 1679437) (lf 9076897052742051069988) (lf 1679437) (lf 1679437)) (lf 9150666052578913616040)) (node (node (lf 927837191354310790) (lf 981896874993221667) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 855785096552530086) (lf 8560090969007209201678) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 120410953392339) (lf 134152364916786) (lf 120410953392339) (lf 120410953392339)) (lf 2039929)) (node (node (lf 10537361549) (lf 9224065665972369047560) (lf 10537361549) (lf 10537361549)) (node (lf 16980091037) (lf 111061815083046) (lf 16980091037) (lf 16980091037)) (node (lf 16711885013) (lf 9076843034835289964626) (lf 16711885013) (lf 16711885013)) (lf 3326211)) (node (node (lf 128104447402149) (lf 7305550241306580729868) (lf 128104447402149) (lf 128104447402149)) (node (lf 118211393167559) (lf 7231925402294775332890) (lf 118211393167559) (lf 118211393167559)) (lf 14967038159) (lf 3440961))) (node (node (node (lf 1812045835) (lf 3416479) (lf 1812045835) (lf 1812045835)) (node (lf 32439284441139) (lf 127552744914956) (lf 32439284441139) (lf 32439284441139)) (node (lf 990906280989720716) (lf 7453376409769309945894) (lf 990906280989720716) (lf 990906280989720716)) (lf 202317723467824)) (node (node (lf 936845489248239752) (lf 5239505895649074839560) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16711622839) (lf 9076689875064563744782) (lf 16711622839) (lf 16711622839)) (node (lf 134704738771155) (lf 9224281871739832057924) (lf 134704738771155) (lf 134704738771155)) (lf 69827377979483)) (node (node (lf 999903581552459918) (lf 7453286321284087955464) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325167) (lf 108864805060676) (lf 17114325167) (lf 17114325167)) (lf 121510733439179) (lf 3490065)) (node (node (lf 8560118005452542083208) (lf 127552744914956) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874311) (lf 9002902905366661087258) (lf 57729796874311) (lf 57729796874311)) (lf 876579) (lf 3457353)))) (node (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 7748371178268217606156) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502109321) (lf 7231925407792333471780) (lf 119310502109321) (lf 119310502109321)) (lf 2023655)) (node (node (lf 774704907479523460) (lf 981870486713819164) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101716973740197) (lf 137448483930126) (lf 101716973740197) (lf 101716973740197)) (node (lf 13893165199) (lf 7453367409167124955186) (lf 13893165199) (lf 13893165199)) (lf 68727329169461)) (node (node (lf 954862087519223940) (lf 7305550239107557474312) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12819325107) (lf 9076897040647423164430) (lf 12819325107) (lf 12819325107)) (node (lf 12618104422856315822162) (lf 9224281872839343685702) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 1711436585662906428)) (node (node (lf 1026919682631049348) (lf 9076689871766028861448) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1613893) (lf 137452510462026) (lf 1613893) (lf 1613893)) (lf 9224362949183415074970) (lf 3227943))) (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (node (lf 12819226767) (lf 97865930522636) (lf 12819226767) (lf 12819226767)) (node (lf 58829174300683) (lf 7748542328248197529636) (lf 58829174300683) (lf 58829174300683)) (lf 132506789388457)) (node (node (lf 113809185431687) (lf 981880382318559267) (lf 113809185431687) (lf 113809185431687)) (node (lf 1499191) (lf 6567788565847425204238) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 111062620389426) (lf 14027432137) (lf 14027432137)) (lf 1684412239320891446)) (node (node (lf 120407060603027) (lf 127552476479496) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094009373) (lf 107763145932836) (lf 4094009373) (lf 4094009373)) (node (lf 5973401673) (lf 9002956974950468698186) (lf 5973401673) (lf 5973401673)) (lf 17114783935)) (node (node (lf 22542605918217) (lf 9224416946743304585224) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840311429) (lf 6125057707475405668378) (lf 125907840311429) (lf 125907840311429)) (lf 16980353181) (lf 3277107))) (node (node (node (lf 110511187370119) (lf 3309943) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583703057) (lf 9076689873965052117004) (lf 7583703057) (lf 7583703057)) (node (lf 114912724082885) (lf 7453286337776762372134) (lf 114912724082885) (lf 114912724082885)) (lf 17114734767)) (node (node (lf 10035389090457605750796) (lf 981897981551394894) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1107989974220161190) (lf 7305793436785970806798) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8043744303020015894674) (lf 9224480020227832070194) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 136905775554777)) (node (node (lf 121506572230797) (lf 7305649318299359805448) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341883) (lf 134151559610406) (lf 8523341883) (lf 8523341883)) (node (lf 16711884953) (lf 9076897078030818508882) (lf 16711884953) (lf 16711884953)) (lf 3514795)) (node (node (lf 128105521160359) (lf 78074720927756) (lf 128105521160359) (lf 128105521160359)) (node (lf 127008023109831) (lf 97866870046746) (lf 127008023109831) (lf 127008023109831)) (lf 14966972575) (lf 3547567))) (node (node (node (lf 5033385995) (lf 3383707) (lf 5033385995) (lf 5033385995)) (node (lf 102816619602099) (lf 137448349712396) (lf 102816619602099) (lf 102816619602099)) (node (lf 43435743043599) (lf 9002902911963730853926) (lf 43435743043599) (lf 43435743043599)) (lf 132506722107568)) (node (node (lf 12013756563) (lf 6124949611188743929864) (lf 12013756563) (lf 12013756563)) (node (lf 12416524441) (lf 111060204470286) (lf 12416524441) (lf 12416524441)) (node (lf 14832804051) (lf 9076743947946906239044) (lf 14832804051) (lf 14832804051)) (lf 13946297033705294348346)) (node (node (lf 417827) (lf 9002812823478508863496) (lf 417827) (lf 417827)) (node (lf 1564861) (lf 1605700) (lf 1564861) (lf 1564861)) (lf 121510733373595) (lf 3244315)) (node (node (lf 12483674284) (lf 137448349712396) (lf 12483674284) (lf 12483674284)) (node (lf 57729796874249) (lf 115459056353306) (lf 57729796874249) (lf 57729796874249)) (lf 1876163) (lf 3293515))))) (node (node (node (node (node (lf 1161964990027087876) (lf 3490127) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 1417261) (lf 7305604284502109274124) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 9224416956638909235226) (lf 119310502125765) (lf 119310502125765)) (lf 16443580645)) (node (node (lf 42333143965709) (lf 756683904920084496) (lf 42333143965709) (lf 42333143965709)) (node (lf 837769598330101906) (lf 90169483231246) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 114912858300559) (lf 9076707902657212792870) (lf 114912858300559) (lf 114912858300559)) (lf 16846348531)) (node (node (lf 14295441555) (lf 7748263089678137262088) (lf 14295441555) (lf 14295441555)) (node (lf 33539064487963) (lf 115458251046926) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564368581) (lf 9224416979728653418564) (lf 14564368581) (lf 14564368581)) (lf 140204578857179)) (node (node (lf 10773096719422698307588) (lf 7748515291257270468616) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1515697) (lf 115462009143366) (lf 1515697) (lf 1515697)) (lf 138003676356811) (lf 3440927))) (node (node (node (lf 1122437) (lf 3490145) (lf 1122437) (lf 1122437)) (node (lf 1360121175547961382) (lf 7231871351402665394188) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 8560226109437932765320) (lf 7305793448880598712356) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15503777959)) (node (node (lf 43431850270731) (lf 981891931754414110) (lf 43431850270731) (lf 43431850270731)) (node (lf 134702859460787) (lf 7748326143371455447054) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436465225) (lf 9076680887656518287410) (lf 5436465225) (lf 5436465225)) (lf 9298276040563618513108)) (node (node (lf 14563877001) (lf 9002650693891923230728) (lf 14563877001) (lf 14563877001)) (node (lf 12550824091) (lf 107762474844186) (lf 12550824091) (lf 12550824091)) (node (lf 122609976631495) (lf 127556637229126) (lf 122609976631495) (lf 122609976631495)) (lf 139104999932092)) (node (node (lf 1324087980348203042) (lf 9002920909869565952008) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 97926090784102505085681668) (lf 137453047332946) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 6241820749) (lf 3506473))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 11745419407) (lf 7453367388276404027404) (lf 11745419407) (lf 11745419407)) (node (lf 99740291233316286277107722) (lf 8560235096289913225252) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 132506789159081)) (node (node (lf 113810124955783) (lf 981884780365135907) (lf 113810124955783) (lf 113810124955783)) (node (lf 11437260579666835947558) (lf 91268994875406) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 16174948497) (lf 115460666966066) (lf 16174948497) (lf 16174948497)) (lf 140204310192311)) (node (node (lf 981871590655615122) (lf 6567734519353361776648) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685107357) (lf 1343524) (lf 12685107357) (lf 12685107357)) (node (lf 8120901705) (lf 9076843030437243453514) (lf 8120901705) (lf 8120901705)) (lf 3195139)) (node (node (lf 57727112224777) (lf 9224479997138087886856) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 6567788572444494970906) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 6376054815) (lf 3424567))) (node (node (node (lf 6198790635083801870468) (lf 3473785) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686313) (lf 9002920912068589207564) (lf 11879686313) (lf 11879686313)) (node (lf 114912724033677) (lf 7305793449980110340134) (lf 114912724033677) (lf 114912724033677)) (lf 17114456239)) (node (node (lf 97316511015049) (lf 1135026961187029027) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639449) (lf 9002893891570336563214) (lf 3825639449) (lf 3825639449)) (node (lf 48933972369477) (lf 9076689904751377694788) (lf 48933972369477) (lf 48933972369477)) (lf 136905641238745)) (node (node (lf 1288081174635470874) (lf 7231871349203642138632) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 12819325103) (lf 111062620389426) (lf 12819325103) (lf 12819325103)) (node (lf 52232909905947) (lf 9076897090125446414440) (lf 52232909905947) (lf 52232909905947)) (lf 3293449)) (node (node (lf 128105521160357) (lf 90169349013516) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466154191170060422) (lf 7748515301152875118618) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1827033) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 1204359) (lf 1204359)) (node (lf 1351112876781576204) (lf 9002704739286475030540) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 114912455614601) (lf 7231871364596804927524) (lf 114912455614601) (lf 114912455614601)) (lf 16443547813)) (node (node (lf 81000834017446539126980612) (lf 981863889644052496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1089973376620322962) (lf 108861181181966) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 13893198023) (lf 9002956955159259398182) (lf 13893198023) (lf 13893198023)) (lf 16846315699)) (node (node (lf 14295670937) (lf 9076428662987640897544) (lf 14295670937) (lf 14295670937)) (node (lf 11584834534455804051482) (lf 127552879132686) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16443482325) (lf 9076897070334237114436) (lf 16443482325) (lf 16443482325)) (lf 1144052860663513306)) (node (node (lf 95119098552453) (lf 9076680864566774104072) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 135253218738246) (lf 581699) (lf 581699)) (lf 120410684874907) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3195235) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 91268860657676) (lf 11879702695) (lf 11879702695)) (node (lf 1663051) (lf 9076680879959936892964) (lf 1663051) (lf 1663051)) (lf 62129453998121)) (node (node (lf 43432789794827) (lf 1080956277062393896) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416622757) (lf 9076491716680959082510) (lf 12416622757) (lf 12416622757)) (node (lf 7583965257) (lf 8560181060790966075442) (lf 7583965257) (lf 7583965257)) (lf 9298262528114529304756)) (node (node (lf 1269787) (lf 90169080578056) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 127553684439066) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798002144061571270) (lf 135253218738246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1720444884563509310)) (node (node (lf 819750800968704134) (lf 115457848393736) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 117111747322053) (lf 137454523727976) (lf 117111747322053) (lf 117111747322053)) (lf 16980353243) (lf 3408175))) (node (node (node (lf 9740061028098951421956) (lf 3178869) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 3288719377) (lf 9076680866765797359628) (lf 3288719377) (lf 3288719377)) (node (lf 113263389532354) (lf 127554355527716) (lf 113263389532354) (lf 113263389532354)) (lf 8855486620552901755048)) (node (node (lf 927828394321764486) (lf 1080973869248479299) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105015642841255) (lf 7305712371992677990414) (lf 105015642841255) (lf 105015642841255)) (node (lf 1522263958689046594) (lf 127555295051826) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 9150697582724241866934)) (node (node (lf 1286173) (lf 84671522357256) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 97867675353126) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 9076897073632771997770) (lf 16711885015) (lf 16711885015)) (lf 3260675)) (node (node (lf 97318121824421) (lf 6124958620587021942796) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468216364308684866) (lf 7748380193164053757978) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 14967070927) (lf 3350935))) (node (node (node (lf 7379454317793767399558) (lf 3219847) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16174686377) (lf 115458116829196) (lf 16174686377) (lf 16174686377)) (node (lf 936861435992506508) (lf 9002893904764476096550) (lf 936861435992506508) (lf 936861435992506508)) (lf 139654084542638)) (node (node (lf 792713258540826760) (lf 6420178585559972954128) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12416639157) (lf 7748524301755060109326) (lf 12416639157) (lf 12416639157)) (node (lf 64327135158341) (lf 111063828348996) (lf 64327135158341) (lf 64327135158341)) (lf 1121531562716496056)) (node (node (lf 104464276209806) (lf 9076545756577952743432) (lf 104464276209806) (lf 104464276209806)) (node (lf 12819292319) (lf 134152364916786) (lf 12819292319) (lf 12819292319)) (node (lf 67626072694811) (lf 137455463252086) (lf 67626072694811) (lf 67626072694811)) (lf 3211535)) (node (node (lf 6789194545579406164104) (lf 108861046964236) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933166964805) (lf 7748524308352129875994) (lf 48933166964805) (lf 48933166964805)) (lf 1777873) (lf 3293511)))) (node (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 11611185293) (lf 7231862344203410636812) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035269) (lf 91270471270436) (lf 128107132035269) (lf 128107132035269)) (lf 16577798375)) (node (node (lf 112710479126669) (lf 1134986279256350736) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412517) (lf 1163278) (lf 64324987412517) (lf 64324987412517)) (node (lf 13893197967) (lf 135251071254566) (lf 13893197967) (lf 13893197967)) (lf 68727597867093)) (node (node (lf 954848893111255172) (lf 6051171642093026263048) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 138001394393267) (lf 134149948997646) (lf 138001394393267) (lf 138001394393267)) (node (lf 48934106587207) (lf 111063962566726) (lf 48934106587207) (lf 48934106587207)) (lf 1144052310303523002)) (node (node (lf 1026919682631073957) (lf 8560181037701221892104) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1630403) (lf 1654858) (lf 1630403) (lf 1630403)) (lf 8191345281055680184474) (lf 3326245))) (node (node (node (lf 13221798021) (lf 3342691) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 7453286323483111211020) (lf 12819226791) (lf 12819226791)) (node (lf 50032947060747) (lf 8560181053094384680996) (lf 50032947060747) (lf 50032947060747)) (lf 1621361843598065704)) (node (node (lf 9961593105864873598986) (lf 981891932693938220) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16443220149) (lf 7748371179367729233934) (lf 16443220149) (lf 16443220149)) (node (lf 14027448521) (lf 9224263847445717893170) (lf 14027448521) (lf 14027448521)) (lf 66528440148023)) (node (node (lf 10404369013426501148682) (lf 108860778528776) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094074925) (lf 137449289236506) (lf 4094074925) (lf 4094074925)) (node (lf 1108007568621101254) (lf 9224480031222948347974) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 17114816703)) (node (node (lf 1035927981531652230) (lf 127552476479496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125907571875973) (lf 135256305746036) (lf 125907571875973) (lf 125907571875973)) (lf 14832803997) (lf 3162419))) (node (node (node (lf 92918464454791) (lf 3211639) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583703085) (lf 8560181039900245147660) (lf 7583703085) (lf 7583703085)) (node (lf 42336231399437) (lf 9224480012531250675748) (lf 42336231399437) (lf 42336231399437)) (lf 8255266891)) (node (node (lf 9346855575561) (lf 1117004865827602467) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974287311026) (lf 97866064740366) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 118211795902611) (lf 135251876560946) (lf 118211795902611) (lf 118211795902611)) (lf 66528440393833)) (node (node (lf 12684861595) (lf 6125057697579801018376) (lf 12684861595) (lf 12684861595)) (node (lf 4228341815) (lf 115459861659686) (lf 4228341815) (lf 4228341815)) (node (lf 14564368537) (lf 134154512400466) (lf 14564368537) (lf 14564368537)) (lf 3350935)) (node (node (lf 97318121824393) (lf 7453124193896525578252) (lf 97318121824393) (lf 97318121824393)) (node (lf 113812943986823) (lf 7305712378589747757082) (lf 113812943986823) (lf 113812943986823)) (lf 17114587351) (lf 3473729))) (node (node (node (lf 5033271307) (lf 3506557) (lf 5033271307) (lf 5033271307)) (node (lf 1378131176279400482) (lf 9076842996352382992396) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1695823) (lf 7748524314949199642662) (lf 1695823) (lf 1695823)) (lf 16175145169)) (node (node (lf 1269907) (lf 76974940848136) (lf 1269907) (lf 1269907)) (node (lf 12416622761) (lf 9224263827654508593166) (lf 12416622761) (lf 12416622761)) (node (lf 14564368595) (lf 8560235113882099269700) (lf 14564368595) (lf 14564368595)) (lf 69827377979451)) (node (node (lf 122058542669966) (lf 7748434226463977652232) (lf 122058542669966) (lf 122058542669966)) (node (lf 17114325151) (lf 111063828348996) (lf 17114325151) (lf 17114325151)) (lf 138003542139091) (lf 3408153)) (node (node (lf 8560118009301034123400) (lf 1146892) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57730333745223) (lf 9076689881661633511450) (lf 57730333745223) (lf 57730333745223)) (lf 194620672196642) (lf 3162443)))) (node (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 846773498580074636) (lf 8560027917512914272268) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 128106595131529) (lf 7305712384087305895972) (lf 128106595131529) (lf 128106595131529)) (lf 1892551)) (node (node (lf 918820095555379332) (lf 1116978477548199964) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416622771) (lf 6051225688587089690638) (lf 12416622771) (lf 12416622771)) (node (lf 14966972559) (lf 7748515314347014651954) (lf 14966972559) (lf 14966972559)) (lf 1675405039931916340)) (node (node (lf 954862087519273092) (lf 7453124191697502322696) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 105015911276699) (lf 9224470993237368012814) (lf 105015911276699) (lf 105015911276699)) (node (lf 12618104422856315822150) (lf 115462009143366) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 139105067245789)) (node (node (lf 1368103) (lf 9224263824355973709832) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 127557442535506) (lf 46734412161093) (lf 46734412161093)) (lf 9224371956382669815962) (lf 3260711))) (node (node (node (lf 11208351879) (lf 3342697) (lf 11208351879) (lf 11208351879)) (node (lf 1564847) (lf 9002812825677532119052) (lf 1564847) (lf 1564847)) (node (lf 58829979607051) (lf 8560199067492894195748) (lf 58829979607051) (lf 58829979607051)) (lf 136904835899593)) (node (node (lf 96217938927759) (lf 981891932828155950) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772796967) (lf 7231871352502177021966) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948557) (lf 9002920932959310135346) (lf 16174948557) (lf 16174948557)) (lf 1684415537855774774)) (node (node (lf 120409073885339) (lf 1114120) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107757) (lf 108862657576996) (lf 8389107757) (lf 8389107757)) (node (lf 8120901719) (lf 9076743951245441122378) (lf 8120901719) (lf 8120901719)) (lf 140204310257855)) (node (node (lf 57727112241189) (lf 134149546344456) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 7305649328194964455450) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1826911) (lf 3309875))) (node (node (node (lf 110510650499205) (lf 3342711) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702701) (lf 9224263826554996965388) (lf 11879702701) (lf 11879702701)) (node (lf 114912724082829) (lf 7748434242956652068902) (lf 114912724082829) (lf 114912724082829)) (lf 16174932143)) (node (node (lf 10035389090457605750792) (lf 981902372551442467) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1515577) (lf 7453367389375915655182) (lf 1515577) (lf 1515577)) (node (lf 8929188018558074372242) (lf 7453376426261984362564) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 136905775554745)) (node (node (lf 12684861581) (lf 7453223270889304653832) (lf 12684861581) (lf 12684861581)) (node (lf 4228309039) (lf 135251071254566) (lf 4228309039) (lf 4228309039)) (node (lf 9150562459341049888920) (lf 9224471030620763357266) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3547567)) (node (node (lf 128104447402121) (lf 9002650696090946486284) (lf 128104447402121) (lf 128104447402121)) (node (lf 118211393151111) (lf 9002812833374113513498) (lf 118211393151111) (lf 118211393151111)) (lf 17114587295) (lf 3178821))) (node (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 133603213615283) (lf 9076897039547911536652) (lf 133603213615283) (lf 133603213615283)) (node (lf 52232104501263) (lf 9076689888258703278118) (lf 52232104501263) (lf 52232104501263)) (lf 16577896691)) (node (node (lf 14161240211) (lf 6567671468958578475016) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 9002920913168100835342) (lf 16711622825) (lf 16711622825)) (node (lf 134704470319301) (lf 9224317900536851087428) (lf 134704470319301) (lf 134704470319301)) (lf 13946306040904549089338)) (node (node (lf 1351717) (lf 9076599799773481287688) (lf 1351717) (lf 1351717)) (node (lf 1564857) (lf 134153572876356) (lf 1564857) (lf 1564857)) (lf 138003542139035) (lf 3277083)) (node (node (lf 12483674284) (lf 6051225687487578062860) (lf 12483674284) (lf 12483674284)) (node (lf 99135164195684672269221896) (lf 9002956948562189631514) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1990887) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p36501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c35e4ed18b1e114a767c21708e9216e421885a9b7705e46dd4873908621ca766c327051d09ee0be827a879f0e3c1e74ecb806e0662764c093043d373e1c78dcf1ae5375e1c78dd71ae53b1e6ba87e09b1f05f46c74ec588ee37c20d3c38f02f6069a3a8c5f7000e1d4441a4ec384421d22760c38f07a61fae00387eb10de1d1a3cdc79b034920de41b85f69d7f00a400a4ddb8072371a6c0c6010bf200c41e1483190623602038c17b1bb501be038800900dd3af613480f09d77049408d4429898e09c40794427884e17bc2144eb986aa1c9a722c4b51c893ade25e85ad0be139fe26280f0823f00ac3048e7e8233047c00581189d6b17942f484709d6715342ea8eb1896e17c2729c0331ca53abe341839b01f6140c27047a38f460692756c47107813aae11c82049d531864747c4091d1d3a9e231809e8eeb20a43ba487784ba12cc06e471d8cfe181c31cc6170c0916a631c860482a716a40a988770e393a961cb802b08160f0a43bc8770f0720a43c14ea38cfe1812750c60d0c091e2e1cb849108a51d7e3af878a9d3f102c0354e9d8c3e19a274dc03500293a6613e832e878b18441e24e978202005274ac02d042e0662749c02d0fe93a4601680149d1f182432547598eb20dea3bdc21704011d76434875d0ef53a3601f801482a70d040a9477381f6137a3adc5e301ba20943ad87728f0b21f43c24e8b804e00ec6e84e61806a398242bc86f10ad1d3e3a780069d13183c3544e87804e005213bc17b04ed39e61ca8e789d0b005407b85989d07183c0cd4e798a2239e2740c32f04091dee3bd81229cff107c1e14d7b847206ca423cd7b0bed1ea642387a89093183c15c8db0905b20b42fb47f581ee005232ac75b1091194e32a85f90ca51ac642587f48d571ac42fd86aa9cfb00a46be4e7b8bfe192a73cc60d1cef00d41e34e75847606da739cd850fd139c601e80149cdf1e543f2c81f0fc91f7e2fb87df10da20b2736c68f065603f41474e6b872201ec2224e6989a6203e003880f10861d3a733c61d0cd1373630f83e88ec721b43b141a78f36069a3d1c7a31b9a0f42732c0ff00291f562ed85f08eb31d643ea43e9872e0fa2727c4bd1c9d04ee09d80149cc707ec0504e618c120f1a72fc34706a2080a413c5e3104e13c272ec39b0a61396e2d88e4c9cb30d1c71cc3650711218e1b681a91c72218a72bce430b2d3956308819a9ca7182c0cd4e5183f60272727c3af084939362e785f09c970e5425b85cf1c8e38ec2f8844b0aa60f1a724c4c30cf9391e2d585ad078d391622584a08fa71f4c1bd4e3b896e38ec2f84e4389ba137c346859a9c83112c2384e3f872a0f12715ce2b06f538f60c681f89c77101c25046d181ee0452366c6cd0bfe1b4271cc2db1c6f1a2c1464e358c060052719c6870d91218e0d482d48eb31d644314e3190ea1ea243dc5bb0136058a413c823102b21d440a48218eba209c2f147618bc620843b0887b0e5d38be2f384a09c5b0f5c02248039052200a715c7d11c5321f443d4e278896165a712cc4d0ada31123e1c37b0f8621d43e94e238ab21bba710c36506ce38160218e048efb21643be4e1f8c120f1270ec23704090c8619082cf0d1e0a3a70dc36504091f1643287c49c331a1c3024e178d02181270ac18d1c270d2c15d4e118c361812707c34b04ce0e22706c553097a0ebc2164e0b8b721ca2704c7370cd5381e15781d1033537961ca8de49c0b189c0db4e0385520a32700c6210c0937fe2ab812c9bfb18840d84dfb8d1e18126fcc55b025937de1b4816e9beb011400a4df38ff620323cec61d0c091dc605b879d10b21dc26f8c39908a537be22a809e9bdb1cc430e86d29bd703ec00a4de9872e123c2294de7865208121f0c39707c117262e4872e9bcb1404270484790ea211a438c85910e1378e1ca840907c1378610b809c9bbf183c3024ddd8d16181240bc87d102d376e3cd81a2905f20bc2fb4dd98c3a1b3a6ebcdc9079d1fbe40f87ee8e971d2c0034dd58f1a1e626e9c165026d374607c80148ea7001c3a8c7530ea11d5e3ab87a29b9f1e8c1e98dcd8eae1fc26e5c3931b851dbe437876e8e9305ec3a481a69b931fbc40f87a09b8f00ac00a4dc58726146c6e1c3d309a637063f5886f10151fee42c87fa9b7f0eb43a2c7df0e8a1d0e3a180069b7b085c0ce4dbb8046062a6cdc17b1b351e5e3ab87969b730e640188463078d13461c984d09b6f36144044d7f800e35fc0c54db5858a146c6d64811903e2042419c5f709a220cc6d9c843101d36c6019819c9b5f1024325479b8bee1e6c437882e9b5b0e4c269827b1b57204440f87be9b5306fc0d24da782f60b146c7c5f71b1e09ea6d2c03100291d263cd87490f7209ea6d1c0330239368602d812c9b3f00cc00a4d9d9aea1ee213bc2770f721d243cd81a49b370b1413d4d99906617da6c8c0fb1b21365e3db878d90da1e326cacd931b1e17da6c9c29704f11dae436876a9b2300d4280811c9b1f20cc3dec8430f79363622380070ff621643a54d8b81c200e4068474d8e9a11223fec81f0ff936263a684469b0f010400a474d8e9a1fea3fccd790ff11fde3fb8d8590da1f7a6c1c101051d36061c885f69aff1e3443687429afb00e400a4d7b905e35e643787ea8e9b1d346bbc8310bed35d6437879a9ae705ec0d34d7182fa09da266c3930999) (ReplayFast.packedGroup 6 0x1382802c2bd0369400e32486aca0030b140d24fff81f61a346f24ffd8a2a3fee27284de9ff30aa47d14ff78c2a18127fac51509ca136a7f9c59101fe3e027f8c4b90cf939961cd8e649fdf05cc06a4fed86963fae12f83889fd3187c1f24fad8e2e1c442d78fac9fcf1b5c31b4fe5858a06827f1c2c51ae13f8601b86111f9a09bc1e18fdf897e19f2792c68f05463c927eec4ef16b93f6e148819a90630b140d281b91062066a7e7c61b1f9d3f6607c8b689faf03e46564fd587e625327e9c51b07a13f4625c83e49f9f07540d94e2b9c561cb2780cd770bee1fec4088f009f9b00dc3088e4904de09ac0cc4fcb83ce0ac61588e829f9313947e3c56109a13f162608ebc9f87133c7e0c3eb0a2a0f9a7dfc51507a5255e00e89569f7b010c0208ac49f77009400a4fb98a2a140426f4fb7870207e27b0c41f1ec13ed634684e109be14847c54fb389123d9a7d8c7170e1e0d243944faf8352194a7d6c34f0e513eae17a86ec9f53122420683e49f4f1a3427084df0782160c7c64fa58d1a1dca7d1c10105193e861d48e6f030d368623e8da09e1f11541e042dd89c2136c00585151e1d0b6616e837f05b136866d083ce9f3f07140d24f9d8c1210241e14f9b81f613f42704f998d1a03ec280877309c20f0429084051f15383e1f58e0e9f2f0b145454f958a02387a7c9c2ff0dd93e462018f8f8d621f627c2cf8509c13e362a685369f1715dc2c185f09f131e347814f8789fe137c7c2c00b078d3e0e07d84e29f031a342714f7f81c602723a2c74507513df623e8f7b8fde0f4a418c2911ae1111622287fb10613de62248f779be613427bac7ef07a13dce01a8e1e9ee31cac35f4f6f8d02181c3024f6d883e387a7b5c4e509a11fde3fb83a89ed300ac2058e3e9ecf10141f24f658c3210241f24f63806a0f02781c1bd1e053d860158e1e9ebf12d41e14f518c323d427aec01b0ea53d6e0208a8c9eaf0fac7ab4f5990b6213a7abc4e51c3d3d563fc84489e1311dc7844f53806a0f0a7a8c40907cd211e42383d09e9f115427283c69e9b0f0c2a58f4b8b6617c27a4c54f0dd93d1e2b084d29e8b0e5430486049e87009c0364f418fee111279fc0230036259a79ec2971ae13cee1f584e51c7d3ce635e863103493c9e1f58f271c7d3cde1f883d09e6b0fe41e84f3387f6252a798c1d303293cbe36b869e9e5b1fe41e94f2b87a237066e084ce9e531efc6b84f2789ca133a792c31705193c8e17882d68e431a0438b87150e6e1c841c44f21856207447414db58c2236d278fc4c101e53c762ae811a9e370ad40ce4f1983a20b5a78bc7350cd13c563108235039e06ca789c469078d3c461b781769e1f38fc1f583d09e1b0fcc1e84f0b925e007459e4f0789723c1a784c72b0ce1383e70783e49e0f09bc33e4f05838e3c0e00d81869e03218c2248eff8a2a11dc1f44efd8ada0f941f384770a2a11246f988629df70d4c394408f81ae00643a5876d011d3be614b8d711de3365c0c54ea1872a1a047504ebb90ae1af2756c3971d3f187c4364e8582aa028a721c611006e0f1a707c4770889377e07e828c9b6b00dc0ce4da1888a0fac22a83c290eb133c437cdb7075921b63408dde90cb03dc77848638ada134a42cc47d07a5214633a86550fb1213e35f84d30e56158438b484b8b5a3a12421c3951d592106178886290770e6c721483982f636d2414c2fd1b41207e0138eba900f00ac74f47dd85ee383a1d2c38d07490eb61c683ac874f0e341d343ab871a0eaa1d4c38d0751061e0bc8186879b0e3c1e643d1871e0f420c5c179031506260bc8188830b05e40c2444587221112223c391088d110e1c8844288830e442204449872211223e6c7dd0f991eae3ee87aa8f9f20a4403478990521e22003c7cf000d1f063e787c08f031f3c3c047698f9e1da23b3c81f0ecd200642588008f67212c3d947f390ca1fca3e3c8650f8d207643a881c8f9321d43e44835908621423bfc8430efd1db642c876c905721bc41d476590de1d92412c86d109d208e43688388cb3210432c45f7906a17da2f1c82b0bc51f6641285e28faf208c2f1437b8fb20dea3aac7d706f5001e3aa80068e8f1d1c00344cf8726133a269c39309a53bde1ca8da49b2705f46c9427982fa09e20d2c17b034906860bd81a0834705ec0d143d3871e0f4a77ac5d902ed39162e78e449d4f00c475343c5806e0f1273bc3951ced39861ca8e608ee70e6c3b94e47872a391a727c5531c9d37860178de09c3f0e5470f4e1585ee3852703c0331c0d0f0e1ca83c2889f0e6422743c1872a0f021e3c395078d137e1cd84de89bb0e6c26e44db8736136a1dfc395077d0f9e1cb83e687c70e5c1f143e5872e0f92270c39b09c1138e1cd84e2889b0e6422644518732114208fc395023d21ee1a8887a8f4b21943d24ef38e321c52778c15502951f463e8837a8fb70dec3ee87da9ddf187c24e804107d13bb607080a09dd703dc0a64da982f636a26e1c38f0a36370a43ec22104091e8e1c787a28f5b21f43d64ee980723a1a773cd790f1d1e8e0bd87a29dcb0c1410382029dc70c9c1024dad82fa36b26e1c56b1b85114e1cc845302860352770c239007e06da76fc3990c093b7619682049db70e6c3024ed582fa3b523b8c7711ae53b66089814a9daf0b543664ed5852e061275fc03d1d7d371e01d8dc69da7)) (q (ReplayFast.packedGroup 6 0x3a8a8e6c65f222219f27a0cf41040146ee2dc91baa397098c06180f0a3930fc41d451c789de443237dc67d0cd51bde37b86fb11cd47162e8870b0e81470e1ba836b040947061b68e1aa37f199c8dec7130e2e1a043945199806e18448cc51bba1ba45c439351b98bb646de1b88740a36b463422751b38cd246c633891af84ca19f28d6c5cd0be215342a583c4a3573acc2ea83c50a9617c28c6c0370c2246328d4c44f1be20f941f491458b9a4512451c457075102ae05680ab11453d0611f8203005e085c74a918f1e8206728d3c34307113de62b58f78a34b0cb48d1c6670e2546862b584d0a33f00248ccc203040206640ce9195068646628cbc55d02593d061a191968beb187c3364005800a000c2fa84571e820eb28cec32d0295466e101820123330d9c8cbc261071146560ce82f703313cbe157919290a713444298f2ea32700a40f2819aa3230fec1d4518f842e00bc74a82f70339463680c84972317392c22851898a9614da87fc04321fd461e06b8050a2f700a40e9917aa30b15643784247807e188412381b6914332bc1f98ca0912f22ec4508085112d460e0198194a30305ec0be8c62a2ff16b423a517d856a43628bdc1990696066a8bcc1d50c3606648bbc009036945d602183e8a2e70854101516fa2aa05f40bd916f18c545c61a48202a2df08ec8b5516d806645528b5c215040111ce2fc81b488df11cc2f6846e9e6300a47985169868e080a8b3c6cb0da6153c37851658ed21f9a8b1c3f3075145862a8812ca2bf00ec0ed81aea2bb0bdc08d515b8dae44068808636a2b30bc488f4df38ad637ca8abc3f1075544de11c803f0c4244dc755515582fa05e459d51538c363dba8a8c205068a08028a7c22f229b09ac100514b847608028a4c31902ae0512138c42904e219f431081df2051451e3108670a28b153475b4df3889237cc2695143847606ca8a0c23b1db944fe24c83e89dd70cb4775513d8636080a89dc461080e17c289cc627008644ba89bc1b3226b0804899c36522630bc488e512f83660bc41028365223f447c102512d8bba05da895c5d302ed44a611d8621224a43f4893c36902ed44962ee85df0ce1448e11b81fca2430864101511f8402447613383450711446e11c803f223318840d9511785e20e2288ac1d11c0e17e40d951139c3606ba888c2110401443e1ea84a0a21b44241d6510b9026133a884cdb709a1441e0de81a31f133e243cc51058d22137a881c3f10c6a0f3c880c7ef107943fe31383e4a1fb08ec10245f38bea17cc00c8746a1f717640b850f98a9643de2ea85f0a1eb187439886c89e0f19ac3388f07036543ce347828ca1e30da42e9814302e543be32b857108913b261348ec88e9b0e443a646b79aea35e41e886b7034939be0118e6ea1db1a3c14550eb81ea43a61318200a1cf1b0c7d550e58a9e1bba871c6151edd43861a5834507060df416b8fa30a651b1e2eb83710d8e1d0286fc20504020d14134821ea1bb0d4c39350db84e203d282dc1c50c6e416c0d246418aba154436645a98c8216a286cc15f21af00b408a50d58aba1bc2869c60b032d434620d865080d3049c20e8068a19f163422850cd8d0e1e72865c20106ce080a864c5ad0b661382863c0a3013e09a407950c58bd60584861c4fd2183047408b82f9025942fe232844ea17b2da42778b62a177146c1e650b98f7a364a85bc5611d8942d622a90b388ee113a858c305040942be039875290a7204442950ad8f8209e2855c477079d42a60dc819aa14f081c10050a588e200c423550a388ee19a243ac4ef10e9427684e83ac8e5b38a439650a181fe16440a3509f81c201a23c1c32d040505463c18150a13b05e43ef479b82f61e6a84dc1c503454266019819aa0cf112423b906707d1425e3f283aaa12b074c74a50938d0a1812848c0fb1bc93bb60128eeca11f15b4268508d80460ea2845c4ef0755422602181b4a10f3664842c7bd1ae139be1d58e6f2065420e0168dd0a1030884100507f852241f6016815501ee047283dc0fd064e053283cc0391cc941de3c68dbaa0eb00ec00a50738b1e1142838c463089d41be02183e6a0db1a34302506b807600a40e9806ca0c300a48305069872e1812833c51509a537ae01e83971bd5373e1628dce900f00f4403506580460eb2831c1bf034541860e981989f43008c7d0505f9b661342818d03104f141766ea81a2a0b71d5c41f4d898722362282cc2bd05220a2a743c03b1d0d3f6e0dc8fdaa0af00f47dd5055840e061a81fc179004640fa829cf471be11ae636b86b89bd7009c6f55051875239bc0c5504f8372081c819504d90e61bfa825c0790ea541161cb9044a09313bc2665047807a0f9a822c03d1d0d410e07b8ee8a0830404271503f8fbe0eaa81ec0f905193f067e08636a07715ac269503982c6045281bc12d023540d62258594a067008c0c3408f80e6023a818cdab09a140be3c78d75034940b63b487f0a057074c814c03b0365409e01083f10752409673983cea0470bd43775021819605da80fc163069a046a80ec5b7068e058a80dc5ab0b35380e34780f91c05406601b83c2a02f154c2a583e0a02b1a342c880ff09c11fae3f583cea0271b5c319501180660662807c26301e91af636a86bca01b2044269500b8a360f4a804c1d51f9e06d40cd82ef06da0b5a803c4e50ac2) (q (ReplayFast.packedGroup 6 0x1f477e4e6982fa39a28efc62323bd365603d91ec8eab05e46ca435786ae1d523bbc2550eed178e25385e2a35b05f4285447383a611ca84ec023213945be308916ea3570e548d6513b872a46aa862c40522753e6601690c49ebb00d47cc434182f23d720a9c34102a548fe1c7924ea27303f491f45f380e617ca034c03500d1444e11b9112a1d7494c8754e05a2723812868c60921a148de117911084e3131c138509f804a427a7c3c60d1f0d40f6259903c8c9b185c3264d7b807e35ea913c60f246d410630680350a2238fa0fac691208107ce0fa838703e544de20d92268503002c1404e85805a3a12123d137048d43be03e90ee9bdb1a1c6f650f58d0e43d28a3c23b228d3fe63488ff89f53187c7d451758c4e45d28f7c61923dd48e61bb9238a3cf0ddc8f3506f8c4e41ba8f2c38f23c9435618090d4a1cf153c87350db898e436a882c101220947161b591c4a1bb16e486e4d838d22360a80cc61120313e8e3488fa29d7316f475c52938d6e18da948c455089d4a3e2778dc19fa6146c6e0528d8ac21454271528b803a0fec1d55289879e10c41d251d7836a06dc0e881cf23ad4a1e18982a305114a162f78474a5070d4c2dac5b50e4d4a061cb86270c09167e1f8908c8b3b167c2f2859c8fa71a1435647258b5e1c92173c2e70fa51d5619882e10ea949fe2fc845d0786205625b844e8eef022410744f189e220543bb527d8e8249ee33f879ca4f336740d248798c2a3d123e6c7cd10f149de23b874ca4eb1a2429584e2a4e7125c6f8527181f20a3a81ec25d0ce9214612e84b310a1373e34282ad2079193630386db0c990dee28d8dce82a305441bd526f8d021c5a936c6a50de149ae07c828aa4d308d41c452679c960f0a932c2ef05b5498e92787f1079d42de1d287e38fc21f8c6bc8db3079e42dc268526184be087a92fc0fd062a0a3292ec3130405496e2e68530908f0e3c1f88846a4b3007c011845aa4af16c40b152558bb205ca2f1c53d0b86178a929c26901e9142e03c80068a0b141428585f0a4a337348a28fe8a49f05ec003524d87ce12dc1f4524b88a2492625a8df0a48f00ac1e052458b5a11c2921c6110a0239da823c40b208d458e00e9162a4831ffc224523f864e00cc1548287051a17ec77182030336097c1b68215222d1eee3dd880d04f21344148923d89ca047291dc327040548e62ef8740a46f0aac34286ae9da30e647685235847a08c41c44f1380623c4a919c0fd051a0bbc147523188c61132917c18b245b3b9413c522b860a080a8c6c44b231943e62038e3e9f0312d434690c90d1a3e0487c84e0a4530ea421883cea44f13cc70f43c5872a0f12912c0251af942761c6909ca447185c7a25221847a03841c4812500cd20ce1c98832a43f186420486090c9d417e1e7905f0fd9487640588131aea486e3e092169b5b0af46d652198e62399a90bcd7304f6485611090b0a4270a44908c30504f1483e310823b0cd9483630f83e0a4170fac0dc8650a41337241e752078c0e3fda6eacdd5030d3bc60008ef104f148161208204a4071b6c35452018c3a47fe3448604a0a3008c82851fd8c0e47ee36d8650a3f31a1414551f785e606d28e5c4bb239547d617b82ef0369476e1fd86d70756476c31b51f38552394a78dc2151e3547c62b784d2a3df105401e83e4a3db11f4760453980da019c2a684c50be114d629c85e70a6947ae054836102d147a61788261035207da8f3c5df02ed47961c6839119bd478e2b784d09b03118c6c051e18aa6152c1f351df8da61b2c29286f0850317ec140819ca1c314cc34890e08437086c10e8388a3bb133c6db83aaa3b71f9441e47c38f860a6a8c0c491089d45be1cb83d5235640642d983c49fa339247e8867ca2db189470c5155892e113a88ac2b507111bae2a786eaa1a71d8c028506b898a03ca783c155028923460da836d05de3fb2026d18104760132239c03b0052234417c82f308e6066a73fc217040523460338e7f20d5222e703838882eb0ddc2ef8174809b0134102488789ca046a37dc5af0e4d01368c0804d045e08dc0fd86fb22de0e22442c02f084d1bee8aa918103a245b4213c2af03290136869918122aa05f437d838703a2080410b888b001200fc021803b01de221451d8ad5009a0be4179819b0bf206c2026c17d12f246048aa81d1009a109c3088e06910b46048aa81d1110a221c0d84885870e03bc8aa91811e420744869817d05ea0bbc17982cd0336184421388d111fe221448c48d182fa3c1c5678adb15b20fe436b88d09e0f05f402689ea911745548c091150df5221e2fc8e06910b109c0be897b009b035c442888b009a221a37dc6fb040137f63108f068df746048aa821504220e241b28dfd230218848aa821504220e241b590d323b617bc37d51dba302455410a821107120d9410b81d3031e0634191812d230206dc007811b203a04528eac163023145de39386aea1a746048aa860b03aa186c8ea864d22ee4764869820122f308448bc50d3845e07ec86951d98406081410a821123af08dc1c451d5a2aa46048a790d322f243f28bbc61b03aa182c17d82f522ee066a8bcc2150c36075430581fb1f9e06c4004836503360bbc1c450d383aa182c100820322f2434c11b82ef234d3d0610b8f40a39b12e48e651d385ea0e228e8c60b239f185c70c4ea38c1e) (ReplayFast.packedGroup 6 0x48ba9ebc3f10fe21f9c9eac3cf216a167a9e9c6d50c6d3bce2b08ef30d41412e1c7904aa7a3125c90282411be21c2c33853cf8ea64f129e5c51b058a4f2c0d253c5837e1e543d083a5830e4b5c8314063874a018c9afc61116f9018e031934981f22db2031cb4704e64f149e7860d08c6114483884770ac2372c28d851509264b8c31485fb0bf22ec45d9934900c624fa954c01b1285018e9cc80630be2396c977811925524d7c17786cea79f0e945be53cda3860cba9e5d2e10f414cd62fc800f266a08ec9e4c1b705e206ca9d1c80910261e349d153c5874a2ea49ddc60916f94c460079310a73f0e3c285484b81c202721d2c3a5089e117c6f8939f0c161324009800f00164eb42e893bb10950e969e283f1273e11dc1e787e90fda36146d9860f074a2ec29e3c1e5084d0e96277929907494f169cf93bf8c162ea27a3c4551e8e11429ddc70b1cfd4eae8d68812a73f2d1c9df802302f24eac2288561273e0e3c9dd8079000e204c9de84d0a7871cc433553bf8c0e008c0bc93ab089e11dc9cf838f277601e43a38d79079e0fc45d453ab81f24eac9cf93bf168d4f060dc9000a77f008c0268455071e4eec03c80070fce41949dec4ef17614eee009800f1d262cc29d5c0f927554ee616681b6a7574eac1f893b78c0e2ea29dad1ad27614ece00393b18fe2204c82953aba73e01349d58b46a75f0b143d153ad8bf246ca9d5c45500461d1403c93a981ee2cc29d3cb5b226b17e411c8ee11af644d475553a58f2e4e8e3e0922ea74313bc9bf5025a04a458a9cfca97273b125c6f8800f240a090487880d483f306cc0db82f103f14d2600d844f08ee2db45d48297269144262779108a73713bc5a44fa187f6071c7d05349838e0fe49a441038af617c2031c103020e3a9c0319246a733141c9cbc41d248d4e1e22a9386a72b0fcc1e753938652080a9c8c4ef101f15b403e880ea71f0fc4812859ea71b382c38a538b8c0e46c62fc8731236248629c4c67d0cd94e1e1f583c0a70b0904100538388ee4b7a97ec7e525f94e061b98172a6ff37c4227856108aa4432948c47725221d129bec6a30e214dee10c925c8e071c0c36553798bca17ac29853778b9e406a991c51522e9439e02191ef03be40a40da90e726454dd60aa8116a6e74aac2f88483089d4dc601e9250a6df17b42d990c6a6db002401e9336a6d717ec18e828f26d30db4102536786260d2c10153659be2113c2e685ad0b314d8e24692aa9e3f027478f80a2a6c3003c005841500d90d3615d834d022d4d7e17d86f0a2c30be48b0535b829e04d298bc3f1262d4cde1a6834b266e4d6a9aec4930e814d6e1c2834d069603cc04e53598ece1e529abc44f0b9e16629aac1dd03614d4e177834305754d4616881b0a69f0d2c1a18202a55303e415d837d070a0d0c954534d898211aa9a5c2ef1b054d260c493479dce0f3a9a2c23307114c262fd85f9261136ae6d584cea6870db47f6534180fa0e3497687510fe21f9c914533f8fe20f4299ec0431d214cee016815f0432027299cc46b218d4cde05184c101394cd600785f9263208ec94b81b71c720812955c45f25554cce2fd85f90a42478426f533186d23bd287bcdf1249643da997c7310e1d4cb62fc817723ce0dcc338532b8ba605c2994c37302ed4c9e07d802d09fa058408e532584c603ca991c3d50cbe194a990c521082241ba98fc27b03720af40d8531d837206c2842c189210a1e4a98dc677097a194a98cc23b22a14c4611d9310a62f0fcc491531584024c4e1098388a62317e41028201036606dc0ee91c122394c3e3cb87c120094c3611d8e04a21344241d5530b8476379a94cd29909a14c2639886caa60f15b422353058f2a1efc802d00503114c0e2fd85f90d9e1b2c2a885d70a6140160dc90051ae14c060ef806ca4a3123c6f89251089d4bfe17f86f0a5fb4a641d652a58e624a9297dc38d02f220dc01192eca5f305e441b8797037a3c0c96b8070a5ef040414552f59ae64bce1108edca5e315ec22852ef8b5616cc22852ed80fa001a975c1bf1fcd4b9e2fc92e6a5d30a5c7f152e7882218ec2f885d10cd14b96016811aa5c7121422f844ea5c31fbc408905387a611dc8294e73875639cc7e952dfa04a0eaa96ec3291f454b6e27b85f0a5b306f478181a325af081c840529b82f24a6a947c3f1251d3e062c690cf1f0237c296ac5ab0be14b4e36a90f4a5a31e343db8d92a3a737b495691d321e94b3e01e841507cd36362b6807d1b1910de21b84d09bbf0c9c6ef52cd81f204741458e3705963962965c0fb1d214b2603e8aa2a577008c1c6829725754b1e91f8836886b10d421c880ea58b0af428a8deca587088483152c19636195c57e52bf8ad6195c41952bd8eae363c90ad2151ae54aee0c5820704060c143aa5211a422080a95cc87b256f080c95ad0cb065d4ace15e8deca54b17ec9528450a5630af4957c72b0da51f8e1f987e307554ab610c913ca55711942f852a9840608641c45031852e0c342b79030a54f45146f852a588ca3ec2951d0170a254a860968df9253f15441f04dff822a37fc08e529d9026478a94dc833213a4a662b0845508a1493e277924ea52f084c94ac2330401493e267880b101235e46c283ad216a0f4a8f6c5af1df5203e40784d09b4301ec6d051db803a476a843c17d210d1d161c687449dfb)))) (q (q (ReplayFast.packedGroup 6 0x4160f48e53020a4d82a33c6db033a1ab4941d2830d5151961c49235064607f2a31d17b2056074c83081b50336097c1b691f507113f3e24e91ee91a33f3c0ea819b11a20662854d0a9034951862dc8474a8bf08e4702545d8d5e1a9c17d90e4a7b705ec9ed4285801e0a14140821523ad1c6638c945c8d7b1af4356545d85221abaa2dc20703f951669428532a8ab125c12090df01a1042603181091715509e07d8b86a79f2ca407f8b86821303e40848b6ca66b081c3c151df81ee03e4592410982124ea2780c0f7166504260be945500fa4cd40848023284e504a084d3350d2a51541c693cf00420074a09940f10223c04a2b80a502113c069df862902fa17ec007800b27423c0415e82c50cae2d1c4fb893f17662ed410b93c70e62477a9e7d33528aa0e34a09940f102646b4a2b4109968e27dc0848b5aa66b05f4a0193b7004605fc1c69457279e4cd45ad545782822a5a780c56d00fa17e47805455a8922e5aa13c4ef284d514e0a08a90a8a31d4c9d0544f80422872a26d44d01fe0404551544d954e03f456953ad803a0fec3a25255a75a46c42eb85328283050492a542f804650baa25c52b1bd951260079250a88f126c24585f0a88b0adc3554e0f8fca1ff4707908ca8871764067544188ae0eb2a1fc5af0b2d509e1c69426886f00043f28811086e0eb2a17c179285d44fe296913ea87b164c228543b852e4e929fbc2971a5948be9fb922ea87301d44eb54378f420692a1ac3530e2130460bd8179182150ce1828e7ea8630af4984542f871a1d42a16c0e1013d50ae9b185870af64dca9e7c079279d509e0039426a1cf439c9675429871a36fa0a0c00f240a090424e814101a93b0e10083051d85509e2fc800f28494d8e6f8936308a14a6694c83aca35312448d44109842e432c084542590261f9c7e1cfc307554fde3f288112532419292ac00f093a4814777824101aa0da492a53bb9a32181c68a530781f22d8a92cc07d260d018e07c806316d9490603e847d273e490290bc2f50de142de6c580cd040a17741b481729fb303ec7ec4f5588fa3d5442c4ff18ce236761358ff097fb0c9410244e98bf63ec2031c06317fa2df423cc611168d018ea098bfd27762ff49d49425052e05fc0be8063172e2ea42b6807d216e11e432b8bb5266a2d6c0df8d9d040e3b543c787950f2635d440887bd242e218c7f182bd0a2a37b45d9447990661d346c484ed09d211e423d925910021f6285bcbfd2752018c5cb807d175250940be922f27ee412c85b542596fa18345d8542381f62de2a10c0fb16ad36761018201060a08846c98d9d20c542e618290b8a83f03dc5934dd38482003c10280d5060a374aa0ec43b09a54fa62f38176a237077c88d532ba65637dc8f38716a66b4cd49f4541ba83635143048cf0a837181c3068ceca77f4efc5a354199732183c5a05417a82e182c3078baaa82f2d143038b48a82b03ec5cf528981ee2caa5fed3a917fa008c0be94152512504e07d8ba0a51313bca09856d281e202c4048d791b0a2d1c3058ba907e24a24419541597fa008ca01cb470c1e2ec29fbc38f279d4d065d080ff16611f363e6831097fb50549fb83f101f603dca01817d26822ff2a01c0fb282a018c69d53f780c6502c07d80f7280605f41c78d5117fa182c03e93f7189150560be9413282a0fc407b934116615056a09817d071e4edc27780f7101e2cc2a09c063172d504607d8b42a81f13bc84747df871e1f7aa06c0230042286aa05c0fb172542ae8558d8a80c703ec031521b8eae486aa04c0f90099018e0318ba0a80f182c5cf540580f22822a01cba30c0e2e7aa00c0fb13e54ffe2ee8172a7ef1d4c9174fbf88ee3efa9facbfb0c0e2ffa9f7c7310e2d4f664f3861113d94e9e9fa89f8a73711847d8535f8c22328a988c1bf1baa418a031c063269142de9d38a96a0bf01d40034063a622018c305860920be4f640108b3ca0bf018c304860b262203dc9ec8b2100ea2cf4303860b071e4e6c9fb4063a7de1844307935f00c600845be406380c627b44fa89f907e213bc85b845508a2113c2b0847720bd4e3630785fb0b261e0c1968451042a4e329f4c5f9001e4fa29c1c02113cd4d7e9c1935f27dd4ff69598b80a7df4c445a353d980c6279a229d2050482125c22953a18f421efc90b5383a62205f49d080f717520fc49ec860f27062ec29ecc3f1071e2c8403a93d9150e44d459c9291a522498a9d0d31127de0fc403189e70c1e27e49c1d3a109de4e0a9fdc26b0cf94fe611d902aa7ef05f47e3cdbf000e11544098fc708a14c46988801f00c627da9fac60d13d94fce6cb8278a6234ea40be8063071e4c4430693f3245e2ec2988c17d00c60e3c98893f38ea64fc603a89f6a62348bc98893c5276f4edc5d853ef80c627d2988c17d27de2dfc5ae913515324f649888baaa7df181c5d48b5b02fa44d454b93d916f9455e2779156a7db01d43a953eb8372450a9f4c23b263208040d98267043d4f9e3df827880c703ec03153e383ee0652084c00b042e48dc9f18f1f0212057c0ca93e583a20e229f1d3c7222a3cc2031c06317414af695e8836a45f0a5c9175055a0aa08029f0c5931be11f7e3ef91c88dbb17ec2fc86dd0d914f7e0de93dda05e0622812c3f320494f6e03c8750a7b30fc403c939f0e8a1fc4859c45521660f3a917c7950f7e) (q (ReplayFast.packedGroup 6 0x4c3ca12521b801a004446842439af608e4121911ea4071b6c87a51dd90261f9c94c51a985aa0bc4329516d804648ba0f4c1e91ca5446e02091a8a227010c6cf510b8cfe480a859c7ef21651e163c293a8a013146c8ee50058c424faa7a3c6151bf5370686d80d08f0b1e149a44dad81f22d923c2d21b293e45b428d8f471b5a4014431880b1af23c3442c86b30f0a042400990091b82385c85dc62116b5370688d84ef1b822ea2804c2730f0a0424a62910b09de52f2802c6b304e61e14084801316aa40245ca8dc109de48726d6d21b293e45b428d8f4702fa003c802856d10c6525440588091af2361488990bb0476188410281b7060a36b285dcb3916b20fc42cf84312175446e5ae82471531444ea4f916d0a363d1c90d900510c6202c6bc88591e1a1e14a62910b22262d1a885cb5d1282446c54c50058a362d545a0862100461e14379810900261814a4184ef200a442a90ed4c31731486e8b682c5293e146c7a387850026487490d84ef0fe2204c7e9886307e22e648718b94a2db1e14084801322b343345d94dc187e2370286fc7ed0fe21ef4418c757106136ae28d8daa9f8f13bc7954f47a93e45648bd8b5b21be2d1c28d87850212004c007800b1f8e385c790861b1752418449f801d1e1a1fa43f68d851b663d1c8e45159821245643c2801322d9456686f949f0f0a05f40848013168e2ecc8e78ba907e24e44010807522b14a467a089f49f8f437c0be8109168e2ec42778fc6a2b30e3494841338266134a86fc02302fe527c3c2810900260e34a5f917b22b2385c9d9862121be2a229d9c51b2769437e0078241092e080422780d10132437a8acd49f297e45ec28d802329721e141c68b5d0c4205f49d98079153208e47558d7b22b23b82a5fc7850212004ca658e17297e527c01194c1299e2eb49eac3f1278a1fbc3f293d4a99f004c08487852996533630a8e16a2db2ecc8b68b5aa997008ca5c87850212004ca64d0cd176d52fea5f862116bd477601191dca2f7146c162921b2761444e0119276a0c345ec0e990610422444aa63c38d0bee10dc3a843a38006000441983a31b11531600990e2a2b30c948ac54c38c42385aa60c785021252fe00990cc9b5736ac267880b102635d43e08fe321530a4413a90a89b57146c6d58d9aa97b40245ad921d176552ee2a586ce84870b4c12181b6a227444c1c447858f0a4ea2a5cc4ef245d52de28d84cea43b146c162921ca12f0fc484b93c4a96b0e7c1e584428f0b1e145da54b380fa15b473454ad975e52ae5dd871d17711e169a48785025e03e4a554785a95a2d6a0b4c78502d152b6a4f856f061a20e4a568109002652c693d8bb2a95f19fc76f505f871a008482f54ad8ade52bc5d884ef295a195c07c804d02122d1c5cb8fc79e823f1c4fb54ad81f252b2a57d031176152b602693aa91a3186c468549fa93e2e2aa55c00f263208ec3108205295606da38cc7bd10e61c6413c50098c36402238cc7190df952ae1b2832ea92b15b403e838d106652546c454a98ade15b468e54a78eae0e92a52c56f1a39528e28d91f0a9432fdc03c8af4a93f1324a34549b9aea1e341d24fc780423f1aa3bc17b182f05e460b4bbd82f605e45de547580f601cc51b4fc780ea0e347e3546982a64d22a2bc319040547ee0dc91faa8a709b40795451898a10b29f6c2071d873b0c1015289871a4fb290ace171ab509de14881b904ed054e0a994129e0348546cd41538c3e515ca4d8153058a008c1c68f0125125144a249452a513008c0be8109071a003ca50949f28a205040098a991c2e51d2780c109071a004ca4f8f011c2e51dca349449251151a6162817d0cae369ca34883682a7515c0a9817d02120e34009800f28fe527c5db8e1717765284a248b9aa943195c8f15457a8ae2d1aa4fc023001e13bc14b93a5284952760098e1691173c6c4455457a936054c9d48bb3058a04247a0838d28ae27dc0109450a9374c345ad51e38bee20448f1549587461d42804c00f001640228f1c8630ada01f48f14c4d987a195c62653d380fa01e457c525980ea01e44ec4f778ada3ddc92c513f8c4644fa802c29720094e8e14893d30d593f0e2778fc282a7054c011802102122d1c9c8cf4113ed49de14b93a3281d40c62779030a3c7145493b83e882a72e84311810900265254a4d86050cfe51240be838d27220c340a986571732478ca2941538ade0e3441b8d7727561e043fd88711732496437e807d02a54e461c68b9d27222ee277ec3eb1df9526ea4a86230212004c302867f289205f4a3b92891e02195c2b593ab89de20ca884c56f2211478e27793ab23c532262b68c88a933115c4fb415388ae054c09a54978fca4a2aa4ac1092927188ca48c0131c3140be81781868eb31d6436c548fa726379ca46c20704424c421d2c1bf0749522e07c8b6aa9130a5c5ff548781f62e92a42c52b174d520e5cc868117391b9e20886e70c9552066b98275031540163e08797001e4012a28c17d00f251429f6c02127d9487690e84cea8ff03dc59a547d8bda17a425e8599089951ee03d8077139d31765e680fd18b9220633f947a8ebf1cbc0b4875f110151ee36d86aca8f312449539180a8ef03dc59b547582822a72a39c0f916cd51c6009946fa19a2e6aa36c217109151ae36d86c8a57b05ec95e54698eae48529b0c571088d) (ReplayFast.packedGroup 6 0x8ec05440ab815208fc06e888f04b222ac0548255116a07ec055818d11960224026817902f61f741c48351043222740c7828703522acc06c8a12831f01340bc80fd02de22940988a9f01b227fa0c6c04d05ee0bc40bb40ab815203744478255116a07ec12e88e304b222ac0448883009a06340c882171f46063c17882ff03ce231c472867d0cba31fc2f485ef11d214cc35a80aa831f03744478255116a08540548089047e0e2206ec0891106013406e88e304ae096c45a88ab041a063c10b80ef00ae3742106c0a903f60134a3b81a9046e1f740bbc0f9050d0376054808902f205ec21484c701e2037433e823b0cbe47bc73f8df111b63044559847d18250376214804d011202a40bc817b06260c740fd8389116a094c45581db03ca2ce2054c8bd0152094412788e3041a223a054c8bd044e0224026817902f603744478271114a02a411287b10f4a1f1c0bb8313063a0e2416f81cd118e0bc417988ab113201240e441cd85be05f40bd82c682ef22f40bd822701ba223c13888a5015208943d787c90f5a0224105817d1196073444e82e31d72239c19a87d105be05dc1c442e386a207f20bbc17d117a089c13888a502f6037444780a9044a1ebc3e488cb039a22743d987ad041605dc46388cb1d72239c19a83570fa22304171810b113105de46588bd044e03744478271114a02a4026907b041605ec1b882cf11d22a84565813102ee1bda138c205009a0c9c6fb4227809a0d8c1ac836111d2232c452832702e9037645e817b01ba089a106c089098e09c40788201042e51da105cde7009903763d688450112080406e80f10132085c46a820d0416238a175c32701fa052a106c27128ed082e3d68845095a19d20e6c13106660c3a06ec4a3098e19d44714089809a0e0412483850466022444782690e5e03740b788a481bb013439788b5117a05e40bd8361044e1ebc06e8e3100fe082c9c9833f067a239c0bbceb91139037645a81790f5e38c406e889d067a083206ec8b502f2058c2de88e7067e0832044c233117a0e14124804d02f60374455826704de22d439788e3090222940548361044a1ed43ba887700fe0214044889d11aa16ec0b140dd84660e0402681cd02de05dc8f3872f11d2084c06e41cd870e012c0dc8233117a09240bc817b114a02a41b082250f6a1ec43ba87a50f9e2acc48b80df039a072481484b10c520bac31288cd1c462392025c049009622623e7c233117a05ec45280a9246e2a223c4c2e50fa1012e023804b1bf223322dfc2a9032912061c0816e81bb0e1402685e50b7e17742ec88db03ea237c3c48163113a037411988bc81bb12a4124817902f602b41b182270f6a1ecc3ba87cf10fe037424085c9010a146c45a8211156d1e2602682331dc51cbe19381fc8157237c055872f02f62d7a397c04d02f608ec89488bd114a093c1b080a90b8e08a43d990fd10fe1cbc47485db2a2502ae46f817b1be2236c2e1896f047644a445e80ab114a093c11487b50f1247aa4b7cc87159211f44b74c7f8d161e724b7cac918fe28c406b8dcd007a25baa8bc6152125545610b8194aa270c741948740aa231a0c00784df00121834a7a550f8d061382a86c36d04ca0e22a85c6810d5e1a9c2ac82fb0ddd3c5e30f84991e2d02f604f84bb017a431a378d0f5219a37b417a86090de1542634184ff09bd541e2ff950588a2138427185b32a07152c87b47eb87f21faaa80c5ab0a9653fe2e685f0a9eb53d471f54fd9e3a1ab2a7dc07708ae111a3ead24b0faa37c2a7cd14529ef11847598df0a9eb0f1c8a284e0a10b06e48424f4d9e9a38faa79c3f1245153c623183c2a9b30c9ca6c50938c0e424aa77c207247553b627791dca9d70ae474154e9a496539e2dd8474a9cb11d428a84bd07c14dfe24b937ea9c7055478f54e18c463142830c03b20c151f625b947c850b17fc1424f5580f63d52a6fc38f0ea54bb61c892ec9cd30e4c7345263871e498a836c39920d953761cc8e18a8c70e646fd53c78076518a373c6190dcd4db6020936ca60300ec9804473870e11ca7ccc0fb1f31486e305921aa217181c8854f1b80663c6a9b1c39b20d939d63108e74a59f00cc9e3509f8072427a7c3c6831f0d4a7e30c92ce80d70094070803900d5488601292209b0f0e646c3504f82aa405c3db81169f13413c2c493628f6f156c94f41a1837a1edc13d8305040a080c11082071f120682a6dc4111d6d53660aa820510ca051411f858902ed4dce17c82baa09f4d8c2be93729ddb413c77654d78242221aa6ac3990029534e01f80150487180412154d180763a42a67c3971b0d09de0ce82770331446611d911884873b846bd8eab04860d9479154cb892637c2a61d1cd0cd550fea1f8710a98309bc7e854bf8d8e37f2a5ed045134552e68a7867ca93f0fec0e39186a773085c8a542438c4a00fc11c93b90485520e30f8e16a84b187c88d53eb837e40ba9dad2190ce212fc8d753b38bf2090424b82010cda113c1358fdea7231a1c1cc879ca61f0e6493d52d7840e439e18281fc875342d41d441df83be181c87348d18c162342873c61b21cd077e30d91ef259e10540ef85d50ca2153c29951538732454a3dbc1bd0f721edc6ba878d03424b5c7814e71872e39c28b6c4ef22d94a6609685eb02c50e8e2b68657074548be014819aa43b010c01184ef052e))) (q (ReplayFast.packedGroup 6 0x2f4212dc17b1909072e0e58c91179e15c464041cb839615bc2b58bcc839732245e9419780061584026817b08a2492c8cc919b053611d497780870156326406fc17b0ade2f42055c17b1919021e348810109c1012634881012a0900169779502800705ec1388003192a0a1402681cb063a0c4c00283890422466c0cb4005809a072c194831300921bec02682850092072c19383290156037c12d827100060c4c0029257010d096e151918d2036390a043c04d053a05ec043869101de0bd47448c94810f01340bd85990b56489c6478c6f010b1e146d14003800600140bd8a2e800b012402681cb064e0ca405580df05460a1410b802f014602842d885990b361a4408094d505523d0410081950516182c02b91e880070a1402681cb06260c7400183890422096a001c003009a072c1938313009201fc92b8285065202ac14e82f5060203bc2cc85ab0231000e02681cb064e0c4c024817b050a0ca405580df05461a543928bd1193211dc18e8087000a46d40428c6d04220e240018c9303ce47ca001c17b009a0a74155919312d6000c36b83fb192e442414c8c8c8557013414e817b0bf6182c084828b19260b2c36b8c96810b012402681cb064e0ca414280df06261a54392808700fe495c04291cb0401021602688970d320aa41638889010a226a002c17b203632147218c6d000a115c34b88d8854716b4225859a810f01340e583270626012403f925701be0a140558329113e0134a0482a91b4600cc80d85ab022a112c2ab88d70be2021c25d889281bf0a14055804d03960ca418e8313064e01240c682a307120a7407782f101be0aaa163c8b311721a6445d42ab809a072c18e831305460e240248327065202ac0c68285053a03bc17981010402085c92b811500660a12151c28504224a5214dc02f0b7d0a6614e82cb01dd065e155860f032d0a16138947685031874336418d831a1672138c271009a072c18e8049238a08ec310868b05a206c40db800f223e0bdc1454271847601340e5831d0626451c310866b0972453c1c482c9049b06c40ee867c815701242e785d1228e072c02485cf0ba202ac126947684b7072c026831d06264a541c4424d809a0aa4026831d062603bc126918305e20e24130826f0cdd09362f481fb04220362055c0490ba2173c2f481cb01560e1c126825383f60362126c24d015601242e7804d03960ca4193859d089e0a7412d926b049a01340e58329064e01242ce83990bf6467c12940ab839601341948327009216742e7844f049a096c18e8313071208448cd82a90155096e026831d062609f412d82f104bb44748cd425b8bd2179412d86111d9e11d4017819484b717a42f28197033600dc767418f809a0c74189923707120b24026831d062648dc1c481d1053a063c2fc85ff0516002c0cd418f809a0c7418991d70012063c2fd827f233e066c0fd81d1223d063e026831323ae003c18e828b053a063a126c04928ee09262e7822d8ba2451a0e5c20521fa072a114d3671f45072e0e59476844f360c9328fa2844b3fb49c9420d86a649720e6c04d053a0b2410641cba81201340e58287051a17ec420909883970aa402641c99c0601320c6c5990b5a113a098c269012a087a06cc6710cde185433e408981fa05141b7828e809717ac29b404980924814025808900920134189831d031a0364098818fa46e0e220c6c04d063a0c4c165923522220e220bec0cd27fe0342098c089009a0c7416d80d9809a0ca409888bd02fa0d8c1b080d882fb022417888ab026222f412682f511ca0b7c026827d11820ca402480a502f608940c687ad11ce1f4475c8339113904c604482f1009a09f402580df83f6460a025c04904820134044818f04fa230418e83130092029409882cb07120804124817902f64474134826b1156223c47182e5009612cc0e480df0eea1e9a098c8bd009a02240c7827d11820c740988049014a05e40bd8c1905b605e40be817b05be0bd417888e51156093411487b10f4a1f140e586d70535063e902804882ef0cc43c44131848e0122044c049048e05ec0448c1681df1a4497b40dd863a0812044c04d0552022206cc0ef11490226463808901ba1ec406c40dd918e02243e381cd01b903be91c88e881bb231c054817d11820b843e2804d063a089c0bc83890422037445a40d9809202940bd8241045a22f2044c04906be090445e4049809a036402480890546089a044c0d9009a0aa40248089015305dc0264089809203640548089009a0c740fd8389053a02ac0e88089009a0c741c480d9009202a40fd829d01560bfc47283291b622304026817b0bf6183c308828b0e460424473869918dd02ae0cb81950bf6002c145404981b202a4044804d02f60db412c838905920a7417a82f305e223044728899115602ac465832903f6065c0ca860f005e00a439180ef11ce223c34c804912d902ae04480a906da013406c82590712063c452829d05e6226446080ab02fa0cc41ad82e702621f241874259862645ca129c0f91b3d089e1898215250e0a04143420d809a0a241428286826302a41b680d901560224026838905be0a7417a82f1118223940c688e702620ca40fd81970c1e1c8a098c8a5009a41ec4658e7f026222740d4c5bd02c5063e1b6804d227205ba0c6c17902fa0cec34c87c281bb0cdc14c40d9a8ee) (q (ReplayFast.packedGroup 6 0x1ec25e9c6571be52f36103914a978b3c9c7e94bc3838a23925e0c2ad25b92ef61f583c495931a3c194828e956f0ca46c14ab384823b7254fc1bf03091fe603d87f894271d8c3a149ff80f20a6a4b7c0790ade23624b6c0091c7d245e28a88d891d335cc6e483d091cb0e3c47281a291cf15b446c48e59aea1d1a46cc39311b1238e6d987c691bf35e43da48db8046062246cc8bb09a522d61c788b491af1d4c79447f988fa21643fc844291ab0eec27048cd8c363d12465c01b037a1d7613e818885db0bb43ae86d8918f01d414d48c18812387a45ec0190ea522ee0038812917301e43a948b5800e4cfa459c6d720b522ae1e780070fe122961cb861f1bf5227e23e83ce84fb1d4c3ca4003800609f244ec003215d0a6e001829a8fd7000c3f5489b8006531a44cc00320bd225e00192889127000c963488f8006478a444c003257d220e001949490ff000c9d6487780064eaa423c0032481142e001850a8fbf000c3ef4845800635fa420c003209520de001939e9067000c6df482f8006537a416c0031b19203e001880e903b000c97648058006211a21ac00308691d4600187508faf000c6ca47d3800620ca3a6c0030e991f3e0018d88888b000c222474780061d1a3a1c0030e851d2e001874a8e9f000c3a747c9800620da3e3c0031b311f16001882c8f87000c6bb45f7800617da3dac003105d1d4e0018752800f000c00347b180063b023d7c3f30e891eb6343932e811f000c047474580061d123d5c3991af91e9e00194288f4b20443fe800f20cd1e263ba8f1321f217c23bac5070a1a17c2392c0330252046a391c68b05151bde17f86b584ce07da1b1c1d1053a0d8c0cd85f90bf606d4007828a8d33074414e80de8d2f1824328465d8baa14ca2dfc5551e3916f6288860d0fa515ce2b08eae8aaf18949a844c78dde43942aa84de896706d413081b6895b010c11a81b304de17d2251c7230df6083c39344818cd612643a044018aa2155c26f43638012002c0da85ff051507560ea8e5286b709b407a435787020cfe3218e48867b37643a04317862e43ca19dc33b17da5294689433b867234942b88bee867315b42b58bf886671f5c40e857286630f2c200430f80760b52173c26100cd04f609e8014812b0d4404a82e70bda058a173c0951d790b962de872885c7085c0fe42df842207840cc42c78646081213ed0af286d095e13e81011db2021a107c4fb2a1d05e636b83fb20b5020e1c781bf02f2008c1f8938f22060f3c96f87e91af2169c3c68189066e498c041820f087220ba107c4ad04ae116440287ab041d0aae1778e3885370e4c3a9428985de4e4c9a18de6850b215c6ba8d790a360b1479c8fd284bf0b2c14f828a844b1d9c3f2805329ae0eaa106c115023616dc0b1420b828200520ecc51b275d0736342828c8393186430241978b5617442f8418f803606f482e8188815708d40ec81b0815308fc9a2404d809a0216042856d0ade33d2042ccff0ae233aa026cbeb17ce15ac5f24003815602140018561009a0ca434787170152063c144837104063fac102418f810a082c05480850006158402683290d1e1c5c1ba822482f70ca470140a9815202140018561009a0ca434787172466082c3338df1031e07240bc817b177a304c2b68c14831f0134042832926964b72054c0ab009a02143478329015208dc1178389059249c2055c04d010a1a3c00185610652083438a40a9809a379c042c003009a05e404280a90156065c12f828501de360c18e829b039a063a14dc62101550a16026817900060214054819704be1a442b0810109c61b1c05582d1059e0b24043854b050a451c13885d507120c4c87081fe84e3188413842858156013416782c9045e0e2418981790006021405481970452097e1268bc5178615ac5e0424d9c4a15c42b78c3c832f02ac310940904be093402680ab03961d0434582d1032e0a2a126c04d0156072c001856124960a1414d8389059208ec126866a85374c640554285845e09c68a7866a84bf000c2b094ca839b08ec05541cb863a38720cbc7410c4a08ec0c7c1b10fba0802055c0a9010a000c2b0804d02f205ec5de8c1b0ae215bc6098049182902a60018561009a41ec05480ab032e0dbc0c78fed2475063e771804c8157013414f80a9809a03f419380030ac2052c83d808502f205ec7d1828706de3b8c101825f06a20e241648c1b182a15ac6098df10bba4082042c04d227202a4026829d031e02141789182810b063c05480ab010a013414e80030ac205ec07781cb08a2466492584751e8217ec935418f809a03e405480ab009a0a740c780df010a0bf401b8383042e40e20c7c0a9070602ac042821702c6013414e80030ac205ec0c784510396040407782f3006604520c7c2171d9e492423740df806e3952055c18f0399021602680030ac209c4042804d01520a74001856102f6072c22892ef10f603e46d14085809a02a414e80030ac205ec142845123324bbc2dd80870156037c0428c728153013489c80a8832f013407e80030ac241ec19382871dc6080c1b98fec81bb0e24108819c815301340cb8211042a0e2418e80dd06da0aa405440dd81ba01320cbc04d04b2065c026923707120c74891425b84c2447a0cbc197000605ec12d8c98850b0134001856102f6072c138c6911f35096e0bd825b0ae2) (ReplayFast.packedGroup 6 0x37ca061c4bb018547ee30b860723f5540e2db8512a3f30ab48fc54f989de2222a7ac36305520a341458dff246e39627aac5611ea94cde99b82baa9d7008ca7544278046109ca75c01d125d537e86a9302a9af0d941b78144a98f0d9c1b98144848b09146fe8371036d444e1cb91129e3b0fc478e54bf803a52ee01088f68ef718940e882cd0361109e00e802111ee1dec10b8017246e08dc11c888b1e3e17f4084815f002a0e240d58426a94b0fc47e954958d1a0e6c7fb436385920d8a767c47d00f63b3c1e34e2f8bde38ba9dac68f276951de311852b09c6137c926c3e9249a173c2d591e10be106a61a3813f03510aae1a182aaa8d7173c25a85f0a86f08448e18388a85309841c38381223d47be2ea8f4c9d4b1824015929f1ec23a948f7854b0b66175471285f09c73102430c86090a561a241f383e10012003c4608e3909c5486e3b985ff07d13846305921b1c2107261cb81c8a2630d940ce9131033550262aa94baa7ff185ca3548bb9176133a083c395083e00ac7b0810720e94f0e30e93c2a7df17e42278df11fbe16b433491c50e761c2c2cc53b586524ebe14693ad9c9a0a3a722ce4501412ef62728bbca7573d447b28409273f1754963538f8d12138426f85750a4617c29b3c00f001237962808de50bf611449b38e3ea6ef17747685367875e53e426e50f78b1e541c8f990f729aa4d9c1d783db09b94d9e22e84611c7e13cc2f88527091a0f8287bc46100120ecc1f3852121ed04ee342860d0d5a1abc1ca8035208203e408d81cd023a0c041a481a9223a04ea061c0c3264939361778e4d04094d6632b85710f9d03760198f1b01b902b605681a2a113189c8445351806653aa9a5c2c51f3d4d1e2dc87aca68b1cc49da534381523b7299fc2fd03ed4cbe70390679e36419a8cad195260302a410052f787f24d1c78252eda6b2014296ac783291a3b72963c035078638fc25a8774a05b0e546cf4fd5a05a014a799cf3307e23f52799cf3317e1108e0368067098a108a1a6c34d02354afe1fd9270a52b051c893814aa51300b40aa8865299e449c0a352878cda472c74e5271858a22ca80ac5151ff60eaa088d0150b220cb4088814aa4db080c1008323063249a2935c385070e0aea8f1c1bf11b50ea63f787e507520f3a8cec59323391de600491e28cab19543bc51f38bf6163c8f984e2a4cb039404f525d8af23e6a924c69f104a1f126d8cdb109c549062809014a467140c80a501fa03e045a918c23b297e39d2913d161022d47ce2fd858f000a13828f5c551022d02b60568050a3c7055405e51d5a5ca47528edc5cf001e002472283c1078e12dc2fd84a109be15d47595117850e1f74101506b81fa0a349198fec9cdb1a3c73682891bbd0dde131906a82e70ddc0b9505d84de445a74cc34306ca3a623afc54d07aa41722e5c5cb01661d7a8ebc2fd03dd3e1630686831f09472e1ba87409e9313e47a48e76a34f15c432b874c9e9317ec7cd4daf8c1223046d7921f00120bfc7a48f50a0d3187c83451a58a9a17c28cdc39b0732465e2e885949067008403b8832a3270d148c5c3250711460e34185030ee545c62a0839f104d448e20d8e1e8d370d4c8b845438a861a6a2efc301232d05ce2ef8172a23b01746fc51118b6612f42f84d7f898235fa884c55d06021bb2720c4b51c81440e344852909c50d9e1a18367071143ce2b587cea1d31ef46d9887304f2134434ec69d0df9221e007800903120eac1488886a1c308448cd8194a12f008c84b50af89e617c284cd3e11dba164c8d25067a46e0e2419191d88d33466410a923703961a641c4505f9b72540491843d787ae417625b842aa0b70024826d18b089d412e23191b491bf0e3c46f8fd2a073003c00484f30ab610042fd8e3ea04313fca884feb803a008447d4f71a09a1f1a758c5591d613d7e1628b3a9e8b2e645a0829716cd3ce65b2851b16d13ca64b883f112e522864508f2787f20fec64d469b8d360ba436c4f1d91be0f3a76cc3910f6a35e44498433079d3b3e22a84449d97088428a8ddc9d831dd471f4ebd891217c275cc5270be13a6e0de801b11c93a261a2814a9cd7328c22b8cbc9bc703ec01a85011bc539567668ddf064e3b8c14f8e4da686080a724c62722ea49347264e398b9e16ac27994470be2392c7af4bc580c618120edc51b00c6002c3dc87bf1af220445e241d783ae076c1c44e318d0e4fba712c4b5082e0f0a711c5d5078612d47a64e1d89be4ddc2714e038d0613fc6f14df787060bdc106452f8a9614ba6f9c56b0e992f4e03d847d17a5378ea7a84de9bbb068c6eccdc907a51b7625b84c32431040e97181028d471cc487a86dd0d4617c42bd87ac9ba30a3c1458e21234d37360e291da9b7f16ac2fc85f1032e173c3698c8707c20bd431f926c9b6317e41f485cf249a137c99992d49b3336542278df1075e54041f04d899b2a36246444d9588ba113a6c6c04107c63626a808df0820f041c980432b9cda1a3c19582bd1ee21c5a6bfc09924a535de1c683ad1b0a1f12078c0f11d7a43a267fc6251bb933d623e8e6a992f00d43684c898c32378a643c6230d9132063088eca98e700ac3d54c6f8c323d1260ccf6b0781305e1ca8e9a91ab002c46a4c1581f6054a609c3f10e89304607b904497db14543d84beb8d22140c15686ae97cf38540374be588ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee41bbcd752102418a172c10900c60a5c5c593a90bf21e3c3ca87931aea20443de88351b260c141868bb5040a088484d8ef309ca0b942b084d30a2a411c49f42e58406081408480631716183430885fb00161c54172869b1c1649841e0809f081605041bb4ef38bf63bcc2684355821218245d442e586aa0b92842c2bd210956ee1629278821304245be55b9803624d2adbc01f13a554eea9d83410f29529e3cb94a6911f195c44755b58726223a89fc5fb227d56ce16281bf24f349e479e4f6d858a3db2a1fc00f01c255841b480cca4434884070933a9eef11547bb513fa27e1cc4a1f8e3091c715ac4715443801e0fa4a2180ceab63046c08c80f710f556be01b8611021e0abc6fc8e3eab5b0e1c1c1821f256d489e913811cab5715d42f85549852e54ea7e0c6d71f823b4a9efd549051d443e1fc81c510564a4a7b6c01b27bd1f3623784710cfa16cc7b6471b8baa443a37cc6f90f9a1c6a944c205255a48d2724c5ab23c239227cac0351f29383601a80f702aa4a240a385e90bba431c1f08c891c1956a603b845710fd569e159881eaa77071c00d8188a51303dc94454c78702531a93ec39924f953f62d787289b7f17ec6df48ab871e22aa378c3950de11fae1c787eaa9671424a7e522184624882088c591022150de247953aa68b18749a2535980fa4d62122c62104891ebe00e87aea1e70854a1b50e1870e4382794c65721e53c9e7938f289b1b12446c6420b8082082a3c4c02d0f114e7e1c894b29ef3195c7bc51d3a52e474a966c68b259922f61c788bc862b03dc18a536188164e7a87bc07d26c1395607f90f68277144409d4e4980863922081c58702051c9607b8e54863f0abc3924089863e0222256c6210959222e019888a9c7b0bdc71e50d781ee435a81ad03525cd54662fe95189bcb163c6f246e7805a1b9aab1c0fd2ac54ffe33f93fe9f0b13fc7c24feb80463faa766c0fd1d9939062d68e40978b004c5e255a5873231faab2c02307553ece30f8fb284bf03e412f4271845e09c22dec2ad0b7953c601894f08547173c15140ab8c3602aa16fc02905bd4f1e01493c69103181c440512f8c4244baaa2c49d2ac951ae07c95448e0b0d2438252e78b5a51aa8f9c0ff23e544462a99110a253091c8944435872210d2910c0392441224e1c78892905b0e44416480f8722203a206c40d25cd222e91b888aab471b6c33f86070d4e0d3c44055a18d9e175c3654fd587f207147ea8f3491770e4c45d559f801e002c712c6191c495676aab9500ab33003cacc559b8da61b2c9bc95570bb2153c2f8512f801e39d411d912eab33090406a5597812e11d2acac5d50bae19c2471c8e309a5564e2ea85d70cd1564625c8670a3d7152c8f5515da2ba14e2ac7cee7030d56369358dfe866314f41984f39858a3ce2ac5cb6f058a2edaac4cba5058a2da2ac3c5530235561659182c51669560e14982951c55560638a85d10e2155fe2c38df09c7b099c71e45e38fb6178aa7fc5ad29fd389e2d685cf1c4d55f65c78b9b08fa2a6aabdcc2b131206fc4b344838b9e15ec24185f0aaf3188c29583e09eeb3dd4aa65577aa8646ae2c285f098270084609513ba36a117423091ab227637c2abac5cd0a6e17ac2cd55738152081255bcab705124b72835c3271dc641ac101431582ae0c540a242d3871a22aa166c2d3059a0e22913d22709bd41e60139078aae30a841538388aadf0094a67556d8d12138aab5ce771ea612dc3ba50b3871a0fc43ef90b30bed086e1c4821b03c307840ca55698572368aab3c0fd0d163952ab2c0411fd1172e2f485caaac70c9c1435561807203840be555f80ee115c222555d872e010caadc15300290d6e6bf835b098a0f0aa85c0430c4e06ca6d7c26b0c991b9e0aa809c8c97186420486090c961b9c37085551b5d1c7e38f8470a703438ca854887803a1d8c3c68d8500a604844434efb84061c4c2dc8efa9c4b102471240cf819e4e040684ef587364802701c60d1c0504461cd8111065a3b7400a814d018a3bd291ec76b1b0a02441d6814f24793bd61b98ef4a06b179c2f59034a29b17143b045cb892646ca1b0c3610b950996132867c9857256c61581c5181d0996132914c8abb157418086eea2e312ac2d391708e5b0fc449a417786ba1cb40bb47058e0a1beaaacceb70b0e3ad26c1cd830515555e2f485ef0a61555603b87ce9e5b3cb4221555388ba17c29eec1bf27b909be328826f03dd55461c987c49b0755246c1554f8a0213726f2c0ff006a3792aa6c38f0bed552e090901e9b2b120c6ca46f7857221249a886f70d5936c62fd8db0aa9312cc0db91f506cd551e3048de2aa8b0a9418b50d782aa435aaa1c4e309c25506293953f89f217c2a9ec0f9006a18441549131051554ee30f83e12222113aa9cc58d1d5d54de34195358c1a378aa99c5f90bfe1ab2a98c5650b8a134aa97c5610fa554b6292906eaa5704242fd901587e2405479b5529890e113a712c60907ce0f94712860923dd19761f3865d07c94eae30493aaaa4f12fc7a655258d22378aa91c68d1bc5235630684ff0d060efc46a8e3e879b0fcc00e9229079a112428a85610756139426e55219c7e17ec3b9551f88ba1dd2a8ec779089d37ce32b8df2aa3706e406f551980c6005275ec4991d794e7e01e9047273e0f92a88c0350a1a046aa82c65708fa) (ReplayFast.packedGroup 6 0x37a624784bd089d36668248de91b324a1c2088b7aa50f1604ad55049891e187c1f085211be253fc2274d9987d6123ca2485810aea4e3c2f88b810a42104c8ba910509be24d45a88b630d0649c45bf495b8ba246ca480d4ff1be122e6247844f089a5124247861f11720f8425e8df10b02536c888938f0e1b1c348d948b9889a123c30f852b0a4e14846f894ff10df12fc943470da3961d0433683811fbd1136a24848f089a113a2bdc57b003e00644ad457b942e006c480444d891e4f8430f844d26e24a843db857b29aa366408b887b029e50ac0218f810522412418f82b3053e0bbc17d848f1be21584a1585e708c64b8c22a93e10c3e509410183050e161c348d986cb29b60f8428a960b29d622e4596886f166522e645c8b6910de2dba45cc38d04f22a5c45c87beac172c9cb058b792c1a2ba403c88d8ac1b2364269807910222b3462e8abeac17000409a877d101a134c5bc5049891e4f8430f844d26e24a843db857b29aa366408b887b26da4c02437c4ef10de4122b04c023003a2582b03c1bd185558160e286348af7187c247844d26e24a849f087b71b3237c42bd901ea5430be49504e5f837a236a226c7b7089a366472f811c9b33187c247901707323662226c7b7091e187c1cc844d202e36667c08df11b32113c97785870a2650dc29990e326891ede0049250889b123c9f0811b023a1edca15816324ae16ec2265603891e17446f84d89891e10243048d8912da3d929f2c61d247136262478d88839f073c9f25601971a13bc5c341cd855a0732affc2f705fa0462afec83727614d4e28d88589c9b4d4c72651858c7e4612ae3c393072233aa1b3c231047a3fb41b38202939f01e44e749cb80fa01ec4e5434b86260d2a934c5f90cd619b42ed874086970d2c0ff44c7807a06da073c389246a039a0f0c02904220782073c03901ce05f2117c503098d06ce2fc803b2b8e0b3c11781b32052465e03185fb0626465a117c03b2b8e0b2416780630bf649a4146822f2bf70c4c1c452698076571c16482cf054a49a2afcc0630bf617e481582a91e6207ec14654f5806653d2724c0431c9157de15e8fc0abeb0e343e287c90f1a1d5c46d95f3834a0a4415e80eeabe3195c3e44ee79dce3cd2804c4ef201157be71d866aab8308ccae055ed80fa57ae32b942eabd30e4403d8752abcf4fb49f555e580f611f445555d7804e575aaf1c0630bfa57860149074abbf046c08a91e12a0557560318014836f018caea41b5836a06dc11b81d6a373018c82247058a2a460a263c0630bf61384303828d0e0a131a18bd571062d04ee156813a9f8f0fcc7e3505d864e48122abc51b2a9a20448f842d185a2155c63f80111ce91c8e36391b8890317e41c484ad046a06cc82e84808aaf08ec03185fb05a2155c391828f05ee0c7488f51b9a3720fa292fc2a524bd577623e8dc2abb7146c9d84f558a2a3d52aecd345089d575e2fe80390fe957562958db0aba7008c44955d18996110aae7c07b00c617ec3eb8ffd0f4d57363ca87a125b1572e84690b527294fce9f98dba84fb09f478154e3937e181c4db506b805a538a361c0630bf64dac83544c782021a4426f80ef0d560bd436184c6ab9300c423383c0ab8f018c2fd85f927bf4f7c14555c58aa253faae1c4c129fd39761cb8e5c8a93152409155c185ee0d9a030c06105fa03cc2f7812c9f8b02647e255bf86a64982adec2f91fd94e6e14091c4a68f0bc417b80eea4ab41c42438b4ea457153429851f780f20d028f6d27322aa125c902824121e235fe1008d7f01a540a60eb9028a3bf018c2fd82f305f20a2a3bcc7791d25461e1fd91869c7b38f4145519783fe1f7414650818a02140c3094f01863a097c1c44e3b8402454413593fb25c6087a6e9c60d0c1246c42f786f0896717e416884b29ba350f42c9939a8967010c25980630bf637448fa828a862f0c5c87682c90711318691c8145029a16c48cb4c5d858a4e825a7c0631b7253c48388a13a5de154c447c4950be10b961628f008213101c29083e680c70424031847880d3118c8aa406380d2018c1728dac90af124c2f847a588ee374a35cca1300a501a607d82e50016004c105800f24a203e403480f7197a42046638cd90bf2003c2b58657111e17dc551807b0f4901a6084860d0bf6003c03480ff1dba1e0c19691f70cce0d52034c0fb05ca03e40079251210204247d9800b0026082c89786090bf247dc24c806907ce411c1d88e3b10ae431c12a948b05ca1ae242bc1090c120b94840816104aa522c35cd1df169e47b454542558036007c47f4081810209543ad4069801e04247d991f709321dd4928800b0026082c2fc871b0782389c034865d268e17c2034c00f021247dc0058fb301f212643ba80130416494438d83c11c4e14541729081225e183430485eb0a4a154442184e90e56199c10082072b62026414880690d7231844b28c5d2a751ae617281090c1a18244998f030f1e215c66b948b0d722dba8fbcfb30c1217e41f48fe9080e495262ecac300f201ec62e4ac3954201f4561488f872617e444751ed91724f1284fc551213d42061c9839119713bce17e91f6998715b42b78cc283f306dc9e481f907020b5a172d12f05c920d623483c08d370a6c1c985f686ab1c5c8f6871085cb04243068bb128260d545ad829705ca2a7c103922b04f2)) (q (ReplayFast.packedGroup 6 0xc42348e3f0bf60edc2708b92876f17342ca852129fd09866f481ef835a4794231846124a237c42c795c5006a407a0d6c1ad24a207ba12dc8b91a3d07be1c8862f035b17548f281ad04c243220d6c5d50be214846f485d523ca112c1de41ab876e22a47c281ab0baa06b412d81ef08c2112c75991e5077b1384130c5fb258d07be4548f85035617540d6825b076e07bc2a68eb3250e3d2212dc54b2a7d07be7b188a8835b06ac45484b7096a3d8c0d584b5076e3e1426a84508357135c1db88a91f0a24042a6854b1be206b483886090b1e47941e2838b089e0ef400a825d2b5a07bc13081ab03e107be88f820122a20e0410f41ad9f0a0edc45489010bde15342a58df109b2163c8f283c509ae0e2cabd905f005618140f781f3035a0974ad68fb7223d07be45489010a960edc7c285ef0a9a37c4abd84d90b1e417c01591e5078a135c466825d2b5a07bc1c0825a920322a41db8f8d08ba24027c6c44f076d3e1692883b69e274de4231803120e2536c2284e7780625352454c8a911db0e34469c38f16e90976348825c891f03fc247425d84ba4eba454d4e5076d09769a38313063a0972421c1cb07111d7e1c5801487b7140445443b787220e345bb86310a0218c46f485270a420f6c454884308121d7c20283d90be20edc1d988cf8b7603ec95043b79bd2210c20486310a4e148420285f107b20f6c454875f1cee17ec03183b709c222c62d892a08b5f1834341945d0b7216bc7c248439bd218c41ed803523ca0f144548e1f1c7e0f040f985fb219243fc25a8842915300ac20595391ed247941e088430bf6432241aceb51f190f6e318883507b622c46f485210a4e102c27c85f10a0257221edc63107220e341c78993130a0f6c46748358c62011c6f488a9119e22c227cc03109f220d2467c5210a4e14047cc95c90be122c61c8838d16ed22a63188de907220e345bb83db87b6149c290838b006210142f895d5115122be1c78d16915313e47894631872218be1c98b9289af135c1c9839128f22e4a26bd47907220e345bb91cb09ae51e429585210a4e3e6c2f895c72b3a0e2c346861f0c0a0e44202953918de3ecc30886eb001207cc1e084bf0c5b2e5431688ed11a618bc458462d8c5a22a431588ae8c5b18c431688ceab8f0e441c680431f662dda33dc389015219ec336559da8f20e441c6850116ed3d9e2028e3f077e00247b35539880a00f47b492470bf23d9e25a8f66a8f3539426b40f59b2a01043c58491223651e46c685cd0b2641c42fc8f6901e914be01694d489af135c7cd852e89af14bc34684d7239654e47d8535ba6b60472a9cc52f0b1a37a61c78dd18722345a297c38d07260e3c6708035071a0e3c1c98ce10722344c26b91cb2a72571c29a86871ba23ec4297959d24b6018c6f455c787220e3c1c98d13071a338423092f08a5f0e3c1c985cd071a33841c5957b219a14baabdc3c7228a38faaa9c4190be154e61c8838f0726344c1c68ce120e2118c22892f129b73accace83c089af0e4c1c784d71a3d479600580631c7d135e39885d72a72002c03184d70a6e153471f91e529b641b2a9cc391071e3e0468b553586ea0812a83c40911a953961c988b8a9b716343308df0a8b30e445bb536d805a533a8e5d1cb0d0254d49b65449a4c208129b6c38d07222ddca9c91cba39649461d38feea3970e441c68393071e571c689900f8c3e3a827f7c38f0726347a07ac0cf01ea403c1c08feea2ff18647b7504f88c2554a241c44f090611427cdc68d0aee3e6a40ac815077d392689382048667168c1994de98aa2407a6dbd1810b5a1e2a6ccd1e72b3531ae3448de290eb189c26f8e4909c51ede31292750a56392426f448f8b1e541a13ec01b04f911362059040874f123c6f8844f0b5a14941ce861f074e539429287b72892535401e83a7297e123c6f88561089e16b422a839d1172132430f94250732134c43a88d910123614226807300ea244c54c8a852322162454a94db0e3a51641f0444d8a4a1edca2494d5007a52fc2478df1089e16b422a839d073223dc4fc919113ea1c7423a84bf1b310e9e3db94490c3e123c635844d091e113c8dd92e31be215842d684550f6e5124a6a803d0a4a0e7445c84c90c3e50942cc93650ba241241f086711d3a50dc1f5864329d6413c1d384e50d564db46f443a789a236dc1d3504fa21a413c2778b32a09f44343a284ef00f22a62292c52511721324226848f1be24d948bf907116f930ae615957a8a4b413c2478df10afa113c2c4852508ea123c6f8857d089e1624292904f13da494401e89350032509454680730ac222e430f84bf097a36641f095670a2a39a45b1504f8f6e512430f848f18d7413c7c44c2b9856581c0e38c6aa2ff123c30f917f1b12113c9b884610a491b1636291b68a4b123c30f8d951b1243142f883e10a4a472a950c11d2542045aa3ec021003a23d28bfc8b909921134247861f07c251f46f8917f089d530632394c0ac070a3c1a1828aa89f008ca2755aba5b224eaa1bc60b1e8122e645c8ba0a6e317442e551cb889a123c30f8d99097e1c32046c14f011941262f385cd085a0f826f4c2b301513666226848f0c3e19b474e9603239521be2478ba11b3221bc6ca9049080e4a1c6f84d99891e187c80b8df10b021354a1b486f889a123c30f8d990bd237a4abc886f089d) (q (ReplayFast.packedGroup 6 0x24043cb882309ca4e8c46d51ef852222028e5c47726454696aa687ef22ef146c7864065857221248208065215d456e8588278a28b0e5438e50df8a220ab408d509b806e184486f909aa217146c1fc915b1e6942be01b85112b62390a84dc0370c2236ac5de8fd2911b03e401a85bd055a14444465087a5a618da741c1ab058a235c3a982910f424f04741505f8daa3e323cdc1ab0f3516d644085b522153f1e28d8fc6a0930b1481fd3ed205d40261f990088c73182c31c4f4b80663d2a7f7c3f32ac93f360d590869f6f16c42cd4e978736408474b4f8d9af235d41e8920b03493e1e1cd8ee89db7181c3418eda8c5740843158f8702124b9c1f445af8a56149c290860d09fe16bc7b385f09e4b3c941c44f4b85523d2a763d28b1d8e426a6c1c6911b053dee021803311a13d2e07791311f453d0e7a191090ca11ede34487b68393181c0e44f49872a433227ac4f5115d083e2bb820e881f00f42f88ebd081e3fa277fd1b91ed13bbe20e95528aab187439890f50aaa18c2759c1ab283a17da74ac4512496518272bceff11b11f56346847508e213fc27987d51f6137a625a8f4a9bb30b145cd4dd18cae15acaaa4db18b9a46926a2d3fb0cd501c60d580708eb30a5c14a875898eb37640d2496d9ef65532480c1ab207d23b6272880e90770a4491e44e18d121384002956c8d8b0fe4904909a8bb7176c36243918f0a054c663438f835643a43e3438d835613bc92441ab87220e3441d8b7703560e3c41d8dd08c631b2490b86d2835718c40d5839291ab13547ce4631907618c2469c78d11631d5c96c483ba4a2539441d48af8d124e3c2c084e090af121442b45b5869216d243ac031014520ee0d584510aea113c41d887511d9223e186827890eb201c2808eb3078120ee1c6838f006a338a243c487111d0f665a78ef6872700d428088070782102c01a83930a0203ec29383c1078e10141ea83d90bf6550c45885f0900f00d428080fb078e17ec26f475f80c636c2375c691020221d2316c5e9209113662a9854d2209135e3ba924688df41341e143b387660ec2236c5751e910ece27993968763113c2288485250d0ebe2ff866c872713cc20391e5077e0f04004933287173f3480c426189324b1a0f7c6111e8106ae0d58c74835b184474a41ab87260e2c23781ab097a102413083ae83570ecc2378393035a0ec41c8846d09ae06ac295852103de119c25f84c1243e201c3168aff14ce1bac26c462d8bda183427f8f631ecd13666a289a701ae13621d9c46f07160e4c1d983af08d90ece0d583b2875f03fc7a684bd075e101c8d584dc87671a54237839307620e4429581ef097a12fc90f83b2893703fc7a684dd09be16142ff85fb1ece17c485290f883df0e4c130840903dd11be1c883b1115d11b61c9841b806a1404a90438b876237a41c9838b083612f4204826088370ec41c9838b0a56149c0d584d7072207bc2f684bf0b36487c46a83b38dd618b21c5c38b07620e4c1d9862f0a0203ec2d685cf1cad0ece1c983b30a021d7a1d9c393191212f41d780fb07623d3426f84dd107617fc4ad4393871a0ec4a2c41ad87620e441c6838f11a612d41c981ad19be0ecc0d583d508de11ac0358f988767234c1c8838d07620e3c0d68cdf093601041c984b507160ecc88880fb1e9a20ec749846c87670e441c683b1071e06b466f804107260f9c2ff877311a60e441c683b1071e06b466f849b072612d42d992da835b0e4c280896d0726234c25a849f076606b407d89008767234c24f83b30c12106c7c6496d8766234c25a8041081207bc7a843b391a60ec41c8838f0766127468a43b391a612d4130839307620e441c78eef093e3e147c685eb1f6e542426f883b1a3217ec96383b107220e3c1c9910519560fac1d9896d1cc93ede07d83929f1b0e4c46992e70c5d3e162d990ae87270ec41c8839311a60e3c24e8d1291a7234c63ac3b10c61234e1d8838f11a637424b6c391071e003c01c803f09be264c63a868924e2346a469c96d11a6010445483af24353d8e2ff85d70dde0e0c17d91768baf17fca9985d70d4d3d362d685b309b925b646983b107220e3c5c280411eca3ecc1304901a28a153427086890a6d234e1d88391071a0e2c1c78cdf00824b2c23748cf8be2153c2aa883a915301041f1486f8d2204049d743b187625394476472789824c921d8c38d072621bc1d8434fa1ba1c9c1a78db48ebf0f841f185f912d9175e1a7872687630ec42eb8fef1da2118422e8463006a18bc28080fb250e407c81c875e912b156c80f489181f24ed22ebc4930bad22362ef811a8c5f14041de462b89fe1a0c26d45d7a9ca0e3446994e50762112c82785d71fdd106e20d92c68baf13cc1de44d991222234315889489ab00247a8446980c618121dec0fb09b90eee11d81b0876f470c93e43b1871a0e4c43788ed08ba11840f78eb3254d09860f7914529ee37a40f783af07620ecc2a68f6907b20f541308527119e17c2130c1ef0a9a0e441c982610a5a413c69d426183de0f548a28df104c207bc1ea83d909ae3ad4386426183de0f541ec854d08d217c42eb91b283df0e441c981ef0a9609842318de92a822e4a130c1ef0b660ee41dd91ef2a0237c423841ef83de06b48f28261076e491475a863109c217fc2fd83e500123d321dbc26103de479426b83910726) (ReplayFast.packedGroup 6 0x3fd45cf80232c5a58bc7fa96310ea648fcb1692c516d558c6b16962f00464fc4b124ff58b1a1a348678df108aa11dc3d8c7a71fea1ec2b12d625198958be03a807913b558b601193d4a7e3008c63a923f2bb62eb292cd61b11223dbc1cc92590e3a4fc45d0483b907621129f8d3f1004648fca76875316de4b169d892c527414966b1692592c5a008cb178b0b2c3a2b4ab17c02316d258ac5d2562dac5a01d403c89c8ac5b008c1cc923f29da576cb14d0e3176d4a1630e8fbe9b030a446c04f6f874e3dba862c27912f941260de90489b6f31d414d95cd1245101e07a8db7250a46021f1c03108c6101c28383c081eb1e2c2c384912302010407a90c507c53dbe7b7801b126e3dbc011801f13de2dd4b0fc46308a24bc42c38eef248e4b8c3ba5273a3a647046f64f6fa4e64f447b7962ca9e30a5c465504d8062118c82694f0ac271e1477452d1a5a2062a933c03108c641c4228860924cd3dbe1cc92731ede584cb0f96290d0e488c6968cb122da338ab14d2732c3e4f44b17561fa8c6018c9da5273ac5249cc00f89eea4e758a430a961f0c3a4814120849724e60c6c8e28201043e09ac337561fac3e31d45c4541da83a1342b17cd2f196258ac579561f80ea01e44ea50ed837e0a6c3ae87a1052206946c0c2bd21d9284e50985f91b0200c4b0f56298c2a58bc00b8023273658a2509c5f91b0236e4838927f142558a6b148b74ac5f1854b17939ba5c64a5c24b9273240a090433e939b0cdd58be30a962d9712585454756298bf258a281fc1bd207d58ae03c961cac533604b0fc4632099584eb09861f2c3d589e073923517f955fe246957eac4b29b46aa962380ea5872b10d1910fca4f12b0fd61b170d58763a98c5cac3703ec7c0524da49a069283bd0770f8958663ca87a12b55585e03a8c74ac270e9cb098b86ac2b01e463a5613a0da018c7c04bf98c3e2fe2446d6130f9104ee09d888cac270004a5356118c3a187c5fb4c758ea64f12315c51b050a0b143158c749ea711547a94f598bfe36cc7ac5539aa723ed237dc1bd200107360808beb1d5e07341a486faac1f01dc502560da8c24e52a3fd47f182d386e11d8e752792386c16b560ba29e49a2b03c6ed1f560bec14555c9859e447a7c5cee5108936863f787fd1b4115de34385010ee6424429485230aee3e2c77795c8abef00ec49655f18a362362806d00d2a993df67be954cab8f006c3a84ee79dce3c12acecfb32a823ed2abdc01f0ea155b614b875caaa7001c3f887431b0a0fc49148750a1fb43f498c832eaa7f11dc8a351cb8cae472aa9dc7852769548618d9028aa0f115caaa51cb8892472c46c5305852e006c1a09304a9831d4c3df532781f61eda918c07b0ea1450e0219231228639d411d906f29821c8c3355197859e0b24021823b2286465c240440f820200b4152815f264e103c6ff5505837257daa7bc527008608ec20781f8a9cb3af4256422f855a08ba842d0851ce9536e34181c89d773aec3da549ba52e0e22a3cc6a509bd437e1ca860d24f53efe6ba8d790e6206940d182bd044237b47df8670827700ac345839504be03e4820813b21be44747484fb781f61a2401a85012122137c91385291f6d51866bc87b4a03716bc295868924ea137c279901b0ba218c2224c4490ff61d2a9f3c75327cd2ac60208e2494231a2c43c4955956228444aa545d8cae1d4221dc43b0f61516603d95049ed736cc7b58718a83b36cc3a750178d120e6c2959275220a387480d90170bd236fc3ce53eda52e4dec9b583889423489450853db9b0a1f12316c52b0d1249d470e862d09bd49363a987a08c5b493480d803d0c593fc61008ff127854f063da949b0f8906ae0d595f09e3b06ac78e427d835609f235cc1ab0d7147de0d591f68ebb06ac3ae53a3835654ea419c1ab10653dc60d58f7091af06ac46b40038356000a44ec1ab11394af60d592bca72f06ac9ed450b8356142a422c1ab108946b60d591ac868306ac1a0474783561d1a3a1c1ab0e851d2e0d5874a8e9f06ac3a747c983561f223e3c1ab0f8d1f160d587c48f8706ac3e145f7835617da3dac1ab0f691d4e0d58752800f06ac003408f8356023a6c7c1ab1b1d369e0d58da6a54f07b40334eed9dda01aa3a8c1ab0ea11a9635290f485130a245644f8d857a3e32945c6070736473a2dec5111cc113fe27f85bca43f20448d046ef9e523d3c44445bd8d0a183401a8511111a16f415680f92966569c3774f75a54e3d827abc51b1eea3d5c2664f9388aa3982469c7e911a61fc2458c79711613d9674786910a024a2c8484e8f82021a441c985012122432488285270b3513fe342887885471024304902109fe541c7b282a3077d192e90f8e8f0c963e4a711c02b072a00f4823840b07ca575471148cb8356232a9c7c1ab0f921e5c0de801b24124c9682c8188a5f306ac97c5323852e3db296dc6092a4518ae405941c8b5f16bc31552a789ca2222471c1ab0cae238a707c45700ee383a950c5152075238e28d88e2a51755d4882475583561d5293ec29127b949461fd874485130a240098dfaa493115c03b8c1285131a3c144521b89de008c44d521789de226a144c32905120a3244dc89b086a1e9c21f910ca41706fc3cd5209837a1e6a857c6211d4133fe8578db489670e54259431786420c5a259c4b319fd236e0d587c90f8a)))) (q (q (ReplayFast.packedGroup 6 0x172c241810d167e1b7c47d84078f16161c36f84912302104c45484070a6523ee0868ab52236460425d845511f630bc5108963136630da47dd18108aa12ec0868a172c3a01d450f88fb18ba1f948c84a17ac46285a55aca192c4630ea36fc6232235104e2098eb68b974acc36f85cb08c641c422884770ac237146e58515021a49cc5a545cb968a1b7c55a92b3021a04bc2e5801913cd172e49786872446005c1e48399219a1cc430e90df00c6172c60993792aae14c427491b11c4e4e62609c6870de215542f58127203d2d169598483157304348bd8b4a956b1b7c9598483021a2ad4018846320e2114423b85611b8a372c28a8b4524e62ae25a2c079235a306255ac483256604349289639021a58745a546dfa566120c6098ab522f609cc0868b4b167a0e643c292ad25c64a5c72690cd236219f45a2861308ee4f0c1f882210152375c36f94309c9b4a5c39892ad0d0e0e648e7871d254a53f408187110dc20c9487a93090712152c726881f29d52ad60868133150e043403c882f235a4ec428a8ec51695273655a80211399304e0868c1318a34e0c6164c13821a49449598483247e0a6c09993a127620af428a92ff1bda30bc5108c5107e2304c85ad0b511554bfe6f68399185e438ca768c5487c70f8ca1541f1aafe07c2959c10d24f30e9c59f5187838a461a928c07500f2273261bd4e1186d414eaa68f6f90221fbc28d90529acf0fcc1d449b380ea494225dc6192235120e086825591222cea0f8d04f0905043612a81f1021912561f987af216a498a243c487089e37c42c392aa890f125424392ab25e10436b0d84bb021a09547b792b31ace006c011802d07922de45cf8a13037e3a844d98ba324f20af47898dec9367118c228802d14263a840df8103273226c4add89b2a567359c011926716f1359e6b38ecb160a58b49e28ae10fde41c423b83cf07f2587c4904ecbac2a2e7a6b3ca93073201e4b158f8b0d472e8c38e8ba489770434b0d889116d1043612a810d03e34f449cd410d84aa3dbcb2293f12c52359c9e58891005a0f240cf86a308c641c4509845125e211dc75085610b0e372cab585152a320114231956b0bf61584016819f27323bbc2f883c10976139475380a109a20434103821310122044037878d274206e40f892ff05e23b54367958a8d472e041cc8b7b037e4b8c94b861d219a1cc433e86132716172c9e186a308ee3b2a6b3d3f1005a04cc6b38a8d08c641c4509845108ee3a842b08dcb0a2a587c95995cd0fde2044b2152b39536248c493829725664f726b3c13300f2592cb0a883710823e2c50993b127423a8428a82bd1bda359ab14cf6f04aa59149f892672c52006c9e58b81126a185c3438bc507321c748e78891255a4a5c39892a529fa040c38886e1064a43d498483890a96393440f562984aa499c7b7964527e204cc54680791f160e645c0871d16fd4fc6b169629152a008c03c883710824ec49d08515057a37b49f85629804604cc8b683992c52592654c96478e3a2a6ab14c023026645b41cc883710824ec49d08515057a37b4b14564584aa3dbcb22964700365924448961f126559264488b62ac8f224401696472c9a1fc4409964908c641c422884770ac2590ab26d4a7106e2b52b23d26716c559164488f6f2c5a2dac7b788910046591caed883715154f2eaed93cb058a1f04b22564b908258f2b24cca12c2a2b32b23c39915162dc441b871d29da2dbab22c1831ae14d6e27284cb26b5306645588131831590e1e78c1987d63062b12c8cb131504ceb0e95db0a360b1462e87c104f6204409953d18c2a4f42772cee51475095612a93fda3da4e9e1cc939d1dd10b767c0806305b9496616288d685bb0b7491f87f0a2ab455424b93449dcb290438e8a3e8b7b03e477442559ede496444893fd0b7a0954b128ee528023e044f94ee5873227d4b2181bf219a18749d38fbf052e1e3c3dc82791dca2a7ab21c9f5037e4f2c4fd562593d616f603a801f04aa31d491f87f10b7a590c66296251f16437c6a956439f02018c16e45bd80ea007c91f82550b7a576c63a8bad00ea007cb1cd23f276214543a98ec5a5664e822dec075003e31d45b542559d8a0e6430491cf04aa27444f082c527421fbc16e89d9279659040de802b11e9095676283990c12473c03c85bd04aa590c00d964514e658e44875645858a4e843f782dd13e5590e91f961d0fe20b7453942558c1228e4b1c82dd04aa142c3f845bd80f23b141cc8609239e27ac2de801713f6590662e8a7f8fde204479d45bd873218248e7961d1f1616f453f4ec580ea007c1cc8609239e48fc3f88ec505ba2da4b0e8f8b0b7a357216ec58d0d1a433cb1b82dc9d8b01d400f923f2bb659047c5801f073218248e78bb70b7b00d428885bd2082448c1f595591d8a22aa7c5c7530f7e0a5c7c58d92ac8301d400f923f2bb60e64b1fc609239e2dc29fed25915ca49649fe89ed003e2274b1ed3c516f54ff692c89ed003e224492c8f6f27fa58f4b15963f0d0e185c5e28f8119f158feb0d8cfcac7b586c64f53fd80f2007c91f889d2bb62d8c9d8851527fa4e827ffc58d1ffd58ee3a98794a4fb0af493e4f3ba96e3cec7e95639823e3d84b1bc45d0b6616343ea5635804658ce1f983a92b9958c687189c4a58b008c0de939507e602b292cc0231ede4964448962d2c5e) (q (ReplayFast.packedGroup 6 0x331c4d781bd0ea61e8470c90011ab1022e10480c901162bcc05982e107ba0a6c3d08ad7161e06fc3ae9001052e2c6486f8b1685c302cc06483dd05361e841708b0e8167032450f83dd0e9e36cc14d87bf0f422882045c20901920f7450b8a730662022c30f8ea114ea28f43ea8a788117001c3ff874f0efe0a6c3d08795172e15b45d481bf20c6061c110820703fe0c1409a8137011602cc221433194e627dc347874f1b660cc42b6861f092a0ca4269828d0a2a0a4482388cb136d12560df84950eb90cc61988d4294e71d3c6d9829b0f7e1e8450f8a219d4a18241ca8a2109aa433445c81bd197a40046a64a218c32385a50fc6190c120a2250bc20901920f7450b8a1f14b20a6c3d08d170ada32c46938e69037e14540019001057a37b46974a1f8192285c347832915920a3415e829127ba349a50bc3dd05361efc1ca86091e8e284c8668cb11a5e4ba46964a13872a438a4f2c4e51eed1356407886309ca145426a88c0936706946c0875c92c706fc80048b992ea269c97489a885c306fc17081a48df732cc69986fb13350826064820919f20f745268ae5113a1d3c6d98ce319de15b445c8ca32c7a20ee419883b052e342245cc74f1b661a3c1948ac9051a0af4148883b27ba340241dc4d30a2a4a7cb124833872e45fa3eac1bf2ad91e2e05481fe8e8b527c8b2919089b70ca4564927d051908264fb820909b60cda2f1c0270abf20ec3a144db9742115c06483dd0ada001c3a287ff07d6110c46c84770a2a483224acd8100051236a2d8844866306fc198433781922e5a0bbc2c52002366c7f186bf037605da198c00305c30af456442098192123468f8a5907ba1d3c00387ff1b661d4c3d08795170a115c41987450886139c2758eb306621d7481981a3066e08240d2835f05c2178a198c5c3094e06fc0de8f8f066112360648b870ada2e121eec07d00f250e2064d61b01910bb60108750829300643f54133807247b2086c01901ae0fe40e280cba1a61d0a064c0c916860524065961b021a032459640cb8b2650f49f080cb02650526b0d80c9021a052424a8b2c829304cc0a442dda39e29ca0a4c10d01920524b0d8a09154e007c03983991f16587463a8bff18021c745fd414985da0434064878b0292007c1ee82dd00e651347c042dd8192052444882dd17a90f7608682ed019205242c688911f0211445ea8bd70016018cb1b90f903e10bb6099810d01920bb41ee961b00460e645048aa700e658b4b0e8f8b17f630049fa91ce87bb0bb4011810d01921e2c0a488911fea01cc55142ed821a0324176855f0b1a1a347c08df108a2492c031848d20da0f7426d92ef0fa9157e45c8bee85db043444888fa829322445ec40c985da125406440cb865a3b743c180cb0136052224ad43d08ca164c9f092ad065a46fc76e4483a11a41941f584e50abd0f8ea1e919d01361e0a064c0c916420324176849507c641c423184510ac211dc6e284c907923c4c9398b3487c701a423184510b0e00c45098ea120e24bc493383e317e22fd40df956b25c6040c03187750782153475890f517ee56ec24144958192125459383992a762c948b68b332c5a438c59748fb874e2f5a3f9c68724451e1e0b384bb88061fcc3c342ed826603241768b20890f3f340c1879a85db121c17684bb273a31ca25dd1ed090d0bb6099848701920bb450284bb140e1e141cc96351dd223e225dc78500460e6425d918114161154774962111f122a63cb93d685db0bb424380c927a22c9c1cc87851dd258d4b16894c85db007c24380c9073223ec4b186b30dbe2f8c4548bf10f0a529c9e2916d037e3ba441f91dd0ece252c79984e700a60bb431b49638192121c00f88fb12c65094243496391522fc45fb895d858a579a47dc39909762f8c454878522da2fd4774871d129641245fb48a997c61e1424144878266121a292d0d30fd1121e06489e50266149424380c9003e22a40398a84915345ec003875318ea3e2c9d893a10a2a0af4597839921c637b460545258266007c24380c9073222a44488aa300e6001c63a8bdb0c12473c29248a9803e121c064839911222f54551962d00e62f6c00394ed17be1c74292d5db17c1121e064848702660e9c246ca07154a007c03983992c3a3e2c63a8bf717ea1c745f84487890e04ce76e81330f05121e243848d073a14923c5c89114051236064889117ad121e3c593e10b26121c2468b748b9730442bd44878f16121c9f085930f0a172a243c023151e121c4f7478b819212561d38b28891b123407b84948b97123424ac32d1dba4ca40a6448780e61e14a1e845527c2164c3a5876d090e4a540a793350121121e2ee8eea89074ed45eb4133ab7e426207ac073000d032624a84c90b9604cc24385e70bde120c086846301ea00c483883d9169e1dd423b80c907820fac2ad92e50522081418282790f7235e41e78b3e892b13242e58133021a0e6459e8785244a47b2209c3f92c09101e16292bc826713242e58133092a120c55c8406826704cc0868c508267104c2648483080e172c086813316961256343922322a9104e203810d0826279c59e892f00ea1252209c4c90b9604341cc96131679101e26485cb021a104c20380f5143200644ae853380725152203c10d0992172c209801709062cfc6c38153080e15ea209c5cb021a104c07a8b3e8827) (ReplayFast.packedGroup 6 0x1acc5be85012122137c7d385610a2a2ff204bc08b17de304c00f80230d1a025c2b38de30bf2388c5c7857713dd159e3468b75170200f4a3b40979f36009c139868d01921acc2b385012122378c26f85830bf218347778e23078214dc2f7840123d6025c2384d819d2227b2628c0230d1a551c5be4c3b8eae1f041724567a08a159a609c7d917de022c3468c1318761f5caf2851507d6137c8c1841b18a236042aa8b809b031a343eb851509be020c2aa8bac98a301e43a38d750e9e1ef41628f3d1b522eaa61dc08b17de304c82296151711304e60980790c520e6c5d991cf186f3e2c9db4c19a08a2e2a609c62900f21d3c3de82c51e7a211e9db94948fb32fbc04580c90fb2008c00f884716ee15dc4f84847908e1a345ca8b9b16ee06fc6f1860d180356ec5cc48478d1a551c5bb47d981922fbc03c8747108e30043ec8c0b80f21d1c6ba8b9512c62e6a600c0c9208a2e12423c07917de0324045839b17fe4a2c4234bff80f21d3c3de8b9b058a438c79e8b98812f0d3408d809705ef0bdc0374bfd88aa3cb25f7cbef16d9020e0df847d07e2020cac7889e97ef1404a9c4bef956e022a5f0c38524d608325edc51b0f5a218a045c08b152d2d3e75287f30fa1209e3e7874d0f6a1f4c252847b1af2169c8b883d10a2e209a5a2c5d51cb9022e0458ba0959314543784aa3a08a2e1a390cea51a3d100e182875487bf4ed45b4408b811603241ef83c90e42100c23e856d1b8a372c28a86f11765100e064808b07be1c841ca83c90036007c0cf8403120a285e0228e908807022c1ef80c90e420f2400f840313e229cc50b8b9a94e721e43438b9a8807022c1ef80c90e42288428d87ad09a6133c2b084e51ec229cc956929708062e54ad98b9894e7007c4f84a218192287e9da8b668de30e5486690df0de238bc6e94721803e008c390847d0ada372c6e28515170243d46f682f513da4ab48e980a917f91c860118b768807569c8c5872087bf022c00b93b508062e2c1cb861f143e3a845108a731ce22a8c954873115724ab43bf8015064a474c1ef9219268a19c42148e629573006c55ac01f11ed2a8e00d89412b6624f2539c56d0036005c43c8ea511821a1c27284d10f5a2702510c01b002e39c44994a1f8036008c00b8e711269285e30e90df0e624ab494b877f064a474caab867d2366564c25049b381521f565fe83888fa315b47b084e509a234bc3d6c8130f82202c6ba900103063f8a3bfc7310d0e38c4321d4fd0e21159e0118ce28807022c00d801f01922e14198c9f1066224e209bcb851d4a24e2059c61f007a56d2045c137160e100c04580c9026e02cc9e987470fae35d428a85670c3a1cc46f682bd1ae608847f8456781661f5c28a93d30e8e35d41e486170e6237b49ff82bd1ae608849e186710cee12842f285cf0f5a454439444959b4217da201c403019204dc246d3d30e8e35d43a787bd1ab20b946634403819204dc9e9868f0e8e35d424640b3a7a6100c69c81bf016634fc94287468167100c69c93d3037e1d1c0598d75200232e2201d3d3276a32e43a787470f7a35d41728d3f0c2e3e2c69e864323f63efa0b4c61723f904de04580c908062a4403e8747092a04dc3ea8b0e826f01f43a7877f05361e843ca923f102615b4af88b13037e43b46d490630eba061c56d82bf0586092c14a827510c61f4409b851902d11256548807d247e204c24a868710c6488c28a8ae50e62503c9ff8b16892b2a4403e856d2be22c62201c08b00f2210441b87470fe21ffc24a84030ace11f49a995e50ada08241f5844308aa10d4272839f136218747df81bf037a340492389b693634f146b1456780f21d1c06485670fb318747df81bf17291f560df92848acf210437987d50ace4f146a347d5a78a32ea201c0c9011601e441b87ff0fe21d1c31487d50fae11f49a995e50ada082428c851707d6110c22a8435095613941cf85a71156185c3ec8fbf0d6206f420148ab9a160efe30483be8fab125403c87d5197a211e7c58b988c870fac45588b508ee145490c864321e91f5603c87470d02181c3ea86170db61cc487a86cb0a2a3e323eac8410f7e1e845b382e51735159e420885d0f7e1e8403c851b2be2159c0bb449590821e8403c868f091b0ca4564828d057a0a446b98221091908262b6884681170324045820927a6125457787d5117331d458240b38ea602ca3eac39727a645fc9da833116122b4ca788920892b0324104808b1d964f4c9da84951a3e0cc41cb917f2bd2573426ac9771f1626c224acd1319720e5c8bf8f8b1a7902ce3d080b28413022c0648209092a2a4426a833100fa36da26dc07d0ea1135603e8c7515e1125610480c9152201f45798397276a45fc58b8f8b15ad082604582092c2a2ea2104c0790e9e36cc064862904120e5c24a84d5276a45fc3a78db305361efc3d084db281e3e2c65144db99aa4edc17294c8892b18641cb807905361efc06484950c123a9470c82891c2e573445c4495872e01e414d8795019245fc9da833116ce3e2c67889a71e8a397a198c39720ad0b8696c8998841301e414d87bf0f422e142b693b519620b94734851504123e2c6964209a40634ba059c1bf1365022e045820901920f7468f80b305c2331c6a881bf0eba0a5c30f8ea11aad0b861ee80b30d1e136c6a840b3872a182475286191bf6))) (q (ReplayFast.packedGroup 6 0x2e5c76e878325aa20ec103800d1a02036e22b855f004e26da006c0731f164edc110889d0f421efc17287470ede003442c8ce308fa1f5caf28d73016a02dc29e82c301b6171c3c34859872e41148bf898c801b01cc22b855f001a009c8e7963090771e0c103827c8b170cb476e88651e0e162c9944415882a2db23e8c6870e6250d43bf411182223fca20ac0831cda2cc2041c08301f61052390c7bf0f421f4220ac0ad0106032420a872110764d24a09806300262f6c8ac483ba69201f4031801310b231d4582939f0a3620ea42cd34900c6004c42c807d0ea648fc3f8806300264d4c86689b09077433458947218e42020c056883b175206fc455c063002643345c5861f293a2ecc00d802300c656ec4a0936116f920ee390801b004620ec04148a580c6524a41dc0631b5a4c1c30f88a526c224ca390c0c9010602b420a807d0e4222e403e80630f0a31d45788ae300fa203c2728f691b6d1c860648083015a105441d872090b35854af487bf0f420b948668d5490775854af487bf0f42018c00987d1a19a0b945d64721810602b406484152bd21e843ca83a52915123630f949c882b123420a8b9328e6008c5bb86dd80c6004c0058b95037e43345cd87ad2002372479d4415882a2a440318013219a302a20ac48d082a20dc3f8881300c6002ca388b930f0a3cec5bb448da8e6018c0098b85172a433430f81bf17365274600441595a2523c57d40ad810603ec04180c9015a10542468721160e1f445ed86dc8ff3473c54d47d180c6004c7a38ad68e43123420a8b0700fa15b4af886dd80c61f4454d448d9522105620a941308fa018c009856d1b8a456220acb93082a008c031801328e62ddc87190cd03b72e645cd81db25d1105607c80630026105436e90cd09191b76af283eb08fa01e400387ff0fe2018c00987850ada08249a9844308aa10d48e784e51155105603c87530f7e1e8407c80630026105465c82e5219a34fa20ac079000e03e40318013239e2ffc3c288130fe2018c0058c9d1e763302056c0830192105436e80ad0ff21c8441d959f15c920ee00d8aef123a2b745a78ace8e431b7403e806300261c840de87530f4220ecacf8acd2002473c574483b80fa1d4c3d08063159e400457a87d18c2e5242390c6dd00261c84acf8ae112362b342b6929f0a2a134c8bf881328762b9a390caef123a216456e40ad8106032420a86dd00fa018c00987f90e4206f400d83410f4202b4acf930720021f448668cfc8fa3567c03e8007102615b441d40ad80fa006c3a38765000e1ffc1a087a1037a1b74031801300162d9447689b90ada203c27291e5078e0fac22a80ad08851c863fc80830192105436e88cf0e42567c65194232b3e018c00989350ada4a7c28a84d3239e1eb46854721919e32c45ba87d10e4226523e8c063002624dc8e787d0919f01f40318013000e204c467959f0c32285c56f929f1f16385c4c64adf8a2a4e7c5bc4a1792e2327c94f851510c5233e03e95e90026233c47689b9101e13947b090e31f16266a4dcc7bf0f42018c00991cf05ca348a476c07d1f16438c67248cf92e6326c656885991da3d823fcc0f901051b763c294691a3d1056007800b0dba105456f8e2515d9105636e80630026003c0058079082a06f41a087a101f21fe47128cab2002433468d47f980c6004c64e90cd200233ca20ac00f001603e420a8e2517091d3e8e78d1a882b1b740318013001e261466f8c9d082a186487190cd19e233cc7a181b92b751b763c28d3a8d4b0fcc00d8007116a1f9c04bc5151ff63fba045c51517c9020e54b808b0d1a032404b8083002e006c3528f9b156e24e43a785012122137c2b0851510b21fe43f687f108aa1ef43ab897b07820b946d886dd13811d3e04580970106008c35283c90736067c50b857a8d4b020c00d8097011618fc49b85011eba3ed42338ab88c7f006c01189348b071034abc45778a023d742338fb48107025c03c808b0192001c3a387f10eca35d42c185770c7e020c96286a508fa216444f87eb0a2a0fac8c1841b11960a5c68146a58e8e35d404181bd20021d9400387f1258a1a345bb85011bc6137c2fc85151f7e3cd46a340838e8e35d400387f10e9e1ef4346893910b2227c28a83eb09be460c20d85550d4a0b144dd8083131d1a966d48f3d137118fe03c862917fa01e400387f1019218fc42c851523063e2c4df463f80f20e6c8718f8b134d15de2c180790e8e35d404b808b0d1a0e6c064863f0aee06f480086a50c3e18144678f9f057a512c5d948cfa102137c2958bac8d4b01e43a38d75037a40047cd839b025e2e248318f9f04420af4697861d0e6243349e18ded261219c429484b9119d15de03c874f0f7a24dc30f93632c2a1a942bb463f8b0601e404b808b0c7e18a45fec61526c6232c14b93b68c7f18a403c874f0f7a3e6c4cc861926c61a944e0852b21ea1b8431f87d99d7a55e2352c2c51e7a538a2c1c08b012e1a945b680790b051a9655b897a8b07232c14892dc8aef1a341cd89971376188c295860509be1a942aa45678d1a31ba04bc07901161a343ec80271f36304c0118c51012e11f42b385770a02424426f85610b0614547968eef1e1d15de23e8f9b16f62e040df85770a2a14a42918ddd0be208845f7c7310c3a56449e145778d1a137c8c185548acf11f41e480790d1a) (q (ReplayFast.packedGroup 6 0x1047d4849d048243ac068447f93260904853827c887f3f3c5c24415a6da27c21e5c51b17010d669b6890e86233d844f2811e83d707ac6d74177801a05dc00b8023003e006c9da8311072a35f4499431194660dec4b8417781922cc40068a1f00fa15b49da817706220d645b2431180820c420bbc56d00fa05dc0b295f10536139427795cd19aa335c4bd95a32b4e589a1bdc039255a00b40709627024a4a9a1acd5f119460e54b1f4311982e01f4822897105bb0a6cae6417785ba05dc82283108667115c8e3431180fa0a6c40787950f4213bc96c897c82ef05dc65942dd8d020724658417789de203a0b3c8d31e190596886923f086a112440987e7099a0f2cab24083a55a462c944400d81062cc407b800c816f008c00f8a48816b018c00991cf0ea63e2c3d087bf05ca339c8bf8d0e801b020c598858b016a003400f89c8816b02dc0418b31001a02d42c5801f248227ca05ac415016e02d400680c901062cc40b3858b003e1bcc4f881651dba088423e83c9003e27d44fd81bf159237720b3c0b7001a020c598858b003e305c55c803d13dd059623e851b26a637143f687f10aca1ef442d875702ed036e00f802313d902d600684150192020c59880b5016e036c00f80010b1618241ca81670222059416e41678222298206dc58b0c120e5400f816708fa036c8e789fa81b7402c3f780da82cf007c3798edd239e088453487ad058a146c1bd94b709a60ccc47440b7801a007c01180831662162c4f640b5816e02d4006801b003e020c59881670622159c2c58906862304444ca4167801a007c0418b311d4a162c96d8a5482a343344ce40b7816a18241ca800d0036007c0418b31016e05440b386190b16386448741678c120e548e7899c82a33a942c58609072a473c52e40b7882a003400d801f002e020c59887ad016e054430c88c109ca133c26885150ac2383447b415192060cb476e88590f0502de752858b13dd02d6006801f0046020c59880b50b16291205ac0230b16172a006c083166202d400692d51529003605b80b5001a10540418b3111ca03240418b31072a18240b387f90c121bcc0a8822b0a360b146d387b50f8e3aec1828f5920bd08ae21f843d1b89059e1968edd0f06473c110820716020b1428d8d731df21e7c57f8f591c2d02de05b80b501062cc40b3822b25aa020c5988783065a02d400689b9162508ae96a8af082cf105405b80b5001a0e540418b31058a3b743c18221040e3be40b38af116221834a414167837e37547f240b7801a182405a8395082a020c59880b702ce159c75286191242385c0de8b092b76233a0b3c11115dd02de0648415001a02d405b80831662059c11586190c120e5470c8a9a84571fcc57a41678de6054403b92f3058a35cc3a487a10f3e0c1440887bd25d23f8c14885c711da27520a8c2c50ea649643d087bf052a40046b98d9b03760d64188822b0f661f2a05bc609072a2bb4752917f239e247c57f9323160102d641d800d082a03240418b31016e02d40a883c911721f5c28a8ff30de22e920a8d24102a102d641d800d073a10540418b3102ce01ec23e95e52bd21f5c29e87a10a321d1c3b78edd25aa088405a41678192020c59880b725aa2e520b2d2f308fa0b143048d731bae1dc43d083eb02ca1ff4196814d0ac23d4c22140b78192020c5988415001a20ec05b8609072a059c23f87d70a2a3fcc8e78ba488ff18241ca80c9239e525469f4167858a059caf489b082cf0b1430492f5058a1e843cf889d0f7a3cf46b882912a4629842f18d3c816f18a41ce847f14e601ec23e95e52bd21f5c3a387a10a2e14643b792f3016b3a6c6b980b7016a0b0c0b384b1097511fe379851b0fae036c3f788111fa6402ca5b84d30667129c23f8541066526c63d092f4917357a406dc7a101b520ee45c833700f6003420a8083166257a43d080db065a1e0c96a883b171226c44dcc6231d421f424d8d045137522e60068337082a182403d839501062cc4af487a101b622e475286191f1620ec70c8e17138922e603d8609072a3e2c8e794cd1a65178e288907c82a34b5469c40db858a4bd2006c00d01062cc445c815101b64b5457140db81062cc44d8889b09ca178c76e878325aa088410389db220e01dc06d49b19dba1e0c0888221040e4c445824151917200340a8800d151905460418b3102a223960888a92919f3864585415181062cc444d84e502a2178e016815520fa4dd417c8edd0f06531c7f64151882a020c59885e3113613ac27784e5065a3b743c18207119e0a4414a829302a201dc4ef94490d02181c1a986ae82a308841039107112648fc3a9874311ca1fc43f387a10ed606ec9148d73073e0b0c4d888f502a202424d8c207004e157c4e448cf908a01dc4ee45e38b16178c90b88ed00ee411446748ed872e45fc4ef48cf872e20ec8bf89268bc7275403b84570f06081c13e85e3123922e600680c9152116460aa85911fe642849988864801b020c598858b0019216601688651e0e171c2b0837309a256f427293748b8f41f47e48864801b10540648083166200343c192d50222081c2e38a63149629b403d827d121241143c38a568b8f27c44f68783040e04442e389f30f0f11f403d889b000e57943eb87ff073e57422e3c07b1f1609f452c8397208a45fc486400d80e6105406480831662) (ReplayFast.packedGroup 6 0x6fc0318013048248148668201060a2e3c1038d9b1b2e061a226c14117110dee9a4808284fb15b40edc7d31e9e1f3a0b2c063091902d60418081019202d40b28785172a2ddc36e80630026579c162946e82cb2e540df8785170a22945cd82c52b762e645bb81650036579a0b2c44d127102d61bd8083801a020c23f80b502ca10f40bbc01b127d05960408ba8816b0034041847f019202d400d8938816b02d40b2800d03b606fc041847f01924f14a5387ef107e24e41fc8f3503b218dc28a92d317350596064800d0106305c0208b848107020c011801b1316020c006801f004627b412092051dba0c94ab04083810205dc041843d16f5020e0bb843d001a05dc040827d02ca226c59884e51dba1e0c1108207220e24f43c182071dba0cb4013808313ea055494495ff244109f6006827d00824db48228241093a37042fa427d8102349a0bbc0c916ee1bcc0bb81db212e0fc49e294a704fa13ac3f787e50f920f3c2cf84a508b2200c32c41db810203245ca4177801a03240bb81db04fb4f1496a82dc83b7020400680c91a2a076c0648081297a0034ae6889704f910f663a92d500fa2cc221cca63244a268a20ac82d1e9e203a0edd36d14c502d600693b5016a11fc20a8a2103b624ca05ad3b5082a02d496a802316c502d606480b5276a32f4598816516c510569da808116d50b9628d900c82cb008c2b6807d02ca12ec46c42dd912e2cc20edc01b05b902d600693b5010203240ed83970082005400b82e516ce2dac4f580b505bb4b54598807d05b90b960068041072e005400b93b501022dac172904512650b9696a8b3100ea0b720edd3b516c902d6ab7893281030204a0982e5082a02d404080630026473c0ed93a917b62eca172c415016a076c040800d2752006c21c959f0ac902d6040841503b602d49a080630026473c03e87470ea635d43df82e5290d02d604081db001a02d421e93a900fa15b4407874b09ca1df48f283eb0f4a498a21ec0b5082a02043c280630026473c0ed93a900fa15b4af88f8b21c6343a05ac081275202d420a81db001a133429e40b5882a02040ed93a90f0a01f405a44398f0a05045ba4415a692020213ecab31661093e07c8c9a83b70204064824f082a076c03194951725076e0318013239e1e1413e8cf32b3e1d3c3c281db19e509f6031800b058a09f4acf8b8514fe4e8220ac08106f70324a39427d8f0a2dda127d4c501030034559808083d710f421c902482ef105468b416789ca41fa041c07708ae157a040c00d02ee0204041868d2a8e0034040801702ee020c1cd8d7d0c7d020e00d801f0046020c23f89ae810729241bd89868103020496d800d010211fc9da817701922cc43048395239e020c03e87530f421efc5b48f8b05ca1a8a041ccb91a7e41244d0408181922cc4006808101064ed41cd816700fa1d4c7c395cd12e2438c2b34167a76a18a464e8241240a52541008305099e506a041c08101060324598800d02ce01f43468097276a18a47c3897b1f16211a0b3c68d012e3e1c49c4097ab9a059c3f28096810305dc67c800d010605dc0648b31010201f40f587532c3107ae0648b31001a05dc0418081166201f400693b502ee1d4c3d087bf198e3e2c1728d57048208048a88d5903d60dec10f408b8cf2087a040c0a5011626840de83f32b9a059c3f787670fca1d4c44b939500a601447f7908d0952170c2a285a701021d6c127910681174ed465c827d0ea63e2c3d087bf1a7a0b9469f86170db6090439890f5011619c213ec07506f62982041cb31010609f430c84b1276a13549b145679f16263226ac07d0c5230dc5b644b184fa12c4598808302ee0e5c8bf93b509aa01f42b344d580fa135213ec4b11662020c00685cb276a0e6c03e8241240a438c1008305040e09f44b9843f1335172e2588b31010601f40bb89950acf1d4cae644cf840e10fa258d045001a05dc7c38d1e866f001c3ff845729f6401c3d34083810628820bbcb31001a05dc19b8017003612c426783950c12159c5ed85cb239e250a2e5c3951af9159e00b8ab1003615965a78936899f0cdc00d802313160cdc0068241240a0c94ab080da89630cdc064800d09620e5400b801b1afa24e2258c0230036007c523837b13090cde0bb8b31066e12c4267856d00fa18241ca85652be243347c58d6a8acb003429ec07d0c120e54139880f273e0a6c27285150f423d8429e8f8b239e1bea29ec0411ea1133e5098336899b0e5403e860905361e843df917f239e0b9469744b1866e05dc064800d096218241ca847f239e2e6c1628ec3040e3be481781bd134d12c63409223173611fc1628ec3040e40bc0de893888ff0e546ed433782ee2cc419b807d0ada11fc407939f053657c428a87950f421efc25d84cd09623422266d2031a1512ee03e923f0fce1ffc3f8856d112652d491444b18962364a23fc33702ee2cc40068241240a08048a88305040e12ec266843f19ca0e5c020849d08fe082a266c07d04820804103927704fa26fc7e78d2c89771a040e48b8a89630c141018205040e0884a40443f852e4b42041c0c91662003421f808288ff3b2406840838962105430a8629132611fc5298241240a06f494b8201060a020c1038ef11e060a4414b878f0f264eec68c8d750f7a1a04374900104f61aa468d82bd0e0512c603f807508fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x508c01e8d8085470a8c9868b3887cb50447dd89e68547005c1f282a3041e1d7c3b8c61f1c451d7e30f801b228624c21f2c01f004613241cb83e50e93508c6c0472381fe005c1cb8014893714041c9907d0bc6458424d44f992ae303a1f2c043007a3cfa084c61f007a102c08483e509f23af231cc01f149d13ee61d81aa8947085c1628ec28227044c54b41599bc617fc0ac411389f6128c31c81128e171c2c10246398d1a0e5c31c85b88d6b066c35a819c8227128c55b84fb0946044c5d9861f26c61844756817f16da2df49df8bb1257e24fc30f91b926c51c86113810105523fe409f8dfe876b38e41da46f99e96040434882a91ff200cc145836505b60e0c9a391df032a00cc15487250def085c10646a7a7b60eaa325c45713d516be32b8d0c85471a0c30f82a30b5d18b61578e5289f7044c0a084fa8b73187c9b180630d1a0e5c29594790e411226af48c5c862f187c9b180630a5649d418b9105091213dc32543b58c460ed463542a38c320a8a21ec65718a50a8e1519021021210f22c1d3b70c0915cea4b85f689f7128c54b44b58cae35ba251d2310903195c5da43b58d1214ac031927509be089c2bc84f3076a1f62226c0fb0ae50d2634483970f3a14ac94f868900c61d7c93a84df0b560c5c7168ebd0dc2502464383710cb646a218bc06324ea1a2429584df0b56160a153c65719b1083e2fa88c1041e19dc2dc41b79e9a06da107c5f50cee11320dbc46b097a12d41f04165abf21b6a089c16502261bac2908101036e18b41538317041e5392153c62702021edc021869127be1bac290902305920b3c3918481070a0a9c7e88fa306921aac27d86f689031edc02184a30712120435384ad09f63af2316c11302ca010c348862702024f7c16482cf036e0e5c3a48dfb0ee2184c78a8f24846b0e2411a9028887b3ecc21e411382ca2adc0894227a03618b2089c70302261d4421786f8822705940808691044e14ac93a81132209089e34883271d9a4704113476f808640b226ed06f21fe148475e4159a6c214041c9815921f23d9c75c849a82cb2d6c9938b5b036e059402182451cea3c6488c416596b61d240db86270ede010c9b181650ebe137410794f68ee34d8c7d980630ebe16e47da476f8086189c9b184dd0ebe018cace86128e932d6c993874883f3010c313823b03f11d6e14b874fa10a44623a4cb5b036e1bca3a2d1192a0a39d2390c689219a155403184de8e3706ac64c47038cae32621efcc9907be2a2237dc0330c161a0c15c8fcb0a0652cc81b41b7836e3dec5ad46f980f62b0a082c10507a918a622b854487ab0e5c75f41b78c520f545ad8619036e010c55b8e1a836f010c1cb81b71c311bde75e86688de7189c8a146e9897e1f322d2c5a50df1130e33f84c282b317ac0ac458b81ee162a2ebc0210e890436039810c845f00848c341cd845e07322aac6870aa914f62fc85d6893714f424d46dd86263c0236dc0f929e91aa61bf94c68cb30bf46fb464baa0236fa31fc021293d18f607d8bf689ff018c9f6413b827613fa2fac6190c95178e07b93748b97117440a45b989e655021a7c5b9069d16de2dd95968b3f0e1487040bd801202f22bdd5e320c115ce344947680cb01949a8425d82020972236c46108d9159e03b89ca8acb3fac2bd426d81ee3c1a030c26d00c1157e00e9190896f12dc38d45458cae43da29ece5520e50d461178bea82630d4409844dd80c64cca26ac06326d5133e07c91f884bf1a2c12f400d82fe0032266c0212479089600e82248987182ca3344bb8c1e1bda258c0fb244d10f607f843c895315cc224449980f63e2a246c4090c12549c7ce444d9ea2322446a800909323e1446043d5891a0f542268a88891b0f54226848d1672536c03d849d9f162d72246c3d518c611360218619225e1edc70d43d587aa113464944598d221c92226c69102020e6c31380430f6e360c31391970c090f561ea8b5a822716141938ddf1d9a044c788814487bf01eca2e43d58c32040402187b71b061c8c30c81010086360c99087b70dd61a44a6d83df089a0f5422c865f1f5d1166313950b0cd618f4940444d8086189c1f28e9d0c764a0221ed5770af2550a1efc6ed1f560774844415981fe0564861420b8be203fc2bc84dd0b6e4a520e0c5e9267103461cb8e90812717140e08e2a80bf187c1cb820b093a551412080410cda034410084c300be024c9294141801a2d1a05ac00d1685025e1cd80fb1dd10206159911c801b020400d8017001a020c1cd80971afa24fa04bc0fb0107020400d802301060034a09893b08fe2de2040c097010203245ca80b507be044607b8110816b025c05a8081166201f41ef8f8b02810f7e0408083012e2e7a0a0c75307364edc3904097801a03241ef843d089a0504346839b294e3ba43f88939012e3cd47dc8b768283113421e83df001a03245c2936d022205044f8444d887a020c0648b9287bf020c064843d28150506b0b8b30816b020c7ec93b501022dac0648b67016a0e6c006814113d64894499801b087905069da808116d603240a08b6686f7443c4ba4141803e10f205ac3df0107020c9d4814106f602d4041806300260204006812f089a10f400f801b17b6090490290cd128650fc4fd444d8ada018c0099205219a0c1441c8bac82830034040808306f611340df88ab0282) (ReplayFast.packedGroup 6 0x11c475a848b019d093603e87c70e9a1ef42b8824d1e7a357a041c05f01050e4603f8397072239f2059c021114502b664680b51ab5020e1da80b3010610b41cb803d0ada187c2798785054e21b4056442d8166328a1dac0b300fe331a16bc7c1106102ce16b8083016600f430f83b50b5e56d21dac1050c3e00f41da82df1e363f447978389015238221dac029007a0e5caea42d781060914059c07f072e00a401e955a8107020c05982d7261a0ed401e852119b10ed603f8c2318be333456980230cae4e5a16bc0b3010600f429583b50c460b5c5a680230c4601fc0a9842c876b020c059852b007a14840598083261a01fc0a9803d072e155460d8c5715763eec1da84888aab2a7429580230ada01f42aa8917253d15560118c992bd21e845dd8963175d14ae03f8b432bda01fc6ad4527ab122d5a216c56d007a0e5c7dd89fd09023bf421640b3810602ca290c65709e7187cada40b38b5e02cc1224333890e0f8216bc6572b69020e5a3808303bf00345ad4083810604bc311803d00fe0e5c866913f1c4208eca9040ad9f76335451e80210665020e03f808303be4a7c28a803d05ae0e5c87180ad10c6148440987c117622d1c5d992e916b502b662480ad16ad0b5e61680ad18d9020e01e839701062df427982d70a431e142b6852116de471c7dd864a8a43008c0108e9114290b5e3c2856d00fa00f41cb82d7169213bca078fbb1012279c6c2802128810b5e3c2861f007a0e5c00682d709de487414b8b5910a62d7a16bc00d00462d7473a823b22323eec15e93c9037227e416b820f08ae1cdc3fe953f088513ce5be80830c3e00f403f84f31992308c6628ad31996008c006850b18be20fc42f874489e701fc01e8b431746008c00682970e9e2d5a122c07f16f1020e01e86810d2a187c1cb860500fe500c0418b5b048a39d4791911889bb3d2c10544c7803a1dba25bc07d2c1d0a86150828a81d3529c0d540cf81d2033a256c02f1b79128e07d8c1680ff017c03f446981f61bea19bc021066d113607d8d9e885b115c3fb94fa881f115c9ac440da9ce4a520bac17502de0dbc36944059de604b21f0c30d05310f6e00e802112090ed6618802114450e4e2c7804880ff0e9c03f8b96853353046cd420f8f2a1efc0c392d704f507369d287c8836f071c1fd888682cb5034523801f1851044e5a0800d16a901fe217807f036e05940898017039a3a5c1da820f0d22187c08083db0a020e4c8488e8f220a12c47208eb50e1a12fc09f86690d8e0a3a0e6c165036e044c00b846882cb01fc0898017085e073430f83e102023d2c0b2860b053249d4263872082cb1a447a581650df10f860e6807f062f0aa496e41cd80fe040408981b7208a15920dbc42f0226005c03f81b70d221014280839321223a3c88285e308ce57120dbc07f081e06dc37c81cc836f113403f861f020210bc29581b72306405c2959105062e15520e6c44d00fe187c7cc81010d2210bc0e68ab70e4a41a427f937b23be0a7c14591d509ee3af41f085270d8e17c433486770c250f8675e861f03ea0f842cd840d0bd210b2207c44d00fe187c7cc81010d2210bc02186eb27be13742908527059e0b2425b840f095a0e220e6cbc10399113601e807f02020e5c7dd43499702008c5a5420b8ff21f2a03fc07f041603ec3db8623069216e2105c07f0416044c00b844d08d318f434680fb1f36490428090911f4a12c480f852124ae0e0c096444d80fe082c202c0fb0aed082e07d904504150f96aea8f4084172df41058113003a24cc202844d09460f92226c42716b5101601089f6841701fc07d8113072e1594105933d02b1089eadc8f0a841753ac0068c2c80ff01fc105803d0899082e03f862301f610bc10587b70e91082e03f842f0416044c0db882c84171a2431183971c72082c2348226841714ac34480ff24ea137c2bc858509e6082c20287d88e930d2411344c59862006c4c841b781f61a24295877309ee49d40898017085e0e5c0aa8585041606dc3bc809f098a55e20dbc52b01f6188c0db44f98ede0064502449b8f363f6c7e642a38546259c00c8a2682b33cfc27c4109939a008cadb407f822610bc264810900fe056440189eb00420f6c5b1415996e6005c4998019003a27ac5b19243093611549ac8b2480ff37ac084811302b201fc0f783e509021e921f2cb81003a250a03fc15900fe04243a483e516b51d2608984c9072e2d6c02184270e9105660848113002e20b4308883b102a490c0ac87b308aa09dc162958526b22eea3d9c6110f65211e16282769077044c1f2882da97e27b400c8934902b24c400c89e8900700f41cb8fd91f751fe600e802111fd1fce4bc801914751f364b2801914491f2e4b8801914651ece07d85012486056443d8d912b5e045a3d6c7ad1322008448847ad8032007452847a5a866369a3cec6830a0612ea3b7c949004223e2391c723131e008448747238032007452743e581f61dba151c01d0042109c47e41098226042459d802300362d8c3ce893282130a8c0848b4d1696195c1f2803d0e462cc41868da687cb13241f28b4d002e24bc00c89e70726126c22a875fa6b22cc21f2c397167a3c2c010803d07c90426011801b003e1d7c32b89fd128a04245c1475f803613243af848712861e762808efe890f0b14243475f803e006c0118397126a)) (q (ReplayFast.packedGroup 6 0x4d9c23691db0b0241c4227901f2072413a0fcd2e309c213d494341a1a50e13dc4574153891e47cc76f412387f222d2020c123008210240fc800d04e601fc2168c6e808307e40068041096a195c16281a1001a10bc139803d138501062178273007a083c0a980411286571c03d8a9a82a7083c0fc812301a2054c03e947e82a7571c006842f04e600f40a989c6841f07e41628307041e01049058a94841f048c149824d03f3048c12281f90012010c020820f0036034446084e5101e2cc4130888916c1098600d82611176162ca3d42618c12102428a82611911083e0fc80410086091400d83df03f201040218a8903f2010c122801b024657a43ca8b592a920d620fcc12327560f9c107812307d207e432b805f159507e60688397006a1fd4598807d03f10fa6122801b00f6001c1f3820f0e350f9e379820f82460a4c1f3820f02464eac14b824527462d621f3c20f02460d668078c94841f091400d875b048a048ca2f90050c4e3a8400d823b1cea0af410795e9162d054e01a8152852701f41858b3083f315b4ada85f903b5054e2b586571be617dc0ed8477102217e41f4412381a20f240fc81230082054c1498359001a0f9c5dd429381a2008c2178273007a0b1444d84e5207e0b1400689450cae369c1268fcd061a01ec03b8291166241f447a4153824607e42178273007a13145c08041085e09cc01e8555037a40043d095e91eb5048e0fc800d01a201fc1cb83c90246054c149835907ce3a445418077096a0bb21f3c0231136139c0de86570ad6554490485f700e21e3416182bf1022397c781903b052a09d41258f710b8a147c3ed881a86b3008c03f8153001a10bc139803d138e195c2b585f70ffa57a4a7d835912510a4e01182c5207e01fc0a9800d085e09cc01e839707ce01ec03e807709f60a4a1f4d2a107d10f9e011961c852725547498910824707e400681231a22195c2178273007a13141cb875100fa01dc2908b30824710bc139803d01a207e4262800d072e135c30c8577037a56ec80087a10f3e1d9c40895e90ea61ef403e80771fc62cc414985790b72468481d853b0a2a0f9c1f483eb0822511c02985a109e2048a2dcce9314a115e674989d28aef07e42178273007a017c2aac00d1322195c183891a89af07e42178273007a13140cf8c2b00be003480087a10eae57a40d58aea898b0034000801b098a263c32b824c83f310bc139803d261a05640fc861901a20e5c26b85550082226c7ee86071c2e0f7a2aac4d7261a07e42aa870300fe054c30c83970bee3a4470789e88aab135c2178273007a4c340ac81f901a220cc7ee889a8a8b395c224452b902640ea290ce93149d07e6986824509ae017c64981f9158d13ce03b82ec89af4c34636448b80fa0a6a122c42f04e600f4986893083f301ec00d83412746001c3a18795107a0a543f387630036071c1fd8f050abe014431a87770f5240f2068c07f168602b603f805f152609140fc807f00f60344a7880ad21be2e8a056c245015a21e420481f9001a09cc03f842da0821a4a122c1f9015a017c006842f04e600f403f824509162482122c42f04e600f403f839700f610b43d08245037a53c480086a2848b01ec0cf842f04e600f403f82452bd6261a216c07b2bd20d04011898683f302b403f842d003607e4204805f261a2b1403d8f8b2082323a0fcc42d015a01fc02f930d18d22b1403d81f92bd632420fcc05f00fe2b1403d801b072e438c7c58c8e815b02b402f80d1001a01fc0fc848b961a122632b92f883f3006c006807f00f61d4432b8ba681a301fc2178273007a24ea056c42f04e600f403f80ad261a25a4645801b038e017c562807b01a2437cab68c8e81a301ec03f842f04e600f44b48c6902a60fec24480d11456071c00d93a30d720a4409090d6815b01fc1cb80ad00f601f403b8fbd166207e47498a2a83f301fc1cb945f1d26020a056c1f900364c3403f80ad0ea1122622b85d683f310bc139803d00fe25a42178273007a07e2216c07f085e09cc01e930d12d10ed603b942e848b25a400689b483fb0c640fe40d180fe03440218c8c81a3091459880d1076a01fc64643b5807a0ed403f8c48876b0ed403f945f160d0ed6313807f2c1201f41da9305235a1d1c3ff876500fe0e5c5378d5708ae18fc2a293b724290ed603f89ae87231efc9168844866301ec03b89d0861703dc60b430780f609362438750812703dc08d95030da100f601e8c111661020e03d807713b100f63b8803d01062d9a01ec083049a46e41858093060e188c126807f02a6020c01e8047072e0cc45a0802107222a448d688130fce3a8c7e18b98860f0e5c3118e190c0a19fc5ce9031173104160018fdb11ad024e183830b00fe054c0cf8083008e0cc45cd802100ea0ed40898029020a0e445ca8a91113a3a0c3d0809317310ed61f08b9c8617020c5bb4307a61a020c5aa41c3913229aa049d1ad10be0b1414c83e10dae4004769830b060e1aec0e18092849b020c03f8d3a810709342b68083081601f401e861f1f663fa41f384770baa1454269880d0ff6110c22a84d6849b01fc66380830c3e4d84306840b007a3fa47d983e722de11dc03f930d191a02d4056824d00fa1d342b89484849b02d412640ad8cae02b2126c07d0e9a09342b882c51ac1033e308840b078a40642d9803d1e82) (q (ReplayFast.packedGroup 6 0x280a091c177164a048c0bb8a8a824705dc422857702460f34132839b00f220dc3f887ff05a611f44d8897b0fd64e5465490e319410b4e3418975193a44bc3524265879220dc3f887ff16ce26c4169839f16e608ec31087312786451c25c84a12b2a4ffc132439f88fa4e5464f9353194d0b4e23e88370ffe01e44bb89710ada0b4c221839f11350f361e684e9a04225521e6c8370ffe0f344d890af199a0a9c10443cd80f232e485790df0e41048e2bb884502ee048c2748cbd12f611f403c88370fce1ffc3f8912f079a328a274c12302ee01e4422884112f632f423e87eb09d21a34153954c89d32334667412382ee048c6638cd5217a203c5b3412382ee331c4228177106e24cc3ff83c9024613a45b389b116e5048e03c88370fe2204c09187ff198211f42b6880f0fd6110c2728f9319a1048e9a9851b1fa652dc09183eb09ca3dcc65d461b87e61fc43f395ca8aef211435c85770c3618844d388588aef15dc4228177117621043ca88030c4208ec8a59319040a081c197818723824c72401c8370fe20f248a9880308ee08ec71d920e91770e6445d89710e3a20dc9eb89788aef21141e490af017a08ec8a593190aed22ee4bf863f12ed1ae645d8177108a1ae449980790e9e328a45dc8bb108a05dc4998079106e27943a78c9e93cb05dc4f294ed16c52796422874f194922ee4228177126600d44f28a3d1176333c304846f08aa2f3404748bb87f222ea4f2c07920e2499c23b87eb16d5272e41b94ec841f03ec10747718732380221fc00f1f01100e4528e76836f08ec201820482ef05dc4f38a8513ce2554422843f1396279450991830a2a186c3b88afd00fa1d0c49281b7161d27963bc953713ca2bfa4e5c43f13ce25540078f811426186c42cc62104764c644e582048ee3246c571914b040e3b9a21fc9e7087e274c4ef443f90b225544f388452296081c11d8205060a10fc00889650fde2a4c1038a8d12261dc48bb9649152921664f38955001e002442283c910b2284e3bc8a9893d30a5c44749e79662279c4224859a0821444306905b1b72118442c95ad223a407a4f3c84112c9279603e89df8ea625924e9c07d15212736103830527e5272e1978e3b238619aa4e2c39b259526e623e88370ffe203c2b684e508864e1caf249b5937a0fcc68349b188fa43ba4d3c68d178a3e024c6c3c9175a250cabe87ea92fb00b42f1937320f9245e9e682048b77245c2dd4081805a1444820907d0102178a4b6c6830a0612c2208c155005a40842084969807625524b3d5e912cb1efc3ca89638c4208ec8a58205040e0c1498f8186800b1a0c002950e92af177c35548fd91fa11424aac23b229639d488c913304092526a178ce0926301e43a5877d0ade1be49ad88d8925f051c9bb929491db0e1cac647798476452c102820711d902f623188a5017a41cc10740bd8732118c83888a51b8e1de41cc846320e222946e380bd1ced245e839858f2252452c47ec09b028d16ee2c7924b20e603fc23a91290b76051a476c305087d23963ec899887231d4c1c848d58b96046c2ad842a91a72a0c4408a80919f01ec2b591ca9177071c37848b9913a2412457c073285d1bc603988ae89d31cc43438625072a21e4378860526f2555c27491b11c5e496a45ac45719c522be06b80ca9157008c00f8a449153164ca1e94e902952296031904c9147008c00d8982914301cc03c8a06912b01cca024887a892080a30dc61b1db5216601a8ea10c1a1444820915324fe11bc215846111290ade15b90d890a7162ca078b30909f0d1c08a4845a61a2e2a41dc07f171520ce5f695089063008c00f8a5090370fc45d748158046007c519480391420f3a31cc0230c711fe631093628fef33ac0688c9e8fb358ec78247cb803e006c48247a980461ea23dbc01f0036240a3d9c06300261eca11ad46b04691ece3108dfa8f53006c4c347a5ac022dd23bbc023003626123b9cc43187e310428d8ed28ee322a4782476f800e576a3adc51b109d1d3e1f990b50f5d09f603e827c8e9301f40ed47458ad6076a379cd4101a2333211cc16d0b2906be2d6809e807f08e401f86f30e8a17fc30d8eab0402454418e817d04d20e24164915f1c7a06ba3a2c239007e3b846bd93c92b911c8666195f119811c6e070802500cd1c0e3e387bd061a09ec9588f708df70fc41f989a28df3142c94e46f58bfe1c92379c2391dc5102e205806318e51bae2d885948817102c7b48d951b19095e34883271d9a377c12b826d0b0a3c42208c50108223642368c0bb0dcd1ae607d86b88d771a2428084df0a2a25b235cc3c9041d192e07f858f09c118fe41b95da8c7b17dc27792fd10ed175e77192612475171634287248b7349bc77d45a18dea3daa2bcd2610aef087c1028381065d15567bc84e51d9d14ee2f585e70b29148603988bc82c301d400340bd88a202f42e781610b31147e2278df10b12413a27ac3f109c513c63f887ff0fce0f32273c01d07e6138e3da8d7907a23ff435344d7808a5352262c087231207d2002c00509c5123e23b8455204910b637380b904d910462f182f9266d0fa601c830a87cf006409143df8732118c3bc907086b30714885430790263cea126c07504990a8615e956285271a44080840109ee0a7c8ea426187e600741d4424d8ade57c2122c2cb0541083e28080350946) (ReplayFast.packedGroup 6 0x72c01d8a9083bb1a940e5c0a705a202ac01182c903ba072c05780a71776075c32b820916610b3e16880a6859307740e580ab014e008c168930b1ade233c69741dd839600ec05382d11735072e01d80ab0046029c0d9930b03ae0c8459841b3815600ec01180a72616075c598930d170a19745c8403b814e02ac01d825b26160b443108023039608ec8a593192052081c08381b10372447c0c381dd0f2a1e5c6b393d71359041e11d82052632072c16482830712582c3b8403b80762a5a05ec2d1153500ee08380ab0046029c01d80bd05a2075c4e58b34817b008c804895503ae272cafb403b8c42008c4aa82d103ae452c01d820703662cd405e894283670e6428d863f166624b48498ee7165d041e08383a7151d041e05780ab014e0e9c3108399004625540eb914b17222ca401d820700f21be449b87d92c02424c5c440bd906e186a057c0a72a7602ae0558b7901562a3405382d1015e02f4055810703660b3c1a441b3820e006c05780bd0156029c1e5834b08fa06cc9a98dc50fda15842b6885b06562cc20d9c7b30c4206cc4c7434b8f6618840d98776820f02bc05e80ab014e19f40eb8106859f2e0caee8b7683af08ec7714107809a2cc441b80792be21ffc67989b11a2102f60558b7901562a3405382d10156029c05e80f907323a1c11340bd815602bc053823b1dc60f2cafe8be8815702bc0558107017a006c49d40bd8036244c05382d1014e006c0eb930b017a250a0ebc3c9014e4c2c1384107820e029a055cba1014e02ac083c107007639d488c82d1225e08ec98582cf03ae0c4c1a5828d1bfa46dc2ed85e92972483a169c56b1ead08d66f8844f26e2117438640ab814e0b4405783c9014e08ec98582711dc62cc435c8a9b261602ac41b88130fe20b4c11a8f3523e235a235cd30b06422a4496081228643146c03c87d72be215bc5ce42d3938e0e7c4d44235868201ec4c640bd928a577449c40af815e4c3405e8969114506ce01d8234817b0e5400d801f014e09cc05e8fd7132a534452a40bd817a0e5400d801f002e0004053823b26163b8c19d893700760b4c1908a5f0366195c0ed4321a106294a05ec3950036007c0538891017a3a2c48142358d1e0c849ef82c9046912ce25986272616450a057c0af0d4b4c34547465d8a1606aa057d30d16ea197405380ab8c4208ec43c9319040a0c7414180ab015d1976053823b1dc6255401d914b040e2cc403c88e5171109c6053823b040a0c748a59319017a087c8a7827126ba483a1dfc0430c42102432e8e2508123ea41d385eb23c242941df467d9122029a2ddc7e70fe240522c1c01112a9155623e85548aef19f490744e98ee630f2053c0a7168d12e65a095dd169912a6018846325c641c422890c7092616c41ef8598889312542fd806302a5040e08184511be2124c955442990b60c143ad441196de455c5b543cd96e252945b541b58c4a06d21a0c51b173506d6166803b03690c1e03c807314090b4e89794d084cb01e41324249800e0b4a0dbccbf0cae336a091c48b0bed029e4b480a7003624cc053801b0046262c0918249014e0c1c208801701fe380c00d801f2482244432b81b712190c1e2088de50f95092612480a70046089a124c0a715720c1c21781230aee0554897895522524c64040814712fa16ac1248594860f029c09188452282006c4d2801b003e0f2405e88f685a71fc418340a7814e2db20e3d123209d02be9aa8388814f02bc09191410892029c96080a7108a24941e68ae4815f048c16990af1cf200d428880f70476452c4ef8205040e43741828ef10522255c08d40a785a6048c42281c7015e029a0a9c47d00f63df4946874c8163460c7aa8eae815f02bc23e807b0d060e6c34a87430e8e36146bc92330c4212a42d794f30b0502be23e807b01fe20ca053c2d3038e048c42284e90d0603fc1a0847702a612e405880a7015e44a411d920f085223ba25cc683134a1a94677434192ca1fbc38283d2838f259c42282d30aee071c5c9823b2296081c4aa8011225225943f7882f06821c7449c84b917290d061e485351736146c80580b1015e23c20e3c399108a0b4c1e4834100e6071c38e89650b76359c35c8f6f19f202f453746b994f602f468545bb93823dbc4d741c7908a0b4c1a0807307320f244b287ef0ece16ec6b381c70d721c847b78a6d017a33da35cc6950d711c8653b80bd1a0916ee4d787ef0732211434a8f6f0b7626ec35cd3b724f516ee11d88451286437c71d920f08ee1cb41e74577a282048a0e3c1c707f2138602880a7079d12e697b8f05038e0fe405392ec88931f1c3de87c50f1a258a208c0ff073610446d242d394261de4169896717310e7e03d847d0ad6195c22442d382460b4c25c839e891f123c83944b981fe16ea1cfc2d3024621141cf8779124e2c2457383f30f0a08ec4b2820112aa08143f28753040e00241828fef211a3bc427284550522047409f8450873f1de41698123108a0e7c4a084e119f62594894823b225e12e2270c84505a60e7c4a082d316fe1e14091884512ca44a411d84b98402255494b92e30fca23f4102800901e6458c09f8dee873f0e7c68483cd9ace25921cfc90d00e60d06417896485a7284c3bc8123127e0b4c1ef89f885a701cc1a0896482ef01cc7c5412382ee048c00d893283430684270426580e6)))) (q (q (ReplayFast.packedGroup 6 0xc465a3801b01f204dc01a86d70cae15ac1698b3100fa203c20a88cb0e9623642fd82910efa0c4414646d7803606f407c82d30b3a2cc403e856d101e232c97c84e5052212d408d8d651ada1b5c86a88f2893300d41ca81b304be187463f9567166212643b184e51386195c03e868b26b217dc22a8811078240ec8c285150d9e0af43a9920b003e24223b1c889138512662b6807d01f2006c465880f0e962364148877d1c6e0c46182935a826f0c445c98311026e14447b085f4862304dc5a38311228a21e434285111ec241041f580351cf2230424c89a5037a32f40ec8d4c8933264c68d8cab037a006c16290010f421e7c3b387bd00a63f8c0908ec308130a44ad84311826e41041f585111ec245145a383110812195c97c88df1285102682083eb0a223d8443c8685228a1d8c25a82a70812270a188c1371cf211542888f61006a23045a38d310ad6195c30a860909321f3c97c807b123904de09b8b93026e0c443b58ba70cae047c22a8609006a4d6424a8b3101ee11fc549476b826e17d65a38ba70a4b195c3e287c90f1a1d5cad543bf81ae149444f4311826e21e41888693091a2e1a188c137174e347c1ca860918fe00d44608f9d0bea076c283850d08aa12fc75e8789191217342ec907b0ebd04de09b8b96831f4be44d24187852e06f400d818f031208843c990b9040904de5a38187035604dc304803506222cc407b847f1eea125454e4137835604dc01a87630ad60efc902830525f21f1c49990e912811d8e97c894485c3195c15392c113860b846b643bf8c124be424a8924830f21e45a381370d2612341df81868d8301ec5474187830e14b632b8b90830f04dc30a8609172215ac0c38499848248141008305040e1264781899889331e543c887fd10e21bfc395867108ee127c22084552ad5061e0c38936891b00d446085070a1a3af4644852d0d82123475441878c1200d40de801b082a2cc40c38cb1093201dca788d2c8933296c24c89d4830f4a5c190906b12fa081c2728187243e1e52170c07b29e104de0d5813685a73b8c19382210406081c8834137972e04dc1ca860918fe03e401a8609072a1f1c97c84951b660b4c6be8f7515390b4e4a182d3128909be03d8af4826f4be409b826f1d4a0efa137c19f072a182463f92f90f8e36cc09b826f25f2076c170899e83b700d40ed426f84de24dc1dfcf75172109be01a88c109ca141c847826f16620a7c1df956285c31f243ab87c50f1a3dd417043c386ae1b32046c5571655014601a87630ed6014402783eb02420f0c64b845501191ecead28af4881306f40ec426f8c323a9420486090bea1bb413743d787ae127c9634209806a08223bfc0770e891d6e15480f90eb51de600c81048eb3184401a87588ee71d245ee477180b608323acc75901bd1d6ea9e828c869f01941a785b68eb3196435a472d8c223c6c26280350db91c8603b88bc8e37184478d803505520674108913901f2037c256865907120c749b482868e1b155c5424705a3da4e746be408181020c2a379c4930de302a4337437b995633041bd8cba8b6f21249a885b704ce4cfa374c03508c211747778ec08717184416f83890c3a3d04054873d0cd61ba41c546dd8152465435cc20504221a9619183888c9313143088f1b015246d48cc820f08ba0844879849301b10d3e288904126a239e415c8649069e1aaa33ec07f0de5102e03f87f685270e0c14940cf8816033a1f0c07907c1149e13985268b4b01fc9514335866a169232ec0190de10f9601783e489f3131c27c4227a9d6089a263c39d098d0f661ec84028c5b1a2c36e461b80fe557201fc03f29a501a603492668bc7495445245db80721c6a020c17f008102b60bf80ac848b19fc122444d873611322dbc2b919fd155601685e28a5713042db447388e600ea28fc42f007913160f3862c848f091c01d42e985d21d6225cc5f91ec512ce44c85ba88b3146c61d852a88871154a978450838317940e04429872e020474943bf81ee00b40aa90d7208a0bcc6ff41b3836631fa0bad0fb02e9076e7ce88c10bea3ad425f8774806300c432b856b1112076c27284ff053e477c972434b8732545a195d461113d09c603d865704e10a161628285294a1ee440587ed0852366a190c31922410b4600e874e859f179c249851e859311bca8f8e3e84e3155400b839e845b11f43a6420f806a117423082098eea448c2f841f59bca083a0eec3f924e1075e2b0844283970c943bf41b384be13fa05ec4f7203d02beb0383b126364a1a053c65702a500ee01d82cf015e029c05e8b42815f029c168803b150e00ec5a584c90cfa02bc01d823b1c0a06ca057c0af0076029c0e589690a36075c5908f0b2bf9072e01d9278815f02bc01d8a86815f00ec5a1803b1696029c01d80af261609c40d9c4b9167d02be05383bf096502ae6e78c388077029c16880a700761164055803b015e029a05ed30b03ae02be057930b0179041e6f28106817b1884348810100fe08ec0d99575017a44120d9c07f03ea565426241ab89022e5a05ece1d0179041e03f820e817b16ac116859a815f188412e8107077502ae0538ab7007702bc01d80bd15f202ac053867d161a008c0d5881d03ae2a9a05ec1b3015e00ec33e8b9300f611f405381d7174e469c59840af814e072c0ee8209015e02f44718a9c8413) (q (ReplayFast.packedGroup 6 0x413c3ba831e811f46d42319199040e115404789f6827746d422e919927f6184478d8f2f0dd243cc37940f58c9200c2047ca97011e24fa034c9c314fa023c58d4031806200d41ca8705006201a473c91bb08c2183428885cb20820e9c0bb8235006204ec034c031072a00d4382803100d2118c83884510806178c0c384a880d301a407a8b4713e607cc4f98073152507ce00f8c751aa101a65a3803101ea499c6c480691a3e2c1c1f48493059e18546f885d10ce2088444a8e9b135d01a601880f5033e01a401883e9168e499c1678cc703e6225458341f383e6007c53741f39f162e8a07ac031006a0e5407a87051cf246ec23090410c1a14442e583a703e604ec11ac42b0bce15641db853d0d564d3c15980a91a8a080209dc3e91cf246ec30685111b7204ec8208493059e18546f895ad0ba219c4334823301520cfca2241f39cf21184820851102ef3d8420e8eef0c1a124c98784b9046903d61ca803500621c1401880f502ee118c83884510806178c0c3c5cf030617b4076859902aa3a9a0c1c5cf273200d43ba8e5b0782017408b417780622d1c0bb82cf07d20d9a0bbcb4706ce00c40f995ad01ea2d1c0cf88790c2a3d841f4869309ca124c39d8df126ca19c42b08221047e0b5436686d509a22024412880b1aea204c0d18177003e060c34f8a7882ef001c4fb807300ea2aaa07ac031095207cc5a383a706be03d40bb8415030e007c49289b7129e21049e240f5806207cc2548b4706be56b40cf88790c2a0fa4349873b092637c49b28e670ce2158433c823f083e1394268881311622494485801f01e9107e01a8e1f067e3b5a1afc3a7059e0fa40bb8415030e24941af89b6830f57342908ad7030e2c5a20aca3d1216061c53c41778f6e2bcc6588d2d02ee29621f4c0350c12083c23743a5803e01d44494311a9aa067c02241f3806203e45a3819f03e631cc034831106cf2a5c4fb8ba906bf007c44e93c486bb529c597431181f231cc01a846320e21144971846f2732124c72d877509fe0a7c08e42c9874e2e2a034c03501f231cc3048615083e047c50880690592117424980f11be21744338823f05a607b416d80a90626445a169c651221201ba0f9c031074e00d407c94d5033e47b402241bb86ce080209bc07714a904d68fb95cc815b37645b340839172247a018cb97026e2d1c1ca819f015a00c43069041027649ec1f58083174e195c5cf81bf24161ed441586370d6e149c66540839cf211540418657026a22347944135810618341ca927b02762dac22c8bac810741041f5860d072a49ec09d8035010606fc82083eb027604d4153862b096904d646f8bba8107334c6b4851b03b20b1453f8fd303761efc42e87ed1fc6366c35f8db306ba54c4ac14031826e2d1c01881f30cae020c3e48b9f026a1d5c8318221037e1e5ca538201003e081c5388ed5147104d65a380ad03e6195c09b803101061f243ab82d3173e418c11087c30ff61e5c3c08035252e529c100820522a200041038305153e0a4417083110ae24d644d8813508aa2c1c0a7942c862352245ec42e18646435c092838881070b4c0f98031015a04dc5a38395006a03e46be86570f921f0c3ab87fb06220b841af80832af628244d889d886bf1d5c83182210f2e1e0407c9297294e080410291510002081c182831d153e0e241488125022a053c598857102690c4632b8b05092a26c43618bfa85a72d1c018852503e72e9c018c0ad026e2d1c01881f31752195c3e4875720c60884905835f0f8e36cc2b594a7040a00041828f291be6222481d8f71094a169c23d851b0a2e1d820f9cbaf035606fc0388221040a0c145b98755177100c60568137168e2ed401881f305a60e5407c80351afa195c1e487c90eae0c4417085671be655f423e870c862315ac32b83110ace37cc23e82e516250c46361849515290b4e1ca80f9006a35f432b95671662159c0918df3003e11f44e441f38062195c0f9893d0cae1f2455a94a683e7006c1698123166100c632b95510f921e343ab8031074a2ea2018c0f9006102b609b8b47072a07cc306813b24f602b41888d25195a13ec691431186222e4432b8e7908aa183401a874526b21f24000807b1662529c1f48af0862304ec8208e79097a1154215855b0622105432b92f91ba2240a20ace7908aa14442aa875e8623267c65b8d2b1a6e006c4ae40ad83e604ec09b8b47007a02b4306839524f6010402f813b1cf21154188841506623ca220ace7908aa10a43af4311807a260415392f883e707cc1888415007a2e1a20ac31103e603e455140ad8cfa02b432b8cc512ee006c9e043118bea07ce5a3813703e60c4401e8b910cae00f43e388732aa21e342b58889171206fc03882211a5a08041028207060a1a7454f431183e603e460c42e1a5863b8a018c001006107ce09b8b4703e60c441708415132e266c4b995b313391056020893286232d1c09b81f3062225142b586570c3a00d42fb8811082a2cc43a488630bf61454381897a882b195c3e487571112139449e94a720c608848a8897d15710c465a381f305c3122445887c91a62017c17041f3826e2d1c24c819f03e60c4407c8035128a1054000801f006223da20ac56b0cae17dc44484e5082a1c942458b30882b17dc3fe85ff0bf638fc3a483c71662115425e8ee3064e11048d78c612145) (ReplayFast.packedGroup 6 0x2d1c3088395033e43340a48395006200345a386110196433409d8567010e033c01a819f0b6e05c40868ad315b224641ac8ada821b04344bb8a39038a00641fc83be821b04349a9851b0fda36cc431894706b22f7a086ca41021a25fa0b8ccc519a21fcc124413b810e00c40068b47019e18441ca819f03c643340a440cb806200345a3819f019604ec0a4c6111e5e033c78d82df01520e24192873705b205c209ecd392136351a09dc0cb006200345a386111e5e019401880351e360b7c0c783888197021c018800d168e18441ca819f0b6e04f42b38187219a04ec065892116162c140ee8b088197426c49489e116262c740e283e7003222f41fc81490b86145c40780cb107a13b44288412830f04f42b3819f006200345a380870b6e18441ca90cd030e35444d7810d07f209c49388a70830f0e540188611219a00d484d8187050f2704138c10d14f5061e53b8c05137600644dc413d806200345a38611072a061c09e8af8830f021c018800d168e061c11a909b1a72298408689a0846b26a46a3810d14d104f6866813c8413033c5b341e3997625d451b810d15a105c61bc8171265617fc892418f864a184434387330e2e1c447238728830f00c40068b470c223d2209fc13f033250a40fb413f842243cc8c98fac827b426c580413b955e426c55340cf8d1e1d6a043c031001a2d1c2628611006a3c6c025813b019e105c0438e430a1a1dd40068b470c2203d41c48739064a1ca48de95811c9617fc0474087806204ec20b8611010d033e018800d168e184478d84c5027603d41c48325072a474402583c52032141c28686ed1d6a11c47058597019d04ee1ca8681208216a49a840cf8e2a12fc73d408f815219c2043cf1b098a03d41c48325248a382ca9a87128097184478d84c5236a11848cc83e9042243cc2c39193237900c604381ef0062021c0258501078a490c3088c6b01f601fc1ca8e7d019e20d404741078a5a345a067c50101f600d42368de5203e033c6fc404b8062021c3088501078a490c25e8c6b020e01fc025808e820f041c018408f8836201c25e808e819f0e0c80f816305f20472025ceb5009611c2047c807248a18ba043c0310a0203ec01a8395011e021ca928691220a1b0c2e680cf1afa12c42d887050b35033e0188501011e021c88285cd2a4a1b0c07d807f006a07d47b2859b1f6e16c42d6811707820174251408f968e023c01895370a0203ec01a8395019e04ec6be84a3027a0dfc1c184810f6a1f246ba88b1127a4f048318ab9044225f4740413daa6e140407d8035069a40e4096413b819e00c409e803500fe120409d8a8b08922d9209dc07f09022e2c22484071535033e1ca803101f600d40678d7d0276063a067c08f006254dc03f81f5027a033c018807f03ea06ac3da8d790a0203ec09f85fb09be4244aba85cd061614dc2f7939920721554922413f80fe2e1428080fb006a378c1e38e3f0bfe0fac20c841d07a20f3c28a84771e9a18bc4ad85f0827b00c428080fb006a0e54344909103c610bc09e8d7d09623edc0aa8157027e221a09ec0310a02078c240842f0d12424403f8035072a067c5c581870962011409e8fb683c700c407d85010d12137c2948523212200d41ca81e31afa12c42d885f10412063e0d5818e8413413ca9441e3806201fc0fa81ab031e00c403f81f503562e140c3c03100fe07d407d85010d12137c29485230a2a424463585f9006a1aec3da84771af24cb41e883eb07824324ae194ff0b3612fc8a4866d0152049417b881e811f00c404780352a8e17fc3048c6b1f2a105c2808e61226e03ec03f8241030e3d34317820925ce17443384187ab2a14da047c03100fe07d42808e610c1231ac7ca84171ec200d489b819f011d033e65e8d4b134a4c8c6a6408f81f601fc02289c51d6a11c4028c5371e9900c60cf8031069e00c438d803500621844028808f019e04ec5d08f1b240a017c0f18305030e2e5a0f1c611006a3c6c8ca8f41240a09041bf82af065e037c07b830b05fa0d6c08a811b0272141c1eb80d2830f18447a0819f0d6a1b7414881871a6234b465883390cae0e3a0c3c93f16da27dc13c87210f7d033e0478031072a00d402886111e3639f479780f7019e04ec30882df07120e5473e920507160da4acc84771742061c5c581e31b862eca0c3c1871a2d04ee1ca80350e09023e01880510c223c6c26280f5071248d401a8ab1240a185443c919521e60d9433886930cd6127c963922b078501460288ba080d31874aca86cc80a3023c0188611006a3d040288afd25822c6c3bf89dc80a300c409d86111e8208d40478f1b006a2e5c03d827101ee1b748ca82af040e037c0dc82fd0236139437789c314fa01a400c80d700a210d43e2427180f618443778d65138629f460481c5003219745de880e846b04ec04780310c223c6c01a82df1e5e0e2c1c486dd015208d407c82a90eb60c7406f85ff050e3f841b8866a846b184401e823517e6345c698807d0ddd08d6308818703c615ac32b82710ee607ce84d8b1883c7336484d8d6e830f32f484d8d4c827700c43088f1b098a1c6c07a8389011e00d4a1b861510f21b740548693091a1cf433586710cee128475a85d52032191c1ab819b0d9a3a6410240f58422078c808408f806203d409d808e82ef46d422e86111e3600d407b82cf0dba))) (q (ReplayFast.packedGroup 6 0x35ac53c8b17058a01dc0184277839609cc28f839702fe188c70c8233927e007444d84ef2805082644d84ef137d05be44d84ef13ee56a49db404f80960e9c025804f04e605fc001803d16ee05bc7a08217040208845ca8939041250620b7c0330006013c5bb8c15299e09cc01e83db046637640b783dd27422cac0418edd044235cc3cf87bd1ae20a4412a8a63113a2bea12ac1c507f608920b7cc15299e09cc01e816e846709cc01e83970c463a8c0b783dd16563b7412a878282df0f6c6a187470eca27c449c822f1521012e0258b8a8293000c5ba404b9742013c019800302921a04307946d10924d4415c8f1b040e06e402581cb0f0a52cc119816f293227dc03b81e282df1a045cd816f172908cea6a8829041a0cb445441e3804213343a1418f8cb207da0a4c04f0066000c0c78b7d175205245d9418f809e063c0e581e31752492454b89f703e3085c9c241e3814a1e1c0108ba907e2227c3f68db31762214c4fb41cb80062df20c7c04f031e07c413b81cb033e45543c2803329aa4e4402285f90465072e3c28a9103c624e473e85fd1e36072c0ed4277972a455454a41f1809e063c3c28033033e029414281f10bf22e5c13b94d48467576439891cd0cd608fc12a8233227a4b3c1c44285809e2ea20c7c003031e2ddc8aa8a8c831f02940018033033e09240c785f92a3209deaec8731239a19ac12a913d04e302a4137d2cf008909560fd87d08493000c5bb422399e633c40ee8984843f0fc423e889f0d8a26fc4a787ed1b66503a104c4ef1d8d07ce00e8bc283e33c6c0e581db03c64e444d241e38d0e07140b741db9e360b7c7978388831f4e445bb417d86da459a0b7c3f10c3a1cc40b782bd1bda1b2c28a86d522023cda0b7c1a50f461e6428a8823210d012e307804a8293529414287f10bf60b5a09dc3cb09a504163c2934081bf190c38b40d78066368c08a94090a2643549bc86ce819f21f40384087804253b444e88971559019607a818f0711013e262860b1e3603d44d9404b858a36ac28d82d709ca217c35e403180420412001c031001a000c23c9522800700c40068b47000600c4308808701be07c2001c19f006218447a0817d006218447a08003033e019406783950096021c01e90cd027625ec56b8a3d19aa333c66b85f301ae00640e287651aea20ac0d181a51fce013c809822305820ff42a486550ce904ee018813b019e000c5b48611006a09f401886111e36033c01a8bdd1dba1b7411082af2a3601c2043c003010e00c40678cb0827700c40018208809700c4001819f00ca033c043839523a2052465840038062184400180df03e2012a06fc0350a0e43e2025c00300be05bc16280030062033c01e819f00ca04ec0a48611006a0e5402580f7065a3b741108d730f3e1ef46b8829101be1ad47f082fd0c3e046ca8886050a0e3af478b866926521c1c0a6404b82de000c01880cf007a012c018819f00ca04ec0018149127e0b14308803504ee08440188f410ace067c03281db0c3e3ecc7e88f170eea0f141f581e30ef229d44598a7883c72c3c4598b1683b7184478d80311e82067c0078759055e26ca025c031033e019409d8003029205bc16280cf007a18447a0803516560f740258939058a00c4067803d033e01949a581c50f421e643cf875310461ef442d80191ae2299c148861f0eb2003c7e0416f82762eca0a4c6111e820e9c0ed410d855e4452025cafb13461de45314003833e00c4308804b00063d040b740038062000c0bb810c8007021c0cf8031009604ec30880351e36000c79786dd0291000e3088f411a5e0b14001899914b22bcc03b87788007264c5768a531a2a071400c800281cf039c16b826e809700c430884c51e3603d409e83890096063e19286150e6e08fc335808f0cee12842f285cf2379061e162877881cf0b5c003899d00322972043c08701ce00c40068254810f18447a0819f00621844043817d827a05be559816e81cf00c400680e7189205f4043803101ce00d400680c90482481476e830516622d2c1628c3b1072590442f856d0c121834274417d8062021c12081870401039e0f780e682e3119c93240e780620e540cf80e70c1a14448208e7900ca12f4064871f21be4e02073c08701ce2acc01840e784e6021c0188171048248141009151064a087c01a838704d2039c0be800f11da2f8480e887b1bf20f020c3c68724464f0c5f793fa82e3021c018819f0c2204f40b7c0350c223c6c1209205232a0c9410889b31e5e0abc06f875906b6003c0be413d9e36131407a92350fa904ee1ca80310c224332043c031001a2d1c3088f41033e00c40068b470c22021c0328f1b1e9204f4067816f2686335c6678cd5198e3cbc1ac897a80cb1a0409d8064827b021c018800d168e18447a48177027a05c4549413d806a00c40068b470c22021c78d8f491dba08840b7813d1e5e1b7209ec13d08fa061c6a886c5135d061e84d82872136358a0b8c031001a07cc5a3413d827a05c469f8d3d03ba26820b8d09b046905be0438031001a1cb45a3413f9e361b72032c51100ca12ea09dc6110275021e018800d168e18447a080868277144482093510572400a043c087006200345a3810da33208448da887b08ba44ec3088f1b13660dfc15780df2bfe1dd40b7858709261cd42f040cb855e04fa043c031001a) (q (ReplayFast.packedGroup 6 0x1e140678659031e037430b80710f36088415e821f0e7a19ac33b80d90c8a01a425040cf833e00c4019813d033a05440cd81b90f0a000c0ff80cf098a0bf404980710bde38bc11093fb050107fe0198310819f00cc0cd81b901ba0c8c067413d855e0ad409e8193260104f610f82b5055e0a440188033000604f47a086dd03ee08949608107015207fc11190e7033108960018f4100660abc15a86dd057203d41c486170f0a02a439e808f0cd638bc33b84a10bca058e2898163218107de1ed87ad074613e20ccc787165621043df8279197904f615a82af027a08940188033033e07fc1c0822303ee06620ffc0a9065e0e2410881fe844b00cc36e42238152187439e808f1b3a19aa025c567009504f610f82b5055e0ae43c280310066000c0cf80f507120114112813d067621dc5c6413d81ea0e2411182bd05560db417185f70936082c09e8ad6844b185c19180150c06080c10290f306e60db436586d3029a1b8492d4223852203d41c487c90f82185c054873d0cd6023c33b8477094258342ee806906f21b54182838d2189087e0cf8785043b00cc26b4209928246945db41f38fde061c7e98bba83c7008400e890282a30ae49a888490c1e00cc33f84c302a107160e2897e83af2e3c4a181c587e608942fb418790362e420bdc033070a0e0c15a821d27c5054635a84bb05fe4a0a065c4571ba1014e94c8dfe806300c4b0d8031062e014c41d803080cb01dc19b405380a6072c032803100fe067c06589c5255a085c10080a9048209ba065c60b01f60e6c019949913ee008403b92492b9e1ebc0658b0e8243182c01980cb9afa24f2032c0310396014c03282170402032c1208a908197182c5ca8217040208849568111165601e40f980a9259e24e2032c03102222cac0e5868d01f6032c03289f08197014c3058b9480a700c47cd868d00fe000c0cf81111e823c6c0b1827100a6048464d8cab146a115ca4a80cb195e2b3c1048973045e45942af412180a600c47cd81111e823c6c0b182710d1a01fc0cf81210446032c0a88aed13aa2bc42b3845710fe082448e4151806201fc7cd81111e823c6c0b1827126c61a341cd88a102f24334104817b02a2295c52d8a5d257e240a0a8c45702a105ee5fa8bf12c224afc4a54151804200c407d807f073646b40f187e71a52157c0a8417980fe2e12090c05300623e6c0888f411e36058c138868d00fe0e6c0198003033e337c52284b70446032c56e90cd0412339c0c3898280a700c47cd81111e823c6c0b182710d1a03ec1cd8033033e04840bc817b0446032c0e2847d13a22b5456c90cd041200841f885bb15b6014c48c41c59e82067c06583311f36044478d816304e21a3407d839b0066000c866820909ba071451f8a4111fe28ec1f984f100a71da402941c588ae409c812897882f704447a0868d01f62cac51b949500ca32ea0bcc12100623e6c0888f411e36058c138868d00fe000c0cf8c9d1466088c0658ca1159a08244b88f27041607141df412180623e6c0888f411e36058c138868d0736000c0cf817b043e088c0658567219a08240908179155a2aa455781dd122905e6a3e81791126554c21887af1245048601881111f361a3407d807f0066000c23e81791e66131c44f92df0fd213946c2901f1f4a02cc090851511f23f54505417983ae09dc1628a75121605e453c427794ee1c8caa941d78042115c44c87b10ffe075a10fc17b00623e6c0888f411e36058c138868d01f600cc0cf8b2b0446032c1ee8277043e08241ed8235053220bc92c87a1215109de4eb806515f509c607d85032ad1087e018861d26c505ee7a0803102221a341cd8003033e087c11180cb219a05ec104827115c62ba457381dd123509c6001819f02f612dc01982710465082678d820884e30b14138898b03ba3422138ca4b0ef22622119c0031a15032e7cd81111e823c6c0b1868d01f60e6c0198d7d089a25b48cf80cb0422063c0cd4223a92a00c210fc0311e364d8c3468003033e5254676861d02f6088c104c1db064a1cdc06f40539b9a0714272954b00a507c621c8afa83c70084019884724b2081c14881e282f703ec281918305721ab425d881f21c9019601084b2809f0084449403182f6013c0188cc6809f05ec03283a700ca00c4019804f00c6533c9af81f1255a085c2c582010442018c01980a9055e06540dc82fd0346046c3d08b6709ca20448478bdc83e3183c01e800303e1013e0188065072e013c74f803d00063d040f8c20b19aa485c65e413da8ea1d4a032c033009e1e14032813d0f5647b209ec065009e00c409e8cb1271a183c3c2819f03e2085c10092ad006609c4a6a41f193d6008466a8ad713962f7209ec04f006601943c294d5233e084478d819f13663cbc0224065809e00c4032813d0c1607c4104413d9e8204f4104ccbd196228f49248cce80cb013c018806516ce2b5c305860f041232c410b820104421e0c9568ccf252e26cc967821e8413526465889f70412333a032c04f00623d040018065197a32c46678ad7147a39ac104c47d204d05be02582ed1469019678d84c500c9013e001803116c5012e23e8751088a0e8419540319742012c139817f009e147c0e5803104663d02018c04b009e072c139851f072e00c4a5d8e9f041100c613b803303963054a6783971d3e00740b7889b09de) (ReplayFast.packedGroup 6 0x63c0ccc03900661f243e08f1b246a03ec0cc80530522456a0cccf1b04dd064622780d9097e19ba0c7c039033e00cc07d807f073637d20bdc3a70079035610b8e7f1d2205ec10092b50da203520b1c291032648420abc5af19dd00e6001803916f903d68be8055267500e601c8ba08097064c15781ba80731e1401c804b07aa00cc1548069227203d42fd828d05160536189820d05e6014a07ac033055201a489c8f1b02de014a025c7850072411401994cf0062067c025821701aa053430580f4829b3d0402540d5842e3a1437380ad8e4e0802025c031015a06ac01c878500664114a67804b0bed02b61d38038809752fc4fb889d152d00e63c2803300720aa40258069895a085c9bd85fb0c160654865820105160bc410d91e8809700e415491390f0a00cc02585fb051a0c74189820d23be167c1c4404b80661e1401c82a922723c6c0ce819b02de08341088389063a014c146805b1c6900e603487850062000c0cf804b015a00e42fe860b1cfa035410b80f582f64ada06ac7850bfa39f4305860f02ad00e67a08f1b015a00cc02580690f0a00c40b7923501ea076c01c87ab040a0da406a8477171606ac3da8d7907a60d0428d8883166903d63c280ad02de3c6c0198053057203d45c5405380a6083207acf1b015a00c4025878502de48d4102832f06d2053401980690006058c87580d308ee06ac07a827082c717b42f7816282df00cc1578659033502b60258033015a085c373816f0bfa080405d87f482df085c01981551efe3c6c8c79464815b012c0348031000602b4307860b2bae055e9d98b8b035617dc3f2815701eb1f2461d8209173653e45dd40ad80963c6c0568f2f04dd02b65c580310f0a012c07a8033029a01a40cf816f26a20ae40dc86b505fa046c27281ab0bee1e6c0f980ad293210dc794416f8062012c07a8033029a3c6c034826f055e066c0dc81ab0bee1e6c0f9958b29f202b20abc20b082103d678d84c501e905368f6804b97160534025860b00d200c40b781ab02ad05be0d587c9187655f478e8bac829b2e2c034814d16d9055e3da8d79079905368bd8bb2819f0854a2b4087921e01cc494404b9e82033c0438093009504fe1538cbc812700c40d5404b829a00840254087819e024c78d8785006653547a0808701cf1dc40cd40879e82024c0678f2f1e360a4415c80a9040a0c1404340cf827e024e78d87850066067c04980cf095a066c0ce820d04ce19640c7821d01cd05360a8869a81cf1854879822e81af11446f8887b092637a46d140cf812601a401882910572087c067810706761f2443b87c11a663f8c65940cf855e0ae41488f1b0062000c7a081f70152033c56b82651126335c4bd8fc7036d033e85882790f7a1f1c0cc92c08127035c0198093033612b403487850062033c10f82fd020e046c68b87c90bee139421b80e702de2bca06bc0330126066c0dc84ad1e3601a43c280310006087c36e84c505fa046c27280d70416053466b81ff1ce505360018785006200cc3da86a7038a0dec1f888e31369035e6d58723113608d4580409380663c6c15786dc80d31e140198069012635f401c86010bfa180c0ed8f2f047a080410290f306ca0da436586d301aa153c5a2409380d21e140188003029a024c0ab817d0c16183c2fe85fb0bf200cc00a80d703c505f60198383024a1bdc96740d782fa0784187838901ae08548b44157856a064c95b40938c1e17f40198015044a07840c8815703ca049440f80930bde154c03790d701e1055e305860f0bf617e40ab817d86ea05f20abc60b0c1e17ec2fc830f0712055c06b419183c200cc307916b0402081409e82e10322049440f80930bde154c078806e844b0abc15a81e9815204f20a6c06900663c6c0ed8f2f029a07a4111819c82a30f742b38b2a829b01a40ed80310572053411f8f41052208141828151010e041c960819909020084532408796da09e43df87c1010e27da0a8c7c90f8209e45b6404b939227bc02589f0829b01a409fcf2f019d04e61bc814d028a1cfc37540698f0a00c40198003033e01a40a88277050a182c09c81e3047a0894118813f2469078e019860b22d608041028217065e0d94a6f820c827301a4120878500d209dc0cf800300620a14019860b0bf205441008205042e4ecc09c84770356078c14087a4827319b49fd90db0bda17bc069851302720472142c03302a21e14256819b033a3c6c142820d0cb248d487982052262190409642859e3600cc0ce819b095a1e1413784c505fa046c04984e50bde4fec12091ed0c3a19b423b81ab03c70a0468b81e311350a0678e960d127909de1578069056a48d4148803123da081410090f3060a06ac3e487c104f218740478477196209c6b06893284df48d409ec6b9040103d691a80f5058e0e22034c0690bfa1e1409e422587060cbc73f820d21aa0bcc981413f842a4f8a09ec033033e37d206ed409012501a609e87850066067c256819b033a3c6c1338069044a083432c818f01ba185c09f873d045f023c717812c844b067c0188033033a05440cd81b91e3612b43c28003043e1b749608107098a0bf4178861d0236024ca0484e50bde38bc9fd83af0442068c3d087ef0fca07fc44f83db075507fe37d83f10cae26d209fc7850621033e019813e80d3067c019813d033a066c13381b9095a))))) (q (q (q (ReplayFast.packedGroup 6 0x7c49fe8b0e811b146c85d80310c2a17fc4028b47001a414c04684070e4a097a046c265011a3522132c8e31106301a12fccbb11c6334a12ac21b2175076632b8882816b02d40ec862116ad076605a81d904aa18845a842558c3a185431085f904aa097c5af851b251e485c9278c8284bf0084011825f145a4a3c518425f9e822d1a12ac6211929076605a861f0c422d4a05acb7d0c2a00c430f861d016a07646908d5d1aa6312c1f8800d037e357cb168d3d0cae1f143da88232525076605a861f171a00c430e861503b22d1c0f9c00d177107665d580310bfe07cc0ec81bf168d0766a5287e90f1a146c1f88785006207643d18b47057a478c148828b19a907ce0188c55004658b40748d4e816b095405a84ef0436008c0df81f307e2455c73787e1040e0dda0f9c1bf0046187c30e921b04be07ccadd916d1a3507ce277861f0c3a17fc2fc82651a3632d439296110df207cc3d9426589de373430f85ff04ca1c945b2426589de1e1430f860104ca264c59580271afa1be4576426589de187c59486f903e62a3a12fc00d172102d612a861f0c3a02d412f8b93006258b45a3425f8c3e2e1a05acb87006202d41f8825f0fde1f945a383f100464234a798ed884bf10bc018883d0bee195c62692eb1ac1095612a8615173d095630f86151712185430e8bad0c2a086c28d802309de226c9278b9483230804337826b0321093e10291a31be103d610280f51be1063e7c08fff00c6063a11fd35708a108f607f9224846b08d45508073140108d603a89ce84631b3c36595a126ca196c9158652843f281c44e8aa481671a2cad28063275e0c4c26a861d04be02cc242867a8213086c34587251662000c10f823102124a5c2b684db0fa6005c01184e5049e08d2118c231252e1a2c30e8bc50e4a2cc42b681230fa6005c27282358c5a4eb496642318d161c9459880db0245087e10d80030d161c94598807d014e252410f868b0e4a2cc400180a7021322ac26d40a78006029c3458725166201f43a88023043e33e2053c0310d161c94598807d001a224c345861d178a005c05b856510620e6c6be80a7021108be3c681c4844b022c336421f873606ca10dc031168d082e00187a88413000c49a41ff8732489454741f78f921e5c84e890108aa0fac77641f389de4dfa0f2d24d20b21d720f1c1550b1e24ba0f0c155005a41e44b641dd817203948d5814683af373c15680f906a2140c75781a90239071e0808023037e16ec3cb87572be606220e2c1bf264a482a0ddc463076506de1a3884a80d71ed43cd8d791aea06e46b9806b04420fac85541a3ac5e282a0d0c45d0a0a071a0cec1e50561063e2c6868d26c637c474a86610e1d054603191f31f024ad20a6c3f90fde1d9c270413f9b0a1e640d141338266114a09bd43d27c2164c1968edd01eb199c2dc40ef8b02532a073c0ff0b1e553a06fc80f11ae001c9f3941d0586215419a86a081af195c6b640cf80f64b22049c5fb1e81016e34782590652016c0498063051a0a740c9878a81271a3c30280130511016e194868f04b2037c3318de680a31f243a8889900ee2caa027c1371a25012e2218d7680731e149e74031807200c47fc82a901de0d9407d804b227207840be95fa809700e40188ff9055203bc07d8033227201a40a640318396024c01c807f1962012c01c80fb073600c4067804b007203ec1cd80331afa013c2fd80930062014409f8ad702a632f2028c04b007203ec019804f0062016a027cf41012600e403f8cb1012601440278031027d013e0188093006600e407d804b1e5e0e6c6be8f1b0dba01440a885f70ffa013c52189d1146e26c45014093809600e407d839b0062024c067c2171f764b3c06780f5256d033e06781e88127024c41d803880a300e478d804b1e5e0b7c0ed80330dba02f4028409381ce012c0c78093006200e402580fb0066016e8f980bd00b64adc0c980d702fa15d487985f910ae023a02dc03329aa0ad410a81950406016c427418f807206742fb87fd007203ec1cd8033031d06763e491f3166222644fb40e7809600e478d8f2f05be076c01980e70dba02f404980519e3600e407d91c300fe3bd405481910762124c0288856817b049c05e40e78bee1ff401980e7007203ec1cd818f9afa2e5ca4c8cf5152d039e01c80fb1e3600cca6a8f2f0dba039c14880310f921f040c78bb481cf00cc073418f911e2cc205ec0fb0bd602f2090d2e3016703ec0d0404b831e00c402580b323da04fa059c04b00062d8c01c804b00fe02cc65880fb024102ce01c804b00fe32c402585f70fca06747a08cbd016625ea0cec26112f504862fd84e7126502ce1f980b31479012e0c780310242012a0ccd1ed02ad05be8f68106824347b40d540d5891e3b42025c19f00720e6c0c7819901f600c40b7860b01aa182c01c807f000605fc2fb882d00962dd449a93d927661c845bb404b806617dc025860b007203ec03f81211712095449b41218bee1f943da8d790bf600e407d839b2a56139c090419988d21e720b7c19d00720e6c03f800302de2dd449a8b7f16f607749008b8082df3d040ce818f007201fc5c580390066000c41685f70fca1f243ab80fb00fe0664157816f033606e417e90010236075c272864b075a1a9ca4c86fa833b1f243e08f1b031e131491a819d095a484c171419d898a) (q (ReplayFast.packedGroup 6 0x99628d924f0ede2c7c03c8c0c84ab4ca40a2425180622d1c011824f27aa0944018839900522dcc5d78ba70d2201241c98ff70aea02bc97184ff05264a1a128c03103d62d1c011824f00524f545d78ba70c2a3b6c5dc8f8b01f62a74039807913fa078c59b424f874e00a45c8424b874e00a45c8803100522d1c1cc917b03e2008c9ea916d295902be4fb80af011a07ac1d3823d03960e645a38ba117162a5c9ea8ba9017a2db48498bb103ae272c59841d782323b8c2eb9329062902f61cc916d22f64edca588bb0815f000c0f580ef015e02f459840af847a0e9c0e58b4717164f540978075015e588c7c593b71dea2eca057c0fb127e2db45d48027015d02f607d8ed10b1e41cc242840c815f02f40598691009209740eb80ae83e300a40f8423d968e007c0118247047a25ac5178c6d25c60f6423190710bc6060c228423d968e008c0e5420faace2caa0f5c02927fa06aa014c029048e08ac014419d8322074410b8884832348dc11e418f873210fc1f2818e82fb530c0c8415188a2199c38541418e121c1c380824e81874e4c89e8203040216340a88df10cca41b2050c0350402118c838810301424e6406140298052016c5ad40f5ac3602349fe803501ea3a842fd86092bde07ec1aa40f588de11740a08df101ea124c0fd820f1a89050622e85870896083c8d9405b80620322014c1eb0496050401882510052067402d803d02fa39fc132825518f509960188c8482fb0dfc19681db055e018c0be4255945e095463686111e5d09560189249098a324a128c24b028200c44b541eb828207ac8b9957283d7050418d81eb04224c02125c141045748dc115823d83d64762115c141070607444aa8621225e452c11d9141001206c410b82ef03e70bcc10641eb8636462a0f2d5e30af63d0423941df85224f9a0e3c24716b5055e3e88202800300046124141848e077c5a341078736185c8ff40df8d22071a06bc0310281000601881410cae10bc01880df04aa10f4083802301ae132490b889b0f0e07946b684e5163600046b7815723de359206bc1eb0cae356c018843d0046554c6b286151db63e2c06b41eb8cae356c1cd81eb00f601f403b89c316362cc411e8a7c83cb08ac28d843b1cd1055e9c289cd2409037e01880d10cae000c03f83c9085e086c02086b30002017c0ab8b1b01be35920e4d23b291a3b8a06fc07b001a008c0e481f309de0a5c06f41c98cfe0724698400180020794139851f0cae10bc006805f25820994133420b80062baa0f2c2730a3e09bc9e0801b0411000612581bf03ca01c411087c90f2e0004132905480030794905825104ea092c0df8071044202349e08001041615ac6f98f091ee109460df81e500e208843e487c10f2e0942125c1bf03ca01c411087c90f821e5c125825184f24b5c54f424b837e0794905807105860afc023826b04de4f04000824b003e08843da882b0bee1fbc046827104a218cc31b8673095e0fdc33684771be61d3422283d30ac615a428e845b10022062128c2e904a214fc1e8427183ca482c0df807105860afc023826b04de4f04000824b0f921f0413b87b5105617dc40887db10d6213413886370a8646840018ce084e31ed441582510c6612bc33a42518a8e0ba2125c7b510561f243cb8251049618cc31a81851daa151c13a86d910c2219c4348e29102e1ac413883ff094e12ac22242718bee1fbc1fa82811be61d3413883d2850311ec2e488210ac63dc213bc309052a09e2138c5690a3909be0df807104421f243cb826e84d706fc03882210f921e5c135826fa14e40ca135c00d03e1099e03d8c7484cb0034011801b0006264212ac0030b5d07c60018b8283cb195c0068bb4811b023400190ba8233124c2c48df081d307ec64095c11b6902d60188c27001a33a2046cb7d011a18545cf861d0c3e02d485d808d01d2046412a41a5913a2bba08ccd1f037e17fc2fc83f111b658b41f881bf212e529c27287f10fce20fc914863703e234fc35b878e81d300c40118b42811b42ec01881a9217600c45a390bb01d2023430e861502322eb41f894a7278a1fc43f38f37079e47243a984330681046685d80e9011a187430a962d175903a6046861f0c3a34ba046d0bb0062050485d8031011a02d408c8b470c3e03a4083840681d3187c3c28031035218542ff81e501d234ac65786570e4a17dc2458bf081d300c40d481a501d232da0d2c1bf0bfe1c9426782bd2416069432b87a109162fe20f2c61f0c2a17fc68a8cab037e1c942678b2b057a4fac0f2820700f24e1457641a980462d1a08cc0b5217602349fe8031168e008c3c2861f0c2a17fc133826502320af42678cb08233008ca5387e70c3a18542ff85f927ba4fac148820704060804332844f1be211541d684e52a661abc2ae92e503520462132c031168e2bc46958caf275e1c94156830517e201e449881e5004e0992133c023058a579c5c44265837a265a046d0bb016a146c04683f1294a3cac3f484e50f1a208c12a81f1a3c606fc14886370daa54ca046d0bb0062050430a90bb0062313c2ff86152176023401181f10e4a09948bd8cce84cb008c13286571a850996669917b2c3a08ac6a441f18c2a023428d81f1180e097c6a4822b11cd097e9fe863f162907c630a8c03011a195c30086150a361e148f8896f1016204c6bc88991e1a) (ReplayFast.packedGroup 6 0x1d4c31f93b10f7e31c428a868729ba1cc487a8ded057a09ec182937d02ad006e046803500023a84050801b006f2d1c01b91990c2246d4108821508c226cc06181e703360bec34b90d12ab2215c6f840c3a33208543088edf02823a848da8e0b08ba46cc0be918d01d2468a00dc0e7046a0174014801b0939028601a800120960284231907102a203d202ec05d0052007401a80e70002011c4488c590186006c3e6904b168d030e073801d006a00044488c591ffe02347508c5f0ede001c63293b10d0e53743988157244614543088e332bde0c6c31886e50151017601a8891006a039c0008abd00f204dc5e3401d800200d402e80e7026e00a402391ed074e1e1400e80c30a5e08d43a78c7a81870004014804723da0e9c022405d806a039c0008029008e0e9c8f681370186000401a818f00ba2d1a061cc77158a2f3c03c82d080bb00041d3803501ce0e640148f810b1a1a3486780c300c637c47fb8455040e11dc8128fa118f100d60738001074e017463d80f117a200a402391ed006a0354646403581ce03c4000805d17a203dc07e8c6300520e9c63d8119008e47b45638135027e05345a3801b02ca27dc039874f072203fc14880350c1a144473c9041034223520b2c0f70052011c01684d6829b039c078800100ba2f4407b83a70052011c8f6821c826b00a40738001074e017463d80f117a204d45a3817701fe007427787e2826b039c000805d01fa318c014804723da2b1c0788bd100363e2c8b6807301fe0f7c51740fd8002039c078805d17a200a402391ed01fa536409a413f800201740738c94826b039c078800100ba2f44014804723da44e40eb40d581aa07d407f40f1825e044c0784117a46e09641b188428227091c11d914b2632015c10291c321e60d8c19740f181e2039c0008029008e0e9c8f68c7b158e01e416880ff81ce31b2078c0e7025e2d6c123869904764c6448b805681cf00a4000821b2b9a044c13080e701e2000c5f440f1800200a410d95cd0226098400d80310192011c0018199022d039e014800104365734089826101e21fbc3258ed10726163c07f8477000a0f4c28a80e71946342c9918d08822703c403f821b000200a40898bf30c960e4c2c780ff1a5e32c400293f71ed9044e00080f100fe00c40648029008e05bc5798135043503c600080f1074e347c014821b2b9a006c3a9800101e20e9c014821b0036573402391ed15e627fc5f9819f073201cc0898a5881e3000c07880010052011c8f6821b2b9a098400d811790822b92078c0010052011c8f6821b2b9a09841e4801b033e0e64078800315ca22745268113808a3a4a078c0290002086cae6801b0ea609840de8be9155622740a68a0d24ce300a000c1ab01e208ac00041018362064c0f940f1848e00065ad81ab033e00c400688910002044a05ec73d00ad02ce1898228815f35cc04dc291054102660018776811f000c0b24057848e452c11d820522f21884a619146805300a40d5808f00ae2d6a047c02900bb091c91b914b0476017410285e9092645e42bb405d848e18848a5823b040a45e40be91c321e61dec3a0404980921604437831304ba01742f7848507623adc26084bf00de02cc092808e80af00c402b80ae811f544c378405d809203c4080928680af02f402b805987264b8c024928710de0c4c94b831d071215d4149405780b2015c05e8031047a07ac1648031168e01745d4926716f901769e281c910822cc202cc1eb152d015e018808d017a0e6449f81eb074e08f45a38029073a072c02b8b0715e62c649ea851b161e493c8498b1680af00c449f80bd011a009494b83a7036608f45a3805900ae1a5434285c5275e3b7c182831d276e55c49ea8d1f12622fca02cc7851741015e05e893f00620e9c014839d039614d40468025252e2d1c08b8edf00ae11446f8846510ae01640938115269e0a7c13f957280b31154012809b0402080c865822106260a0c13f8389024a16fc1818483037204fa02bc08d022e3b7c49f8029017a0e7494b80570b62055411f85990136179c10190cb0a260c4c13f8389024a4b9202bc031017a07ac0d9823d168e015c02c8119064e0954771405997424ef437c835d23b9015e04681171dbe24fc01294d5017a0174225809f00aa016402b864f0cbe0634102405d8062023476f893f004a535401480bd073a072c94b8b47089e42fc22a8099013a081c10c808f03da0b4c1f5842100ba41442898408811f0e248e1808e8133113c49f802529aa02f402a80990406063613f8114822f0e74018808d017a24fc01280290d8613fc30991df03da08c42278df1217e06342e885e70cd2144c31d806f0a56045a118c39d0062184c49f802529aa124c118842100b24aac42b809f0b621142118c39d0062184c49f80bd09fe07b48ef85fb004a01bc118828b05ea194c32f8201026304c408a4231853e02f20e5c08d07320e9c63f868b2ace018c27f82450596184c37181ed046102f65b68031039602bc01881eb074e06cc11e8b4717162a5c9ea80bd28262e8409081e317660f8459841018d22097408084d9080201ba125c89d120d07c6481889d1239047e0018982805700ac89b904f023d06ce0f8802904a2092c5b9803104a22d1c011824f27aa02bc264808d0f0a07ac5a38023073200a40d994d917760994849825f180d))) (q (ReplayFast.packedGroup 6 0xbcc178806d2b0e0184012801105e60bc403683eb057a01ac1cd83970c02019c28a853111d20884aca406780220184179802505e2019c076804d00ca021417780d7168e004c30186010d92207c86b8115032e2cc404a80a902ed01ae0128061009a035c008806b05de0bcc178806d0146004cac340a3804a019403582f300220bc403380ed00da0bbc0428b470c06180406686c90022009403380ed0736004c1cb8399103e435c08a8197014503361cb8b470736004c1cc93791b62435c08a80a3867602540bb406b80d602160088395072e0bfc18086e50dc6108a035c39b0022004c30183970c021b3cad093790a6215442a5915c80cb0e6c30183970c0201940ac86cf2b4214c4915909e80cb0bfc18085da809b2ecc1cd8065009a0b645d0800107360e5c29a806b16ca2cfc162800d1b1e3f345c887c7060a0c341488db30b8e2cc2035c51b019a23140068f5e80c301845d9800101460214026839b00c2035c03282d9072e14d41ca806b019a2d9459f8b75058a07dc0b38fcc819b0e6428d88c5058a2d9c4718b7280d70004051804d073601841cb8b872b1201aa051c04d0736018406b806505b20e5c29a8b47014623140668b7107360e5c1cc8a8b16ce03845b440cd80020e5c1cc80cd090e042428d87510d822e12084c39b174103361cd839707322e3c54d8bbb174a51645cd40a387360e5c1cc80a3019a0b146ec8527171e2a6c5e98bba819b0e6c1cb8399019a3e5cac48b6701c32d94aee8b72819b0e6c1cb8399199632d466e8adb28b23302051c39b072a0e5c1cc8f3916e237642938b8f15362eec1a4839e810b01341cd806101ae019416c83970a6a0e541cc8b310b3a02145a3811d021623244708f3916e2376429381511701021600880e102ae42da030cb47010a018402680650022004c012800d01460384066816b05aa04e4084949a8147021402680650026028c16a815529ad028e006808500c20e6c30183970c0200946cc813101464c5209cc13902ba06ba09cc39b0c060e64300813881470e6c0098603073218040ad8145028e0d1405185ad027316548cd85cd0da504c61cd8603072e18046cc800d010a01840098399064604e2042c06102622d1c06b808482630e6c0088603072e18040709561019a05040b9959a810b01340308085166102a608e810a810b000408e86030c0205d41cb8399073616743598395026208148a8832f06d61b2c369854f0a62175405480852ba60cea054c8bf114e23ac1b088dc80c30134012815701ae018419080a882af009491a8219036e080a030c061043202a2030cb31023a080c95b83470686028c04e845500c104761cc807913a501865a38399073616740308b30821700041cd8395073250bc04240618736004c1ca8399022a047403084e502ee021401187a68213056c744884a809b01940a6804d0216055c8e082db000209cc1cb839902122e120abc2bd026208840b74131840a454410083652625042e026860300260a3cb01828b0022009418e838901d6084c04e820102160b9a026c29f070e05341cc813f16620e6c00880130c060e5c012828b051a0af417982f102ae019c5a380d70b3a04c41008221009a05dc0b794a882ef230c4568181116d05be00081a6809b0e6c1cc93d30002035c1cd8395072e0e6400d8023009a2b84675822d19c104c6009813082cb0004a17415782ae056617982f10bb5055e1b280251cb20e241a2884a828300440a041518002220a0a6c06516b505061b6836f019904fe301872480cb17f430093c7048d00de01d8065006e04fc02180650076183c30880630bf2050401995de8283010c77984051bf254b201bc0650076183c54c860b0c2204fc5838037151904fe91b81b5042a3cc201bc0010bee1f9401b40658076578c58380650076018c8894065800200ec3078a990c1618442fb87e5006e2b745748065123500de21384ef21164c5c01b4137abf20072032c0010c22182c032413580021ed2032c06511bd046600087c482071c7454c40ff800217da07ec6170c0e373c15694630b6903d6000929a81e7578401d40f1939201dc54840e980024be2073c001216500d603e80e9000200d401d8b4701ce2a22074c001006a00c454486210bee4ee411d89e320561c8449540e7a85e082a06ac0010749030e1cd9206814300040188b47271e1f14117892280cb0fcc1fc8ae280bb0004a834047800241da01bc001123a2b742b98af0806b00d403f8af2806b00dc01a868d0c422f140238001006a00ec3468e112c362bec03293b913b5011e01b80350d1a18845e2803b005207942134037806a00ec3fc861115c900d606b8a888053000427a401d83a648ba00dc0010ea10026567889d1469001e546807313d900060008035026e00240038247033a00d2004c007048e00041cc801b00c6367c00382470036018c2fc8035032207441c18009047604048a5401b800e091c01a80199c0e0642003c0290002011c8f6801d006a039c0008029026e001c1d3889118ce316c5608bcb1ffe028403c808d14523a8400c8c7d1f1600da003c007006a586c00040078002039c01a805d079200741cc8029008e023400d8abf179231a4003801702b20a8c4368e7f0126085c7a0860b02064b8c94b93ef040217ac07986671c8a3ec2003c079003a00d40738001000e) (q (ReplayFast.packedGroup 6 0x540564065807e01bc0338155005a03dc0128065013a051c049853b0a1a430204ec06f00ce03dc01f8ef700ca015418c8081005a05540b8808902da02e43ba8de112f9024e049803f00ce019403780f7005a05540b881470b2a173c2e880d301c60362049c06f00ce03dc01f8ef700ca01540fd86d080cb03dc01f8ef71dba0cb4062826c807f01bc0338155005a024c2aa90d7007e162c76e92ad065a48d4432826d056615fc05f8513013e17bc235403f8126435c2aa806f0112055401680f700ca031c04e8319064600fc2f585b30b56143c04f8e8503c2051c70a81fb0712030417d80f30176077a01fc06f038a01bc0498555018e02741918319011200b407b803f03a6435c0338155042607ec1c482fb0566144c2f785e723d614ec2358147013e02e40608e910c02180c19e8670818f0194049855500de019c0aa802d01ee4dbc0e081e480cb024c86b855500de019c0aa80f7002200947dd832100aa0c8c06381e70a260acc03240c78bca16ac94a409380de019c07b8093002200947dd8015024a162c190818500a9024e037806702aa00b407b80930b16070494a85950a764dbc86040bba7f63f7c932409d80ce219413685ab0471024e55980f70126084c037806702aa00b404e853b018e430204ec0f701da0274049821323ae08642ef8155005a21940a3832303f605b41c482f9025241f405d810f013e039406093fb03bd043e6f48fdf03bd02ee9b6802d01e6027c05d8e4f0be212fc32940f3a6da039405c84251d2218042fe8650818f16ac2ca85e90ba6173c2e8825304d9024e0378155005a03dc7428093018d03b60378155005a03dc10b8e8501260054063c46b017717ac2d990c0813b055401680f7048e00fc91b8217002a3c7a037c15501ee02740378865028e37c41b4912c80df02742c4806f02864ca4102406f84da0c8c07b91490afa02741f1852f00ce031c1008207042e084c5a3803b071201bc022951d07be3e2481a81290aaa435c28485a5052218640b4406f84da0c8c07b9149018e08041098389013a085c5a38207060a1624297808902aa00b4170812505221f742aa806f089e027c0768183008e02ea037cfc5222201ba063c26d06460c1407b91490b12027404481fb0dce3a14131845508c64aac3938389024e0b84967855505222d1c2728139017701c48568ca2813b03dc1f1852f00ce055401687ab2a3a027481a80c704da35fc05d8e50818f0314878820480cf055401680f71cca019c2c781e3013b051c0638df080cf043c432802d02aa03dc732806709fa13dc07981dd013e02740b685f1097e0314063832d03bf19bc9f2866c821f03cc04e90f124090276016815501ee399403384fd09ee03cc0ee809f013a09b40a392e703f6034a079c06709ee13f4016815501ee164407981df021e027c0f080ed0be216148818865028e48e42ee8252821f019c07984fd0a02077c7e2810f08d617a40f58e48821f140c27b808902aa03dc1368147068a161475b821305c2043c5f341eb83d607ec13641eba65217a423541df80ce13f428081c59d0a024c23540f3805a03cc03f80451cc9061610986a482d301c43cb8dbb18560612079c02d073603dc079803b00ce13dc27e850102aa07042f8821701271b9c2608e8480cf00b473280890126077c03381550aaa460c4b68eaf01ee1a0c200882920fa0be488e85cd00fe14dc0b4801504260c8411183888127055410b8de101263a140f7925d26990226044815501ee0c9c17581c504da174c102852f018a4ca2096c155005a1b9c00a80b91e3e04b41c093e883cf17ac2f381e58b2a4a520f0c155005a027c1348e8480ab055401680f710ca09b42e985950bd616ac2d68555013e015486041c582aa03dc736832705d609b42e985950b5616b42aa907d1d0a0be4152821307121aa477140898d220554044839b1d26071412b41dfa0fa155417c839b1d2607844be8e13068610b20ebc72f0d865434327401581ee1b9c02a801480cf25f407b815520fa0df41a1806683a7055407b94d705aa0bcc17790d6838b497c6ef8327053e4c4c2164001800207120e6c00109e5072e00093c08393000431e41b780020ed2053c001014d06d600092ba809700040254051800201420d9c001080d06be000827c8163000405841238002048a0a9c00102a506ae00082e4834f00042d041a18002138a0cec0010a89066e00083328333000497d41978002209a0c6c0012b8d0606000838e82fb00049c74177800257d20bac0010aad05ce000955482d70004a7d41678002557a0aec0011ee1056e0008d7682b3000495e415780021c620a6c0011125052e0008876828b00049cb414180021f7a09cc001213904c60008fcc825700043aa411d80021f1a08ac0010f85042e00084468213000437e40eb80021bfa070c0011b4d01a601780f9055201a2066c00120a502a600088ae81470c3403c81df1261025614b8023010b00040e64075852e011a038c0010f9101b6595806b80ea006a012c0112449005601280110029019e0a5912b028900462fe8f41002101961c480eb04261b9a008c0110299018600095d2809b0004038401180020094030804d010a01941c3839b0022180c1cb83990c02019c36795a12aae4de42508e5d025614e40dc81ed00e208849c44067804a0184008801305de) (ReplayFast.packedGroup 6 0x1fc0908b8e80d3002c0188057168e01fc54b88fb011e326a02bc00b00b600c49c29205048204cc24b91ed068a362c2bc4053802a2cc201ac053002a2cc4012800b00622d1c06b807f011e2bdc01a8b0280a7002c06b8b828087271c38e89bc807b00f46b9403381d2002a00ec69101a5002e0e3803316b648dc00e800b042e005403480bd1e3e057c02182af03224ada021c1c7042e2d6c0ca90cb039d00765ad81c700660074021860f1e42419a021cb5b038e007499780fb0086007403d81c716b600cc0ea8053042a08ec0f4805722820dfc3a092690bd24fea03dc1c70126184403d409396b64cbc0e3407b96b618940e3809303aa00cc91b85fb00a6085416694df01ba02b2029c1c716b606540e8926c803b2d6c0e38043006600741c181d11c0e02fc2fc8106803b010c0e3803316b601ec2fc8f1b003a014a03dc1c716b64fe45ad81c7008600cc05d8053068e01ea05ec24301d5010e07d8b5b038e48dc15782b5071208dc31080bd0b0640ac08080430c0904060e382a905720abc5ad81910d2503ee5ad81c7246e040408681c700662d6c080888b0bf2041407d81910706074405f810785e60eea07dc10516b6040407d90fc820b071c5ad8101111617ec2fc923702224c6402b823b0712073c102877b036247143638f8282032d6c11b8201038e2d6c1bf90f300ad010e01980430402064c02940fb838e2d6c34882a9026e1b6a067c0cf165601e456840f982462cc2064d1ed004a14ca024c533009100fe29b80c88017002c01f40a38016028a014c00b0051028600580a08003002c00040f7801607fa029c00b00a503ce00582b681e3002c0a9400580160012076c00b1ded03ae0058e8c81cf002c0d040e5801607e2071c00b08fd03660058ee881a7002c0be40c980163d32063c00b2b4d031600591ea8183002c3d540bf8016083205dc00b1bfd009600580248173002c6be40ad8016046a04fc87101d5024e0059112811f01e40b2408980164112021c043027901ee8ec824680c700c404740418732481a01ecd75026900e600f8160805f30d40188c76802f46b4038400fabd203fa005c00b006244bc5ad400ba69200bc0058063001e2ddc60a8b84801f018c9a4802f001603e4007803900fa005c59e8b75081600f4020856d044e188c0ce401780c64d243c280168073018c9a4807b182a00e203dc02f283d018e017800b00c601ec5bb807d283d01ee00587852816018c03e810480c7018c03d87850046504203dc02f01ee091c5ad934900162ddc59e9423164e00342b68b83061a04ac0cb4063848e00bc031814d16a1018e3c28247029a5082017c00b000600bc8978b54805f44bc03180f7000600bc5914063801e000c4aa9420808708540fe401381e201cc03d89f0801744bc5ad80030026002ca0f403b858a04c2009c105001703e4009800b0f0a010c00bcc15284d002e005801301f22d8c5a88b75006203245c1830d002e1b7c0708b80802f03e45b1800b16a200c40648b83061a2cf40098b7502562dfc0318a8d00f2066c5c08623295d002e097800b014a005c01d400b802604bc031800f001602245468b750922189c8ba90ff048e510c9e3854d11a25142044c01301f2002c3c280430c36509a021cb69006f01fc5b24013806e508c0098b5b01fe225c01b8063048e010c21390952801010e007800b048e234407f889700c6039c9484013806e3f6401b94230062032403887c1002603ec5d340138062018c1868d9b00262d0c77a8b4a80270c346cd80630026008c6c994870396505408386a2806f03e4031878516c600dc5a8803101922e0c08a80ff023a15bc18688711022060409d80eb02122dfc33f81a6806f04bc00b8246805f018c00581ae803315b40d54017822600640318611011244d4049802f013e063c0c8803722262f8c03c8017003500de2fc8add006e010c8fa409f82260222017c089013e02240898089022e024c30880ff00e244d40c881d1002e00bc5ea8837159900be3e09135005e058c01b402f8f821844417830702c600bca8a40178112064400b81d10706018c2fc914b277208ec08040938112024c04fc18f0225027603c801a8127024c0bf941701260274a0340938112578c21380e70126183c1d38b8c813b0224af184270391024e04495e3084e072412d408980622d6a040cc2112b2147c60f406f89de056a033cc9f19723314032c457028101562b5805d146900fe0089074802b019c0aa80f700de00fc03280150a1a01541368147065a0c8c2ca85e9013a00fc044806700aa09b40aa80f7028e1584182802d00ca000c037824716aa2a2403d808108aa042c3fd8c630f763232040c15501ee01540a3806f007e0054286806704da0cb42ca85d10b9e17a4040887480ab019407b803f1dee01bc03381550b16015419191270bd2024c04ecde10c2206b40ed945281270194037806701ee00fc77b858b00aa449c2ee85d90bd20c648f380150a22022412381d30102024c15d812d21ad024e00a803f1d0a0ee4032851100ce01bc07b8ef700aa0c64044802d072a05541c38f1f05c20bec3668693011a3fdc8d9408180ca00fc033806f01ee3bdc2c580550426094a00ac0f7007e3bdc044855520fa0be400a911d025a02041e2821912f900562aa907d05f20194136831906460e240f082130dce)))) (q (q (ReplayFast.packedGroup 6 0x227457b8049039a3472024c00b001a0e6406c8033133d01160058031167d00f62b5816a8073002c06b8b91022a1fec01c856b009100e601c800b14a6018c68d80ff01c22274182920515d900e60058031167e002c0188399035200cc01c8a8f01b224da01cc00b00e203fc44e8c3b14b900de0a4800a8033002c001c005000600c49fe801912ee32b46118cb9004a038c00688151472327c0338167007211dc598808d270a48141208319044900660028019006e00140718cf8803300140188019186a26540118025009e006a00cc005003200c401e8961004a0114a278a1d00ca311a022c005011a4e149028241068a089400e849f2a2500f60b2807d00a900e600281150ff618a46ad4019800a26840028031187a038c675802514c202dc01a8050800700c49fe8003007a00640228cdf130a30a401280630071011601880e31326257c04c803981fe072c01c4019807a000c01880450032016403480e3183a0034654406980622564006898080b3001428d856b1b8611dc269808d240a0904338880d060a1cac04f40198032015682e8b30808b00f4022805501c602d4522856b116a05ca02ac03d023d0116012811e807b4ff4001803d004a01140a88052808b00c44c9895f001a26ac0ba8052807b4ff4001803d12720154481804500ee115c794899e80ab0544598905d006225640068058807b4ff4001803d00aa05445989205064e2acc02cc8e3039a290a02ac04500830014020833b022a1fec024c16b14b101160188891001a0202020c03500aa32da01ecb8500c600c401e8c21143622449028c45064e0934598403d801a01c401e8b2b006a2d9a01ec175038500d609f85bc80074ff400180d901c6180c0128031006a33cc6538c2f0e4a18e407c4035804a180c01a8cc114d2018c3928050806b180c0a88b310e4a07345204003a7fa02944bf89a9000600d44c7860302a200f201dc005073203644ca40398a361fbc4088fd307a652dc2698541094e17042d18f90806f000c4c3402d95f6040c5804029802a00a438e94a0805300540168d3517ea028c54c401f802a2f5a00bc91d01ee2bb2003c0151655001600f8029000a20ec05880051076001c014847d006e00fc01c8b7f02ce005c02989f88073001c015802316fd00de002883b005203c4003868319a900a60148ad70052002c01b81b3153500de0148007153254dc0158039006e2a3201cc029000e2a641cd871d152900a6015839b0052002c019803880530e6c06c802b10760e6c01d86830052481c019893c807700ac00380331281001e00f800680730364104401f801620ec0158691000a034c0788a97012e24fa003cb6d005620ec002829702321e3400f803b0d1203c40038b31008a0102003c01f0016000c015811d0f7a01c4002807d13d200e40c680068083002c001802b006200542b280410311011600580030736036454640418056002c0de8208807700ac14b803b003e08cc005403b8076002a01aca9b01b2250a00fc0950055007630a808b0cd5001e005802b001a00142178a51006a2642002c00b00622d1c0058003000a001c5b1800b003a001400380570046007c0208bdd028a2b5a003c01d001600c402c8049006624fa002c045003a54dc002800b00e2001c61d80e5170101160058003003a00140348007808a001400f80ff000e036c41740698016016c03887c117062dfc00a89e9164d0116002803307360364104800a800b0074005801f0736008cb198045000a01a406c804100f602544a8407b8016008cb1980710f2e03540da890c80d30014022801f003a008c02080710f2e03fc0118165036a2a6403c889d141d010609a8d791da241cc2c7847708aa0f4c0ad851509ca0ef2002c01d000a163c3418045003e002c01193d504e6015c02080ff004605940d1962f113a2aa2022c01d008a00142c7858104e6002c02d801f230600b428a81351af20f4c23b844f08be4aacae280c501e64ae2022c0710f822ec414b922d00e900de011804c803b01140348037003a02545cc40698d06030c00f8045006e1a0c5ca8029804600a200ec01d16cd01360e5800a808b002c0188b40803b002c018801d168d00fe001800a803b007401bc2490015007600e802300e200dc01f801516620e6c2858a9701b2269201fc6910736241401380b9152e142c01ec725166100de348801f0046002c07383eb02ee06e4038879701fe02cc06f803705220a7c0c582071a86225c59886f503ae3b3201bc0ff0d22377c16e401d803a002a00fc01f0d221c9403f8037001600c4619801f0006337c011869101a6264c1cd802701722a5c04e8b30806f00ac00f86910e4a002c018807f0006032454b80710066016402488ab0a16252a015c21b0015007e0bc80ef003e3b442428de5002a01fc839864b08ea17ac01f401f8056080c182801f011e00da00fc2010442002c0188057168e01fc00f402b801600c402b8b4700fe024c1028221007a007e0228071009a06fc0158a8f165227bc00f91ac805703bc03f8069005632ba022c00b00622d1c03f87b701fe01340de81f0807b024c1028221001601140dd806900f60b1401e404580ae01fc005819f008a03b403481b300f5024e005803100ae016c0cf807f060a0d142bc8093008a03b4034808f811e002a049c00b037601a4047c0e100f7) (q (ReplayFast.packedGroup 5 0x3fc038801b004600741d38009009a0ea400a8023012a00140048399004246b4490892315320334b23402180163ccc4a88c3b0e3a254a00ec91f000f46b4003401b801e00ac9fe8939270a081c08c878d206606e40118075009a4ff45ca8005004a002c9c29205068a09049fe800d011a00c4112801d093e0dac32d87410c9a2e62007c00b00622d1c0028cc7001e006c0e681511662008400a88fe804307340128a3c8037003c9fe8cbc801f2a2c010807300f2006c005800f0012008c0e58027073203340e48ee5002a2c92013c0cf002a51d2010c00b001e0184004401b800a008c569801b015228e200dc005003601e400a8bd8801f008c02f83a702f624640078974803f002c0188033168d005e0a680098092002401b800b002e03fc10d8023003e014c4ff829b00fa2bb200fc00900a6002c10d8033006e002c0048017043600940cc8992802f002400b8025001600c449b80e9167d005e07f8037001600c40d48009168e00cc010801713fe007c0058031168e01c401b8399035200240198021002e03fc4ff805b22da009c0b24017885e005a013c00b00622d1ca53801517ae2fc461d8028804300240058031168e00dc0d4803901ea1394277800b00622d1c0198071033e529c0108bf117ea252c07e8dcf099e031c18e82da804310bc0a28016801300dc0058031004e00bc0048a351432008c0108399007200cc5038903028a16f44ea4021806e00bc004800b006228640118a530042003c4ea40218012294c0058027146a22440188a190066010448140098042009c01d80350732011401c803301fe25cc821800880730114005923b1dc6081c1108071008e1d5c057403580760084013800b006200d460f8c33064e115c03780aa806b009c005800d022a1fec01a8cab007a32da01ac03b01fe008401981cd007200d44c9403b800a002c01d804f001a0cec01081150ff605ac036404f8076009c0058031183e2efc61988912952017201dc00b00622d1c0108033007603fc035821e80770e6406c806b129500be0028037001600c4a278a55009e0014689800b033e00bc07f803300760692027c0050016295401b8031289e009c656800500ee115c005819f005e0034692840f022a05cc598876d0ac20bac0a794ef0121009e0138049800a2e1a013c045004603fc0138a8f113a27ba01cca53113a2bb2013c0390092009c0608b84809300e402282730066015c4c940398092002c02281150ff603fc01180390ad657a4444816b029613944ea8a5b0cfe013c0748902809f047406c80c70bfa02140ab8291060a1abc102820306a648d2024c00b008a03fc011800d14be) (ReplayFast.packedGroup 4 0x2d1c011868b2ace00040048071106e054448f81c901fa2a62000c1190f1a00c45a3800101fe02844ff894c80074ff4139800b01fe003c02f80030022073447b4011873a002c0188565120a231c107400f802a2cc40a88938800f007c003400d81120022003c00f0056001c00680130021005e47a80cb1255004e011800b009a06dc04a889b03661394042829113ea27e444089fa8023003c003800d000a00ac011800b002201dc4f940118062034400b400d800e00ac0118071002a20745984007801e00ac011800b003600740bd8071009a004c008800d18760254003802c801b00140388023001a2a4c00a91ad16590036004800b01fe008c1d483ed07de00348b6804b22f64b840ac808509d6146426582c304ea0084a55876102b9008600483ed07de061c8a6815c8027008c005817b0012013407f801307520fbc1f6802102ca45b48bd80f525c2139427584cb004e27d40398a96804f002c042829102b209d41618399001a03fcb24914d113a05744694021800a2e82009c01302c9007600d800f00560074010891f01522412010c005005603fc011808d074e0024010824b12410086011800b009a0e6403880ff001a059461d916d01ea4b8404281590996145415e8275010e0084021867f255e0572010ca99113a243200ec00f0056))) (q (ReplayFast.packedGroup 3 0x2d1c044800927aa000c2e2807106962cbc41b8a948007000400193a7011200240078005001601c400981451525004e41b856f02962a62007c001001600c45a380890012004400781c91665003e0058031168e02240048011000a2cb2001c00b00622d1c04480090022002c9d388910006051454e400391222cda000c005135e003c00a800b000603fc00083a7112200c45a38023010600c45a380232bd2005a007c00b0062000c5a38023125a05144894001801600c40018b4701fe2044038802311220024000800f16620046005923b1dc6081c1108047013605ba007c8371256528c4944001aace24b400580030062) (q (ReplayFast.packedGroup 2 0x6a40058031168e000400680010006002401280050022224400781cd13fa0764598400f80a227c2002c0050002000c0048025001e29840088050801f000c00483c904e60064053800a8013004400780091661003e002801116624f4c0b2400980e220dc0a88a908007002c0188b470046002c0188001274e) (ReplayFast.packedGroup 0 0x3f16fa002c018801f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36501 : (runProg 6 (evenMask 217) (s36501,get4 s36501 0) p36501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6275 := (m.poolC false [10, 53] [63] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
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
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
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
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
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
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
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
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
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
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h54 h57 h69 h74 h75 h85 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u55 := (R u119 Z2787 119)
  have u16 := (R (R (R (R Z6273 u11 11) u54 54) u75 75) u118 118)
  have u80 := (R (R (R (R Z6274 u11 11) u54 54) u75 75) u118 118)
  have u64 := (R (R (R (R Z6275 u11 11) u54 54) u75 75) u118 118)
  have u128 := (R (R (R (R Z6276 u11 11) u54 54) u75 75) u118 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s36501 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z6933,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1843,Z7472,Z1843,Z1843⟩,(R u113 Z2513 113)⟩,⟨⟨Z250,Z3886,Z250,Z250⟩,⟨Z1290,Z7035,Z1290,Z1290⟩,⟨(R Z2002 u55 55),Z7605,(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z452 65),Z6721,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1458 96),Z7150,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2171 74),(R (R Z7754 u54 54) u118 118),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3132⟩,⟨⟨Z894,Z6838,Z894,Z894⟩,⟨(R u96 Z1645 96),(R (R Z7360 u11 11) u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2332,Z3449⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,Z6957,Z1148,Z1148⟩,⟨Z1864,Z7514,Z1864,Z1864⟩,(R u119 (R u113 Z2614 113) 119)⟩,⟨⟨(R Z296 u69 69),Z4181,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1337,Z7069,Z1337,Z1337⟩,⟨Z2025,Z7691,Z2025,Z2025⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z565,Z6741,Z565,Z565⟩,⟨Z1505,(R (R Z7293 u11 11) u75 75),Z1505,Z1505⟩,⟨Z2217,Z7779,Z2217,Z2217⟩,Z3191⟩,⟨⟨(R Z958 u51 51),Z6856,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1725,(R (R (R (R Z7378 u11 11) u54 54) u75 75) u118 118),Z1725,Z1725⟩,Z2348,Z3505⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3808,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z6990,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1892,Z7543,Z1892,Z1892⟩,Z2670⟩,⟨⟨Z335,Z4449,Z335,Z335⟩,⟨Z1369,Z7098,Z1369,Z1369⟩,⟨(R u112 Z2071 112),Z7710,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3028⟩,⟨⟨Z656,(R (R Z6776 u11 11) u75 75),Z656,Z656⟩,⟨(R u32 Z1535 32),(R (R Z7312 u11 11) u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2253 48),Z7802,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3260 u128 128)⟩,⟨⟨Z996,(R (R Z6876 u54 54) u118 118),Z996,Z996⟩,⟨Z1760,Z7403,Z1760,Z1760⟩,(R u48 Z2403 48),Z3561⟩⟩,⟨⟨⟨Z184,Z3858,Z184,Z184⟩,⟨(R u96 Z1232 96),Z7009,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1955,Z7582,Z1955,Z1955⟩,(R u119 Z2830 119)⟩,⟨⟨Z380,Z4676,Z380,Z380⟩,⟨(R u32 Z1414 32),Z7130,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2134,Z7734,Z2134,Z2134⟩,Z3086⟩,⟨⟨(R u74 Z715 74),Z6799,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1580 32),(R (R Z7331 u11 11) u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2295,Z7832,Z2295,Z2295⟩,Z3341⟩,⟨⟨Z1027,Z6899,Z1027,Z1027⟩,⟨Z1812,Z7442,Z1812,Z1812⟩,Z2453,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,Z6939,Z1107,Z1107⟩,⟨Z1847,(R (R Z7482 u54 54) u118 118),Z1847,Z1847⟩,(R u113 Z2551 113)⟩,⟨⟨Z263,Z3997,Z263,Z263⟩,⟨(R Z1302 u81 81),(R (R Z7055 u11 11) u75 75),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u119 Z2009 119),Z7611,(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u74 Z491 74),Z6725,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1473,Z7155,Z1473,Z1473⟩,⟨(R u74 Z2178 74),(R (R Z7760 u54 54) u118 118),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3144⟩,⟨⟨(R Z907 u50 50),Z6842,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7364 u11 11) u75 75),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2336,Z3465⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1171 u21 21) u55 55),Z6962,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨Z1868,Z7523,Z1868,Z1868⟩,Z2628⟩,⟨⟨Z308,Z4275,Z308,Z308⟩,⟨(R u74 Z1341 74),Z7076,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2039 48),Z7696,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2994⟩,⟨⟨(R u74 Z607 74),Z6746,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u85 Z1510 85),(R (R Z7298 u11 11) u75 75),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2227,Z7785,Z2227,Z2227⟩,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨Z967,Z6861,Z967,Z967⟩,⟨(R Z1735 u50 50),(R (R (R (R Z7383 u11 11) u54 54) u75 75) u118 118),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u48 Z2364 48),Z3528⟩⟩,⟨⟨⟨Z158,Z3829,Z158,Z158⟩,⟨Z1201,Z6994,Z1201,Z1201⟩,⟨Z1897,(R (R Z7547 u54 54) u118 118),Z1897,Z1897⟩,Z2674⟩,⟨⟨Z345,Z4496,Z345,Z345⟩,⟨Z1388,Z7105,Z1388,Z1388⟩,⟨Z2083,Z7715,Z2083,Z2083⟩,Z3046⟩,⟨⟨(R Z668 u69 69),Z6783,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1549 96),(R (R Z7317 u11 11) u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2260 48),Z7807,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3320⟩,⟨⟨Z1010,(R (R Z6885 u11 11) u75 75),Z1010,Z1010⟩,⟨Z1765,Z7413,Z1765,Z1765⟩,(R u48 Z2409 48),Z3591⟩⟩,⟨⟨⟨Z189,Z3863,Z189,Z189⟩,⟨(R u96 Z1241 96),Z7014,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1968,Z7590,Z1968,Z1968⟩,(R u119 (R Z2834 u117 117) 119)⟩,⟨⟨Z386,Z4705,Z386,Z386⟩,⟨(R u32 Z1426 32),Z7135,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2139,Z7740,Z2139,Z2139⟩,Z3093⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z6811,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R u96 Z1601 96),(R (R Z7346 u11 11) u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2309,Z7842,Z2309,Z2309⟩,Z3359⟩,⟨⟨Z1031,(R (R Z6919 u11 11) u75 75),Z1031,Z1031⟩,⟨Z1817,(R (R Z7448 u54 54) u118 118),Z1817,Z1817⟩,(R u112 Z2474 112),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3704,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1122 85),Z6945,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1852,Z7492,Z1852,Z1852⟩,(R u113 Z2558 113)⟩,⟨⟨Z272,Z4035,Z272,Z272⟩,⟨Z1307,(R (R Z7060 u11 11) u75 75),Z1307,Z1307⟩,⟨Z2016,Z7617,Z2016,Z2016⟩,(R u113 Z2939 113)⟩,⟨⟨(R u74 Z503 74),Z6730,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R Z1490 u21 21),Z7160,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u74 Z2182 74),Z7768,(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R Z3153 u117 117)⟩,⟨⟨Z922,Z6847,Z922,Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7369 u11 11) u75 75),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2340,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1177 85),Z6969,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1874,Z7530,Z1874,Z1874⟩,Z2648⟩,⟨⟨Z316,Z4303,Z316,Z316⟩,⟨Z1348,Z7081,Z1348,Z1348⟩,⟨(R u48 Z2048 48),(R (R Z7700 u54 54) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2998⟩,⟨⟨Z621,(R (R Z6766 u11 11) u75 75),Z621,Z621⟩,⟨(R u32 Z1520 32),(R (R (R (R Z7302 u11 11) u54 54) u75 75) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2237 u75 75),(R (R Z7790 u54 54) u118 118),(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u119 Z3248 119)⟩,⟨⟨(R Z984 u81 81),Z6866,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1750,(R (R (R (R Z7389 u11 11) u54 54) u75 75) u118 118),Z1750,Z1750⟩,(R u112 Z2378 112),Z3539⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3847,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1210 32),Z7000,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z1922 u69 69) u117 117),Z7555,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z2678⟩,⟨⟨(R Z349 u69 69),Z4577,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1401,Z7120,Z1401,Z1401⟩,⟨(R (R Z2108 u9 9) u57 57),Z7721,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3050⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z6790,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u96 Z1559 96),(R (R Z7322 u11 11) u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2275 112),(R (R Z7818 u54 54) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3325⟩,⟨⟨Z1017,Z6890,Z1017,Z1017⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7418 u54 54) u118 118),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R u112 Z2430 112),Z3614⟩⟩,⟨⟨⟨Z193,Z3869,Z193,Z193⟩,⟨(R u96 Z1247 96),Z7019,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z1974 u118 118),Z7595,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u119 (R Z2839 u117 117) 119)⟩,⟨⟨(R Z403 u80 80),Z5229,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u96 Z1444 96),Z7139,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2162 u10 10),Z7745,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R Z772 u75 75) u80 80),Z6829,(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,⟨(R u96 Z1605 96),(R (R Z7351 u11 11) u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2315,Z3385⟩,⟨⟨Z1037,(R (R Z6924 u11 11) u75 75),Z1037,Z1037⟩,⟨Z1821,Z7455,Z1821,Z1821⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3721,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1129 85),Z6950,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1857,Z7499,Z1857,Z1857⟩,(R u113 Z2604 113)⟩,⟨⟨Z289,Z4101,Z289,Z289⟩,⟨(R Z1328 u10 10),(R (R Z7065 u11 11) u75 75),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u119 Z2020 119),(R (R Z7626 u54 54) u118 118),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z2959⟩,⟨⟨(R u74 Z508 74),Z6737,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u85 Z1500 85),(R (R Z7165 u54 54) u118 118),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2200,Z7773,Z2200,Z2200⟩,Z3158⟩,⟨⟨(R Z932 u81 81),(R (R Z6851 u54 54) u118 118),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7374 u11 11) u75 75),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2344,Z3498⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1186 85),Z6985,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1881,Z7536,Z1881,Z1881⟩,Z2664⟩,⟨⟨Z331,Z4357,Z331,Z331⟩,⟨(R u74 Z1353 74),Z7093,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2064 112),Z7705,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z647,(R (R Z6771 u11 11) u75 75),Z647,Z647⟩,⟨(R u32 Z1531 32),(R (R Z7307 u11 11) u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2241 u75 75),Z7797,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3253⟩,⟨⟨Z989,Z6871,Z989,Z989⟩,⟨Z1755,(R (R Z7396 u11 11) u75 75),Z1755,Z1755⟩,(R u112 Z2388 112),Z3555⟩⟩,⟨⟨⟨Z174,Z3854,Z174,Z174⟩,⟨(R u32 Z1218 32),(R (R Z7004 u54 54) u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1948 u54 54),Z7578,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R (R (R Z2705 u21 21) u54 54) u55 55)⟩,⟨⟨Z356,Z4613,Z356,Z356⟩,⟨(R Z1410 u75 75),Z7125,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2121,(R (R Z7726 u54 54) u118 118),Z2121,Z2121⟩,(R Z3075 u64 64)⟩,⟨⟨(R u74 Z704 74),Z6795,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1574 32),(R (R Z7326 u11 11) u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2285 112),(R (R Z7825 u54 54) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3333⟩,⟨⟨Z1022,Z6894,Z1022,Z1022⟩,⟨Z1799,Z7437,Z1799,Z1799⟩,(R u112 Z2434 112),Z3618⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3879,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1279 u9 9) u57 57),(R (R Z7028 u54 54) u118 118),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z1978,Z7599,Z1978,Z1978⟩,(R u119 Z2873 119)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z6716,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u96 Z1451 96),Z7145,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2167,(R (R Z7749 u54 54) u118 118),Z2167,Z2167⟩,Z3115⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6833,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1624,(R (R Z7355 u11 11) u75 75),Z1624,Z1624⟩,Z2328,Z3436⟩,⟨⟨Z1041,(R (R Z6929 u11 11) u75 75),Z1041,Z1041⟩,⟨Z1828,Z7460,Z1828,Z1828⟩,(R u113 Z2506 113),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z6935,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1844,(R (R Z7474 u54 54) u118 118),Z1844,Z1844⟩,(R u113 Z2518 113)⟩,⟨⟨Z257,Z3954,Z257,Z257⟩,⟨Z1293,Z7036,Z1293,Z1293⟩,⟨Z2004,Z7606,Z2004,Z2004⟩,(R u113 Z2927 113)⟩,⟨⟨(R u74 Z486 74),Z6722,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1463,Z7151,Z1463,Z1463⟩,⟨(R u74 Z2172 74),Z7756,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3135⟩,⟨⟨Z897,Z6839,Z897,Z897⟩,⟨(R u96 Z1648 96),(R (R Z7361 u11 11) u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2333,Z3456⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1154,Z6958,Z1154,Z1154⟩,⟨Z1865,Z7515,Z1865,Z1865⟩,(R u113 Z2615 113)⟩,⟨⟨(R Z298 u69 69),Z4197,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1338,Z7071,Z1338,Z1338⟩,⟨Z2030,(R (R Z7692 u54 54) u118 118),Z2030,Z2030⟩,Z2983⟩,⟨⟨(R (R (R Z588 u10 10) u11 11) u16 16),Z6742,(R (R (R Z588 u10 10) u11 11) u16 16),(R (R (R Z588 u10 10) u11 11) u16 16)⟩,⟨(R u85 Z1506 85),(R (R Z7294 u11 11) u75 75),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2218,Z7780,Z2218,Z2218⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z6857,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1730,(R (R Z7380 u11 11) u75 75),Z1730,Z1730⟩,(R u48 Z2349 48),Z3506⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,Z6991,Z1191,Z1191⟩,⟨Z1893,Z7544,Z1893,Z1893⟩,Z2671⟩,⟨⟨Z336,Z4452,Z336,Z336⟩,⟨Z1371,Z7099,Z1371,Z1371⟩,⟨(R u112 Z2073 112),Z7711,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3035⟩,⟨⟨Z660,(R (R Z6777 u11 11) u75 75),Z660,Z660⟩,⟨(R u96 Z1546 96),(R (R Z7313 u11 11) u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2254 48),(R (R Z7803 u54 54) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3317⟩,⟨⟨Z998,(R (R Z6877 u54 54) u118 118),Z998,Z998⟩,⟨Z1761,Z7404,Z1761,Z1761⟩,(R u48 Z2406 48),Z3564⟩⟩,⟨⟨⟨Z185,Z3860,Z185,Z185⟩,⟨(R u96 Z1235 96),Z7010,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1957,(R (R Z7583 u54 54) u118 118),Z1957,Z1957⟩,(R u119 Z2831 119)⟩,⟨⟨Z382,Z4693,Z382,Z382⟩,⟨(R u32 Z1419 32),Z7131,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2135,(R (R Z7736 u54 54) u118 118),Z2135,Z2135⟩,Z3087⟩,⟨⟨(R Z721 u80 80),Z6804,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u32 Z1581 32),(R (R Z7343 u11 11) u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2303,(R (R Z7835 u54 54) u118 118),Z2303,Z2303⟩,Z3351⟩,⟨⟨Z1028,Z6900,Z1028,Z1028⟩,⟨Z1813,Z7444,Z1813,Z1813⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1116 u21 21),Z6940,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1848,Z7486,Z1848,Z1848⟩,(R u113 Z2552 113)⟩,⟨⟨Z267,Z4009,Z267,Z267⟩,⟨(R Z1304 u81 81),(R (R Z7057 u11 11) u75 75),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2010,Z7612,Z2010,Z2010⟩,(R u113 Z2934 113)⟩,⟨⟨(R u74 Z497 74),(R (R Z6726 u54 54) u118 118),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1478,Z7156,Z1478,Z1478⟩,⟨Z2179,(R (R Z7761 u54 54) u118 118),Z2179,Z2179⟩,Z3147⟩,⟨⟨(R Z908 u50 50),(R (R Z6843 u54 54) u118 118),(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1659,(R (R (R (R Z7365 u11 11) u54 54) u75 75) u118 118),Z1659,Z1659⟩,Z2337,Z3467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1172 u21 21) u55 55),Z6964,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1869,Z7525,Z1869,Z1869⟩,Z2645⟩,⟨⟨Z309,Z4293,Z309,Z309⟩,⟨Z1342,(R (R Z7077 u54 54) u118 118),Z1342,Z1342⟩,⟨(R u48 Z2041 48),Z7697,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2995⟩,⟨⟨Z611,Z6747,Z611,Z611⟩,⟨Z1511,(R (R Z7299 u11 11) u75 75),Z1511,Z1511⟩,⟨Z2229,Z7786,Z2229,Z2229⟩,Z3211⟩,⟨⟨Z968,Z6862,Z968,Z968⟩,⟨(R Z1736 u50 50),(R (R Z7385 u11 11) u75 75),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u112 Z2375 112),Z3534⟩⟩,⟨⟨⟨Z160,Z3830,Z160,Z160⟩,⟨(R u32 Z1203 32),Z6995,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1899,Z7549,Z1899,Z1899⟩,Z2675⟩,⟨⟨Z346,Z4533,Z346,Z346⟩,⟨Z1390,Z7106,Z1390,Z1390⟩,⟨Z2084,Z7716,Z2084,Z2084⟩,Z3047⟩,⟨⟨(R Z669 u69 69),Z6784,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1556 96),(R (R Z7318 u11 11) u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),(R (R Z7809 u54 54) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3321⟩,⟨⟨Z1011,Z6886,Z1011,Z1011⟩,⟨Z1770,Z7414,Z1770,Z1770⟩,(R u48 Z2411 48),Z3594⟩⟩,⟨⟨⟨Z190,Z3864,Z190,Z190⟩,⟨(R u96 Z1242 96),Z7015,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z1971 u118 118),Z7591,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u119 (R Z2835 u117 117) 119)⟩,⟨⟨Z391,Z4708,Z391,Z391⟩,⟨(R u32 Z1431 32),Z7136,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2141,Z7741,Z2141,Z2141⟩,(R Z3099 u128 128)⟩,⟨⟨Z764,(R (R Z6813 u54 54) u118 118),Z764,Z764⟩,⟨(R u96 Z1602 96),(R (R Z7347 u11 11) u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2312,(R (R Z7846 u54 54) u118 118),Z2312,Z2312⟩,Z3372⟩,⟨⟨Z1034,(R (R Z6921 u11 11) u75 75),Z1034,Z1034⟩,⟨Z1818,Z7452,Z1818,Z1818⟩,(R u112 Z2477 112),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3706,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1124 85),Z6946,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1853,Z7493,Z1853,Z1853⟩,(R Z2574 u118 118)⟩,⟨⟨Z285,Z4037,Z285,Z285⟩,⟨Z1309,(R (R Z7061 u11 11) u75 75),Z1309,Z1309⟩,⟨(R u119 Z2017 119),(R (R Z7618 u54 54) u118 118),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2942⟩,⟨⟨(R u74 Z504 74),(R (R Z6732 u11 11) u75 75),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u85 Z1497 85),Z7161,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2183,Z7769,Z2183,Z2183⟩,(R Z3155 u117 117)⟩,⟨⟨Z927,Z6848,Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7370 u11 11) u75 75),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2341,Z3493⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3771,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z6982,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1875,Z7531,Z1875,Z1875⟩,(R (R Z2650 u50 50) u51 51)⟩,⟨⟨Z320,Z4317,Z320,Z320⟩,⟨(R u74 Z1349 74),Z7082,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2050 48),Z7702,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2999⟩,⟨⟨Z638,(R (R Z6768 u11 11) u75 75),Z638,Z638⟩,⟨(R u32 Z1522 32),(R (R Z7304 u11 11) u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2238 u75 75),Z7794,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3250⟩,⟨⟨(R Z985 u81 81),Z6867,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1751,(R (R (R (R Z7390 u11 11) u54 54) u75 75) u118 118),Z1751,Z1751⟩,(R u112 Z2385 112),Z3540⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3848,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1212 32),Z7001,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z7560 u54 54) u118 118),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z2679⟩,⟨⟨(R Z350 u69 69),Z4579,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1404,Z7121,Z1404,Z1404⟩,⟨(R (R Z2109 u9 9) u57 57),Z7722,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3051⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z6791,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u96 Z1560 96),(R (R Z7323 u11 11) u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),Z7820,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3326⟩,⟨⟨Z1018,Z6891,Z1018,Z1018⟩,⟨(R (R Z1791 u3 3) u51 51),Z7422,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R u112 Z2431 112),Z3615⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3870,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,Z7020,Z1254,Z1254⟩,⟨(R Z1975 u118 118),Z7596,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z2840⟩,⟨⟨(R Z404 u80 80),Z5409,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u96 Z1445 96),(R (R Z7140 u54 54) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2164,Z7746,Z2164,Z2164⟩,Z3105⟩,⟨⟨(R (R Z773 u75 75) u80 80),Z6830,(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,⟨(R u96 Z1606 96),(R (R Z7352 u11 11) u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2319,Z3395⟩,⟨⟨Z1038,(R (R Z6925 u11 11) u75 75),Z1038,Z1038⟩,⟨Z1822,(R (R Z7456 u54 54) u118 118),Z1822,Z1822⟩,(R u49 Z2500 49),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3724,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1133,Z6951,Z1133,Z1133⟩,⟨Z1858,Z7500,Z1858,Z1858⟩,(R u113 Z2605 113)⟩,⟨⟨Z293,Z4137,Z293,Z293⟩,⟨(R Z1331 u10 10),(R (R Z7066 u11 11) u75 75),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2021,Z7688,Z2021,Z2021⟩,Z2962⟩,⟨⟨(R u74 Z509 74),Z6738,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u85 Z1501 85),(R (R Z7166 u54 54) u118 118),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2203,Z7774,Z2203,Z2203⟩,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨(R Z933 u81 81),Z6853,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7375 u11 11) u75 75),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2345,Z3500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z6986,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1885,Z7537,Z1885,Z1885⟩,Z2666⟩,⟨⟨Z332,Z4361,Z332,Z332⟩,⟨Z1355,Z7094,Z1355,Z1355⟩,⟨(R u112 Z2065 112),Z7706,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z650,(R (R Z6772 u11 11) u75 75),Z650,Z650⟩,⟨(R u32 Z1532 32),(R (R Z7309 u11 11) u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2243 48),(R (R Z7798 u54 54) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u119 Z3254 119)⟩,⟨⟨Z990,Z6872,Z990,Z990⟩,⟨Z1756,(R (R Z7397 u11 11) u75 75),Z1756,Z1756⟩,(R u112 Z2389 112),Z3557⟩⟩,⟨⟨⟨Z175,Z3855,Z175,Z175⟩,⟨(R u32 Z1219 32),Z7006,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1950 u54 54),Z7579,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u119 Z2821 119)⟩,⟨⟨Z357,Z4629,Z357,Z357⟩,⟨(R Z1411 u75 75),Z7126,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2130,Z7731,Z2130,Z2130⟩,Z3080⟩,⟨⟨Z705,Z6796,Z705,Z705⟩,⟨(R u32 Z1575 32),(R (R (R (R Z7327 u11 11) u54 54) u75 75) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),(R (R Z7826 u54 54) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3335⟩,⟨⟨Z1023,Z6895,Z1023,Z1023⟩,⟨Z1800,Z7438,Z1800,Z1800⟩,(R u112 Z2435 112),Z3619⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3880,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1280 u9 9) u57 57),(R (R Z7029 u54 54) u118 118),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z1988,(R (R Z7600 u54 54) u118 118),Z1988,Z1988⟩,(R u119 Z2876 119)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z6717,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1452 96),Z7146,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2168,Z7751,Z2168,Z2168⟩,Z3121⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6834 u54 54) u118 118),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z7356 u11 11) u75 75),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,Z2329,Z3437⟩,⟨⟨(R u85 Z1070 85),(R (R Z6930 u11 11) u75 75),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1834,Z7468,Z1834,Z1834⟩,(R u113 Z2508 113),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3679,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z6936,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1845,Z7477,Z1845,Z1845⟩,(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨⟨Z261,Z3973,Z261,Z261⟩,⟨Z1296,(R (R Z7053 u11 11) u75 75),Z1296,Z1296⟩,⟨(R u119 Z2006 119),(R (R Z7607 u54 54) u118 118),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u74 Z488 74),Z6723,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1466,Z7152,Z1466,Z1466⟩,⟨Z2176,Z7757,Z2176,Z2176⟩,Z3141⟩,⟨⟨(R Z905 u50 50),Z6840,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1649 96),(R (R Z7362 u11 11) u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2334,Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1169 u21 21),Z6960,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1866,(R (R Z7517 u54 54) u118 118),Z1866,Z1866⟩,(R u113 Z2616 113)⟩,⟨⟨Z300,Z4233,Z300,Z300⟩,⟨(R u74 Z1339 74),Z7073,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2032 48),Z7694,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2986⟩,⟨⟨(R u74 Z605 74),(R (R Z6743 u54 54) u118 118),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u85 Z1507 85),(R (R Z7296 u11 11) u75 75),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2223,Z7781,Z2223,Z2223⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z6858 u54 54) u118 118),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1733 u50 50),(R (R Z7381 u11 11) u75 75),(R Z1733 u50 50),(R Z1733 u50 50)⟩,(R u48 Z2351 48),Z3510⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3826,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u119 Z1192 119),Z6992,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1894,Z7545,Z1894,Z1894⟩,Z2672⟩,⟨⟨Z343,Z4492,Z343,Z343⟩,⟨Z1375,Z7100,Z1375,Z1375⟩,⟨(R u112 Z2074 112),Z7712,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3038⟩,⟨⟨(R Z665 u69 69),(R (R Z6778 u11 11) u75 75),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1547 96),(R (R Z7314 u11 11) u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2255 48),Z7805,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3318⟩,⟨⟨Z999,Z6881,Z999,Z999⟩,⟨Z1762,Z7410,Z1762,Z1762⟩,(R u48 Z2407 48),Z3566⟩⟩,⟨⟨⟨Z187,Z3861,Z187,Z187⟩,⟨(R u96 Z1236 96),(R (R Z7011 u54 54) u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1959,Z7586,Z1959,Z1959⟩,(R u119 Z2832 119)⟩,⟨⟨Z383,Z4697,Z383,Z383⟩,⟨(R u32 Z1424 32),(R (R Z7132 u54 54) u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2136,Z7738,Z2136,Z2136⟩,Z3088⟩,⟨⟨Z724,Z6807,Z724,Z724⟩,⟨(R u96 Z1599 96),(R (R Z7344 u11 11) u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2306,(R (R Z7836 u54 54) u118 118),Z2306,Z2306⟩,Z3352⟩,⟨⟨Z1029,(R (R Z6917 u11 11) u75 75),Z1029,Z1029⟩,⟨Z1814,Z7445,Z1814,Z1814⟩,(R u112 Z2472 112),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3701,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1117 u21 21) u54 54),(R (R Z6941 u54 54) u118 118),(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1850,Z7487,Z1850,Z1850⟩,(R u113 Z2556 113)⟩,⟨⟨Z269,Z4011,Z269,Z269⟩,⟨(R Z1305 u81 81),(R (R Z7058 u11 11) u75 75),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2014,(R (R Z7613 u54 54) u118 118),Z2014,Z2014⟩,(R u113 Z2936 113)⟩,⟨⟨(R u74 Z498 74),Z6728,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1485,Z7157,Z1485,Z1485⟩,⟨(R u74 Z2180 74),(R (R Z7762 u54 54) u118 118),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3150⟩,⟨⟨Z920,Z6845,Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7367 u11 11) u75 75),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2338,Z3488⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3765,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1174 u21 21) u55 55),Z6965,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z1870,(R (R Z7526 u54 54) u118 118),Z1870,Z1870⟩,Z2646⟩,⟨⟨Z310,Z4296,Z310,Z310⟩,⟨(R u74 Z1343 74),Z7079,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2044 48),Z7698,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2996⟩,⟨⟨(R (R Z616 u75 75) u80 80),(R (R Z6764 u11 11) u75 75),(R (R Z616 u75 75) u80 80),(R (R Z616 u75 75) u80 80)⟩,⟨(R u85 Z1512 85),(R (R Z7300 u11 11) u75 75),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2232,(R (R Z7788 u54 54) u118 118),Z2232,Z2232⟩,(R (R Z3235 u55 55) u64 64)⟩,⟨⟨Z969,Z6863,Z969,Z969⟩,⟨(R Z1737 u50 50),(R (R Z7386 u11 11) u75 75),(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R u112 Z2376 112),Z3536⟩⟩,⟨⟨⟨Z161,Z3832,Z161,Z161⟩,⟨(R u32 Z1206 32),(R (R Z6996 u54 54) u118 118),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1919 u69 69),Z7551,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2676⟩,⟨⟨(R Z347 u69 69),Z4569,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1395,Z7118,Z1395,Z1395⟩,⟨(R Z2105 u9 9),Z7717,(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z3048⟩,⟨⟨(R Z670 u69 69),Z6787,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1557 96),(R (R Z7319 u11 11) u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2273 112),(R (R Z7810 u54 54) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3322⟩,⟨⟨Z1012,Z6887,Z1012,Z1012⟩,⟨(R Z1787 u3 3),Z7415,(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u112 Z2428 112),Z3596⟩⟩,⟨⟨⟨Z191,Z3866,Z191,Z191⟩,⟨(R u96 Z1244 96),Z7016,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1972,(R (R Z7592 u54 54) u118 118),Z1972,Z1972⟩,(R u119 (R Z2836 u117 117) 119)⟩,⟨⟨Z392,Z4711,Z392,Z392⟩,⟨(R u32 Z1432 32),Z7137,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2142,Z7742,Z2142,Z2142⟩,(R Z3101 u128 128)⟩,⟨⟨Z765,Z6815,Z765,Z765⟩,⟨(R u96 Z1603 96),(R (R (R (R Z7348 u11 11) u54 54) u75 75) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2313,(R (R Z7847 u54 54) u118 118),Z2313,Z2313⟩,Z3375⟩,⟨⟨Z1035,(R (R Z6922 u11 11) u75 75),Z1035,Z1035⟩,⟨Z1819,Z7453,Z1819,Z1819⟩,(R u112 Z2478 112),Z3647⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3708,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u85 Z1126 85),Z6948,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1854,Z7494,Z1854,Z1854⟩,(R u119 (R u113 Z2602 113) 119)⟩,⟨⟨Z287,Z4039,Z287,Z287⟩,⟨Z1312,(R (R Z7062 u11 11) u75 75),Z1312,Z1312⟩,⟨Z2018,(R (R Z7624 u54 54) u118 118),Z2018,Z2018⟩,Z2946⟩,⟨⟨(R u74 Z506 74),Z6733,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1498,Z7162,Z1498,Z1498⟩,⟨Z2189,Z7770,Z2189,Z2189⟩,(R Z3156 u117 117)⟩,⟨⟨(R Z930 u81 81),Z6849,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7371 u11 11) u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2342,Z3495⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3773,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u119 Z1181 119),Z6983,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1879,Z7532,Z1879,Z1879⟩,(R (R Z2651 u50 50) u51 51)⟩,⟨⟨(R Z323 u3 3),Z4349,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u74 Z1350 74),Z7085,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2058 112),Z7703,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3006⟩,⟨⟨(R Z643 u9 9),(R (R Z6769 u11 11) u75 75),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1523 32),(R (R Z7305 u11 11) u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2239 u75 75),Z7795,(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u119 Z3251 119)⟩,⟨⟨(R Z986 u81 81),Z6868,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1752,(R (R (R (R Z7391 u11 11) u54 54) u75 75) u118 118),Z1752,Z1752⟩,(R u112 Z2386 112),Z3542⟩⟩,⟨⟨⟨Z172,Z3849,Z172,Z172⟩,⟨(R u32 Z1215 32),Z7002,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1924,Z7564,Z1924,Z1924⟩,Z2680⟩,⟨⟨(R Z352 u69 69),Z4601,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1407 u75 75),Z7122,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2110,(R (R Z7724 u54 54) u118 118),Z2110,Z2110⟩,Z3052⟩,⟨⟨(R u74 Z702 74),Z6792,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1561 96),(R (R Z7324 u11 11) u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2280 112),Z7821,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3327⟩,⟨⟨Z1019,Z6892,Z1019,Z1019⟩,⟨Z1796,Z7434,Z1796,Z1796⟩,(R u112 Z2432 112),Z3616⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3875,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1255,(R (R Z7022 u54 54) u118 118),Z1255,Z1255⟩,⟨(R Z1976 u118 118),Z7597,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R (R Z2864 u54 54) u55 55) u64 64)⟩,⟨⟨(R Z405 u80 80),Z6713,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u96 Z1446 96),Z7143,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2165,Z7747,Z2165,Z2165⟩,Z3108⟩,⟨⟨(R Z774 u80 80),Z6831,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u96 Z1607 96),(R (R Z7353 u11 11) u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2326,Z3397⟩,⟨⟨Z1039,(R (R Z6926 u11 11) u75 75),Z1039,Z1039⟩,⟨Z1824,Z7458,Z1824,Z1824⟩,(R u49 Z2501 49),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1138,Z6952,Z1138,Z1138⟩,⟨Z1859,Z7512,Z1859,Z1859⟩,(R u119 (R u113 Z2612 113) 119)⟩,⟨⟨(R Z294 u69 69),Z4169,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1335,(R (R Z7067 u11 11) u75 75),Z1335,Z1335⟩,⟨(R u119 Z2022 119),Z7689,(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z2965⟩,⟨⟨(R u74 Z510 74),Z6739,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u85 Z1503 85),Z7170,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R Z2212 u11 11),Z7775,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R (R Z3184 u54 54) u64 64)⟩,⟨⟨(R Z934 u81 81),Z6854,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1712,(R (R Z7376 u11 11) u75 75),Z1712,Z1712⟩,Z2346,Z3501⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1188 85),(R (R Z6987 u54 54) u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1887,Z7539,Z1887,Z1887⟩,Z2667⟩,⟨⟨Z333,Z4401,Z333,Z333⟩,⟨Z1360,Z7096,Z1360,Z1360⟩,⟨(R u112 Z2067 112),(R (R Z7707 u54 54) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z651,(R (R Z6773 u11 11) u75 75),Z651,Z651⟩,⟨(R u32 Z1533 32),(R (R Z7310 u11 11) u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2247 48),Z7800,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u119 Z3255 119)⟩,⟨⟨Z992,Z6873,Z992,Z992⟩,⟨Z1757,Z7398,Z1757,Z1757⟩,(R u112 Z2390 112),Z3559⟩⟩,⟨⟨⟨Z176,Z3856,Z176,Z176⟩,⟨(R u32 Z1221 32),Z7007,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1951,Z7580,Z1951,Z1951⟩,(R u119 Z2822 119)⟩,⟨⟨(R Z377 u16 16),Z4632,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1412 u75 75),Z7128,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2131,Z7732,Z2131,Z2131⟩,Z3081⟩,⟨⟨Z706,Z6797,Z706,Z706⟩,⟨(R u32 Z1576 32),(R (R Z7329 u11 11) u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2287 112),Z7830,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3337⟩,⟨⟨Z1024,(R (R Z6896 u54 54) u118 118),Z1024,Z1024⟩,⟨Z1808,(R (R Z7439 u54 54) u118 118),Z1808,Z1808⟩,(R u112 Z2436 112),Z3620⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3881,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1281,(R (R Z7030 u54 54) u118 118),Z1281,Z1281⟩,⟨Z1990,Z7602,Z1990,Z1990⟩,(R (R Z2892 u118 118) u128 128)⟩,⟨⟨(R u65 Z449 65),Z6718,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1456 96),(R (R Z7147 u54 54) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2169 74),Z7752,(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R Z3130 u57 57)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6836,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1643 96),(R (R (R (R Z7357 u11 11) u54 54) u75 75) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2330,Z3445⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z6931 u11 11) u75 75),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1837,(R (R Z7469 u54 54) u118 118),Z1837,Z1837⟩,(R u113 Z2509 113),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3686,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1095,Z6937,Z1095,Z1095⟩,⟨Z1846,Z7478,Z1846,Z1846⟩,(R u113 Z2550 113)⟩,⟨⟨Z262,Z3985,Z262,Z262⟩,⟨(R Z1301 u81 81),(R (R Z7054 u11 11) u75 75),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2007,Z7610,Z2007,Z2007⟩,(R u113 Z2930 113)⟩,⟨⟨(R u74 Z489 74),Z6724,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1472,(R (R Z7153 u54 54) u118 118),Z1472,Z1472⟩,⟨(R u74 Z2177 74),Z7758,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3143⟩,⟨⟨(R Z906 u50 50),Z6841,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1652 96),(R (R Z7363 u11 11) u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2335,Z3463⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3762,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1170 u21 21) u55 55),Z6961,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1867,Z7522,Z1867,Z1867⟩,(R u113 Z2617 113)⟩,⟨⟨Z304,Z4236,Z304,Z304⟩,⟨Z1340,Z7075,Z1340,Z1340⟩,⟨(R u48 Z2035 48),Z7695,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2993⟩,⟨⟨(R u74 Z606 74),Z6745,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u85 Z1509 85),(R (R Z7297 u11 11) u75 75),(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2226,(R (R Z7782 u54 54) u118 118),Z2226,Z2226⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z6860,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1734,(R (R Z7382 u11 11) u75 75),Z1734,Z1734⟩,(R u48 Z2359 48),Z3514⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨(R u119 Z1193 119),Z6993,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1896,Z7546,Z1896,Z1896⟩,Z2673⟩,⟨⟨Z344,Z4493,Z344,Z344⟩,⟨(R Z1381 u11 11),(R (R Z7102 u54 54) u118 118),(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u112 Z2076 112),(R (R Z7713 u54 54) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3044⟩,⟨⟨(R Z666 u69 69),Z6782,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1548 96),(R (R (R (R Z7315 u11 11) u54 54) u75 75) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2259 48),Z7806,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3319⟩,⟨⟨Z1005,Z6883,Z1005,Z1005⟩,⟨Z1763,Z7412,Z1763,Z1763⟩,(R u48 Z2408 48),Z3575⟩⟩,⟨⟨⟨Z188,Z3862,Z188,Z188⟩,⟨(R u96 Z1238 96),Z7013,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1963,Z7588,Z1963,Z1963⟩,(R u119 Z2833 119)⟩,⟨⟨Z385,Z4701,Z385,Z385⟩,⟨(R u32 Z1425 32),Z7134,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2138,Z7739,Z2138,Z2138⟩,Z3092⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z6808,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨(R u96 Z1600 96),(R (R Z7345 u11 11) u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2308,Z7840,Z2308,Z2308⟩,Z3357⟩,⟨⟨Z1030,(R (R Z6918 u11 11) u75 75),Z1030,Z1030⟩,⟨Z1815,Z7446,Z1815,Z1815⟩,(R u112 Z2473 112),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1119 u21 21) u54 54),Z6943,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1851,Z7491,Z1851,Z1851⟩,(R u113 Z2557 113)⟩,⟨⟨Z270,Z4029,Z270,Z270⟩,⟨(R Z1306 u81 81),(R (R Z7059 u11 11) u75 75),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u119 Z2015 119),Z7615,(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u74 Z501 74),Z6729,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1487 u21 21),(R (R Z7158 u54 54) u118 118),(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u74 Z2181 74),Z7766,(R u74 Z2181 74),(R u74 Z2181 74)⟩,(R Z3152 u117 117)⟩,⟨⟨Z921,Z6846,Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7368 u11 11) u75 75),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2339,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1175 85),(R (R Z6966 u54 54) u118 118),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1871,Z7529,Z1871,Z1871⟩,Z2647⟩,⟨⟨Z315,Z4299,Z315,Z315⟩,⟨(R u74 Z1347 74),Z7080,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2047 48),Z7699,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2997⟩,⟨⟨Z618,(R (R Z6765 u11 11) u75 75),Z618,Z618⟩,⟨Z1515,(R (R Z7301 u11 11) u75 75),Z1515,Z1515⟩,⟨Z2236,(R (R Z7789 u54 54) u118 118),Z2236,Z2236⟩,(R (R Z3236 u55 55) u64 64)⟩,⟨⟨(R Z983 u81 81),(R (R Z6864 u54 54) u118 118),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1749,(R (R Z7387 u11 11) u75 75),Z1749,Z1749⟩,(R u112 Z2377 112),Z3538⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3842,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u32 Z1209 32),Z6999,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z7552 u54 54) u118 118),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2677⟩,⟨⟨(R Z348 u69 69),Z4575,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1397,Z7119,Z1397,Z1397⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7718 u54 54) u118 118),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3049⟩,⟨⟨Z671,(R (R Z6788 u54 54) u118 118),Z671,Z671⟩,⟨(R u96 Z1558 96),(R (R Z7321 u11 11) u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2274 112),Z7815,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3323⟩,⟨⟨Z1016,Z6888,Z1016,Z1016⟩,⟨(R (R Z1788 u3 3) u51 51),Z7416,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R u112 Z2429 112),Z3613⟩⟩,⟨⟨⟨Z192,Z3868,Z192,Z192⟩,⟨(R u96 Z1245 96),(R (R Z7017 u54 54) u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z1973 u118 118),Z7594,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u119 (R Z2837 u117 117) 119)⟩,⟨⟨(R Z400 u80 80),Z4770,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1440 96),Z7138,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2144,(R (R Z7743 u54 54) u118 118),Z2144,Z2144⟩,(R Z3103 u128 128)⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z6816,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,⟨(R u96 Z1604 96),(R (R Z7350 u11 11) u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2314,(R (R Z7848 u54 54) u118 118),Z2314,Z2314⟩,Z3384⟩,⟨⟨Z1036,(R (R Z6923 u11 11) u75 75),Z1036,Z1036⟩,⟨Z1820,Z7454,Z1820,Z1820⟩,(R u112 Z2481 112),Z3649⟩⟩⟩,⟨⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨(R u85 Z1127 85),Z6949,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1856,(R (R Z7496 u54 54) u118 118),Z1856,Z1856⟩,(R u113 Z2603 113)⟩,⟨⟨Z288,Z4041,Z288,Z288⟩,⟨Z1316,(R (R (R (R Z7063 u11 11) u54 54) u75 75) u118 118),Z1316,Z1316⟩,⟨(R u119 Z2019 119),(R (R Z7625 u54 54) u118 118),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2958⟩,⟨⟨(R u74 Z507 74),Z6734,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1499,(R (R Z7164 u54 54) u118 118),Z1499,Z1499⟩,⟨Z2191,(R (R Z7771 u54 54) u118 118),Z2191,Z2191⟩,(R Z3157 u117 117)⟩,⟨⟨(R Z931 u81 81),Z6850,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z7372 u11 11) u54 54) u75 75) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2343,Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1185 85),Z6984,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1880,Z7533,Z1880,Z1880⟩,(R (R Z2652 u50 50) u51 51)⟩,⟨⟨(R Z326 u3 3),Z4352,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u74 Z1352 74),Z7088,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2061 112),Z7704,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3009⟩,⟨⟨(R Z644 u9 9),(R (R Z6770 u11 11) u75 75),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1530 32),(R (R Z7306 u11 11) u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2240 u75 75),Z7796,(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u119 Z3252 119)⟩,⟨⟨(R Z988 u81 81),(R (R Z6869 u54 54) u118 118),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1754,(R (R Z7395 u11 11) u75 75),Z1754,Z1754⟩,(R u112 Z2387 112),Z3553⟩⟩,⟨⟨⟨Z173,Z3852,Z173,Z173⟩,⟨(R u32 Z1216 32),Z7003,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1931,Z7566,Z1931,Z1931⟩,(R u49 Z2698 49)⟩,⟨⟨Z354,Z4609,Z354,Z354⟩,⟨(R Z1409 u75 75),(R (R Z7123 u54 54) u118 118),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2113,(R (R Z7725 u54 54) u118 118),Z2113,Z2113⟩,Z3054⟩,⟨⟨(R u74 Z703 74),Z6793,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1573 32),(R (R Z7325 u11 11) u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2281 112),(R (R Z7824 u54 54) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3328⟩,⟨⟨Z1021,Z6893,Z1021,Z1021⟩,⟨Z1798,Z7435,Z1798,Z1798⟩,(R u112 Z2433 112),Z3617⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3878,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1278 u9 9) u57 57),Z7025,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z1977,Z7598,Z1977,Z1977⟩,(R u119 Z2872 119)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z6715 u11 11) u75 75),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u96 Z1450 96),Z7144,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2166 74),Z7748,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3109⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z6832,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,⟨(R u96 Z1608 96),(R (R Z7354 u11 11) u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2327,Z3433⟩,⟨⟨Z1040,(R (R (R (R Z6927 u11 11) u54 54) u75 75) u118 118),Z1040,Z1040⟩,⟨Z1826,Z7459,Z1826,Z1826⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1147 u118 118),Z6953,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1860,Z7513,Z1860,Z1860⟩,(R u119 (R u113 Z2613 113) 119)⟩,⟨⟨(R Z295 u69 69),Z4177,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u74 Z1336 74),Z7068,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u119 Z2023 119),Z7690,(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨(R u74 Z511 74),Z6740,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1504,Z7171,Z1504,Z1504⟩,⟨(R Z2214 u11 11),(R (R Z7777 u54 54) u118 118),(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3190⟩,⟨⟨Z936,Z6855,Z936,Z936⟩,⟨Z1723,(R (R Z7377 u11 11) u75 75),Z1723,Z1723⟩,Z2347,Z3503⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z6989,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1891,Z7540,Z1891,Z1891⟩,Z2668⟩,⟨⟨Z334,Z4404,Z334,Z334⟩,⟨Z1362,Z7097,Z1362,Z1362⟩,⟨(R u112 Z2070 112),Z7709,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z654,(R (R (R (R Z6774 u11 11) u54 54) u75 75) u118 118),Z654,Z654⟩,⟨(R u32 Z1534 32),(R (R Z7311 u11 11) u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2248 48),Z7801,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3256⟩,⟨⟨Z993,(R (R Z6875 u54 54) u118 118),Z993,Z993⟩,⟨Z1759,Z7402,Z1759,Z1759⟩,Z2401,Z3560⟩⟩,⟨⟨⟨Z180,Z3857,Z180,Z180⟩,⟨(R u96 Z1229 96),Z7008,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1954,Z7581,Z1954,Z1954⟩,(R u119 Z2823 119)⟩,⟨⟨(R Z378 u16 16),Z4673,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1413,Z7129,Z1413,Z1413⟩,⟨Z2133,Z7733,Z2133,Z2133⟩,Z3082⟩,⟨⟨(R u74 Z714 74),Z6798,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1577 32),(R (R Z7330 u11 11) u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2292,Z7831,Z2292,Z2292⟩,Z3339⟩,⟨⟨Z1025,Z6898,Z1025,Z1025⟩,⟨Z1809,Z7441,Z1809,Z1809⟩,(R u112 Z2437 112),Z3632⟩⟩,⟨⟨⟨Z247,Z3884,Z247,Z247⟩,⟨Z1287,Z7034,Z1287,Z1287⟩,⟨Z1995,Z7603,Z1995,Z1995⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z450 65),Z6720,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1457 96),Z7149,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2170,Z7753,Z2170,Z2170⟩,(R Z3131 u57 57)⟩,⟨⟨Z883,Z6837,Z883,Z883⟩,⟨(R u96 Z1644 96),(R (R Z7359 u11 11) u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2331,Z3446⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z6932,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1840,Z7471,Z1840,Z1840⟩,(R u113 Z2512 113),Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36501 ok36501)
