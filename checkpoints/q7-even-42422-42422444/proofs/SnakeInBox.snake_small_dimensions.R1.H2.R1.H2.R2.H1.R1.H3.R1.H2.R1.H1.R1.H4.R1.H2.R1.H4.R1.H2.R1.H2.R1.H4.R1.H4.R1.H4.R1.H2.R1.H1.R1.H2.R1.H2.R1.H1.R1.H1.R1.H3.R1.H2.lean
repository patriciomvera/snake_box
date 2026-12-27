import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s13042 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 13893197967) (lf 3490079) (lf 78066667864072)) (node (lf 32437673631771) (lf 50033349713947) (lf 5829873768000938803216) (lf 135247849619476)) (node (lf 168229171789875) (lf 1941739) (lf 6862972508620426952734) (lf 16778215528)) (node (lf 8523341883) (lf 68727731871803) (lf 1117024657439916144) (lf 8523341883))) (node (node (lf 1812062219) (lf 185823505596499) (lf 3178821) (lf 14093533192)) (node (lf 33537051025421) (lf 8389369933) (lf 819738703521300504) (lf 91266444738586)) (node (lf 65424633159703) (lf 1135039063399416012) (lf 8043681222930297585694) (lf 65424633159703)) (node (lf 1564861) (lf 9445872513899808129212) (lf 10805690382) (lf 1564861))) (node (node (lf 44533509398537) (lf 134154915848402) (lf 3318163) (lf 675618013994729486)) (node (lf 270367) (lf 778321) (lf 8043537106642709839900) (lf 801731997700866086)) (node (lf 8120639513) (lf 16443662515) (lf 819754096684089396) (lf 8120639513)) (node (lf 5839069255) (lf 3260675) (lf 108862456250394) (lf 5839069255))) (node (node (lf 30238650327047) (lf 5973401685) (lf 3506553) (lf 9224281842053018107918)) (node (lf 12416524455) (lf 1777825) (lf 8855274910680699322396) (lf 111063962566726)) (node (lf 1126004373065261234) (lf 2023543) (lf 8043744288718243676218) (lf 1126004373065261234)) (node (lf 119860593524939) (lf 3178773) (lf 17248911468) (lf 119860593524939)))) (node (node (node (lf 1543626759) (lf 5436465169) (lf 3309875) (lf 1744994312)) (node (lf 50031738724379) (lf 9224371956933029675210) (lf 6862900443329807499280) (lf 747680008495218710)) (node (lf 133053122248883) (lf 1925323) (lf 6863008537417445982238) (lf 137455329034356)) (node (lf 8523341871) (lf 1135045110511911098) (lf 17247076360) (lf 8523341871))) (node (node (lf 42333143965709) (lf 133055538430163) (lf 3162443) (lf 9529573388)) (node (lf 120958896832669) (lf 14832853197) (lf 1080947481909264408) (lf 15838576666)) (node (lf 105015642841255) (lf 16108044494) (lf 8855419026968287068190) (lf 105015642841255)) (node (lf 2105533) (lf 14093889002893577273406) (lf 1098966829294845966) (lf 2105533))) (node (node (lf 114361021759633) (lf 47834326425623) (lf 3473761) (lf 747675608032788494)) (node (lf 1319071) (lf 1056849) (lf 6862972507520915324956) (lf 9076707902657212792870)) (node (lf 16711622839) (lf 16846315699) (lf 8043618185729653817398) (lf 16711622839)) (node (lf 14362935495) (lf 3416479) (lf 135250735710234) (lf 14362935495))) (node (node (lf 10256777044238889312262) (lf 5973286937) (lf 3375485) (lf 9076861011850404134926)) (node (lf 11879702695) (lf 1990891) (lf 8043699236229295472668) (lf 134153707094086)) (node (lf 4094124085) (lf 135805995245751) (lf 981886981804605498) (lf 4094124085)) (node (lf 1679437) (lf 3293463) (lf 16778535034) (lf 1679437)))) (node (node (node (lf 13745036271623) (lf 14027448521) (lf 3350935) (lf 1107967979624251400)) (node (lf 50031738707979) (lf 1126020867820241098) (lf 918813497277120528) (lf 10067181590)) (node (lf 64324987412501) (lf 68727060930605) (lf 7600896314765679738910) (lf 64324987412501)) (node (lf 12819226783) (lf 114852675792889672658419772) (lf 88520215609356) (lf 12819226783))) (node (node (lf 43432789811215) (lf 46734814781461) (lf 3195219) (lf 13556596748)) (node (lf 52228882915351) (lf 6376087583) (lf 7526983236581629083676) (lf 108862791794726)) (node (lf 135802505322663) (lf 13577380161132188794928) (lf 1080950780444147742) (lf 135802505322663)) (node (lf 2105521) (lf 1056893) (lf 97867339808788) (lf 2105521))) (node (node (lf 46732801187861) (lf 135804116164807) (lf 3285391) (lf 111060204470286)) (node (lf 12148121769) (lf 1827025) (lf 8043591149838238384156) (lf 11946229810)) (node (lf 16711622825) (lf 68727597867061) (lf 1080963974583681078) (lf 16711622825)) (node (lf 40136939708425) (lf 3547567) (lf 11946696754) (lf 40136939708425))) (node (node (lf 963870386419859607) (lf 16711885015) (lf 3506557) (lf 135247849275412)) (node (lf 3288702993) (lf 860199) (lf 8855419025868775440412) (lf 13556842570)) (node (lf 4094074909) (lf 113643749955257345633878072) (lf 1080976069211586636) (lf 4094074909)) (node (lf 59928551661581) (lf 3490073) (lf 945864784204152902) (lf 59928551661581)))) (node (node (node (lf 9740205152083657170950) (lf 16174948553) (lf 3473729) (lf 91266444738568)) (node (lf 10404369013426501148682) (lf 8389369947) (lf 8043483061248158040088) (lf 1062931982680129558)) (node (lf 1098981675520925874) (lf 139104396091597) (lf 8855274911780210950174) (lf 1098981675520925874)) (node (lf 466993) (lf 139105067245805) (lf 1318924) (lf 466993))) (node (node (lf 113261375897743) (lf 102762974726248130400518164) (lf 3342675) (lf 78067070566414)) (node (lf 86441664369572614550765582) (lf 14967070927) (lf 9150296715071022415900) (lf 129753513033766)) (node (lf 9076653869361651925142) (lf 1153054011597390000) (lf 8043618180232095678508) (lf 9076653869361651925142)) (node (lf 178125984563269) (lf 2105593) (lf 135250735710228) (lf 178125984563269))) (node (node (lf 30238650343447) (lf 135804116066455) (lf 3252619) (lf 134149948997646)) (node (lf 12215189671) (lf 1810641) (lf 7379535384781250838556) (lf 14093533252)) (node (lf 138001394393267) (lf 139104664330421) (lf 8043699252721969889338) (lf 138001394393267)) (node (lf 1486230763086635018) (lf 3440913) (lf 17248632906) (lf 1486230763086635018))) (node (node (lf 84628054252200188107194376) (lf 14564270233) (lf 3408255) (lf 13556596756)) (node (lf 11879653521) (lf 8121098345) (lf 1080949680932519964) (lf 135254024044626)) (node (lf 8389107741) (lf 1153058410180837560) (lf 1080981566769725526) (lf 8389107741)) (node (lf 1695823) (lf 3326235) (lf 115459526295634) (lf 1695823))))) (node (node (node (node (lf 1006706695) (lf 14966972615) (lf 3457327) (lf 9529573384)) (node (lf 50029859676187) (lf 67626072694811) (lf 6862891436130552741904) (lf 1108015258624950292)) (node (lf 168229171806259) (lf 16846266603) (lf 6862999530218191224862) (lf 135255768875116)) (node (lf 4228309023) (lf 69827243499579) (lf 1135039055949430896) (lf 4228309023))) (node (node (lf 5033287691) (lf 120410953392339) (lf 3227973) (lf 851976)) (node (lf 51129237069837) (lf 6241755165) (lf 7822257240352062128152) (lf 557082)) (node (lf 93694038668630720082395158) (lf 1135039063399415980) (lf 8043699237328807100446) (lf 93694038668630720082395158)) (node (lf 1564833) (lf 9445872510601273245884) (lf 891801246435426318) (lf 1564833))) (node (node (lf 82209907429036952849072140) (lf 134155184283858) (lf 3375457) (lf 9076473702282449567758)) (node (lf 270365) (lf 761945) (lf 6862963500321660567580) (lf 801732000116785190)) (node (lf 12416639157) (lf 16846348531) (lf 7822257255745224917044) (lf 12416639157)) (node (lf 4899528711) (lf 3293443) (lf 115459526115354) (lf 4899528711))) (node (node (lf 47830836371463) (lf 5973401625) (lf 3539321) (lf 9002956941965119864846)) (node (lf 101166882300070) (lf 2105553) (lf 9150422815860589019164) (lf 115462009143366)) (node (lf 137451705696443) (lf 8523817079) (lf 8855419042361449857082) (lf 137451705696443)) (node (lf 128656686547147) (lf 3326229) (lf 17248977012) (lf 128656686547147)))) (node (node (node (lf 2617368583) (lf 5436448785) (lf 3326259) (lf 163848)) (node (lf 32437673615371) (lf 999920078253867210) (lf 8043492064049366286352) (lf 108861718052886)) (node (lf 133053390684339) (lf 16846250187) (lf 8043600158137004769310) (lf 137455463252086)) (node (lf 8523341855) (lf 9298289549712696230074) (lf 10804740104) (lf 8523341855))) (node (node (lf 42334217707533) (lf 133055538446547) (lf 3244363) (lf 213004)) (node (lf 120958896832669) (lf 16980353243) (lf 6346391615862070296604) (lf 129749620686874)) (node (lf 100617327796375) (lf 16108044462) (lf 9150566932148176764958) (lf 100617327796375)) (node (lf 1515681) (lf 14093889002893308837950) (lf 17247191060) (lf 1515681))) (node (node (lf 29139004497941) (lf 65426781003799) (lf 3490145) (lf 747675610448707598)) (node (lf 1319069) (lf 106390194915959185433296928) (lf 8043564128240474112028) (lf 1125991174495862822)) (node (lf 12416622761) (lf 16309182643) (lf 900819989488533558) (lf 12416622761)) (node (lf 14362984647) (lf 3449251) (lf 141304022384666) (lf 14362984647))) (node (node (lf 10256777044239291965446) (lf 8120901657) (lf 3391869) (lf 4563615764)) (node (lf 105015105872015) (lf 1982698) (lf 918820094346887196) (lf 135253218738246)) (node (lf 4094124077) (lf 136356019716310) (lf 1080966173606936634) (lf 4094124077)) (node (lf 59928551710789) (lf 3375385) (lf 17249026170) (lf 59928551710789)))) (node (node (node (lf 22541666230281) (lf 16174948559) (lf 3375425) (lf 4563615752)) (node (lf 10404224882845128286218) (lf 1126021967331868874) (lf 1080943083862753296) (lf 137449020801046)) (node (lf 93091568025198314593337364) (lf 132507057873101) (lf 7822257243650597011486) (lf 93091568025198314593337364)) (node (lf 516153) (lf 114852675792889672658288700) (lf 10804690956) (lf 516153))) (node (node (lf 113811198828687) (lf 64327135158293) (lf 3227987) (lf 14093533196)) (node (lf 34636696870927) (lf 8523604055) (lf 7822131141761518780444) (lf 111061815083046)) (node (lf 135801968320663) (lf 13577380161131920359472) (lf 819747499614322728) (lf 135801968320663)) (node (lf 2105505) (lf 1056889) (lf 108862456250388) (lf 2105505))) (node (node (lf 1243039680132481045) (lf 118211661586583) (lf 3457393) (lf 115458251046926)) (node (lf 1368103) (lf 2105567) (lf 6863008536317934354460) (lf 129754318340146)) (node (lf 1531963) (lf 139104933028053) (lf 1116992771602710582) (lf 1531963)) (node (lf 57729259970569) (lf 3326217) (lf 1318980) (lf 57729259970569))) (node (node (lf 13745439023113) (lf 14564368585) (lf 3539325) (lf 137447140966420)) (node (lf 3288670225) (lf 974919) (lf 9150566931048665137180) (lf 135253487173706)) (node (lf 8389107765) (lf 136905775554777) (lf 1135019264740130892) (lf 8389107765)) (node (lf 1062970472298815690) (lf 3522841) (lf 108862456528966) (lf 1062970472298815690)))) (node (node (node (lf 1006739467) (lf 1728595) (lf 3506497) (lf 1107976775717404680)) (node (lf 15944730714125) (lf 6241869853) (lf 6862900447727854010392) (lf 1107967979624923158)) (node (lf 1499191) (lf 139104396091565) (lf 9150422816960100646942) (lf 1499191)) (node (lf 1056825) (lf 139105067180221) (lf 10805379084) (lf 1056825))) (node (node (lf 26939175854089) (lf 134704738771155) (lf 3391829) (lf 9529622542)) (node (lf 999903581619609750) (lf 14966972575) (lf 9297870667660967264284) (lf 134151559610406)) (node (lf 3825655833) (lf 16577896691) (lf 918828890439909420) (lf 3825655833)) (node (lf 178126521434181) (lf 2105585) (lf 137449758998548) (lf 178126521434181))) (node (node (lf 47830836387863) (lf 9076798002144061571270) (lf 3408249) (lf 135249460641806)) (node (lf 12215238823) (lf 2105565) (lf 7527109337371195686940) (lf 852036)) (node (lf 138001528610995) (lf 1135043461982863540) (lf 9298077849736501100602) (lf 138001528610995)) (node (lf 1486237360156401674) (lf 3457297) (lf 17248698450) (lf 1486237360156401674))) (node (node (lf 972878685320454294) (lf 1794139) (lf 3473791) (lf 14093533204)) (node (lf 16174686377) (lf 8121032745) (lf 8043537107742221467678) (lf 15838576744)) (node (lf 12685107381) (lf 2056315) (lf 9298239996915272777818) (lf 12685107381)) (node (lf 14027448519) (lf 3391773) (lf 1108000967859552338) (lf 14027448519))))) (node (node (node (node (lf 1543577607) (lf 122609439662223) (lf 3227955) (lf 78069889089544)) (node (lf 32437539397643) (lf 67626072629275) (lf 7822122127965194256400) (lf 91269531746326)) (node (lf 102816619602099) (lf 15906726091) (lf 7822230222052832739358) (lf 137454792163436)) (node (lf 8523341879) (lf 1135045111048913114) (lf 10805583884) (lf 8523341879))) (node (node (lf 5033385995) (lf 1089990970954121427) (lf 3260741) (lf 16509747208)) (node (lf 85837127663781805736280084) (lf 8389369885) (lf 8043618169236979400728) (lf 13288128538)) (node (lf 101717107957927) (lf 16174932143) (lf 8043735266125826129950) (lf 101717107957927)) (node (lf 2105535) (lf 14093889002893577470014) (lf 945844441963970574) (lf 2105535))) (node (node (lf 82209907429036952849072136) (lf 134155184308437) (lf 3408225) (lf 9529671694)) (node (lf 270361) (lf 761937) (lf 8043555121041219354652) (lf 9076599816266155704358)) (node (lf 12416639145) (lf 16577880275) (lf 8043618184630142189620) (lf 12416639145)) (node (lf 5839052807) (lf 3318163) (lf 141301337702426) (lf 5839052807))) (node (node (lf 47832447049751) (lf 8120901717) (lf 3187075) (lf 1062927584633618446)) (node (lf 129754989985965) (lf 1712289) (lf 9297996768450533867548) (lf 13288407110)) (node (lf 137451571470514) (lf 136905775538359) (lf 9150566947541339553850) (lf 137451571470514)) (node (lf 128657491853515) (lf 3211543) (lf 16510099574) (lf 128657491853515)))) (node (node (node (lf 2617434119) (lf 5436416017) (lf 3391797) (lf 10066509832)) (node (lf 50029859659787) (lf 1126021967399051474) (lf 819734305474789392) (lf 111060741341206)) (node (lf 133053390700723) (lf 1941613) (lf 7379535385880762466334) (lf 137447141605444)) (node (lf 12819325111) (lf 1130536563082215610) (lf 1318920) (lf 12819325111))) (node (node (lf 17043571204103) (lf 1744981) (lf 3342667) (lf 11140382732)) (node (lf 17044242358287) (lf 16980353237) (lf 6641539521041959993372) (lf 135247849914394)) (node (lf 135801968418983) (lf 16107815086) (lf 9298140884738121613342) (lf 135801968418983)) (node (lf 2105529) (lf 2105473) (lf 1318932) (lf 2105529))) (node (node (lf 46731190542357) (lf 135804250415315) (lf 3514795) (lf 9076545759876487626766)) (node (lf 1319065) (lf 1827037) (lf 6862999529118679597084) (lf 11945934898)) (node (lf 16711622837) (lf 2007157) (lf 918834387998048310) (lf 16711622837)) (node (lf 1646665) (lf 3482023) (lf 11141390374) (lf 1646665))) (node (node (lf 100066162573463) (lf 14564384981) (lf 3416479) (lf 6979534868)) (node (lf 11745419407) (lf 974953) (lf 8043708243428550230044) (lf 137452242026566)) (node (lf 4094124061) (lf 135805928128694) (lf 1080973870188331080) (lf 4094124061)) (node (lf 42336231399437) (lf 3408153) (lf 134151224066116) (lf 42336231399437)))) (node (node (node (lf 40133852274697) (lf 14027432137) (lf 3408193) (lf 111055640674312)) (node (lf 10404368998033204142090) (lf 6241869909) (lf 5829873772398985314328) (lf 82470351962134)) (node (lf 12685058227) (lf 132507057873069) (lf 7896044219945569435678) (lf 12685058227)) (node (lf 499769) (lf 114852675792889672121417788) (lf 17247141900) (lf 499769))) (node (node (lf 113260302041231) (lf 64327135043605) (lf 3277139) (lf 851980)) (node (lf 52228882915343) (lf 8523603999) (lf 8043492070646436053020) (lf 115459861659686)) (node (lf 7010591510958326464662) (lf 111225898279994892218925104) (lf 8043618178033072422952) (lf 7010591510958326464662)) (node (lf 9445588753034933305504) (lf 1056881) (lf 115459526115348) (lf 9445588753034933305504))) (node (node (lf 1243039680132513813) (lf 135804116164759) (lf 3482023) (lf 9530310670)) (node (lf 100617059377319) (lf 1826977) (lf 8043600157037493141532) (lf 13288128580)) (node (lf 67624059232283) (lf 139104933028021) (lf 1135007170112225334) (lf 67624059232283)) (node (lf 14497218761) (lf 3375377) (lf 13288874054) (lf 14497218761))) (node (node (lf 84628054252200188107210772) (lf 16711885013) (lf 3359103) (lf 11140382740)) (node (lf 7583703057) (lf 974887) (lf 9298140883638609985564) (lf 137452510462026)) (node (lf 4094009373) (lf 9445854497302812229816) (lf 1080977168723214414) (lf 4094009373)) (node (lf 120960239378634) (lf 3244315) (lf 1098987171535028294) (lf 120960239378634)))) (node (node (node (lf 1812045835) (lf 185823237144659) (lf 3522881) (lf 13288128520)) (node (lf 33537051025429) (lf 8389369941) (lf 7822131139562495524888) (lf 9076861016248450646038)) (node (lf 30239992635415) (lf 132507057627309) (lf 9297996769550045495326) (lf 30239992635415)) (node (lf 1056817) (lf 139104664527037) (lf 141303082745868) (lf 1056817))) (node (node (lf 26939175837705) (lf 120960776315090) (lf 3424597) (lf 945833992576466958)) (node (lf 999903581619609742) (lf 778333) (lf 711654511487467548) (lf 135251071254566)) (node (lf 3825639449) (lf 16846332147) (lf 1080958477025542188) (lf 3825639449)) (node (lf 178126521466949) (lf 3162371) (lf 10805755926) (lf 178126521466949))) (node (node (lf 30238247673863) (lf 9076798002144061571222) (lf 3424633) (lf 137448483930126)) (node (lf 1384489) (lf 1810593) (lf 7822257242551085383708) (lf 16509747268)) (node (lf 104466222637234) (lf 1117027414004367540) (lf 8043708259921224646714) (lf 104466222637234)) (node (lf 1486237360290619402) (lf 3490065) (lf 1319016) (lf 1486237360290619402))) (node (node (lf 972878685320454294) (lf 67626206978075) (lf 3506559) (lf 851988)) (node (lf 1466419) (lf 66528037642313) (lf 6862963501421172195358) (lf 16375513192)) (node (lf 16980091067) (lf 69827377979483) (lf 1080983765792981082) (lf 16980091067)) (node (lf 13893198023) (lf 3473693) (lf 141303082745960) (lf 13893198023))))) (node (node (node (node (lf 2617319431) (lf 13893165199) (lf 3277107) (lf 1107963581577674760)) (node (lf 50029725442059) (lf 138003407855819) (lf 8043483056850111528976) (lf 747680006079299606)) (node (lf 133602945179827) (lf 2056427) (lf 8043591150937750011934) (lf 135256305746036)) (node (lf 4228243487) (lf 1135045111048913082) (lf 137449759055994) (lf 4228243487))) (node (node (lf 24740957921293) (lf 133055269994707) (lf 3342661) (lf 6979878920)) (node (lf 85837127663781805736230924) (lf 14832853205) (lf 9150539907251877609496) (lf 851994)) (node (lf 135802102669479) (lf 15772278959) (lf 8043744273325080887326) (lf 135802102669479)) (node (lf 1548449) (lf 115457138711704186634616894) (lf 88520216346638) (lf 1548449))) (node (node (lf 82209907429036952849055752) (lf 1761367) (lf 3440993) (lf 91268994875406)) (node (lf 270353) (lf 1056857) (lf 9297933718055750565916) (lf 1125991174495567910)) (node (lf 12416639129) (lf 16846315731) (lf 1080962875072053300) (lf 12416639129)) (node (lf 13826064583) (lf 3326211) (lf 10805379098) (lf 13826064583))) (node (node (lf 47832446984199) (lf 5973385241) (lf 3219847) (lf 1107963581578412046)) (node (lf 11142112670088899641358) (lf 9445732885817342951584) (lf 837755301054070812) (lf 129755660517446)) (node (lf 137451705688242) (lf 136905775308983) (lf 9298140900131284402234) (lf 137451705688242)) (node (lf 128657491869899) (lf 3277079) (lf 17248993398) (lf 128657491869899)))) (node (node (node (lf 4764917767) (lf 7583965201) (lf 3359031) (lf 82467935666184)) (node (lf 50031738740763) (lf 1126021967399051466) (lf 8043618164838932889616) (lf 115458787917846)) (node (lf 1482805) (lf 68727060930637) (lf 7527109338470707314718) (lf 1126035154961088616)) (node (lf 12819325103) (lf 114852675792889672658419804) (lf 17247830024) (lf 12819325103))) (node (node (lf 25840603766799) (lf 64327135158341) (lf 3162451) (lf 13288128524)) (node (lf 34636696870935) (lf 8523604059) (lf 6862900449926877265948) (lf 11140628518)) (node (lf 135801968418967) (lf 15705161902) (lf 981871588641816606) (lf 135801968418967)) (node (lf 1450145) (lf 1056895) (lf 2105364) (lf 1450145))) (node (node (lf 46732801155093) (lf 135804250415303) (lf 3539297) (lf 108861181181966)) (node (lf 1319057) (lf 1827033) (lf 7822230220953321111580) (lf 108863597101106)) (node (lf 12416524441) (lf 68727597867093) (lf 954863185017077814) (lf 12416524441)) (node (lf 57729259987013) (lf 3514795) (lf 1107976778603741222) (lf 57729259987013))) (node (node (lf 117658348617879) (lf 14564384969) (lf 3441021) (lf 129749620047892)) (node (lf 3288719377) (lf 860231) (lf 8043735265026314502172) (lf 115462277578826)) (node (lf 8389107771) (lf 113643749955258445950812216) (lf 9298140910026889052236) (lf 8389107771)) (node (lf 44535388872717) (lf 3424537) (lf 137449758998596) (lf 44535388872717)))) (node (node (node (lf 40134926082057) (lf 14027432081) (lf 3440961) (lf 129749620047880)) (node (lf 10404369013426366930954) (lf 6241869901) (lf 6862891440528599253016) (lf 1107967979624628246)) (node (lf 16443154611) (lf 139104127639725) (lf 8043618172535514284062) (lf 16443154611)) (node (lf 499761) (lf 114852675792886373586534460) (lf 17247191052) (lf 499761))) (node (node (lf 113261375783055) (lf 102762974726248130400632852) (lf 3293523) (lf 16509747212)) (node (lf 52231030431771) (lf 14967070935) (lf 8855148809891132719132) (lf 11140923430)) (node (lf 9076653869361651925158) (lf 16175177937) (lf 1080956278002286632) (lf 9076653869361651925158)) (node (lf 1459212463857270853) (lf 2105597) (lf 10805379092) (lf 1459212463857270853))) (node (node (lf 1237015) (lf 135804653068487) (lf 3506545) (lf 129751902421006)) (node (lf 11678318759) (lf 1810649) (lf 819740902544556060) (lf 13556596804)) (node (lf 67623924949019) (lf 136905641074869) (lf 8043681238323460374586) (lf 67623924949019)) (node (lf 1663051) (lf 3408145) (lf 17248600134) (lf 1663051))) (node (node (lf 84628054252200188107210760) (lf 16711885001) (lf 3383707) (lf 13288128532)) (node (lf 11879702697) (lf 581671) (lf 981870489130188828) (lf 14093713490)) (node (lf 8389107757) (lf 1153058410315055288) (lf 1080980467258097748) (lf 8389107757)) (node (lf 129757137731789) (lf 3277083) (lf 1107994370789785670) (lf 129757137731789)))) (node (node (node (lf 5033271307) (lf 185823505580115) (lf 3547567) (lf 13556596744)) (node (lf 51129237069845) (lf 6241820701) (lf 8043492068447412797464) (lf 91264028819482)) (node (lf 65424633258007) (lf 139104127393965) (lf 837756400565698590) (lf 65424633258007)) (node (lf 96718788214909369626001440) (lf 9445872513900345000124) (lf 134151224066060) (lf 96718788214909369626001440))) (node (node (lf 44531361882121) (lf 1098999269854716114) (lf 3539285) (lf 1098956382188765198)) (node (lf 1318945) (lf 778329) (lf 6862945485923151052828) (lf 137450094542886)) (node (lf 3825541145) (lf 16443662547) (lf 8043618181331607306286) (lf 3825541145)) (node (lf 1630279) (lf 3227907) (lf 1318938) (lf 1630279))) (node (node (lf 47832447000599) (lf 9076798002144061472918) (lf 3449251) (lf 1107963581578117134)) (node (lf 11879653543) (lf 2105561) (lf 8043618171436002656284) (lf 16778215492)) (node (lf 1126004373065261234) (lf 1135041812513849524) (lf 8043735281518988918842) (lf 1126004373065261234)) (node (lf 120410416455883) (lf 3522833) (lf 2105448) (lf 120410416455883))) (node (node (lf 118759605141657) (lf 67626072694859) (lf 3539327) (lf 6979878932)) (node (lf 168228903354419) (lf 66527500509225) (lf 8043555122140730982430) (lf 16509747304)) (node (lf 4228341791) (lf 69827377979451) (lf 9298276025712291807322) (lf 4228341791)) (node (lf 113813078204559) (lf 3490077) (lf 135250735710312) (lf 113813078204559))))))
set_option maxRecDepth 524288 in
private def p13042 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcc21ffc44d0801030620880c087f7104420543f988220fe21f1c41107c50f4e20883d287d311041f443f788aa100a1eec45107ed0b2e22782ca87a3112416543cf888a0b2a1e3c4430595067e20d819e877b10640cf4001877a0002060c3c70001011606380448173030405c41b1818e06c219ac3b50669012606780488177032405d407f819a01fa1d1c3b707450de61dc837886ef0ee41bb437587720dd205ec0c901790e861db83a0873f0edc1cf43cb833e0b2c398841c8793104c0cf43c1833e107c20e43ad840e072a1c4c3c10001005e1dd83b7002e15ec1bf8562870b009414281dc86d30edc055855b06fa1562199c0c3009a04fc03c4323802a03c4013845a85ff085415482e685fb0ed419942df876e05341aa837484cb05e41ca423d818e00a415180a68447030c0ba8027014d07be0a0826b05960f4403a41df868a1c4a0d9c44d07b906c607a820f008504161528447020a0e5a0d6c25300dd041623880a9889a0ffa052c33b05d501ee03d84f709ce023c25e407b80f6147c041856880f70224040852e80b7055c38c401787760b6c0d981a9002e02a427c401787760b8c0d981b1035a06a40d2801700ae012439584930952016c05580290b1201cc2ca405b85c6016c16d81f480b7005c02b83bb076e0b4c0d981ad034a02ec298805b0afa020c1588597064612a402c823d00f6012c2a380a50b960c2c1c48385020a1cd2052c3b70776160c0d481a506f60e042b5810502c101ee1dc83bb0b02050413583b70b0605e415280c3075a0b8c0d981b1014a0fec1e483ed088a01e4165803f05fd016e00b805707760b7c0d981ad00f6077c1dd81a505a6005c02b81b3017614c41db82df05b6016c02c8579047a07bc132857704460a3412e830b06d20e1a0f7c3bb03be0bf40f7857704cb01342d541df87760694169801700ae06cc05d8531035202c4040856b04ca15dc19184a9009a077a191c01700ae12420efc32303bd09961dd81a505a6005c02b81b3017614c4040856b05fa0b7c0d681ef00f701ec25441ef87760694169801700ae06cc05d853105be016c02c8579047a088c12e836905d5077e1db83bb0b0605e415280c3077216041d682e3036606c41a78265072611ac237847107920f2c1e78445087a0ffc1658239088e07bc05581df0aea082417f42fd835206941858162802f12341e48017069a0eec25082fd0aed005e1dd848d07920b8c23583fb076e160c0bc82a5075a0b7c1cb830d09d607541dd81b3035a0b7c03f84a90096151c17181b10092124c2b6801709ae0344013853c89d70eec17181b10366012424983b70b060a9406182db09d512861dd82e3036206cc024849308d60fec1db858302f20a9406183b90b020eb416d834f072e0c3425084eb888e00a40fb80aa89430eec16f81b3035a013425044d787760b8c0d881b30092124c16f81ad0b120054250c07f095112361dd80c30772160417182df036606c41f6848d095209ac0a080770092124c00a81d50ad9124616f81b3035a01ea246c2df036606b403f445f818a0a940258446882f067c03b841707df117c1f74477882e067a22dc0c500f2011c1ecc3ef08be0f62207c477081d0fc622683f0888f05e405343df86a212321edc2cb07a30fbc22f8446879b0f341ed42ff8092124a00bc3bb0772160425485370ada0bfc00b858e81cb0f441ef40ab8e7206c40d480e5077615c42f184910e720edc2b982db036606a429d83110b3a009c05584ea88a70f3422942fd85be0b6c122423d877615441dc855308b6152c17e823d076e155417182db0bfa0c3c0fb854c88b70b8c16f81d486470dec0b1423d8772154c16f82db0646116c132823d0a9d0cd607a820f066912360b9839688b70c8c16d81b30352123426b873d061a0ee42a983b70aaa0eb416f81b3035a116c0a084a0891b0ee42a983b70aaa0b7c16d834d069e08fc2a7445b82f20a941b8839708b611b6236846a86470c8c299873d05be06cc0d6858f0bc6123400984a180fe12822f1c2e3036606c4024454186960baa191c3bb076e0c0419183b90aa6155439f80d10a820d442f1473f867e0baa1f9c3d107e5135e05584d68e7b0ee42a983bb05f2154239dc30707111ce61dd83b706020c82263c221086b000421a8451078105de12981ca81ef03dc0b7816b098d03de261817709c9035607b80d501c51cde19e82ea8e5b0eec3964735868604e22dcc5b905da16da19cc3bb06711cce1a18720882b10540cf472f8e5e067a398c3d1089d04d606a813488bb0f2c22e443b88da10ea225c3cf08960b2a397c41308eb11dc23a440d88da103222cc09908660fd622c83f48e5b086419c415b82b604a41a4810c8e57033439382df036916be1a182ea88630c0c17543e5844210c41f245ad8b5a16bc0da472986920baa03ec0cd04f201f2393c0cd00f91c9621584328e470d24390c30705d51c7e183832887570ebc1d5471d87620a940cf80a7082a119e23683fa87cf0ed4199819f08a6115420c43c588a20f9a1dfc3bf00010f0e00083c5078510c62338430885711642154465884210ba1f0c46507c1025e00e809b012d1c5e0808717043d10de22084368e37114421a47198442040c38bc4370882102202ac09b00a9101e22884068e2b07ac0ed442188ca1082389c3b904a20daa388c2530455) (ReplayFast.packedGroup 6 0xe9c23e844b07a215c61aa83a289fb0b840d58376810b0324065808509eb060403d4085853a020406780c9091602141acc0f509f9021614e80810ad603240b6826105c202fc1e0847309ea141c042852b02a20d341aa83d106230e4c2964085853a020406484f50a0e0eac067848b017e15ac0b6847707de067c0d9856f0aaa14a405483c1087e11cc04281a705ba0c441d1834d06b2149414f823889eb02fc14e80810ad605b423b83ef0756012c27a80788473013403c823d047200442214311853a05b404082610192032c1e8852d04ca0e4c1a883110a0e0344055456f802a08342b6c0790136011a2b5c0c9076a13f62aa852889eb0a7406480810756033c24580150a4213ce17082e503a90f9e00980f309fa01e214ec0cb053a13d416e81a707420e8c19e830707190e461b183a6853b032406584b502fe0eac0b7829d09e6050406580cf090e02fc17281af067213c407a820f07ce032c0d782e506720be4278429d82de0ec406480cb096a05fc06784870756098417081ab017e0b940d7807b06720ddc1bc84f106c20d3407a839108f211fc23683c1072604f414e84d10ad30d5c27744e3819e032424480f50a31126e06480cb0a36020c27142898192032c14444978192032c06684970106126a2b0c1b1013601d224fc4f3010214aa1e8c081054a14b21d5c0c90196033424f80810931098616e81a706f60e8406780c901960b940d7807b0aa61544247826101ea156a130c0cb09be0b740d3837b0742159c15281790192145c15a818b075e02fc17281af04c20f0423f83ab06c20f442adc3390ac50f4605f80cd094a033c24782e10356083c1e5826b06ee1592130c0c90a2e0ad40c580cd094a033c24783af05c206ac05f813b028204f42a485650a8a15542b1820f06ee05341b083670abe0eac2b0826107a1155617281af067110f602c813b087a02e22a9c0c901960e0c1bf82d28aa30324065837d05130a2428e43b984220ee20a6c14d06ae0de22a7c02101810cae099832a8423072410881ca88b30d0c181838c86df0dbc141845887170c0c19e839907151536118821e8a9709440e545478b9e0bc42ff453d83fa170201ac0cf019207fc01a453b83fa078a29bc5bf003a16620d6c0c9019a06b2298c2f70b8113fe2e082f30b9113f61f7847689cb069c0d1816287b305e41c9414b840200d20a1c14b028603621b7c28304410bf607a820f05f905160a0826b00ee0f6402240d5828a0352139c14106dd09b6139826d039112ae10e846588ca06ea254c1ff03c5084e3968213067112860e381cb04de0752248c399070d106e18585ae87a70c2410081e28777092410e4147828e03621dcc1d503910ede0e781b886d31cec1c6833d0745005e0e381cb056e005a1b2c49307250cbe136825e865703b406d427184e20de2194c3d3084d005e1378016864312441b282ea861f0aec19742ff8192033429842e98696089a173c32b065e106c06b4287850e0792171c34902150b6e1a48108829305241bc41f584e20dda0a8c15106f106d612c81ca802f005c17f41a1802e0b9a0b3c017036905960b281a102cd005e00b81f505d20ca425442d38a6614b2144c08309c907d600b81f386120baa0efc18b074906a623a83a4834b13a429180810ab102ae25584ff011213f200bc2db05a6005c05584f7051502ae1db81a9034a1cec391815c802f17ac254801703be0c842ef40178bbe07d42f082db06f60b4c14485d903ea0b8c2ed827f0942005c1b4830f03e602aa1b4c3bb07720edc1b445338ace020427a43698afe0be42bd40ab876e02ac2b7837f06d114c6095806c8a3f0a0410f41dd804a077202dc28300b5017e28a850900be126a27cc37d0a3d1046012841089ef0d1c39044eb86c20e9a273c34304b907d618081f489af0c0405244a1835206940b1432185da179a0fac4a107760edc17182db03ea0c8225ec30105d511ee23d833089431284254c5d705de177a250c30506530eec0fe8328892711b41e7447b88a611ea248c14906ed0646153828e817b064405e407f829e01fa217c46d082906f60f581bd03b608b413d822881c3038409280d888470e241ee809484b717142e181b483b3096c03741b7836e108c21581d903f210bc0e5412184960482109c213038d123600380c088d71cbc1d24455822e04220dbc1b7039a0724217c247085d114610e81cd048e0722201c3bf088610ac201444f8206101c1c4444d823e040a224c27b045208b4223c41f0379100e20181d8888b10840dc442f843a10cc217842b0842076420181b68887107c0dc444180061902090c121001a01aa21ec3ff033d107e210800080d301cc0028069078a0e2220ec3c3081203fa06fc0e901be035a20dc21301f60ce220cc1dd048e104e0fc81ca88230a040e381c903f2091c0ee87250645102e07680d6880707340fc81c688030c1c39b43d1889611f2191c28104410aa622983d083df0aa41464105841a0c8a062c0c503dd030e061810487bf030c38e433384ce0cca132c3b104c90ea61d983de826b051409a437187660dc2053c0c3014d0e9e1d783a6874b0ebc1d44391875e0e921b7c3b306dd031e1d88390808f031c0234043818e010a03cc0c500f101d6062807480ef031403b439387620e4a1cbc3b1072d0e3e1d8838e872b0ec41ca4331876a)) (q (ReplayFast.packedGroup 6 0x29e04281a705ba0d340538567073e0c0c06684a505c202a4026855f047e04161a382ea8153033c24781790a7203c404e85bf017e041416382c3044602a41f3819e820b033c24781790a72033425282e105ca04140ea855683630b8416e8244814f0d3417081ab014e0d3417082dd069e09142af4179869a033c24782e10356028411c817101e614d41bc818506a203442a24171814208e4067848f0192145c04281710ac60c742ac820b005205e41e68043005e00c40ef4179819e123c04280a1047205c42b1831d0ab200a418a809d019a129417081ab034e0b741fe823d08be01342a281190abe150411f41718762033c24780cd094a032428b85bf05c206ac05f829d014f0de40c240a1813a033c24780cd094a02140d382dd06360c5c18f839f0ac6156401482a301420ff40538171009615120b8c1ab034e1ca408c40a1819e123c10780f5010a0c342298330813b16fc0428195032e05d40508171013a05e429c85450ace0c6c2b181b1019e123c10780cd094a0b8422d826704d6157c0a68184836314e42a280cf091e03340d884a485530e5c1058492846f032c067848709be16fc04280f101ea131418d826280f30c642a8404f841e0aa419a403f8b7e0afc24b808507160d3418680cf019202fc0658483095e0ac403d83af05820d4c1aa84dd099a0a54133813d009e16ec1418237087e10ec2c983f3079e00fc03c42c18192032c257818b05620a242a8829905820e3a15fc08507160d342df830d0192032c044808f00f60e0c1578181057e12ec0b780c7058306a423442bf81920334065849506a60d5425984ad053f013c2dd41138192032c2df807b096a05fc1d5834d017e05542a9815706a60d5427784d1027a013c20a840d0225098e06480cb09e20204294426189ae13f20c2c5bf030a159211cc5bf0192032c16941f785c206ac0d382dd009a012c08c823f0a85015602a83e10001061606480cb093d02de2df80c901961524284808309a5021604285be810f021c1c0837f0a5d021e27c8516810b0b840d580cf019202fc06581a705ba03341308085010e023c04484950902155425b83b5041e02dc03d82bf03020e841d284bb08f211d414c816f08da0f1c1c9826b069a0de425c40b7810a032406581f6810f033c06482e5035e02dc244829f0aaa021424b8087093609ac05f80c9019602dc257829b030a01ec157844b08ae033c244851905fa032405b8085010e126c17c851882e70fcc072856c810f061406480b7010a032c1608173010e07de157807a830b032405b82e5035e0ed411c4173819202dc06584af010a125c17081ab04ce098c289851500f6155427181f706ee0de40a6836706a6140c284828902e6012c09e818507bd07de06480cf0912032c25782e505ba00a40fb850e85830324067848905ca06bc14fc20f0471021e04280c9019602dc257829b017e0b940d7844b079e0b2c2388467087603941f9808704730ce428c4087810a032406580b7095e021c14d80cf0912125c13082e1035603d411c834d06f108e606480cf0912032c25781a705ba0f6428e83a306a60d542898503027a05c42b78238816f033c06580850106120c2aa84e1041e032403d83af016e0ac424b826105c206ac05f81a705ba0e9423e82bf07420a2414c844b04d6126c14f8378857f069c16e830706d10a7e1a6847908da11f405f80cb05320e4c225817304ce13341ab84dc816f032c0648358810b021417281af016e156a0efc55d064a14fa09fc2b503bd02de0668085094a04fc2b2826b02820afc06584df019e123c0648517017e03d410780b700ea05c40ba809d0142151429c845b0363004c0688534816f033425280cf091e032428b80b3015e061c0c181450a7e152404fc01301aa14d203ac0b7041e03d41e5819f013e028c0d983f1036202b403a40b781ea02da14ec0f504d605040bc829d016f02dc05a80b1033e06cc1f88560853b05e4152820f01ea09ac0a083cb059602cc05780e50362026c062413f857e021406684a50196033c24780c90a2e09841708311053a04fc09e85350a8a15542b1807b041e0ad40a880cd094a032c26f80c90a2e02fc1a6835706aa157c299829f04ce0d9215fc08505ca06bc1da855a853b02141f38311053a033425280cb09be033c24780c90a2e098417081ab017e067c20a83f108da0b0429a80130666157c15f8378858302141f38311053a033c24782610aaa0b04107856287cf032428b80cb06b3062c03d43118196021426f80c90a2e069c16e817102f215142b885328583033425280cb09be032428b82e1017e067c20a83f108da054415f855f053e099c02683cb016201d2134c3f1036609a42b742bf869a0d4c29982a507250a76067848f01ea15542b1408584c2033c06480bf01960eac14e808102da122c04282bf058e0b0c133826b0a4a14ac0c9807b05820c441ac83c086230b84064813f027a13ec283835702a10b0617081ab019211fc23983a706c20dd41a683530621064e06480cb09e90216064829d01020984065808509f601ec1d5813f019e0324040848b01e6004c0b680bf075e06041f383c1033e026c23f81b3008e0b041d2408581920a7404080cf09160eac13080bf0196069c16e856b010a064c09d8141027a142c29585070aaa14a4107807b09fa0d841b385270566) (ReplayFast.packedGroup 6 0xe7c1818459071a0d241a381f7018a015c09c825d00bd00fe0d382dd06f60e7c2a8403d802a083401dc173059500a601385bf05c206ac06480290106022428d8379005216fc013808901060324054851a8053009c2df82e1035600a401f8378805f09640e440298192032c24d808f0971009e04282e10356009c0c2837909ae0dda013c085004e00a42df80cb09be033c24380f504c600bc11b823901e2131418e84e90542082c18a80f3098203bc2658199033a032425a80cd09320c3405f81a304d600ec03b805700b202c426a844b026a11c41d4809d09a100ee0138029046e08e406580cf090e03c426280850b7e137c07a8263063a13a41508197061a0fb42368087072900c605680b507b601da017c0cb019e121c07984c101de132c0d581af007a00ec07180ed0b2100a606480cb004e12d40668499019e121c26f85bf005200bc0568031032a05ac0b484c509a201340c2826b008601dc00980d10981010e0658027005e032425a84df0b7e01ec04f80b502fe06a41f540318192032c2df8027005200bc25a807b075e027c05a80ad09be05fc066849905c206ac05f80430142061401883c908ee11d41f783a700ee0d84133837506a613ba050c26b0282105a021c09f0196009c06484b5019e121c01785bf016a00a426f817f019a126405f80130982010c0c283b302820f2423a83a500f5027e0658027019212d42df802909be05fc0668499017e069c16e809e805f00a4065802709be16fc06484b502fe033424c80bf034e0b74017809f86f605541cf834d00f60ebc089818504d6050423b845d013d00be065802709be033424c80cf090e00bc00984c1014205ac0b484c501a21342050c0cd0196009c24c8029019e121c01780130982010c0c281410766137c06484b502fe02fc0cf847707fe117405080850606032c01384df019212d40bf80cd093216fc0d580bf034601ec22c838d056a0d2405c843d00ae04e426a40a1819a032c01384990982010c0c2814104d6069c16e839f069a027e13982ed06e1010e06680cb004e126404282e102a20e2c1aa835309a20a7c277402f8052010c065802709be032425a817f019e121c04282e1035602fc02281b3005e027c0c2837500620b7c1c584d10b0e05a40cf409f8196033c0138487008601140d9802909be032425a817f019a126404281ab017e068c1d98141028a067c02b805902d605a426a84c509a204e418b809d820e0baa017c0cb019e009c2438043008a0f5423a81b309be032425a817f019a12642df8361005e06140a280b1074e01ea017c0290196009c26f80c9096a05fc05f8031013a067c0b4802e813b032c2df80c9075e01ea018c0cd0196009c24c813d005f013426840298086032c01384df0b7e032425a808b02fe033c243823900520af4150808700f61cec017809d008a0f54018847509d5027606680cb0932033c2438015002201d622185ee8063021c065802709be08e40b783b1019212d40bf80cd0932021418682e1035602fc1eb81b308da067c0638141069a0dd40c2402f804e032c06484b5019e121c01884ed005e132c2df807b010e010c26f8085061a0c9409f847b04c500a6065802709be08e406485bf005201d2043c0c9019616fc11c80270052137a03ac0cb004e137c0b783b10086032425a817f019a12642df8085061a0b840d580bf072a11a4238847308ea0f040a0813d030a134403d82b5074e112c1b082670ad20dd2021c0cb004e137c06484b502fe033424c80cf090e16fc042830d05c202fc16482c50416083c0d28263063a0c4c18c823901ee010c1ca8473078204ec0a084d506420612021c5bf0192032c014c37f00f5009e2df802700ea00a40c980428053033c06485bf004e02042458085076a0ec4131852d0632148c014858480eb033c06485bf004e020424580f504c6021406580f101560c6c11c873b010e17a2021c0c90b7e009c04083ab010a0c3406580430276050409e850b030a141c03d804d04720f442a9826508d211d403a82b30a4e0d9c27e4075874e0d8427e404d810a0b840d382dd05be0d5422c839e8087033c06485bf004e0204245816d07560b8405f82e5033e09a40ea8520804f16fc04281ab019e032405f80cb0346033428b84a5091e027402680c3030a0ecc135802700f6062c15a80750ac60c04021855d064a14fc05282eb01de00bc1a083bd087a0fdc05b80e701a604da021c0bf0b7e032428b80cf091e033425280c3030a0ecc135804d013a032c042807b031601d42b182b5014e0c341048031008603c429c831b04720a942258471072d010e1de83cb079a028c0214027819a1294061818504d60ecc026809d019e123c06485170b7e02fc013856301ea083c03a80b3015e061c0c181450a7e027c05b4027814e033c24780a102e214e4013859e8143033425280c3030a09ac1d980a7013a033c24780c90a2e16fc042830d017e032c078853901420c7411c855900f60a941cb820b056a124a061c2e103560de4054c26101090136053809d019e123c06684a50192145c2df8085061a02fc065819b028204f40c2854500f60ad4054835506ae08e42af82a504ce01341cb80c308e2009c014844b0a720694107831d0ac502a606684a50282061409d80b705c20522053c0cd094a0b841a680a70276050405b81490309))) (q (q (ReplayFast.packedGroup 6 0x7c40dc417383fe072a046c08d024105be0108009015a05bc1c441718506055c091c021001202b4091838882df0f14035416d85da1af2082c2d905a2085414681e0816307f4184805903960bac05882d505c2139a06cc2070cc102f617886f080e30c2c394403381320184081402f840e03b41964015805e005401981b5057602f202cc30900b100fe1858104806706d40178033002900be0998259005e036401f807082d708c4059411d823a10720b4c2f10ded055608e844e82a31b0c17686c4829b074c002844282930bb437c41458736059a0a0c251075904fe01086a4827b0bc4372413b84ae08140e54139840e191a07fc2ab0515014e088805280bb0a0402e407585020094060805d887210b4191824700e9014e029805d01fd04d612b82030395027e0f5809e824f0264032810282470f7404c409f813e104421481cd0889044e08986f0802f00d400b40b38872109c059411385e21aca083c0090a9d04060ab86ec811b023411040f7849e072200bc4a903fe005a07ac30f017503ce01282810e29027e012809e81e30e8c1c340ef845e147a074c2ef0de103961778690811308c407280c10111039e0f8801d088d03960e281c30955038e177863481ab0bbc36840d385de1b6a068c15706dd031e09380da818b018438c40c385de1bda05fc22f009f0a04012804e8033001403981d300620ca400c40b98062001420f40b7801e10d41dd40b5804a1912059c451037502c60f381e3056e07ba03ac41303b9017e02f8074815f06340c780da81570b341678244815307ec19b832c814f1954051c2ed0cb502861408411043e0734232409f8502076a04ec12d0211022621c8427043a07040dd4087810a10e41914085804a030203fc07f05ea0bb4325407f8c9a0bc4333407b85e2195203cc24305ae090203bc28d002101d631e82350cc5017e11782310c7d01660fe81e3002f005c0f3404f886a087a026c34b0455011e1858286808b0d0c1b5404384ea0532020c27702a100fe13c807e807b0d2c086403b8696042a018c1d3037500ae15683a080530a4c1668290804f03a406d40158266036a009c34106b9004606480cb0b7e01ec01485bf004e004404480c9019a032c0478495028209ac06784810766021418680bf07060abc0c0801309760a640b7839508e211cc22583c10416083c07884b1096e0c7405540138022060401382af070600a42df808901920334065808f092a050406784810766021405f8013052e12c418c831f096e02ac07a816b08d5004e04285bf004e0044044808f0026060415783830052032406680cb092a09ac1d980bf078e11d41c840138196033c06484810416083c2588319096d004601483b3004e16fc042830d019e032405f80cb092e09ac0a0802b069a0044041829b091201ec1578013002a083401e80310896065c0788471072e02ac18d82888027009c2df80110106004a018c0c9019e122405f851909c6083c01d4013819213cc2864011810a00ac1c585bf004e125c06780c90196120c257808d006200540088013052e09f403a4013804e16fc06480cb095e033c2418497010a00ac03d818b05620d34014814104d60ecc05f8013007e1184231844b0782082c10784db09c20c7418c80f6807f09ac1b182728027032c06784830b7e009c24b8031002612fc06484af010a01ec0c582b1005209ac1d9830d017e03d407880ef0082138426184c9078e112c18d840f08e20a241d4803e8063032406585bf010a00ac03d8027095e0ac40678483069a00a424b814104d60ecc18680bf008601142708031032e03c4261831d0636136c15482888063032c05f8497019e120c06484af05620114270818b0062082c026807909b5011607a820f0061010e2df808500560e2c013827d0bd100ae2df80270056010c04180cb052a06c426e402b819e032c01385bf0086020c241802b09c20ac4014849704d60ecc042830d017e0be4027403f8196009c2df8083019e120c0468029092e05040d581af0022038c06a83c301a602dc20480590202048a015c0cb004e16fc0218083056200a424b826b0766021406480bf00be011425f803f0596112c0728471008e130c01584db063201dc0438288808f017c065830d06360a241d480d1099900ae06780cb09060b8417280f10056011c00a81d509b101de02f830d01960c7418c80f7072a0a2201fc0270b7e010c04180cb019e120c014849702820ecc04280c90416136c18e84c301e201ec0c5803f0099011604285bf004e020c02f80cf0196120c1588029092e050413583b3019202fc022820b09b60c641448077010f0df403d40778106032c0678483017e125c158805f008a082c26d831905120c7407b801301e60c340268395015e11bc1f7807680bf032c14c829705120c6426d4045802603cc018c03105960394022404d819e032c241830d017e0b1410584db063a0c6407b8289078211cc1ca40438192033c24485bf010a032c02684e301e202ac18e850f0416010a026c0270192032c257829b019e122401485bf092e05041d98085061a02fc03d803f0086082c10782090a1e1464288831d06320c9405582890a0205d41ca8189085d010e2df80270192032c03d803f055e12bc14d8029092e09ac1d98085061a0b8416a81ab017e069c16e81a3019a112c23882650512) (ReplayFast.packedGroup 6 0x5342e340178baa14dc028800f001a174c0f480c1084e0edc2ee401180a200241c483dd007500362e98051034e068c045859900c2006c023803f001a0574008827b00aa026c02885b1002e16d2006c08b00e2003201fc03f0019011e006808b008e003404580610b320c2c00d80510012068c0d381ab035e096c0f181e504f6019c124853c80cf068c0d381ab035e131c12d40618b7e0034045804700c20f4c2d240618116003418581e303fa022c028806104920f4c2d140618116003418581e504f6166400e80510baa003c263403b815a024c0428054801b0034043402d850a048a006c3d30b7e003402881a70346058c2d08061002100360a9806700d600f400685cd025a0b5416e8011051e00b427f83090a7500b60a9806b007a04b416a82dd00220a3c01d810f0a6e09ec02881ab034e06bc0d185ad0b32026c01680350b42015600480ad084500b6028802d05c20b5412f85d505d2003c1168054801b054c00882d505ba0a3c29b8051001a0efc1fa8153002214dc13d80510356069c0d781a30612078c0fe82010a6216b42cc85a1013602b404a406b80220b540c04067834e068c0af85d1010e004413d8051019e03242f485bf02ae048c0a585a080a316f4016c02d05fe023404785cc80970e241ee8096805b1744028802d035a0324066804b00da04cc04c404b805a03f40d580c903460334025806e80a300b406480cd00de0954048404b80da095409b402d805a03f403b841b00d500b601681bf05c20b5406480cd03b100b601680fd00ee012c050830b0e6d012e07e81a703460572016c02d0b66027c2dc402d8b7e0b74170823f013a03f406481a70346033404181110bea00b40258051093a02040ae84a2805b044416e82e1047e03f40d381a3014a00b413d8066805b032c06484b3019e121416a82dd09de087c29b828b087200d4060802d0b51029611885ec810703f40d381ab02320b74170823f010608c411985ec8107032406584cf0a0a020c0408716813b17c404f809c80ef0b5403b40a185aa0b740c2408d81920334046409f8192033412c806e813b17ec17685f8813317dc17685f281230bcc2f2408f85ea151a046c12f00d9022e0458723010d022e0d3808b010e0b740d1815d00d60d1c183840101e1022e043808b00d60d1c218408b810e0d24218406b85aa0b74145806a810f0b5416e828f09ca0042042c27b02a60042035c1a70346019e0ae801080cb0d0422a4043869601940148043022e09c4174406586ee07d413a822680c70564171405d8682042a02bc34b0451014e1a58108809f007c0f681da8073064c3584029868a027200bc01705de00a2019c0210ca900a600b867d0c6a08c400e80b6804b0bdc35b4017802e014c0148025013e00e40198063009e015c38180910cad013e02780a3001201ac046404f8dfe024432a40338072013c01480330116092c08f802f02de197201cc04f0052027c01c815300ba018c03280d10cad01961a1821b060604d422c80ff070d018e017804e80bb027c0198705005e0c04052865d0e12002405f402f805e102c04780fb042500a6014805b83121bc202bc33d086100a6399802902e21bd2014c651009e03f40b2821b0052015c09d80db0176017402d801d0c61017606c81c709420864017405b8506055c02d851700c60194227404f8226013c02e805f8d7a0bb435b405d82260174027c03902ae054c02786bf0686028411786bb00be041c21680f3060e124435c405f86861734323813b02720c1c1d681c70e3e093c1c6838704320aac0d0404f8072055c012800d023a0214027810f085a08b411780f305e21c0437e86fb0686063a029c0eb00be041c0b88439085a014c01c80ef01e6054c37686e90dce0d0c1cc8303070d017e0c180530072054c0ab86ed0baa193c06d8343060e03b406f80c705ce05141c34053802e1b8201cc281004a00e404383bf024e0e2201cc281004a00e404c83f5080a10cc0818067064500e603180c4802f00e40298017020e02cc117805f06161cdc010800900d61c1a02fc021001201ac0b8870a802f086c053801703fe05cc18581c704de03d2029c0eb007300e418480a500a6041c059822f02e2106c38440538612086c082805f014a014a02fc01d0c51014e090821b020a086c02f80b301720f8c1fd80c10c02014c32c412184361954082c01703fe05cc18581c7049e03d608281d4807300e4327817108361bb2058c231003100e618480b101b6015c076820101ea00e202ec05d031502c60c18057043602c2030c27b0245016e141805b00c2131a048c00900d5023638380bf0de5022e38580330de50176125800d011a01ac204844d00ba02441f2405d801a0484045806a80670a04012815700ba0fe41fd803301090476006811c82630bcc17786fe81d71bac17686e481b704c407580da83270bbc35b4183827a1ac2046c00d011a0f0a068c10700b902a60118182811f081c1d680ed038e09bc05481d4811b092c1f48437011901ae125811f0712131c1e2840700d6023c226406180c203420c7c39906bd063617a818b85e21bfa0c4c2ed0de5061e1768682830b0a2c0084183818205aa0c0c2dd051905560068154824f0fd42038126816b008c05a417f83da06da0bcc0c1098e10b420c4161868610c203bc1a305ba069c0b0807682eb)) (q (ReplayFast.packedGroup 6 0x5401780010016002401e86d90016002400280750d45002e0008009001a001c0018015001e002c30f86210c06019c054400f8002000c00486f10caa1bdc05980a8801700040038009002a0034001800b04621a3c377806f0c65002e000800700120054006800b0d1e1bbc32980230171002e000800303a606ec212871b000e002400a8021001a153410e8247039202341dc807904ee0114040807300320bec25340098006001c004800b008e1b9430e800f027e193a007c0010dc6102c19580dd0d1602c436a400b808e000c00380090dca187436a80010dc608c401880b90c9e0cac34540038002001c005800f0cf619e4305802f0c76008c04c82810cd618e4304866d03a6026400182ed088609fc33881eb0ce60584337400f801219da005c00900b1001e00386af0072000435a862d001a00aa004c2ef0012002c33e80890db5002e17b82ef037e00e400580a10de1002e01b80330d4d002600080c2800b002400280a4800300940058049012e000400780d48017002c024400f801e1c8c009400f801e01ac1a5802901be00440f98016801f014c0948125022a0152005c00b0052025c00d86ce80030004069801a8003000400d803b001e0074177802d05e61bc437f8345009d000600e802d003e0d1400d803f0076003c1778001084201440ba86fa803f04c400d401d804a007c01b801c803f00b400f80e9003500b6071801b801618bc27b800b00361b84016861c8037002c01d801b000a187200dc00b004a00d400d80370c9d00d600583c308121b5401d80fd0d4a024422686eb068a00fc37380e7045a08a413d804b0ced0096012803480770394005868a806b013400586b0805b1b54372868b00de18ba015c6750d6600d401d4021810600b403e80f680270cfc0328117008604a402e835b0026058c1ce802a800f027c020802100820bc4050800b05e2188c0b48007091a05e40b5827f00ae1c3202dc01f02fd015e399809a807f0c141754017807e002c0368016807f015c055803e80b3003433b4051839e0744311404d8016010617b813c80430bc400686f0803b008400e403f8016010201ac03f0d6500860108034803b00743224031800600c2024c00b008f04c40754037840203b41e980370092035a020c057065e0132004c6050012029201dc23102fd002e0058141007500fe00f862c807b003436b403b8076063402f403b805e002a01ac01b0c5500b6041872680170034016800b017900b6005802d006a011c364403589ee010400586f3005b002c0284027801a016a00bc04d01260ba2005c01700f613dc023802d002e0d2c00582f5097a008c013402d808e00b400b80230016030421682f505e202740bb81f90e1e0e14356402d805a1b3400b8023005a00ec0aa402d805a0d1400b8023097a00d400580630da500d60168345097a005c011800b00c600d40aa402d802e0bd40c58016804f1b740318702802f005c1a584bd002e0d2c0518027008e046c01f8247012a02d401680af010e01dc053806100d2184a016c017016a0254023802d00b201fc00480050079016605180170696009c08d803f048e025402381d700c6100c0c38071010a01a402c402d816a005c0518095069600b404a86ab0cca018434c4085812a011c042806100e1029e17686808147011c02f401789ee005a042c2ed0cd101c6176869c805b02cc0314017802e075c016804184a208440e48041010a0752020c34505d609440e4854b064e0dac02080d6805b00b40518070810f0bb432f407f85da029a038c655005b00b4001862300060bb4312402d805a01c436d802d804600b420181ed010d00b6011840303da18d200bc04700fe13dc0568345002e00b40048684805b02b405b86c1068a005c0168686816f02b41a2802300c612f435c40ad89ee054405680030c32000c176861a815b05b401180c1085a1a84365838502ae07e40bb80ac805b1b1c324802d0d3d018601f8053048e0182008c15b002102ce32a80090d2100b60ab802c815f1a5431380690cfd02b6344864b005a1b2a053c6110006190a052c4410c1d028600f8634813b0bc404e404f818210b40f68449009d027e178867c813b0bd434d409b85ea1b7200ec01d004218a204cc003004605e204bc255012d02161a282d7059e0a3c0424097868a04cc1b64031883e00c204ac34b002f094c00b8710812702ac0c84047868a011a015c17d005500fe1a5803e809303e410b804881231b3c08086a4811f1b7417686da811b0cec1b583730771022e31a808785da18da031c3bf018210ac21381bc804f009c084401180c60b6c0928010810b08ec12682248107053c0a340818d1a09fc349407785da1a5a038c2ed0db9009e013810c80df007c0f6814c80870384021402585de009201ec2ed0c0d00a6014812d007901b615b825f05ae0a3a035c34b025600f4084405380a600f6013803c80cf18340048602804f05ec057802700cd012e00e804a80cf050c0084061823605ba02cc61503d6185a02ac0df0021014617686f0808f094401fc22b002f089c0e5821105720a9c136801680771b3436f81570d4500d6369870502ae1aa2006c00d00b1005e00681a08023059c006c03b0116005c01a8537001a166c2d38011013616da006c0510ba600340f48537029a163201dc58b0ba6014400681e90a6e) (ReplayFast.packedGroup 1 0x24000800700060014118808b00b6009a000c0010dee00040028148800f023c002c0070012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13042 : (runProg 5 (evenMask 217) (s13042,get4 s13042 0) p13042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h66 h67 h77 h82 h85 h114 h116 h119 h127
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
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
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s13042 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u119 Z2019 119),Z3465,(R (R Z6731 u68 68) u74 74)⟩,⟨Z621,Z2313,Z4751,(R (R Z7255 u74 74) u98 98)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u119 (R u113 Z2708 113) 119),Z5224,(R (R (R Z7677 u21 21) u85 85) u116 116)⟩,⟨(R u32 Z1576 32),Z3115,(R Z5870 u127 127),(R u32 Z1576 32)⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3632,(R (R (R Z6822 u21 21) u68 68) u85 85)⟩,⟨Z679,(R u48 Z2362 48),(R Z5001 u127 127),(R (R Z7417 u77 77) u116 116)⟩,⟨Z1380,(R Z2781 u114 114),Z5272,Z1380⟩,⟨(R u96 Z1643 96),Z3208,(R (R Z6122 u21 21) u85 85),(R u96 Z1643 96)⟩⟩,⟨⟨Z372,(R (R Z2186 u74 74) u98 98),Z3756,(R Z7058 u98 98)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2458 48),Z5083,(R Z7578 u98 98)⟩,⟨(R u32 Z1432 32),(R u113 Z2928 113),(R Z5597 u127 127),(R u32 Z1432 32)⟩,⟨(R u51 Z1773 51),Z3323,(R Z6314 u77 77),(R u51 Z1773 51)⟩⟩,⟨⟨Z529,(R u48 Z2243 48),Z3863,Z7151⟩,⟨(R u82 Z1017 82),(R u112 Z2483 112),Z5144,(R (R Z7652 u21 21) u85 85)⟩,⟨(R Z1515 u77 77),Z2999,Z5738,(R Z1515 u77 77)⟩,⟨(R (R Z1919 u69 69) u97 97),Z3412,(R (R Z6476 u21 21) u85 85),(R (R Z1919 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u48 Z2039 48),Z3560,(R (R (R Z6749 u68 68) u74 74) u77 77)⟩,⟨Z628,Z2342,Z4773,(R Z7326 u116 116)⟩,⟨(R (R Z1304 u73 73) u81 81),(R u119 (R u113 Z2719 113) 119),Z5247,(R (R Z7686 u21 21) u85 85)⟩,⟨(R u32 Z1581 32),(R Z3155 u127 127),(R (R Z5956 u68 68) u70 70),(R u32 Z1581 32)⟩⟩,⟨⟨Z262,(R (R Z2134 u73 73) u97 97),Z3661,(R (R (R Z6889 u21 21) u70 70) u85 85)⟩,⟨(R (R Z721 u70 70) u77 77),(R u112 Z2376 112),(R Z5053 u127 127),(R (R (R Z7429 u21 21) u77 77) u85 85)⟩,⟨Z1397,(R (R u119 (R Z2834 u115 115) 119) u127 127),Z5303,Z1397⟩,⟨(R u96 Z1651 96),(R Z3235 u55 55),Z6158,(R u96 Z1651 96)⟩⟩,⟨⟨(R (R Z405 u68 68) u70 70),Z2204,Z3761,(R Z7097 u98 98)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u48 Z2468 48),Z5104,Z7610⟩,⟨(R u96 Z1446 96),(R u113 Z2937 113),Z5658,(R u96 Z1446 96)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3331,(R Z6342 u77 77),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R Z536 u9 9),(R u48 Z2260 48),Z3873,Z7165⟩,⟨(R u119 Z1181 119),(R u113 Z2515 113),Z5160,(R (R Z7657 u21 21) u85 85)⟩,⟨(R u32 Z1520 32),Z3041,(R Z5746 u127 127),(R u32 Z1520 32)⟩,⟨Z1924,Z3428,(R (R Z6490 u21 21) u85 85),Z1924⟩⟩⟩,⟨⟨⟨Z146,(R u112 Z2061 112),Z3613,(R Z6777 u68 68)⟩,⟨Z638,(R Z2346 u77 77),(R Z4875 u127 127),(R (R (R Z7337 u21 21) u85 85) u116 116)⟩,⟨Z1317,Z2749,Z5260,Z1317⟩,⟨(R u96 Z1606 96),Z3180,(R Z6030 u70 70),(R u96 Z1606 96)⟩⟩,⟨⟨Z309,Z2145,Z3699,(R (R (R Z6974 u21 21) u70 70) u85 85)⟩,⟨Z737,(R u48 Z2405 48),Z5064,(R (R Z7569 u21 21) u85 85)⟩,⟨Z1404,(R Z2864 u55 55),(R Z5309 u127 127),Z1404⟩,⟨(R u96 Z1656 96),(R u48 (R u32 Z3280 32) 48),(R Z6190 u74 74),(R u96 Z1656 96)⟩⟩,⟨⟨Z478,Z2229,Z3823,(R (R Z7110 u21 21) u85 85)⟩,⟨(R u82 Z920 82),(R u112 Z2474 112),Z5122,(R (R (R Z7637 u21 21) u85 85) u116 116)⟩,⟨(R u96 Z1457 96),Z2959,(R Z5704 u127 127),(R u96 Z1457 96)⟩,⟨Z1822,Z3339,(R (R Z6450 u21 21) u85 85),Z1822⟩⟩,⟨⟨(R Z563 u67 67),(R u112 Z2274 112),Z3878,(R (R Z7200 u74 74) u77 77)⟩,⟨(R u32 Z1215 32),(R u51 (R u49 Z2579 49) 51),Z5183,(R (R (R Z7661 u21 21) u85 85) u116 116)⟩,⟨(R u32 Z1531 32),Z3078,(R Z5813 u127 127),(R u32 Z1531 32)⟩,⟨Z1943,Z3437,Z6574,Z1943⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R u112 Z2073 112),Z3617,(R (R Z6812 u68 68) u116 116)⟩,⟨(R Z644 u9 9),(R u48 Z2351 48),Z4916,(R Z7383 u116 116)⟩,⟨(R Z1356 u74 74),Z2774,Z5264,(R Z1356 u74 74)⟩,⟨(R u32 Z1636 32),Z3189,(R (R (R Z6054 u21 21) u70 70) u85 85),(R u32 Z1636 32)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z2162,Z3706,(R (R Z7038 u74 74) u77 77)⟩,⟨Z749,(R u112 Z2429 112),Z5070,(R (R Z7573 u21 21) u85 85)⟩,⟨Z1409,(R Z2892 u116 116),Z5459,Z1409⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R u112 (R u96 Z3309 96) 112),(R Z6226 u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩,⟨⟨Z518,Z2235,Z3854,(R (R Z7115 u21 21) u85 85)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2478 112),Z5138,(R (R (R Z7645 u21 21) u85 85) u98 98)⟩,⟨Z1499,Z2991,Z5720,Z1499⟩,⟨(R (R Z1894 u33 33) u53 53),Z3394,(R (R Z6464 u21 21) u85 85),(R (R Z1894 u33 33) u53 53)⟩⟩,⟨⟨Z591,(R u112 Z2286 112),Z3882,(R (R (R Z7230 u21 21) u74 74) u85 85)⟩,⟨(R u96 Z1244 96),(R u51 Z2633 51),(R Z5189 u127 127),(R (R Z7671 u21 21) u85 85)⟩,⟨(R u32 Z1535 32),(R Z3104 u116 116),(R Z5859 u127 127),(R u32 Z1535 32)⟩,⟨Z1977,Z3449,(R Z6630 u116 116),Z1977⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u119 Z2020 119),Z3540,(R (R (R Z6736 u21 21) u68 68) u85 85)⟩,⟨Z622,Z2314,Z4757,(R Z7285 u74 74)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u113 Z2712 113),Z5236,(R (R Z7680 u21 21) u85 85)⟩,⟨(R u32 Z1578 32),Z3121,(R Z5871 u127 127),(R u32 Z1578 32)⟩⟩,⟨⟨(R u1 Z207 1),Z2110,Z3635,(R (R (R (R Z6823 u21 21) u68 68) u85 85) u116 116)⟩,⟨Z680,(R u48 Z2363 48),Z5005,(R (R (R (R Z7424 u21 21) u77 77) u85 85) u98 98)⟩,⟨Z1381,(R Z2782 u114 114),Z5280,Z1381⟩,⟨(R u96 Z1646 96),Z3210,Z6134,(R u96 Z1646 96)⟩⟩,⟨⟨Z377,(R (R Z2187 u74 74) u98 98),Z3758,Z7066⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2461 48),Z5091,(R Z7582 u116 116)⟩,⟨(R u96 Z1440 96),(R u113 Z2930 113),Z5601,(R u96 Z1440 96)⟩,⟨(R u51 Z1775 51),Z3325,(R Z6322 u77 77),(R u51 Z1775 51)⟩⟩,⟨⟨Z530,(R u48 Z2249 48),Z3864,Z7155⟩,⟨(R (R Z1040 u68 68) u116 116),(R u112 Z2484 112),Z5145,(R (R Z7653 u21 21) u85 85)⟩,⟨(R (R Z1516 u77 77) u85 85),(R u51 Z3004 51),Z5743,(R (R Z1516 u77 77) u85 85)⟩,⟨(R (R Z1920 u69 69) u97 97),Z3420,(R (R Z6484 u21 21) u85 85),(R (R Z1920 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u48 Z2045 48),Z3561,(R (R (R (R Z6752 u21 21) u68 68) u74 74) u85 85)⟩,⟨Z632,(R Z2343 u77 77),Z4779,(R (R Z7334 u21 21) u85 85)⟩,⟨(R (R Z1305 u73 73) u81 81),(R u113 Z2724 113),Z5253,(R (R Z7687 u21 21) u85 85)⟩,⟨(R u32 Z1582 32),Z3156,(R (R Z5970 u68 68) u77 77),(R u32 Z1582 32)⟩⟩,⟨⟨Z263,(R (R Z2135 u73 73) u97 97),Z3665,(R (R (R (R Z6934 u21 21) u70 70) u77 77) u85 85)⟩,⟨(R (R Z723 u70 70) u74 74),(R u112 Z2377 112),Z5058,(R (R Z7474 u77 77) u116 116)⟩,⟨Z1400,(R (R u119 (R Z2835 u115 115) 119) u127 127),Z5304,Z1400⟩,⟨(R u96 Z1653 96),(R Z3236 u55 55),(R (R Z6176 u74 74) u77 77),(R u96 Z1653 96)⟩⟩,⟨⟨Z471,Z2205,Z3762,(R Z7101 u116 116)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2471 48),Z5110,(R Z7622 u116 116)⟩,⟨(R u96 Z1450 96),(R u113 Z2939 113),(R Z5671 u127 127),(R u96 Z1450 96)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3333,(R Z6348 u77 77),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R Z538 u9 9),(R u48 Z2261 48),Z3874,(R (R (R Z7192 u74 74) u77 77) u98 98)⟩,⟨Z1191,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R Z5164 u127 127),(R (R Z7658 u21 21) u85 85)⟩,⟨(R u32 Z1521 32),(R (R Z3046 u115 115) u127 127),(R Z5749 u127 127),(R u32 Z1521 32)⟩,⟨Z1930,Z3432,(R (R Z6492 u21 21) u85 85),Z1930⟩⟩⟩,⟨⟨⟨Z158,(R u112 Z2064 112),Z3614,(R (R (R Z6783 u68 68) u77 77) u98 98)⟩,⟨(R Z639 u9 9),(R Z2347 u77 77),(R Z4900 u127 127),(R (R Z7342 u21 21) u85 85)⟩,⟨Z1330,Z2763,Z5261,Z1330⟩,⟨(R u32 Z1628 32),Z3181,(R (R Z6034 u70 70) u74 74),(R u32 Z1628 32)⟩⟩,⟨⟨Z346,Z2146,Z3701,(R (R (R Z6975 u21 21) u70 70) u85 85)⟩,⟨Z738,(R u48 Z2407 48),Z5066,(R (R Z7570 u21 21) u85 85)⟩,⟨Z1406,(R Z2865 u55 55),(R Z5362 u127 127),Z1406⟩,⟨(R u96 Z1657 96),(R u48 (R u32 Z3283 32) 48),(R Z6198 u74 74),(R u96 Z1657 96)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z2230,Z3829,(R (R Z7111 u21 21) u85 85)⟩,⟨Z936,(R u112 Z2475 112),Z5127,(R (R Z7638 u21 21) u85 85)⟩,⟨Z1466,Z2984,(R Z5706 u127 127),Z1466⟩,⟨Z1834,Z3359,(R (R (R Z6454 u21 21) u85 85) u98 98),Z1834⟩⟩,⟨⟨Z567,(R u112 Z2279 112),Z3879,(R (R Z7201 u74 74) u77 77)⟩,⟨(R u32 Z1218 32),(R u51 (R u49 Z2589 49) 51),Z5184,(R (R Z7665 u21 21) u85 85)⟩,⟨(R u32 Z1532 32),Z3081,(R Z5816 u127 127),(R u32 Z1532 32)⟩,⟨(R Z1971 u98 98),Z3439,(R Z6578 u116 116),(R Z1971 u98 98)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z2083,Z3618,(R Z6816 u68 68)⟩,⟨Z676,(R u48 Z2352 48),Z4926,(R Z7386 u116 116)⟩,⟨Z1360,Z2775,Z5265,Z1360⟩,⟨(R u32 Z1638 32),Z3193,(R (R Z6078 u70 70) u116 116),(R u32 Z1638 32)⟩⟩,⟨⟨Z359,Z2165,Z3708,(R (R (R Z7041 u21 21) u74 74) u85 85)⟩,⟨(R Z773 u77 77),(R u112 Z2436 112),Z5071,(R (R Z7575 u21 21) u85 85)⟩,⟨(R u32 Z1419 32),(R u113 Z2921 113),(R Z5480 u127 127),(R u32 Z1419 32)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R u112 (R u96 Z3310 96) 112),(R Z6230 u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩⟩,⟨⟨Z519,Z2236,Z3859,(R (R Z7116 u21 21) u85 85)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u112 Z2479 112),Z5139,(R (R (R (R Z7646 u21 21) u85 85) u98 98) u116 116)⟩,⟨Z1505,(R Z2994 u114 114),Z5723,Z1505⟩,⟨(R (R Z1896 u33 33) u53 53),Z3395,(R (R Z6468 u21 21) u85 85),(R (R Z1896 u33 33) u53 53)⟩⟩,⟨⟨(R Z614 u74 74),Z2295,Z3884,(R (R (R Z7231 u21 21) u74 74) u85 85)⟩,⟨(R u96 Z1245 96),(R u51 Z2637 51),Z5203,(R (R (R Z7673 u21 21) u85 85) u116 116)⟩,⟨(R u96 Z1546 96),Z3105,Z5864,(R u96 Z1546 96)⟩,⟨(R u119 Z2009 119),Z3452,Z6646,(R u119 Z2009 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z2021,Z3557,(R (R Z6738 u68 68) u98 98)⟩,⟨Z626,Z2315,Z4761,(R (R Z7320 u21 21) u85 85)⟩,⟨Z1281,(R u113 Z2713 113),Z5240,(R (R Z7681 u21 21) u85 85)⟩,⟨(R u32 Z1579 32),(R Z3152 u127 127),(R Z5879 u70 70),(R u32 Z1579 32)⟩⟩,⟨⟨(R u1 Z212 1),(R Z2130 u97 97),Z3637,(R (R (R Z6827 u21 21) u68 68) u85 85)⟩,⟨Z694,(R u48 Z2364 48),Z5007,(R (R (R Z7425 u21 21) u77 77) u85 85)⟩,⟨Z1388,(R u119 Z2823 119),Z5293,Z1388⟩,⟨(R u96 Z1647 96),(R Z3233 u55 55),Z6142,(R u96 Z1647 96)⟩⟩,⟨⟨Z378,(R (R Z2188 u74 74) u98 98),Z3759,(R (R (R Z7070 u21 21) u77 77) u85 85)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2462 48),Z5097,Z7586⟩,⟨(R u96 Z1444 96),(R u113 Z2933 113),Z5603,(R u96 Z1444 96)⟩,⟨(R u51 Z1785 51),Z3326,(R Z6324 u77 77),(R u51 Z1785 51)⟩⟩,⟨⟨Z531,(R u48 Z2254 48),Z3866,(R Z7158 u116 116)⟩,⟨(R (R Z1145 u70 70) u85 85),(R u112 Z2485 112),Z5146,(R (R (R Z7654 u21 21) u85 85) u116 116)⟩,⟨(R (R Z1517 u77 77) u85 85),Z3029,Z5744,(R (R Z1517 u77 77) u85 85)⟩,⟨(R (R Z1922 u69 69) u97 97),Z3424,(R (R Z6486 u21 21) u85 85),(R (R Z1922 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u48 Z2048 48),Z3564,(R (R (R Z6767 u21 21) u68 68) u85 85)⟩,⟨Z633,(R Z2344 u77 77),(R Z4848 u127 127),(R (R Z7335 u21 21) u85 85)⟩,⟨(R (R Z1306 u73 73) u81 81),Z2734,Z5258,(R (R Z7758 u98 98) u116 116)⟩,⟨(R u96 Z1599 96),(R Z3157 u127 127),(R (R (R Z5982 u21 21) u68 68) u85 85),(R u96 Z1599 96)⟩⟩,⟨⟨Z305,Z2136,Z3670,(R (R (R Z6959 u21 21) u70 70) u85 85)⟩,⟨Z735,(R u112 Z2386 112),Z5060,(R (R Z7477 u77 77) u116 116)⟩,⟨Z1401,(R (R u119 (R Z2838 u115 115) 119) u127 127),Z5305,Z1401⟩,⟨(R u96 Z1654 96),Z3264,(R (R (R Z6186 u21 21) u74 74) u85 85),(R u96 Z1654 96)⟩⟩,⟨⟨Z472,Z2218,Z3763,Z7105⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2472 112),Z5116,(R (R (R Z7633 u21 21) u85 85) u98 98)⟩,⟨(R u96 Z1452 96),Z2946,(R Z5679 u127 127),(R u96 Z1452 96)⟩,⟨Z1818,Z3335,(R (R Z6402 u21 21) u85 85),Z1818⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u112 Z2269 112),Z3875,(R (R (R Z7196 u74 74) u77 77) u116 116)⟩,⟨(R u119 Z1193 119),(R u51 (R u49 Z2577 49) 51),Z5167,(R (R Z7659 u21 21) u85 85)⟩,⟨(R u32 Z1522 32),(R (R Z3051 u115 115) u127 127),(R Z5785 u127 127),(R u32 Z1522 32)⟩,⟨Z1931,Z3433,(R Z6558 u98 98),Z1931⟩⟩⟩,⟨⟨⟨Z159,(R u112 Z2067 112),Z3615,(R (R Z6785 u68 68) u77 77)⟩,⟨(R Z640 u9 9),(R u48 Z2349 48),Z4904,(R (R Z7356 u98 98) u116 116)⟩,⟨(R u82 Z1338 82),Z2764,Z5262,(R u82 Z1338 82)⟩,⟨(R u32 Z1632 32),Z3182,(R (R Z6036 u70 70) u74 74),(R u32 Z1632 32)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z2156,Z3703,(R (R (R (R Z6976 u21 21) u70 70) u85 85) u116 116)⟩,⟨Z739,(R u48 Z2411 48),Z5068,(R (R Z7571 u21 21) u85 85)⟩,⟨Z1407,Z2866,Z5368,Z1407⟩,⟨(R u96 Z1658 96),(R u48 (R u32 Z3284 32) 48),(R Z6206 u74 74),(R u96 Z1658 96)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z2231,Z3830,(R (R (R Z7112 u21 21) u85 85) u116 116)⟩,⟨Z967,(R u112 Z2476 112),Z5133,(R (R (R Z7643 u21 21) u85 85) u98 98)⟩,⟨Z1476,Z2985,(R Z5707 u127 127),Z1476⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),Z3392,(R (R Z6458 u21 21) u85 85),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩⟩,⟨⟨Z588,(R u112 Z2280 112),Z3880,(R (R (R Z7215 u21 21) u74 74) u85 85)⟩,⟨(R u32 Z1221 32),(R u51 (R u49 Z2590 49) 51),Z5185,(R (R Z7666 u21 21) u85 85)⟩,⟨(R u32 Z1533 32),Z3101,(R Z5834 u127 127),(R u32 Z1533 32)⟩,⟨(R (R Z1972 u70 70) u98 98),Z3445,Z6590,(R (R Z1972 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3619,(R (R (R Z6820 u21 21) u68 68) u85 85)⟩,⟨Z677,(R u48 Z2360 48),Z4930,Z7390⟩,⟨Z1374,Z2776,Z5266,Z1374⟩,⟨(R u32 Z1640 32),Z3202,(R Z6084 u70 70),(R u32 Z1640 32)⟩⟩,⟨⟨Z365,(R (R Z2184 u74 74) u98 98),Z3710,(R Z7046 u74 74)⟩,⟨(R Z774 u77 77),(R u48 Z2456 48),(R Z5072 u127 127),(R (R Z7576 u21 21) u85 85)⟩,⟨(R u32 Z1425 32),(R u113 Z2924 113),(R Z5505 u127 127),(R u32 Z1425 32)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3317,(R (R Z6246 u21 21) u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩⟩,⟨⟨Z520,Z2238,Z3860,(R (R Z7117 u21 21) u85 85)⟩,⟨Z989,(R u112 Z2480 112),Z5141,(R (R (R Z7650 u21 21) u85 85) u98 98)⟩,⟨(R (R Z1513 u77 77) u85 85),(R Z2996 u114 114),Z5727,(R (R Z1513 u77 77) u85 85)⟩,⟨(R (R Z1897 u33 33) u53 53),Z3397,(R (R (R Z6470 u21 21) u85 85) u116 116),(R (R Z1897 u33 33) u53 53)⟩⟩,⟨⟨(R Z616 u68 68),Z2305,Z3885,(R (R (R (R Z7232 u21 21) u74 74) u85 85) u116 116)⟩,⟨Z1254,Z2645,Z5211,(R (R (R Z7675 u21 21) u85 85) u116 116)⟩,⟨(R u96 Z1549 96),Z3108,(R Z5865 u127 127),(R u96 Z1549 96)⟩,⟨(R u119 Z2015 119),Z3455,(R Z6656 u116 116),(R u119 Z2015 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u119 Z2022 119),Z3559,(R Z6746 u68 68)⟩,⟨Z627,Z2338,Z4763,(R Z7322 u98 98)⟩,⟨Z1284,(R u119 (R u113 Z2718 113) 119),Z5242,(R (R Z7685 u21 21) u85 85)⟩,⟨(R u32 Z1580 32),(R Z3153 u127 127),Z5951,(R u32 Z1580 32)⟩⟩,⟨⟨Z261,(R (R Z2133 u73 73) u97 97),Z3641,(R (R (R Z6842 u68 68) u98 98) u116 116)⟩,⟨Z697,(R u112 Z2375 112),Z5039,(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116)⟩,⟨Z1395,(R u119 Z2829 119),Z5298,Z1395⟩,⟨(R u96 Z1650 96),Z3234,(R Z6146 u116 116),(R u96 Z1650 96)⟩⟩,⟨⟨Z379,Z2189,Z3760,(R (R Z7095 u21 21) u85 85)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2466 48),Z5100,(R Z7596 u98 98)⟩,⟨(R u96 Z1445 96),(R u113 Z2936 113),(R Z5649 u127 127),(R u96 Z1445 96)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3327,(R (R Z6326 u77 77) u116 116),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩⟩,⟨⟨Z532,(R u48 Z2255 48),Z3868,(R Z7161 u116 116)⟩,⟨(R Z1173 u55 55),(R u112 Z2487 112),(R Z5147 u127 127),(R (R Z7655 u21 21) u85 85)⟩,⟨(R (R Z1518 u77 77) u85 85),Z3035,Z5745,(R (R Z1518 u77 77) u85 85)⟩,⟨(R (R Z1923 u69 69) u97 97),Z3427,(R (R Z6488 u21 21) u85 85),(R (R Z1923 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u48 Z2050 48),Z3572,(R (R Z6769 u68 68) u98 98)⟩,⟨Z634,(R Z2345 u77 77),Z4854,(R (R Z7336 u21 21) u85 85)⟩,⟨Z1307,Z2748,Z5259,(R Z7842 u116 116)⟩,⟨(R u96 Z1600 96),Z3179,(R (R Z6008 u68 68) u116 116),(R u96 Z1600 96)⟩⟩,⟨⟨Z308,Z2144,Z3697,(R (R (R Z6973 u21 21) u70 70) u85 85)⟩,⟨Z736,(R u48 Z2404 48),Z5062,(R (R (R Z7568 u21 21) u85 85) u98 98)⟩,⟨Z1402,(R (R u119 (R Z2839 u115 115) 119) u127 127),(R Z5306 u127 127),Z1402⟩,⟨(R u96 Z1655 96),(R u48 (R u32 Z3274 32) 48),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u96 Z1655 96)⟩⟩,⟨⟨Z475,Z2223,Z3764,(R (R Z7109 u21 21) u85 85)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2473 112),Z5120,(R (R Z7634 u21 21) u85 85)⟩,⟨(R u96 Z1456 96),Z2958,(R Z5692 u127 127),(R u96 Z1456 96)⟩,⟨Z1821,Z3337,Z6442,Z1821⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u112 Z2273 112),Z3876,(R (R Z7197 u74 74) u77 77)⟩,⟨(R u32 Z1209 32),(R u51 (R u49 Z2578 49) 51),Z5173,(R (R Z7660 u21 21) u85 85)⟩,⟨(R u32 Z1523 32),Z3075,Z5809,(R u32 Z1523 32)⟩,⟨Z1937,Z3434,(R Z6566 u98 98),Z1937⟩⟩⟩,⟨⟨⟨Z161,(R u112 Z2071 112),Z3616,(R (R Z6788 u68 68) u77 77)⟩,⟨(R Z643 u9 9),(R u48 Z2350 48),Z4910,(R Z7360 u98 98)⟩,⟨(R u82 Z1342 82),Z2769,Z5263,(R u82 Z1342 82)⟩,⟨(R u32 Z1633 32),Z3184,(R (R Z6044 u70 70) u77 77),(R u32 Z1633 32)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z2159,Z3704,(R (R (R Z6980 u21 21) u70 70) u85 85)⟩,⟨Z740,(R u112 Z2428 112),Z5069,(R (R (R Z7572 u21 21) u85 85) u116 116)⟩,⟨Z1408,(R u119 Z2869 119),(R Z5414 u127 127),Z1408⟩,⟨(R (R Z1733 u33 33) u50 50),(R u112 (R u96 Z3306 96) 112),(R (R Z6210 u74 74) u116 116),(R (R Z1733 u33 33) u50 50)⟩⟩,⟨⟨Z512,Z2232,Z3831,(R (R Z7113 u21 21) u85 85)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u112 Z2477 112),(R Z5137 u127 127),(R (R (R Z7644 u21 21) u85 85) u98 98)⟩,⟨Z1485,Z2988,Z5712,Z1485⟩,⟨Z1871,Z3393,(R (R Z6460 u21 21) u85 85),Z1871⟩⟩,⟨⟨Z590,(R u112 Z2285 112),Z3881,(R (R (R Z7229 u21 21) u74 74) u85 85)⟩,⟨(R u96 Z1232 96),(R u51 (R u49 Z2591 49) 51),(R Z5186 u127 127),(R (R (R Z7667 u21 21) u85 85) u116 116)⟩,⟨(R u32 Z1534 32),(R Z3103 u116 116),(R Z5849 u127 127),(R u32 Z1534 32)⟩,⟨(R (R Z1976 u70 70) u98 98),Z3446,Z6594,(R (R Z1976 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3620,(R (R (R Z6821 u21 21) u68 68) u85 85)⟩,⟨Z678,(R u48 Z2361 48),Z4932,(R (R Z7413 u77 77) u98 98)⟩,⟨Z1376,Z2780,(R Z5267 u127 127),Z1376⟩,⟨(R u32 Z1642 32),Z3207,(R Z6090 u70 70),(R u32 Z1642 32)⟩⟩,⟨⟨Z366,(R Z2185 u74 74),Z3715,(R Z7050 u74 74)⟩,⟨Z777,(R u48 Z2457 48),Z5077,(R (R Z7577 u21 21) u85 85)⟩,⟨(R u32 Z1430 32),(R u113 Z2927 113),Z5537,(R u32 Z1430 32)⟩,⟨Z1765,Z3321,(R (R (R Z6302 u21 21) u77 77) u85 85),Z1765⟩⟩,⟨⟨Z522,Z2240,Z3861,(R Z7135 u98 98)⟩,⟨(R u82 Z1016 82),(R u112 Z2482 112),Z5143,(R (R (R Z7651 u21 21) u85 85) u98 98)⟩,⟨(R Z1514 u85 85),(R Z2997 u114 114),Z5733,(R Z1514 u85 85)⟩,⟨Z1899,Z3399,(R (R (R Z6472 u21 21) u85 85) u116 116),Z1899⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z2312,Z3886,(R (R (R Z7251 u74 74) u98 98) u116 116)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z2648,Z5217,(R (R (R Z7676 u21 21) u85 85) u116 116)⟩,⟨(R u32 Z1575 32),Z3109,Z5866,(R u32 Z1575 32)⟩,⟨Z2016,Z3456,(R Z6666 u116 116),Z2016⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13042 ok13042)
