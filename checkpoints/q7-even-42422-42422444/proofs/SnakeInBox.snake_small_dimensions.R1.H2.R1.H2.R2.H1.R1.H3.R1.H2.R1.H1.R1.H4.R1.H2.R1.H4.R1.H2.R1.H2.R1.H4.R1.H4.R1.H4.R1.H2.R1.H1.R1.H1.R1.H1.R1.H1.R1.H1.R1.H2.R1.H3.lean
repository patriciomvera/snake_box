import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s30757 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3482023) (lf 84669643948058) (lf 286731)) (node (lf 31338833174565) (lf 8855247889082935050268) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291233317385855918146) (lf 10805755926) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 111225898279994892218925104) (lf 9076689873965052117004) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 25840603766799) (lf 783712101566103580) (lf 135251071254566) (lf 25840603766799)) (node (lf 1378133375436873762) (lf 9371927861033094037534) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 117661972979858) (lf 2105418) (lf 117661972979858) (lf 117661972979858)) (node (lf 114852675792889672658419772) (lf 801718806782558222) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10256777044239291973655) (lf 1117002666804314179) (lf 137454926381166) (lf 10256777044239291973655)) (node (lf 12416639129) (lf 9150548929844295155764) (lf 12416639129) (lf 12416639129)) (node (lf 52232909905947) (lf 137449758998632) (lf 52232909905947) (lf 52232909905947)) (node (lf 3440913) (lf 16509747220) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736280084) (lf 7822131139562495524888) (lf 130849266565224) (lf 85837127663781805736280084)) (node (lf 516145) (lf 9127075848) (lf 516145) (lf 516145)) (node (lf 1810641) (lf 9127411720) (lf 1810641) (lf 1810641)) (node (lf 3375425) (lf 891795197376643094) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188989885655154697) (lf 3473785) (lf 14093533220) (lf 1188989885655154697)) (node (lf 59927477723173) (lf 9371864809538799108124) (lf 59927477723173) (lf 59927477723173)) (node (lf 43435743043599) (lf 17248239642) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826975031351) (lf 1107963581577723918) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 113811198828687) (lf 954849988058832926) (lf 1107976775717945382) (lf 113811198828687)) (node (lf 64325524299797) (lf 9371864816135868874792) (lf 64325524299797) (lf 64325524299797)) (node (lf 47834326425623) (lf 16509747233) (lf 47834326425623) (lf 47834326425623)) (node (lf 115457138711704186097745982) (lf 1125977980356329486) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 963870386419859607) (lf 1117024657037197379) (lf 945853786067976242) (lf 963870386419859607)) (node (lf 138001394393243) (lf 9298140900131284402234) (lf 138001394393243) (lf 138001394393243)) (node (lf 1810525) (lf 630578719588712456) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 7785234452) (lf 3408153) (lf 3408153))) (node (node (lf 52228882915343) (lf 7822230218754297856024) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105521) (lf 88520081571852) (lf 2105521) (lf 2105521)) (node (lf 1621361844068098120) (lf 74773770616840) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3539273) (lf 82471157596182) (lf 3539273) (lf 3539273)))) (node (node (node (lf 900812294652559497) (lf 3441023) (lf 108859436351524) (lf 900812294652559497)) (node (lf 131403519221903) (lf 8043555122140730982430) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065200782) (lf 97867339808804) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 66528440295481) (lf 693632412906897422) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 97316511015053) (lf 1134999473396146216) (lf 13288161350) (lf 97316511015053)) (node (lf 65424633159703) (lf 8043618180232095678508) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068487) (lf 108862456283206) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105593) (lf 1071939182068416532) (lf 2105593) (lf 2105593))) (node (node (lf 972878685320454280) (lf 6420169578360718196752) (lf 1071965570348154950) (lf 972878685320454280)) (node (lf 4094009373) (lf 9372026965513663807564) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 9126969352) (lf 16980353229) (lf 16980353229)) (node (lf 3490079) (lf 6567734527049943171094) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627843104910) (lf 9371909843336049639448) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 88520215789582) (lf 1630279) (lf 1630279)) (node (lf 62129722466349) (lf 76972793430028) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342675) (lf 84670180261914) (lf 3342675) (lf 3342675)))) (node (node (node (lf 42334217805837) (lf 783709902542848024) (lf 137447141605412) (lf 42334217805837)) (node (lf 7583703081) (lf 7896044219945569435678) (lf 7583703081) (lf 7583703081)) (node (lf 16174948557) (lf 891803996489564198) (lf 16174948557) (lf 16174948557)) (node (lf 13946306041455445885018) (lf 747675611254013966) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 46731190542357) (lf 954862082686738484) (lf 14093746258) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 9372080991117006307372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973286937) (lf 130852689133642) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 4966350868) (lf 3547567) (lf 3547567))) (node (node (lf 120407060603027) (lf 7379481334988652527632) (lf 7785480266) (lf 120407060603027)) (node (lf 8523341883) (lf 9372081016405773746266) (lf 8523341883) (lf 8523341883)) (node (lf 14967038159) (lf 7305604282303086018568) (lf 14967038159) (lf 14967038159)) (node (lf 3359023) (lf 747680008763654166) (lf 3359023) (lf 3359023))) (node (node (lf 1315075283132653602) (lf 9297870667660967264284) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 99135754527527676485877768) (lf 10804822036) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13503584176538449985582) (lf 91268860657676) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3228003) (lf 7305712378589747757082) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 1107970178648211482) (lf 1204357)) (node (lf 57727112241161) (lf 6863008536317934354460) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 88520753250326) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1153054011731607728) (lf 76973599178764) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 43432789794827) (lf 927827290380328988) (lf 9224173768856100552742) (lf 43432789794827)) (node (lf 102266796671155) (lf 7379481348182792060968) (lf 102266796671155) (lf 102266796671155)) (node (lf 64327135158293) (lf 852001) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067049149) (lf 891790798793261070) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 100615582834835) (lf 1117004865827602499) (lf 891810587720859698) (lf 100615582834835)) (node (lf 16711622837) (lf 9372080995515052818484) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694811) (lf 10805477484) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178773) (lf 945853783786012692) (lf 3178773) (lf 3178773))) (node (node (lf 121506572230797) (lf 9371657641756916432920) (lf 137447141703788) (lf 121506572230797)) (node (lf 1564857) (lf 141296371580936) (lf 1564857) (lf 1564857)) (node (lf 2105561) (lf 130851011411976) (lf 2105561) (lf 2105561)) (node (lf 3506497) (lf 1071939182068842518) (lf 3506497) (lf 3506497)))) (node (node (node (lf 84122371432581) (lf 3219847) (lf 950308) (lf 84122371432581)) (node (lf 11812577420) (lf 8855419025868775440412) (lf 11812577420) (lf 11812577420)) (node (lf 100948774286038799349235726) (lf 141297579540506) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1684415537855774774) (lf 82472901722126) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 927837191354318991) (lf 1116979577060089886) (lf 9076870032243798425638) (lf 927837191354318991)) (node (lf 103366442524850) (lf 9150666016837537234984) (lf 103366442524850) (lf 103366442524850)) (node (lf 119311441748167) (lf 16778272890) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310388927) (lf 1071934784425279502) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 31337759301653) (lf 1135043453861691427) (lf 1071954575231909938) (lf 31337759301653)) (node (lf 138001260109979) (lf 8855365006862502707272) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241820749) (lf 5534662808028219293704) (lf 6241820749) (lf 6241820749)) (node (lf 3522841) (lf 115455969345556) (lf 3522841) (lf 3522841))) (node (node (lf 86440483642843358226989070) (lf 9150395792063801491480) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 614467) (lf 17248124940) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 1107960283043282952) (lf 7449976939) (lf 7449976939)) (node (lf 3260747) (lf 9224443976037650251798) (lf 3260747) (lf 3260747)))) (node (node (node (lf 5033271307) (lf 702640711203520528) (lf 6979928100) (lf 5033271307)) (node (lf 131404458745999) (lf 6862999530218191224862) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965263) (lf 17247584292) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445145505848) (lf 747675606019506190) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7674566190327676371080) (lf 1116987273641295907) (lf 130855172161606) (lf 7674566190327676371080)) (node (lf 101717107957927) (lf 9298077842039919706156) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 108862456528966) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3219847) (lf 10334978068) (lf 3219847) (lf 3219847))) (node (node (lf 50029859676187) (lf 8043483056850111528976) (lf 1071965570750857286) (lf 50029859676187)) (node (lf 12685107373) (lf 9150666037728258162766) (lf 12685107373) (lf 12685107373)) (node (lf 6376087631) (lf 1071931485487005704) (lf 6376087631) (lf 6376087631)) (node (lf 3260709) (lf 693636813235109910) (lf 3260709) (lf 3260709))) (node (node (lf 270365) (lf 6420178592157042720796) (lf 270365) (lf 270365)) (node (lf 1468220762355195970) (lf 10805690382) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 13429788191944845393964) (lf 82472767504396) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3424599) (lf 7305658335394219212826) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9887797121271134789642) (lf 918817891968114712) (lf 137447141638180) (lf 9887797121271134789642)) (node (lf 11879702673) (lf 9297996769550045495326) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 1107976778603741222) (lf 16174948497) (lf 16174948497)) (node (lf 139105067032763) (lf 108861181181966) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1243039678521868309) (lf 1135006070465912884) (lf 137453047332946) (lf 1243039678521868309)) (node (lf 1515577) (lf 9297996778346138517550) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 135250735710282) (lf 16711885015) (lf 16711885015)) (node (lf 3227913) (lf 137447141048340) (lf 3227913) (lf 3227913))) (node (node (lf 120409073901723) (lf 9372080975723843518480) (lf 7785513034) (lf 120409073901723)) (node (lf 8523341855) (lf 9372081032898448162936) (lf 8523341855) (lf 8523341855)) (node (lf 14966972575) (lf 9127100424) (lf 14966972575) (lf 14966972575)) (node (lf 3195187) (lf 10066935830) (lf 3195187) (lf 3195187))) (node (node (lf 30239724216359) (lf 6862945485923151052828) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512009) (lf 2105364) (lf 13490512009) (lf 13490512009)) (node (lf 140203773255855) (lf 108861046964236) (lf 140203773255855) (lf 140203773255855)) (node (lf 3178857) (lf 891797393581326362) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1122437) (lf 3211639) (lf 91266444738596) (lf 1122437)) (node (lf 97318121824393) (lf 7896044218846057807900) (lf 97318121824393) (lf 97318121824393)) (node (lf 12249052440094493458444) (lf 1157560354231730198) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66528305913909) (lf 693632409685622798) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9961593105864873607183) (lf 1080949679992627228) (lf 9076689888258703278118) (lf 9961593105864873607183)) (node (lf 1482805) (lf 7527082322370501181480) (lf 1482805) (lf 1482805)) (node (lf 14832804051) (lf 1319020) (lf 14832804051) (lf 14832804051)) (node (lf 1153060609606779068) (lf 78073110806542) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 118209782161559) (lf 1144027563506122787) (lf 945853783786209330) (lf 118209782161559)) (node (lf 9150418326558640242840) (lf 9371909859828724056118) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 138003542139035) (lf 141304022384748) (lf 138003542139035) (lf 138003542139035)) (node (lf 3293461) (lf 945864778902454292) (lf 3293461) (lf 3293461))) (node (node (lf 990895282853224602) (lf 7379454317788934766616) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548473) (lf 88519813791752) (lf 1548473) (lf 1548473)) (node (lf 9445732885817342951584) (lf 801715505429102600) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211591) (lf 945838392099880982) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110512261111941) (lf 3375485) (lf 97861501337636) (lf 110512261111941)) (node (lf 1433647) (lf 9372026939125384740892) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 141297579884570) (lf 131405666967695) (lf 131405666967695)) (node (lf 140204310192311) (lf 675618016679084046) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 26939175854093) (lf 774711499381112872) (lf 11945984050) (lf 26939175854093)) (node (lf 1499191) (lf 9372080988917983051816) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 97867340251186) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445881518900173848766) (lf 9224480000436622770190) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 31337759285257) (lf 1144052852273938499) (lf 108858631077958) (lf 31337759285257)) (node (lf 1126004373065261210) (lf 9372081006510169096264) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8389369885) (lf 7305550239107557474312) (lf 8389369885) (lf 8389369885)) (node (lf 3277083) (lf 7785480212) (lf 3277083) (lf 3277083))) (node (node (lf 86441664369572614550765582) (lf 9150404799263056248856) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 13758963845) (lf 141296640262156) (lf 13758963845) (lf 13758963845)) (node (lf 7449960523) (lf 1071931485487693832) (lf 7449960523) (lf 7449960523)) (node (lf 3457357) (lf 10335059994) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9597722763) (lf 1080943082922598416) (lf 135247849668644) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 8855247890182446678046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965257) (lf 130852689133604) (lf 7583965257) (lf 7583965257)) (node (lf 1153058410315055288) (lf 78073110495246) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10403111059) (lf 927837185984806947) (lf 14093533258) (lf 10403111059)) (node (lf 100617327796375) (lf 9150539918246993887276) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 108862456627270) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 84669374873620) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 7895918111459421437968) (lf 115455700910154) (lf 50031738740763)) (node (lf 12685058205) (lf 9298239993616737894484) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 82472499068936) (lf 8523604055) (lf 8523604055)) (node (lf 3211559) (lf 891795194289356822) (lf 3211559) (lf 3211559))) (node (node (lf 1319069) (lf 7379409283991684235292) (lf 1319069) (lf 1319069)) (node (lf 13826064583) (lf 88520216100878) (lf 13826064583) (lf 13826064583)) (node (lf 69826572574799) (lf 675616917704327180) (lf 69826572574799) (lf 69826572574799)) (node (lf 3408225) (lf 10335371290) (lf 3408225) (lf 3408225)))) (node (node (node (lf 6346382602072256233604) (lf 1080947480969109528) (lf 97867675353126) (lf 6346382602072256233604)) (node (lf 16174686381) (lf 8855364983772758523934) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157712302146) (lf 11946696754) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1144052860663316666) (lf 9530343438) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10182981059645553180693) (lf 1135007169977540662) (lf 16509747304) (lf 10182981059645553180693)) (node (lf 3825639465) (lf 9372026949020989390894) (lf 3825639465) (lf 3825639465)) (node (lf 14564368537) (lf 10805411944) (lf 14564368537) (lf 14564368537)) (node (lf 3178765) (lf 11945787412) (lf 3178765) (lf 3178765))) (node (node (lf 8043492070650799079562) (lf 6862891440528599253016) (lf 1108016358136594506) (lf 8043492070650799079562)) (node (lf 17114325179) (lf 17247862817) (lf 17114325179) (lf 17114325179)) (node (lf 1056857) (lf 1071931485487136776) (lf 1056857) (lf 1056857)) (node (lf 3359031) (lf 130851950936086) (lf 3359031) (lf 3359031))) (node (node (lf 1324087980348203042) (lf 7822194192156302082076) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 972891882211819656) (lf 10805379092) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1144046262788145326) (lf 9396125708) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3342697) (lf 9224263834251578359834) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 40133852274697) (lf 3342711) (lf 1125991174495322148) (lf 40133852274697)) (node (lf 96768366002312) (lf 9297996768450533867548) (lf 96768366002312) (lf 96768366002312)) (node (lf 120960239378572) (lf 84671052677146) (lf 120960239378572) (lf 120960239378572)) (node (lf 1675407238955171892) (lf 891790796242714638) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 96217938927759) (lf 810734798842003486) (lf 1071947978161864742) (lf 96217938927759)) (node (lf 29140480991253) (lf 9150404808059149271080) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641470535) (lf 17248927854) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827243663423) (lf 78072574181390) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 118209782210711) (lf 1117010363385823267) (lf 97864320106546) (lf 118209782210711)) (node (lf 67623924949019) (lf 9371864826031473524794) (lf 67623924949019) (lf 67623924949019)) (node (lf 1126021967399051474) (lf 137449758998644) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3227927) (lf 115454224449556) (lf 3227927) (lf 3227927))) (node (node (lf 17044242358287) (lf 6641602569237720039448) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 1157503178955145228) (lf 1515697) (lf 1515697)) (node (lf 66528037642313) (lf 891787499989942280) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342663) (lf 1071939182069088278) (lf 3342663) (lf 3342663)))) (node (node (node (lf 756688309946753156) (lf 3506557) (lf 108856617779236) (lf 756688309946753156)) (node (lf 11142328850567662002190) (lf 6862945487022662680606) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 131406606491791) (lf 294945) (lf 131406606491791) (lf 131406606491791)) (node (lf 1144050661371592886) (lf 693632410356760590) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 82209907429036952849072140) (lf 954855485616971816) (lf 130853829984306) (lf 82209907429036952849072140)) (node (lf 34638307680279) (lf 7527082324569524437036) (lf 34638307680279) (lf 34638307680279)) (node (lf 122609976631447) (lf 141299190497330) (lf 122609976631447) (lf 122609976631447)) (node (lf 1056889) (lf 891795194289242132) (lf 1056889) (lf 1056889))) (node (node (lf 828750302635278472) (lf 6420151563962208682000) (lf 1126008766681661510) (lf 828750302635278472)) (node (lf 4094124077) (lf 8855419052257054507084) (lf 4094124077) (lf 4094124077)) (node (lf 14832853149) (lf 675614712372822024) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 7785512980) (lf 3490077) (lf 3490077))) (node (node (lf 122606218043535) (lf 7896134288639582126104) (lf 122606218043535) (lf 122606218043535)) (node (lf 1745101) (lf 88520215658510) (lf 1745101) (lf 1745101)) (node (lf 62129722712109) (lf 639588117866725388) (lf 62129722712109) (lf 62129722712109)) (node (lf 3195219) (lf 945840589646364698) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1155085) (lf 1143993478645571600) (lf 1126015363751493668) (lf 1155085)) (node (lf 3288719377) (lf 9150404802561591132190) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 141304022384676) (lf 14027448521) (lf 14027448521)) (node (lf 69827377979483) (lf 6567788565847425204238) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14161240211) (lf 1135002771931029550) (lf 950346) (lf 14161240211)) (node (lf 135802505322663) (lf 9150666019036560490540) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385289) (lf 115459526115402) (lf 5973385289) (lf 5973385289)) (node (lf 3416479) (lf 91262015537172) (lf 3416479) (lf 3416479))) (node (node (lf 10404369013426366930954) (lf 8043537100045640073232) (lf 1108000964973576266) (lf 10404369013426366930954)) (node (lf 16980091037) (lf 9372026971011221946454) (lf 16980091037) (lf 16980091037)) (node (lf 14967070935) (lf 675614718144200712) (lf 14967070935) (lf 14967070935)) (node (lf 3326247) (lf 82471157006358) (lf 3326247) (lf 3326247))) (node (node (lf 319523) (lf 7895918118056491204636) (lf 319523) (lf 319523)) (node (lf 57730333745223) (lf 141296774578190) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438094895) (lf 9395535884) (lf 69826438094895) (lf 69826438094895)) (node (lf 3514795) (lf 130852219371546) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7527046286980775231620) (lf 1134990677303123992) (lf 11140923430) (lf 7527046286980775231620)) (node (lf 1466419) (lf 9371909846634584522782) (lf 1466419) (lf 1466419)) (node (lf 120410819158163) (lf 17248600134) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727732084845) (lf 137448483930126) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 47832447000599) (lf 1116994970222878778) (lf 16509747308) (lf 47832447000599)) (node (lf 8120639529) (lf 7822338320538517733428) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 10805477480) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 851988) (lf 3162383) (lf 3162383))) (node (node (lf 8043618172539877081226) (lf 6198817661073102192664) (lf 115455969525842) (lf 8043618172539877081226)) (node (lf 17114325167) (lf 141296371138568) (lf 17114325167) (lf 17114325167)) (node (lf 1827025) (lf 9076545756577952743432) (lf 1827025) (lf 1827025)) (node (lf 3391803) (lf 7748434234160559046678) (lf 3391803) (lf 3391803))) (node (node (lf 12215189671) (lf 8043564128240474112028) (lf 12215189671) (lf 12215189671)) (node (lf 58829979639883) (lf 17247928340) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856913457) (lf 137448349712396) (lf 62129856913457) (lf 62129856913457)) (node (lf 3244399) (lf 1107970178647932954) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 548875) (lf 3506545) (lf 84670180818970) (lf 548875)) (node (lf 22542605918217) (lf 9150395794262824747036) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 17248206870) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507191877809) (lf 945832893065281548) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 43432789811215) (lf 810733699330375708) (lf 137450094542886) (lf 43432789811215)) (node (lf 102816619602099) (lf 9372026940224896368670) (lf 102816619602099) (lf 102816619602099)) (node (lf 119860996235410) (lf 14093533217) (lf 119860996235410) (lf 119860996235410)) (node (lf 114852675792889672658288700) (lf 9076599803072016171022) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1252047979033067543) (lf 1135017065582231619) (lf 16509747316) (lf 1252047979033067543)) (node (lf 16711622839) (lf 9150666023434607001652) (lf 16711622839) (lf 16711622839)) (node (lf 67626341195803) (lf 141304022384744) (lf 67626341195803) (lf 67626341195803)) (node (lf 3457297) (lf 16778215444) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280076) (lf 7895918115857467949080) (lf 7785513064) (lf 85837127663781805736280076)) (node (lf 1056831) (lf 10805641224) (lf 1056831) (lf 1056831)) (node (lf 2105565) (lf 115457848393736) (lf 2105565) (lf 2105565)) (node (lf 3408193) (lf 945838390623420438) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188989886728896521) (lf 3506553) (lf 852004) (lf 1188989886728896521)) (node (lf 59926403915789) (lf 8043708243428550230044) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556239) (lf 891801247240732698) (lf 61028197556239) (lf 61028197556239)) (node (lf 1684415537923154006) (lf 5682272792713718054926) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 783713206245908618) (lf 1080950779503992862) (lf 1125991174495862822) (lf 783713206245908618)) (node (lf 64324987297813) (lf 8855364989270316662824) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003799) (lf 17248993398) (lf 65426781003799) (lf 65426781003799)) (node (lf 115457138711701987074490430) (lf 1071934784022609934) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 963870386419851410) (lf 1135039055815114819) (lf 9224317890641246437426) (lf 963870386419851410)) (node (lf 105015911276699) (lf 9371927876426256826426) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869901) (lf 630578721601978376) (lf 6241869901) (lf 6241869901)) (node (lf 3424537) (lf 135247849668628) (lf 3424537) (lf 3424537))) (node (node (lf 52231030431771) (lf 7896017195049270280216) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105505) (lf 141296639705100) (lf 2105505) (lf 2105505)) (node (lf 1621361844068098088) (lf 74774039052296) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3162443) (lf 1107967979624955926) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138699) (lf 3506559) (lf 1107994367903711268) (lf 1138699)) (node (lf 105015105872015) (lf 6715398556030482104350) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125265038) (lf 141299189956644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528306077785) (lf 7748326143371455447054) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 114908697059465) (lf 819749694678155308) (lf 115462009143366) (lf 114908697059465)) (node (lf 93694038668630720082395158) (lf 7600977387255553949740) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068439) (lf 108860308799558) (lf 135804653068439) (lf 135804653068439)) (node (lf 2105585) (lf 82471156891668) (lf 2105585) (lf 2105585))) (node (node (lf 1269787) (lf 6641530507245635469328) (lf 108859436630086) (lf 1269787)) (node (lf 8389107757) (lf 9372062994310682837068) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 891787497707831304) (lf 16980353181) (lf 16980353181)) (node (lf 3178789) (lf 7305604289999667413014) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627843072142) (lf 9372026936926361485336) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 47834058006599) (lf 141296773922830) (lf 47834058006599) (lf 47834058006599)) (node (lf 68726792233005) (lf 76973598736396) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391829) (lf 1107970178647621658) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9887652997286160605194) (lf 810731500307120152) (lf 130849266565156) (lf 9887652997286160605194)) (node (lf 7583703057) (lf 8043618172535514284062) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 91270270484518) (lf 14027432081) (lf 14027432081)) (node (lf 13946297033705294348346) (lf 9076545759876487626766) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 46732801155093) (lf 981883680853491747) (lf 130855977467986) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 7600878309163263246382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901657) (lf 141303216980042) (lf 8120901657) (lf 8120901657)) (node (lf 3383707) (lf 6979616788) (lf 3383707) (lf 3383707))) (node (node (lf 102814874558603) (lf 8043618164838932889616) (lf 135247849914442) (lf 102814874558603)) (node (lf 4228309023) (lf 9298276037806919712880) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 693629116385280008) (lf 17114587351) (lf 17114587351)) (node (lf 3457327) (lf 8781397859094644441110) (lf 3457327) (lf 3457327))) (node (node (lf 1315079681179164706) (lf 9371657643955939688476) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 12101532535098593320968) (lf 17247272980) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 140203907735759) (lf 7305658327697637818380) (lf 140203907735759) (lf 140203907735759)) (node (lf 3260771) (lf 801725401033752602) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204363) (lf 3309941) (lf 11140382756) (lf 1204363)) (node (lf 57727112224777) (lf 8043600157037493141532) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 1071945232067444758) (lf 1679437) (lf 1679437)) (node (lf 140753663295664) (lf 1107962482066538508) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 43433863536651) (lf 954848888546943004) (lf 891803990651093030) (lf 43433863536651)) (node (lf 100067639189650) (lf 8855220874082240544808) (lf 100067639189650) (lf 100067639189650)) (node (lf 12544200349672429731860) (lf 1056872) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140754468946140) (lf 891790799330131982) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 118207768879251) (lf 1135019264605519939) (lf 7748524321546269409330) (lf 118207768879251)) (node (lf 12416524441) (lf 8043618185729653817398) (lf 12416524441) (lf 12416524441)) (node (lf 67626072629275) (lf 17247928428) (lf 67626072629275) (lf 67626072629275)) (node (lf 3195157) (lf 97863514603540) (lf 3195157) (lf 3195157))) (node (node (lf 121508719730843) (lf 6420223625954293252120) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564849) (lf 88519813693448) (lf 1564849) (lf 1564849)) (node (lf 1777825) (lf 9127755784) (lf 1777825) (lf 1777825)) (node (lf 3522881) (lf 82471157317654) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92918464454789) (lf 3244411) (lf 16509747236) (lf 92918464454789)) (node (lf 103365905588364) (lf 9150566931048665137180) (lf 103365905588364) (lf 103365905588364)) (node (lf 100949364644900102929432590) (lf 88521021653018) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140204444672215) (lf 6567716508253387145230) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 927837191354310794) (lf 1134993975838007326) (lf 1107976775718043686) (lf 927837191354310794)) (node (lf 12349513906) (lf 9298239969427482083368) (lf 12349513906) (lf 12349513906)) (node (lf 135804250415315) (lf 17249026170) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445881521099734106334) (lf 9224443971639603740686) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 48929945346069) (lf 1135043453861691459) (lf 97864320385074) (lf 48929945346069)) (node (lf 855787295844221082) (lf 9150512912042392404040) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8389369941) (lf 6124958618387998687240) (lf 8389369941) (lf 8389369941)) (node (lf 3162395) (lf 115456506216468) (lf 3162395) (lf 3162395))) (node (node (lf 86441664234464075638292494) (lf 9297969744653746339864) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 680003) (lf 801729253753634828) (lf 680003) (lf 680003)) (node (lf 8255283307) (lf 1125974681821200392) (lf 8255283307) (lf 8255283307)) (node (lf 3293515) (lf 1125982378402938902) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1812062219) (lf 810727102260609040) (lf 7248363556) (lf 1812062219)) (node (lf 855780697969049742) (lf 7822230222052832739358) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465169) (lf 10805379108) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955257345633878072) (lf 9529753614) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7674638256168252850316) (lf 1116987273641484332) (lf 13288505414) (lf 7674638256168252850316)) (node (lf 101717107859607) (lf 9371864818334892130348) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 141300532576326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227907) (lf 891797393312530452) (lf 3227907) (lf 3227907))) (node (node (lf 50029725442059) (lf 6198817656675055681552) (lf 9076870049835984470086) (lf 50029725442059)) (node (lf 12685107357) (lf 9298239990318203011150) (lf 12685107357) (lf 12685107357)) (node (lf 8523604059) (lf 1107960283042840584) (lf 8523604059) (lf 8523604059)) (node (lf 3309861) (lf 693636813771980822) (lf 3309861) (lf 3309861))) (node (node (lf 270361) (lf 6641539521041959993372) (lf 270361) (lf 270361)) (node (lf 1468220762757849154) (lf 17248141326) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1957999) (lf 6567716507153875517452) (lf 1957999) (lf 1957999)) (node (lf 3539287) (lf 8781397861293667696666) (lf 3539287) (lf 3539287)))) (node (node (node (lf 95117487743115) (lf 954846689523687448) (lf 130849669234724) (lf 95117487743115)) (node (lf 16174686383) (lf 9371783745845017919518) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 1125991177113255974) (lf 1728595) (lf 1728595)) (node (lf 140204578660539) (lf 9530064910) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10182981059645553180693) (lf 900819985864613942) (lf 884840) (lf 10182981059645553180693)) (node (lf 3825655849) (lf 9371783754641110941742) (lf 3825655849) (lf 3825655849)) (node (lf 14564384921) (lf 141303753916490) (lf 14564384921) (lf 14564384921)) (node (lf 3260681) (lf 11140382740) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868947) (lf 5829873772398985314328) (lf 135247849947210) (lf 120409073868947)) (node (lf 12819325111) (lf 88520216551438) (lf 12819325111) (lf 12819325111)) (node (lf 17114587295) (lf 74771757039624) (lf 17114587295) (lf 17114587295)) (node (lf 3277107) (lf 115458787917846) (lf 3277107) (lf 3277107))) (node (node (lf 10846928735012546469922) (lf 8855193845887406506012) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 119310502125705) (lf 97867339808788) (lf 119310502125705) (lf 119310502125705)) (node (lf 139654084813006) (lf 9395847180) (lf 139654084813006) (lf 139654084813006)) (node (lf 3211625) (lf 7748524308352129875994) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1155205) (lf 3252619) (lf 91266713174052) (lf 1155205)) (node (lf 101716168335497) (lf 8043618171436002656284) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249124504285802504204) (lf 1125988427595989014) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68727329169461) (lf 747675606019375118) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9961593105864873598986) (lf 1116978477548199964) (lf 9224263840848648126502) (lf 9961593105864873598986)) (node (lf 31339638579237) (lf 7822230227550390878248) (lf 31339638579237) (lf 31339638579237)) (node (lf 120960776315090) (lf 2105452) (lf 120960776315090) (lf 120960776315090)) (node (lf 140754468700348) (lf 1107963581578166286) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 100615985488019) (lf 1080980466318344259) (lf 97863514800178) (lf 100615985488019)) (node (lf 1531963) (lf 9372062982216054931510) (lf 1531963) (lf 1531963)) (node (lf 138003676356819) (lf 130852689182830) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326229) (lf 108858631045140) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615939724) (lf 7895963151853741735960) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548465) (lf 141296371925000) (lf 1548465) (lf 1548465)) (node (lf 876611) (lf 8781451894593591590920) (lf 876611) (lf 876611)) (node (lf 3227975) (lf 945838392368316438) (lf 3227975) (lf 3227975)))) (node (node (node (lf 92919001391241) (lf 3391869) (lf 945853783786012708) (lf 92919001391241)) (node (lf 34637770711055) (lf 9372080982320913285148) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491847) (lf 1107974029354909722) (lf 131406606491847) (lf 131406606491847)) (node (lf 139654621749462) (lf 8781325797102559870990) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 44531361898509) (lf 783718698635870248) (lf 115460666966066) (lf 44531361898509)) (node (lf 31339772796967) (lf 7600842279266732589100) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 97867340283954) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105473) (lf 693636807732150292) (lf 2105473) (lf 2105473))) (node (node (lf 84628054252200188107210772) (lf 5756068777307456864272) (lf 108858899513414) (lf 84628054252200188107210772)) (node (lf 1126003273486450842) (lf 8855365009061525962828) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14832853205) (lf 639585918843469832) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 135247849914388) (lf 3293467) (lf 3293467))) (node (node (lf 87421577519247) (lf 9371765728147973521432) (lf 87421577519247) (lf 87421577519247)) (node (lf 1745097) (lf 141296640294924) (lf 1745097) (lf 1745097)) (node (lf 8255266891) (lf 1107960283043528712) (lf 8255266891) (lf 8255266891)) (node (lf 3359055) (lf 801725399423025178) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10403029131) (lf 1080943082922860560) (lf 137447141359652) (lf 10403029131)) (node (lf 1450033) (lf 6863008537417445982238) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 10805477412) (lf 5436416017) (lf 5436416017)) (node (lf 140754200232120) (lf 1107963581577854990) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 12013723795) (lf 954858784151855150) (lf 852042) (lf 12013723795)) (node (lf 135801968418983) (lf 9298113870836938735660) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401673) (lf 1107994370789785670) (lf 5973401673) (lf 5973401673)) (node (lf 3318163) (lf 84669643309076) (lf 3318163) (lf 3318163))) (node (node (lf 50031738707979) (lf 8043492064049366286352) (lf 115455969345610) (lf 50031738707979)) (node (lf 16980091061) (lf 9372026969911710318676) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 675614715862499336) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 82468338434070) (lf 3227943) (lf 3227943))) (node (node (lf 1319065) (lf 7526983236581629083676) (lf 1319065) (lf 1319065)) (node (lf 14362935495) (lf 141296774479886) (lf 14362935495) (lf 14362935495)) (node (lf 69826572574767) (lf 84671790792716) (lf 69826572574767) (lf 69826572574767)) (node (lf 3440993) (lf 115459056353306) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7526974222789667537028) (lf 1080947480969371672) (lf 108862791794726) (lf 7526974222789667537028)) (node (lf 11879653521) (lf 8043735266125826129950) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846519874) (lf 17248436274) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 138555311210682) (lf 130851414065166) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1237015) (lf 1080966172666970147) (lf 16778215528) (lf 1237015)) (node (lf 3825639449) (lf 9371765743541136310324) (lf 3825639449) (lf 3825639449)) (node (lf 16711885001) (lf 17247862888) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 13288128532) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539944263826) (lf 8043483061248158040088) (lf 135247850012746) (lf 8043618172539944263826)) (node (lf 12819292319) (lf 725156514947497992) (lf 12819292319) (lf 12819292319)) (node (lf 106390194915959185433296928) (lf 1125974681820889096) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424567) (lf 10067279894) (lf 3424567) (lf 3424567))) (node (node (lf 100617059377319) (lf 9297933718055750565916) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081294923) (lf 17247830036) (lf 50033081294923) (lf 50033081294923)) (node (lf 139654017433774) (lf 130851279847436) (lf 139654017433774) (lf 139654017433774)) (node (lf 3178861) (lf 945840589646675994) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 40134926016521) (lf 3408249) (lf 11945787428) (lf 40134926016521)) (node (lf 101166412513416) (lf 9371783744745506291740) (lf 101166412513416) (lf 101166412513416)) (node (lf 1695823) (lf 1157516374034399258) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 78070291791886) (lf 2023543) (lf 2023543))) (node (node (lf 113810124972175) (lf 837756396606275614) (lf 945847188461338662) (lf 113810124972175)) (node (lf 64324987412517) (lf 8043618178033072422952) (lf 64324987412517) (lf 64324987412517)) (node (lf 65427317907539) (lf 950305) (lf 65427317907539) (lf 65427317907539)) (node (lf 69826975227967) (lf 1071934784022577166) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 819742003801809042) (lf 1117010363385823299) (lf 1107983372787466290) (lf 819742003801809042)) (node (lf 11585104751533025091610) (lf 8043744288718243676218) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 999920078253867162) (lf 141304022384756) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277079) (lf 6979928084) (lf 3277079) (lf 3277079))) (node (node (lf 34636696870935) (lf 7822194189957278826520) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 141296639574028) (lf 1515681) (lf 1515681)) (node (lf 66528037642281) (lf 891787500258377736) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424585) (lf 82471157563414) (lf 3424585) (lf 3424585)))) (node (node (node (lf 900803498022609028) (lf 3539325) (lf 945864778902454308) (lf 900803498022609028)) (node (lf 91277957943850287122137102) (lf 7895963155152276619294) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978771065200838) (lf 1318948) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 139654554370230) (lf 6125012664882062114830) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 82209907429036952849072136) (lf 1080956277062172707) (lf 11946328114) (lf 82209907429036952849072136)) (node (lf 30239992635415) (lf 7822230229749414133804) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 1107983375673507890) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056881) (lf 82468338319380) (lf 1056881) (lf 1056881))) (node (node (lf 972865490711134344) (lf 7895891089861657165840) (lf 945864780378947654) (lf 972865490711134344)) (node (lf 4094124061) (lf 9371927886321861476428) (lf 4094124061) (lf 4094124061)) (node (lf 14832804045) (lf 693629111150739464) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 135247850012692) (lf 3522845) (lf 3522845))) (node (node (lf 7010483411371519295630) (lf 7896161310237346398232) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14295867525) (lf 141296773791758) (lf 14295867525) (lf 14295867525)) (node (lf 68726792478765) (lf 8781289767206029213708) (lf 68726792478765) (lf 68726792478765)) (node (lf 3227987) (lf 84669374955546) (lf 3227987) (lf 3227987)))) (node (node (node (lf 24740957921293) (lf 756688304778575896) (lf 7248609316) (lf 24740957921293)) (node (lf 3288703017) (lf 9371765731446508404766) (lf 3288703017) (lf 3288703017)) (node (lf 16174948559) (lf 11140382753) (lf 16174948559) (lf 16174948559)) (node (lf 69827377979451) (lf 747675608435441678) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14161436819) (lf 1144009971319816227) (lf 16509747274) (lf 14161436819)) (node (lf 135801968320663) (lf 9298239971626505338924) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901717) (lf 115457378631754) (lf 8120901717) (lf 8120901717)) (node (lf 3449251) (lf 294932) (lf 3449251) (lf 3449251))) (node (node (lf 10404369013426501148682) (lf 6420241635954756255760) (lf 1126015363751493706) (lf 10404369013426501148682)) (node (lf 4228341815) (lf 9372081014206750490710) (lf 4228341815) (lf 4228341815)) (node (lf 14967070927) (lf 675614718681071624) (lf 14967070927) (lf 14967070927)) (node (lf 3424553) (lf 1125982378402283542) (lf 3424553) (lf 3424553))) (node (node (lf 417827) (lf 8043492070646436053020) (lf 417827) (lf 417827)) (node (lf 57729259986953) (lf 1107963582316724238) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503584177088541573198) (lf 76970780295180) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3539297) (lf 10335715354) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7527046286980976582788) (lf 1143997876692082712) (lf 11140956198) (lf 7527046286980976582788)) (node (lf 32439284441139) (lf 8855419026968287068190) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953375891) (lf 606241) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727732084797) (lf 801718803963985934) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 47832447049751) (lf 1135009369000796218) (lf 16778215532) (lf 47832447049751)) (node (lf 8120639513) (lf 9371864822732938641460) (lf 8120639513) (lf 8120639513)) (node (lf 51133398212635) (lf 17247928424) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211535) (lf 884756) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 6420178589958019465240) (lf 115456506429522) (lf 1286173)) (node (lf 17114325151) (lf 725164211529007112) (lf 17114325151) (lf 17114325151)) (node (lf 2105567) (lf 9224119709167897591816) (lf 2105567) (lf 2105567)) (node (lf 3473723) (lf 801723204292198422) (lf 3473723) (lf 3473723))) (node (node (lf 12215238823) (lf 6862999529118679597084) (lf 12215238823) (lf 12215238823)) (node (lf 50033081278475) (lf 135250735710228) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722695761) (lf 7748434228663000907788) (lf 62129722695761) (lf 62129722695761)) (node (lf 3285391) (lf 945840591123136538) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 141841429446666) (lf 3539313) (lf 1107970178648178714) (lf 141841429446666)) (node (lf 57727112241189) (lf 9297969746852769595420) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291179273090748661770) (lf 88520753217558) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140753663541456) (lf 76972793872396) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 43433863553039) (lf 837755297094647836) (lf 801732000116785190) (lf 43433863553039)) (node (lf 100617462112403) (lf 9372080983420424912926) (lf 100617462112403) (lf 100617462112403)) (node (lf 119861130453138) (lf 14094180434) (lf 119861130453138) (lf 119861130453138)) (node (lf 114852675792889672121417788) (lf 891790796511559694) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1252047979033116695) (lf 1144024264971190339) (lf 16778215540) (lf 1252047979033116695)) (node (lf 12416622761) (lf 9298239976024551850036) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694859) (lf 130850541650028) (lf 67626072694859) (lf 67626072694859)) (node (lf 3490065) (lf 891810587452260372) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736230924) (lf 8043492068447412797464) (lf 130849669234796) (lf 85837127663781805736230924)) (node (lf 96718788214909369626001440) (lf 801729253485199368) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810593) (lf 9127657480) (lf 1810593) (lf 1810593)) (node (lf 3440961) (lf 82470352011286) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188989886728962057) (lf 3539321) (lf 884772) (lf 1188989886728962057)) (node (lf 11068532865974057410572) (lf 8043735265026314502172) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 61028197523471) (lf 1157533966220705818) (lf 61028197523471) (lf 61028197523471)) (node (lf 1684415537923153974) (lf 675618011847245838) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 927828394321764490) (lf 1080950779504255006) (lf 91267250618406) (lf 927828394321764490)) (node (lf 103366442524850) (lf 9150512894450206359592) (lf 103366442524850) (lf 103366442524850)) (node (lf 65426780905495) (lf 16778215457) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578889967) (lf 78073111085070) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1253401) (lf 1144046255204073507) (lf 97863783481394) (lf 1253401)) (node (lf 138001528610995) (lf 9372026955618059157562) (lf 138001528610995) (lf 138001528610995)) (node (lf 8389369947) (lf 630578722407284744) (lf 8389369947) (lf 8389369947)) (node (lf 3473689) (lf 137447141359636) (lf 3473689) (lf 3473689))) (node (node (lf 34636696838159) (lf 8043591147639215128600) (lf 34636696838159) (lf 34636696838159)) (node (lf 9445588753034933305504) (lf 9395511308) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621357445551554600) (lf 1071931485487448072) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3195211) (lf 1071939182471790614) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1006739467) (lf 3539327) (lf 1126008766681628708) (lf 1006739467)) (node (lf 131404458746023) (lf 7895990176750040891422) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071978770998018190) (lf 108862456250404) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528306077753) (lf 693632415188598798) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 114908697043081) (lf 1080958476085461027) (lf 13288407110) (lf 114908697043081)) (node (lf 93696104730989123407855654) (lf 8855355984270085161004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 141300532330566) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 1107967979624251412) (lf 3162371) (lf 3162371))) (node (node (lf 17044376608779) (lf 6862891436130552741904) (lf 1107994367903989830) (lf 17044376608779)) (node (lf 8389107741) (lf 9372081008709192351820) (lf 8389107741) (lf 8389107741)) (node (lf 9298154428528259072156) (lf 74771756908552) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3195173) (lf 7748326147769501958166) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 9372080980121890029592) (lf 1318945) (lf 1318945)) (node (lf 12027664488512367419458) (lf 1157516373229092878) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 13429788193594314407980) (lf 1107962482066096140) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3424597) (lf 1125984577425539098) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9887797112474236461066) (lf 837753097467224088) (lf 7785512996) (lf 9887797112474236461066)) (node (lf 11879702701) (lf 8855274911780210950174) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 1071947981584711718) (lf 16174948553) (lf 16174948553)) (node (lf 13946306040904549089338) (lf 9224119712466432475150) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 46732801187861) (lf 1080962874132160564) (lf 14093811794) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 7896026214343152943150) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384981) (lf 10805477450) (lf 14564384981) (lf 14564384981)) (node (lf 3178761) (lf 7248052244) (lf 3178761) (lf 3178761))) (node (node (lf 120409073885339) (lf 9371864802941729341456) (lf 137447141605450) (lf 120409073885339)) (node (lf 8523341879) (lf 9372063014101892137072) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 693629116653715464) (lf 14967038111) (lf 14967038111)) (node (lf 3506479) (lf 97866601611286) (lf 3506479) (lf 3506479))) (node (node (lf 1315079681447600162) (lf 6641584557038233780252) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 14027399367) (lf 270356) (lf 14027399367) (lf 14027399367)) (node (lf 140203907735727) (lf 747674508923813900) (lf 140203907735727) (lf 140203907735727)) (node (lf 3309923) (lf 7748434236359582302234) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 9799024772) (lf 3342709) (lf 91264431472676) (lf 9799024772)) (node (lf 89462576903014139050622984) (lf 7379535384781250838556) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 59928820162635) (lf 88520753315862) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727597867093) (lf 1107962482066784268) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 43433863667727) (lf 963856087936163868) (lf 7748524314949199642662) (lf 43433863667727)) (node (lf 102266662445202) (lf 9150368779262130241576) (lf 102266662445202) (lf 102266662445202)) (node (lf 102762974726248130400632852) (lf 2105448) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754468946108) (lf 945833992576909326) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 100615985504407) (lf 1080977167783411747) (lf 891810589734125618) (lf 100615985504407)) (node (lf 16711622825) (lf 8855401025763917086774) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139091) (lf 135250735710316) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227925) (lf 97863783038996) (lf 3227925) (lf 3227925))) (node (node (lf 121508719730829) (lf 6641584554839210524696) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564833) (lf 88519813726216) (lf 1564833) (lf 1564833)) (node (lf 2105553) (lf 135249057988616) (lf 2105553) (lf 2105553)) (node (lf 3547567) (lf 1107967979624677398) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001325701) (lf 3277179) (lf 16778215460) (lf 92919001325701)) (node (lf 12617883788) (lf 9298140883638609985564) (lf 12617883788) (lf 12617883788)) (node (lf 131405666967751) (lf 141297579786266) (lf 131405666967751) (lf 131405666967751)) (node (lf 140204444672183) (lf 675618014397382670) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1187857) (lf 1144001175226703902) (lf 1125991174495961126) (lf 1187857)) (node (lf 12617949362) (lf 9372026945722454507560) (lf 12617949362) (lf 12617949362)) (node (lf 119311441748119) (lf 891810593559330866) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445881521099733975230) (lf 1107963581578510350) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 31337759301641) (lf 1144050653250650147) (lf 9224443991430813040690) (lf 31337759301641)) (node (lf 1126004373065261234) (lf 9298239987019668127816) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241820701) (lf 78074452492296) (lf 6241820701) (lf 6241820701)) (node (lf 3195163) (lf 7248609300) (lf 3195163) (lf 3195163))) (node (node (lf 86441664369572614550798358) (lf 7896026202248525037592) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14295867593) (lf 1157533965281181708) (lf 14295867593) (lf 14295867593)) (node (lf 7315742795) (lf 945830695518486536) (lf 7315742795) (lf 7315742795)) (node (lf 3342667) (lf 9224480004834669281302) (lf 3342667) (lf 3342667)))) (node (node (node (lf 5033287691) (lf 900799095143686160) (lf 130849266286628) (lf 5033287691)) (node (lf 1071961176731410598) (lf 7896017198347805163550) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436448841) (lf 17247830052) (lf 5436448841) (lf 5436448841)) (node (lf 140754200477912) (lf 78070291922958) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 7674638256168252850312) (lf 1135001672419401772) (lf 135253218738246) (lf 7674638256168252850312)) (node (lf 135802102669463) (lf 8855364991469339918380) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 108862456561734) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3252619) (lf 84667361607700) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 6346391609265000529936) (lf 1107994367904088134) (lf 50031738724379)) (node (lf 16980091067) (lf 9372026966613175435342) (lf 16980091067) (lf 16980091067)) (node (lf 6376087583) (lf 5682272789415183171592) (lf 6376087583) (lf 6376087583)) (node (lf 3326245) (lf 10066624534) (lf 3326245) (lf 3326245))) (node (node (lf 270353) (lf 6715326497336932417564) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 801718807654973454) (lf 118211393167559) (lf 118211393167559)) (node (lf 69826572574827) (lf 675616914885754892) (lf 69826572574827) (lf 69826572574827)) (node (lf 3318163) (lf 97866870046746) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112709673787531) (lf 954846689523949592) (lf 1126030756914511908) (lf 112709673787531)) (node (lf 11879686313) (lf 8043699237328807100446) (lf 11879686313) (lf 11879686313)) (node (lf 12470404365078758056002) (lf 1157562554328760358) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 139654890217690) (lf 115458251046926) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 1243039680132481045) (lf 981884780365135907) (lf 15972810856) (lf 1243039680132481045)) (node (lf 3825655833) (lf 9298086850338686091310) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 141304022384714) (lf 14564368585) (lf 14564368585)) (node (lf 3293449) (lf 91266444738580) (lf 3293449) (lf 3293449))) (node (node (lf 120409073868939) (lf 6346382606463792283672) (lf 137447141638218) (lf 120409073868939)) (node (lf 12819325103) (lf 1319041) (lf 12819325103) (lf 12819325103)) (node (lf 778329) (lf 945830694041714696) (lf 778329) (lf 778329)) (node (lf 3309875) (lf 10067181590) (lf 3309875) (lf 3309875))) (node (node (lf 1324083581899038754) (lf 6641602571436743295004) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 14027399305) (lf 141299189956628) (lf 14027399305) (lf 14027399305)) (node (lf 139654084812974) (lf 115458116829196) (lf 139654084812974) (lf 139654084812974)) (node (lf 3260777) (lf 891797395594592282) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1122313) (lf 3277175) (lf 1071947978161569828) (lf 1122313)) (node (lf 828759099802173576) (lf 8855274910680699322396) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027432077) (lf 84664811528218) (lf 14027432077) (lf 14027432077)) (node (lf 1675407239156768820) (lf 9529622542) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 96216999387275) (lf 1116978477548462108) (lf 91266445033510) (lf 96216999387275)) (node (lf 33538661834789) (lf 8855247895680004816936) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 15972810785) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 1125977980356083726) (lf 2089087) (lf 2089087))) (node (node (lf 118208171532435) (lf 1117009263874179139) (lf 97863783235634) (lf 118208171532435)) (node (lf 67624059232283) (lf 9372080996614564446262) (lf 67624059232283) (lf 67624059232283)) (node (lf 122610245066907) (lf 1108016361022341230) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 108858899480596) (lf 3162391) (lf 3162391))) (node (node (lf 990895282853224588) (lf 8855193843688383250456) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548449) (lf 1157560353292206088) (lf 1548449) (lf 1548449)) (node (lf 876579) (lf 891787497976676360) (lf 876579) (lf 876579)) (node (lf 3260743) (lf 945838392905187350) (lf 3260743) (lf 3260743)))) (node (node (node (lf 110512261177481) (lf 3416479) (lf 97863783039012) (lf 110512261177481)) (node (lf 61026049777679) (lf 6641584558137745408030) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439662223) (lf 1157560354500165658) (lf 122609439662223) (lf 122609439662223)) (node (lf 139654621749430) (lf 675618017215954958) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 26939175854089) (lf 810740296400142376) (lf 11946229810) (lf 26939175854089)) (node (lf 31339772796951) (lf 8855220876281263800364) (lf 31339772796951) (lf 31339772796951)) (node (lf 122609976631495) (lf 1071954578654478386) (lf 122609976631495) (lf 122609976631495)) (node (lf 1056895) (lf 82465788182548) (lf 1056895) (lf 1056895))) (node (node (lf 84628054252200188107210760) (lf 5829855753602429288464) (lf 108859436384326) (lf 84628054252200188107210760)) (node (lf 1126004372998078618) (lf 9298086866831360507980) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853197) (lf 639585920856735752) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 137447141605396) (lf 3375389) (lf 3375389))) (node (node (lf 105014032031887) (lf 8043618169236979400728) (lf 105014032031887) (lf 105014032031887)) (node (lf 14295834757) (lf 141296640360460) (lf 14295834757) (lf 14295834757)) (node (lf 68727060930667) (lf 1125974681821446152) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457359) (lf 891797393312612378) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10403045515) (lf 1116971880478695440) (lf 115455700910116) (lf 10403045515)) (node (lf 3288719405) (lf 8043600158137004769310) (lf 3288719405) (lf 3288719405)) (node (lf 7583965201) (lf 141303753916452) (lf 7583965201) (lf 7583965201)) (node (lf 2056315) (lf 1125977980355772430) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 1080959575597105187) (lf 884810) (lf 14161207443)) (node (lf 135801968418967) (lf 8855419034664868462636) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901719) (lf 1126008769299300422) (lf 8120901719) (lf 8120901719)) (node (lf 3326211) (lf 84670180179988) (lf 3326211) (lf 3326211))) (node (node (lf 10404224882845128286218) (lf 6346436645261274316816) (lf 1071972167417741386) (lf 10404224882845128286218)) (node (lf 12684992669) (lf 9372081013107238862932) (lf 12684992669) (lf 12684992669)) (node (lf 8523604047) (lf 7748308125674411048968) (lf 8523604047) (lf 8523604047)) (node (lf 3260711) (lf 945838390623109142) (lf 3260711) (lf 3260711))) (node (node (lf 1319057) (lf 7600770212876601507868) (lf 1319057) (lf 1319057)) (node (lf 14362984647) (lf 88520216379406) (lf 14362984647) (lf 14362984647)) (node (lf 62129856700463) (lf 6567734521552385032204) (lf 62129856700463) (lf 62129856700463)) (node (lf 3473761) (lf 10335617050) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7527046280383705464964) (lf 1116976278524944408) (lf 11140677670) (lf 7527046280383705464964)) (node (lf 16174686377) (lf 8043744273325080887326) (lf 16174686377) (lf 16174686377)) (node (lf 120410953392339) (lf 13288128545) (lf 120410953392339) (lf 120410953392339)) (node (lf 139654822838458) (lf 9530408974) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 30238650343447) (lf 1080966172667043898) (lf 15972810860) (lf 30238650343447)) (node (lf 8120639541) (lf 8043618184630142189620) (lf 8120639541) (lf 8120639541)) (node (lf 14564270233) (lf 130852689133672) (lf 14564270233) (lf 14564270233)) (node (lf 3293453) (lf 606228) (lf 3293453) (lf 3293453))) (node (node (lf 8043618172539944263818) (lf 9297861658262689251352) (lf 137447141703754) (lf 8043618172539944263818)) (node (lf 17114325175) (lf 1157502079175065608) (lf 17114325175) (lf 17114325175)) (node (lf 1827037) (lf 91268592222216) (lf 1827037) (lf 1827037)) (node (lf 3522871) (lf 135249997512726) (lf 3522871) (lf 3522871))) (node (node (lf 100067236446375) (lf 6862972507520915324956) (lf 100067236446375) (lf 100067236446375)) (node (lf 58829979623499) (lf 17247862804) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 9396191244) (lf 1974385) (lf 1974385)) (node (lf 3244397) (lf 84669375266842) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 40134926082057) (lf 3424633) (lf 13288128548) (lf 40134926082057)) (node (lf 101166882300040) (lf 8043681221830785957916) (lf 101166882300040) (lf 101166882300040)) (node (lf 52232104534087) (lf 10335035418) (lf 52232104534087) (lf 52232104534087)) (node (lf 69827109511255) (lf 78072305057806) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 113811198713999) (lf 900806791725080606) (lf 8781596026274342125606) (lf 113811198713999)) (node (lf 64324987412501) (lf 7600959370658021179432) (lf 64324987412501) (lf 64324987412501)) (node (lf 52232641470487) (lf 1319028) (lf 52232641470487) (lf 52232641470487)) (node (lf 115457138711704186634747998) (lf 78073111052302) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 963857191877664914) (lf 1135026961187029059) (lf 1125997771565383730) (lf 963857191877664914)) (node (lf 103916399648923) (lf 8855419042361449857082) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675162) (lf 1157562559697469558) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293463) (lf 7248363540) (lf 3293463) (lf 3293463))) (node (node (lf 52228882915351) (lf 7379481339386699038744) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105529) (lf 1157507577001721868) (lf 2105529) (lf 2105529)) (node (lf 62129453998121) (lf 891787500795248648) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457353) (lf 1107967979624923158) (lf 3457353) (lf 3457353)))) (node (node (node (lf 900812294115631236) (lf 3359103) (lf 108858899480612) (lf 900812294115631236)) (node (lf 97318524477583) (lf 8043537107742221467678) (lf 97318524477583) (lf 97318524477583)) (node (lf 999913480378695822) (lf 1056804) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2039929) (lf 84671925010446) (lf 2039929) (lf 2039929))) (node (node (lf 82209907429036952849055752) (lf 1080956277062393896) (lf 135251876560946) (lf 82209907429036952849055752)) (node (lf 65424633258023) (lf 9150395803058917769260) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 1157560356110778418) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105599) (lf 945838390622994452) (lf 2105599) (lf 2105599))) (node (node (lf 972878685320454294) (lf 5829873768000938803216) (lf 945864781184254022) (lf 972878685320454294)) (node (lf 8389107771) (lf 9150666036628746534988) (lf 8389107771) (lf 8389107771)) (node (lf 16980353237) (lf 74769206771720) (lf 16980353237) (lf 16980353237)) (node (lf 3359007) (lf 693636808403271702) (lf 3359007) (lf 3359007))) (node (node (lf 8191075032088930599054) (lf 8855392002071987912728) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1679493) (lf 725164211931660302) (lf 1679493) (lf 1679493)) (node (lf 68727060930637) (lf 9395404812) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277139) (lf 84669643391002) (lf 3277139) (lf 3277139)))) (node (node (node (lf 42333143965709) (lf 774702701744513048) (lf 130849266532388) (lf 42333143965709)) (node (lf 7583703085) (lf 7379535385880762466334) (lf 7583703085) (lf 7583703085)) (node (lf 14027448465) (lf 11141390374) (lf 14027448465) (lf 14027448465)) (node (lf 68727731871803) (lf 747675610448707598) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 945853788618670227) (lf 918833285130903604) (lf 16778215498) (lf 945853788618670227)) (node (lf 7010591510958326464662) (lf 9372026947921477763116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385241) (lf 141301337702474) (lf 5973385241) (lf 5973385241)) (node (lf 3482023) (lf 97859890610196) (lf 3482023) (lf 3482023))) (node (node (lf 120407194837147) (lf 7600833256674315042832) (lf 7248609354) (lf 120407194837147)) (node (lf 4228341807) (lf 9298239996915272777818) (lf 4228341807) (lf 4228341807)) (node (lf 17114587355) (lf 693629111821877256) (lf 17114587355) (lf 17114587355)) (node (lf 3522857) (lf 91269531746326) (lf 3522857) (lf 3522857))) (node (node (lf 29140078370853) (lf 8855148809891132719132) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101532535098593321030) (lf 1157562552718147598) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 13503584177088541573166) (lf 76973061996556) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3162467) (lf 135250265948186) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1171471) (lf 711654507528044572) (lf 130853024677926) (lf 1171471)) (node (lf 1378131176279400482) (lf 9150566932148176764958) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 119861130461395) (lf 1318986) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727732019261) (lf 801718805977251854) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1252030385236410391) (lf 954873077803057219) (lf 15972860014) (lf 1252030385236410391)) (node (lf 12416639157) (lf 8855392017465150701620) (lf 12416639157) (lf 12416639157)) (node (lf 67626206978075) (lf 135250735710312) (lf 67626206978075) (lf 67626206978075)) (node (lf 3244303) (lf 15972810772) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 6641539518842936737816) (lf 1108000964973789266) (lf 15944730714125)) (node (lf 516157) (lf 88519813136392) (lf 516157) (lf 516157)) (node (lf 1826977) (lf 97865662087176) (lf 1826977) (lf 1826977)) (node (lf 3506491) (lf 891795194558070806) (lf 3506491) (lf 3506491))) (node (node (lf 1384489) (lf 7822230220953321111580) (lf 1384489) (lf 1384489)) (node (lf 58829174300683) (lf 141303753916436) (lf 58829174300683) (lf 58829174300683)) (node (lf 111225898279995991998988336) (lf 891789696999931916) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3342703) (lf 945840591391571994) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 1138821) (lf 3178869) (lf 84670180851738) (lf 1138821)) (node (lf 26940786663433) (lf 9371756723147742019612) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233316286277107722) (lf 141297311350806) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 140753663541424) (lf 1071933684510703628) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 25840603750411) (lf 900805692213452828) (lf 801732000385220646) (lf 25840603750411)) (node (lf 837769598330101906) (lf 8855211866882985787432) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1744981) (lf 17248698450) (lf 1744981) (lf 1744981)) (node (lf 114852675792886373586534460) (lf 7748524301755060109326) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 87421443301523) (lf 1117004865827602467) (lf 137455463252086) (lf 87421443301523)) (node (lf 12416622745) (lf 9372026952319524274228) (lf 12416622745) (lf 12416622745)) (node (lf 50033349713947) (lf 141303216980076) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522833) (lf 97861501337620) (lf 3522833) (lf 3522833))) (node (node (lf 103914386186381) (lf 8855148807692109463576) (lf 1126030756914511980) (lf 103914386186381)) (node (lf 1564861) (lf 88519813447688) (lf 1564861) (lf 1564861)) (node (lf 1777873) (lf 9127690248) (lf 1777873) (lf 1777873)) (node (lf 3473729) (lf 82470620446742) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205152083657228297) (lf 3187075) (lf 15972810788) (lf 9740205152083657228297)) (node (lf 12617908397) (lf 8043744272225569259548) (lf 12617908397) (lf 12617908397)) (node (lf 100949364644900102929465414) (lf 88521021407258) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1684412239320891446) (lf 6124994650483552600078) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 927837190414786698) (lf 1116979577059827742) (lf 1125991174495895590) (lf 927837190414786698)) (node (lf 103366442524850) (lf 8855392010868080934952) (lf 103366442524850) (lf 103366442524850)) (node (lf 103367511432038939215151126) (lf 16778535034) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204578824415) (lf 1107963581578444814) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 13745439023113) (lf 1144046255204073539) (lf 97864320352306) (lf 13745439023113)) (node (lf 138001528610971) (lf 9371864833728054919240) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241869853) (lf 639585915219591176) (lf 6241869853) (lf 6241869853)) (node (lf 3490073) (lf 115455700910100) (lf 3490073) (lf 3490073))) (node (node (lf 52228882882575) (lf 8855247886883911794712) (lf 52228882882575) (lf 52228882882575)) (node (lf 581699) (lf 10805673996) (lf 581699) (lf 581699)) (node (lf 1621361843598065704) (lf 74774575923208) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3244363) (lf 9076870023447705403414) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1812045835) (lf 684626312694005776) (lf 115454224449572) (lf 1812045835)) (node (lf 131403384938639) (lf 8043564129339985739806) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 10805133348) (lf 1712209) (lf 1712209)) (node (lf 113643749955258445950812216) (lf 693632415725469710) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6493974569610265067656) (lf 1080958476085649452) (lf 13288439878) (lf 6493974569610265067656)) (node (lf 93696104730989123407757334) (lf 9150503889449974857772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 945864784204152902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195139) (lf 84664811470868) (lf 3195139) (lf 3195139))) (node (node (lf 32437673631771) (lf 7600761199080276983824) (lf 108859436662854) (lf 32437673631771)) (node (lf 12685107381) (lf 8855392031758801862734) (lf 12685107381) (lf 12685107381)) (node (lf 6376087639) (lf 74773770174472) (lf 6376087639) (lf 6376087639)) (node (lf 3227941) (lf 693636812966674454) (lf 3227941) (lf 3227941))) (node (node (lf 270367) (lf 6346391615862070296604) (lf 270367) (lf 270367)) (node (lf 1468216364308684866) (lf 9529729038) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 13429734148749316948012) (lf 675616912335618060) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3359063) (lf 91269800181786) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9887797121270329483274) (lf 900803493190197272) (lf 135247849947172) (lf 9887797121270329483274)) (node (lf 11879702697) (lf 9150422816960100646942) (lf 11879702697) (lf 11879702697)) (node (lf 14027399313) (lf 141298385190950) (lf 14027399313) (lf 14027399313)) (node (lf 140204713140443) (lf 97866064740366) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1243022086335823893) (lf 1116991671687995444) (lf 135254024044626) (lf 1243022086335823893)) (node (lf 9076653868811560468630) (lf 8043618181331607306286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384969) (lf 17247928394) (lf 14564384969) (lf 14564384969)) (node (lf 3211529) (lf 130849265975316) (lf 3211529) (lf 3211529))) (node (node (lf 102815008776331) (lf 9372026932528314974224) (lf 130849266565194) (lf 102815008776331)) (node (lf 4228243487) (lf 9372081028500401651824) (lf 4228243487) (lf 4228243487)) (node (lf 17114587343) (lf 693629117190586376) (lf 17114587343) (lf 17114587343)) (node (lf 3162419) (lf 108861718052886) (lf 3162419) (lf 3162419))) (node (node (lf 1368103) (lf 6715371533333206204444) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 1318932) (lf 14564270279) (lf 14564270279)) (node (lf 132507191861423) (lf 97865930522636) (lf 132507191861423) (lf 132507191861423)) (node (lf 3342691) (lf 801725403315453978) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 9463472261) (lf 3162487) (lf 945847186716147748) (lf 9463472261)) (node (lf 89464347826477860678565896) (lf 7600896313666168111132) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 59928551710733) (lf 141297311449110) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867061) (lf 675618010907705358) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9961593097067841052682) (lf 981870486714081308) (lf 8781541983078813581350) (lf 9961593097067841052682)) (node (lf 102266796662930) (lf 6715425583125804515368) (lf 102266796662930) (lf 102266796662930)) (node (lf 14564368595) (lf 884769) (lf 14564368595) (lf 14564368595)) (node (lf 1153060609606779068) (lf 78072305500174) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 118208171548823) (lf 1135020364117164099) (lf 891810590539431986) (lf 118208171548823)) (node (lf 16711622809) (lf 9150548930943806783542) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439131) (lf 137449758998636) (lf 121510733439131) (lf 121510733439131)) (node (lf 3277077) (lf 108856617779220) (lf 3277077) (lf 3277077))) (node (node (lf 990879889489084556) (lf 6715371531134182948888) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2105535) (lf 1071945231127920648) (lf 2105535) (lf 2105535)) (node (lf 1712289) (lf 137448081276936) (lf 1712289) (lf 1712289)) (node (lf 3162439) (lf 1125982378402594838) (lf 3162439) (lf 3162439)))) (node (node (node (lf 110511187370117) (lf 3342715) (lf 891810587452260388) (lf 110511187370117)) (node (lf 103365905588364) (lf 9371927859933582409756) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858267791) (lf 88521021685786) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905775308983) (lf 675618016410648590) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9346855575561) (lf 1144001175226966046) (lf 108863597101106) (lf 9346855575561)) (node (lf 12617973941) (lf 9372062974519473537064) (lf 12617973941) (lf 12617973941)) (node (lf 135804250415303) (lf 141299190153266) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445881521099197104318) (lf 1125977980356427790) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 48929945346057) (lf 1144050653250650179) (lf 945864778902487110) (lf 48929945346057)) (node (lf 9224227824150620029082) (lf 9372026963314640552008) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369933) (lf 6567680476157833232392) (lf 8389369933) (lf 8389369933)) (node (lf 3244315) (lf 130849266532372) (lf 3244315) (lf 3244315))) (node (node (lf 86441664369572614550798350) (lf 8855256894083166552088) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1679561) (lf 88520082128908) (lf 1679561) (lf 1679561)) (node (lf 8255299691) (lf 74774039298056) (lf 8255299691) (lf 8255299691)) (node (lf 3440973) (lf 747682203089272858) (lf 3440973) (lf 3440973)))) (node (node (node (lf 5033385995) (lf 954842291477438480) (lf 7785234468) (lf 5033385995)) (node (lf 1071961176731410574) (lf 8043591150937750011934) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965261) (lf 10805411876) (lf 7583965261) (lf 7583965261)) (node (lf 140754200477880) (lf 78072305188878) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7674638256168252833928) (lf 810743594935025710) (lf 137452242026566) (lf 7674638256168252833928)) (node (lf 105015642841255) (lf 9371873825534146887724) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061472918) (lf 1071965573770756166) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260675) (lf 945840589646282772) (lf 3260675) (lf 3260675))) (node (node (lf 50029859659787) (lf 6862900443329807499280) (lf 1126008766682005574) (lf 50029859659787)) (node (lf 12685058221) (lf 9372081009808703979598) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 675614713312362504) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 801723200399769622) (lf 3162407) (lf 3162407))) (node (node (lf 1319071) (lf 6862900449926877265948) (lf 1319071) (lf 1319071)) (node (lf 117661570236615) (lf 891801246435426318) (lf 117661570236615) (lf 117661570236615)) (node (lf 62129856929871) (lf 7748308127873434304524) (lf 62129856929871) (lf 62129856929871)) (node (lf 3375457) (lf 108861986488346) (lf 3375457) (lf 3375457)))) (node (node (node (lf 86321394720901) (lf 981868287690563608) (lf 1126035154961088548) (lf 86321394720901)) (node (lf 11879686289) (lf 8043708244528061857822) (lf 11879686289) (lf 11879686289)) (node (lf 1522263958689046594) (lf 11945787425) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139654890217658) (lf 9530310670) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 1243039680132513813) (lf 1116992771199623222) (lf 950376) (lf 1243039680132513813)) (node (lf 8120639543) (lf 9298239972726016966702) (lf 8120639543) (lf 8120639543)) (node (lf 16711885013) (lf 1157560358258262098) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 1125991174495322132) (lf 3326217) (lf 3326217))) (node (node (lf 6862900449933387776138) (lf 6641530511643681980440) (lf 130849669234762) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 17247830049) (lf 12819325087) (lf 12819325087)) (node (lf 778321) (lf 74774038741000) (lf 778321) (lf 778321)) (node (lf 3326259) (lf 10067214358) (lf 3326259) (lf 3326259))) (node (node (lf 1324087979945549858) (lf 6862963500321660567580) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 14564270217) (lf 10805133332) (lf 14564270217) (lf 14564270217)) (node (lf 131957436039342) (lf 9396092940) (lf 131957436039342) (lf 131957436039342)) (node (lf 3309929) (lf 891797396399898650) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 22541666230281) (lf 3309943) (lf 91267250044964) (lf 22541666230281)) (node (lf 101166882300070) (lf 9150422815860589019164) (lf 101166882300070) (lf 101166882300070)) (node (lf 14832738445) (lf 88521021095962) (lf 14832738445) (lf 14832738445)) (node (lf 1675405039931916340) (lf 801718802353127438) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 113809185431691) (lf 1134992876326379548) (lf 91266713468966) (lf 113809185431691)) (node (lf 33538661834773) (lf 7896026211044618059816) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106587159) (lf 15973228654) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827243729007) (lf 945833994321805326) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 118209782145171) (lf 1135023662652096579) (lf 1071954575231631410) (lf 118209782145171)) (node (lf 67624193450011) (lf 8043699252721969889338) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003407855771) (lf 1126030759531855982) (lf 138003407855771) (lf 138003407855771)) (node (lf 3211543) (lf 108859436351508) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 9297915701458217795608) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 725157614727577612) (lf 2105533) (lf 2105533)) (node (lf 194620672196642) (lf 7748524298456525225992) (lf 194620672196642) (lf 194620672196642)) (node (lf 3293511) (lf 82470620692502) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110512261243017) (lf 3441021) (lf 97864319909924) (lf 110512261243017)) (node (lf 11142328850567662002214) (lf 6715371534432717832222) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 131405532684431) (lf 91270269943844) (lf 131405532684431) (lf 131405532684431)) (node (lf 136356019486902) (lf 9076473702282449567758) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 44533509398537) (lf 900812289283219496) (lf 11946262578) (lf 44533509398537)) (node (lf 34638307680295) (lf 9371729710346070769708) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804653068499) (lf 97867340349490) (lf 135804653068499) (lf 135804653068499)) (node (lf 1056893) (lf 10066509844) (lf 1056893) (lf 1056893))) (node (node (lf 84628054252200188107194376) (lf 6198790635077291409424) (lf 1107994367903744070) (lf 84628054252200188107194376)) (node (lf 4094124085) (lf 8855392030659290234956) (lf 4094124085) (lf 4094124085)) (node (lf 16980353243) (lf 9076437670186895654920) (lf 16980353243) (lf 16980353243)) (node (lf 3391773) (lf 130849266565140) (lf 3391773) (lf 3391773))) (node (node (lf 122606218076303) (lf 7822338305145354944536) (lf 122606218076303) (lf 122606218076303)) (node (lf 1646725) (lf 1157562552583929868) (lf 1646725) (lf 1646725)) (node (lf 62129722712141) (lf 78074720927756) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162451) (lf 84667361689626) (lf 3162451) (lf 3162451)))) (node (node (node (lf 84671925944459) (lf 1134986279256612880) (lf 1071972167417741348) (lf 84671925944459)) (node (lf 3288719401) (lf 8855256897381701435422) (lf 3288719401) (lf 3288719401)) (node (lf 14027448525) (lf 137449758998564) (lf 14027448525) (lf 14027448525)) (node (lf 69827377979499) (lf 91268994875406) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 12013756563) (lf 1116988373152940067) (lf 15972810826) (lf 12013756563)) (node (lf 105015642742935) (lf 9298140892434703007788) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401625) (lf 115454224449569) (lf 5973401625) (lf 5973401625)) (node (lf 3350935) (lf 1107970178647539732) (lf 3350935) (lf 3350935))) (node (node (lf 10404368998033204142090) (lf 6420223621556246741008) (lf 115456506216522) (lf 10404368998033204142090)) (node (lf 16980091053) (lf 9298239994716249522262) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 675614717875765256) (lf 8523603999) (lf 8523603999)) (node (lf 3309863) (lf 82470620135446) (lf 3309863) (lf 3309863))) (node (node (lf 303139) (lf 7822131141761518780444) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 1071945231530573838) (lf 1646665) (lf 1646665)) (node (lf 61030076637231) (lf 7748326142271943819276) (lf 61030076637231) (lf 61030076637231)) (node (lf 3490145) (lf 10335649818) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7527046286980976582794) (lf 1116976278525206552) (lf 115459861659686) (lf 7527046286980976582794)) (node (lf 16174686353) (lf 8855401012569777553438) (lf 16174686353) (lf 16174686353)) (node (lf 118211795902611) (lf 13288874054) (lf 118211795902611) (lf 118211795902611)) (node (lf 2072701) (lf 135249460641806) (lf 2072701) (lf 2072701))) (node (node (lf 47830836387863) (lf 1116994970222805027) (lf 950380) (lf 47830836387863)) (node (lf 3825541145) (lf 9297996781644673400884) (lf 3825541145) (lf 3825541145)) (node (lf 16711884953) (lf 141303216980072) (lf 16711884953) (lf 16711884953)) (node (lf 3326221) (lf 14093533204) (lf 3326221) (lf 3326221))) (node (node (lf 8043618171440365453450) (lf 9371648634557661675544) (lf 1126035154961088586) (lf 8043618171440365453450)) (node (lf 12819226783) (lf 1157503178686709768) (lf 12819226783) (lf 12819226783)) (node (lf 1827033) (lf 8781397851398063046664) (lf 1827033) (lf 1827033)) (node (lf 3359035) (lf 137449020801046) (lf 3359035) (lf 3359035))) (node (node (lf 11678318759) (lf 7600842270470639566876) (lf 11678318759) (lf 11678318759)) (node (lf 58829040082955) (lf 10805477396) (lf 58829040082955) (lf 58829040082955)) (node (lf 62129856946281) (lf 135249326424076) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211631) (lf 84670180573210) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1188972293469110281) (lf 3449251) (lf 606244) (lf 1188972293469110281)) (node (lf 1417261) (lf 8043699236229295472668) (lf 1417261) (lf 1417261)) (node (lf 61028197556295) (lf 10805788698) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528440148023) (lf 78073110364174) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 113811198697611) (lf 927828389891694622) (lf 91267250585638) (lf 113811198697611)) (node (lf 64325255864341) (lf 8855355982071061905448) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003847) (lf 2105460) (lf 65426781003847) (lf 65426781003847)) (node (lf 115457138711704186634616894) (lf 1107963581578412046) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 963870386017198226) (lf 1117024657037197347) (lf 945853785531105330) (lf 963870386017198226)) (node (lf 138001394393267) (lf 9150566947541339553850) (lf 138001394393267) (lf 138001394393267)) (node (lf 1126021967399051418) (lf 76974940848136) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3326231) (lf 130849266286612) (lf 3326231) (lf 3326231))) (node (node (lf 34636696870927) (lf 7895990173451506008088) (lf 34636696870927) (lf 34636696870927)) (node (lf 1450145) (lf 725164211797442572) (lf 1450145) (lf 1450145)) (node (lf 66527500509225) (lf 945830694042025992) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490121) (lf 1125982378402840598) (lf 3490121) (lf 3490121)))) (node (node (node (lf 900812294652502148) (lf 3383707) (lf 1071965570347876388) (lf 900812294652502148)) (node (lf 131403519221927) (lf 6862963501421172195358) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071971074416623758) (lf 2105380) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 66528440393833) (lf 7305604285601620901902) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 79724190736521) (lf 1116985074618228776) (lf 137450899849266) (lf 79724190736521)) (node (lf 65424633258007) (lf 9297969755648862617644) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164759) (lf 108856617779233) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105597) (lf 82470620020756) (lf 2105597) (lf 2105597))) (node (node (lf 7969822190145161576584) (lf 6198808649475800924176) (lf 9224317901636362715206) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 9298239989218691383372) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 747672307484491784) (lf 14832803997) (lf 14832803997)) (node (lf 3408159) (lf 84672461881366) (lf 3408159) (lf 3408159))) (node (node (lf 8191210140627843104918) (lf 8855401009271242670104) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 116561924391044) (lf 1157509776159227918) (lf 116561924391044) (lf 116561924391044)) (node (lf 68727060930605) (lf 76970780164108) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293523) (lf 1071941381091786778) (lf 3293523) (lf 3293523)))) (node (node (node (lf 42334217707533) (lf 783709901133471768) (lf 7785480228) (lf 42334217707533)) (node (lf 3288670225) (lf 7600896314765679738910) (lf 3288670225) (lf 3288670225)) (node (lf 14027432137) (lf 17248337958) (lf 14027432137) (lf 14027432137)) (node (lf 69827243499579) (lf 747675610717143054) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 29139004497941) (lf 954862082686615587) (lf 14093713490) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 9298276000423524368428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 17247830090) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 108856349065236) (lf 3514795) (lf 3514795))) (node (node (lf 102814874558611) (lf 6715398548333900709904) (lf 130849266532426) (lf 102814874558611)) (node (lf 4228341791) (lf 9372026973210245202010) (lf 4228341791) (lf 4228341791)) (node (lf 14967070879) (lf 84671522357256) (lf 14967070879) (lf 14967070879)) (node (lf 3457325) (lf 747680008495218710) (lf 3457325) (lf 3457325))) (node (node (lf 10773132750418941878306) (lf 9150296715071022415900) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 12101460473106039095304) (lf 141297579147284) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 13503521126143666798638) (lf 76973598867468) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3195235) (lf 137449289236506) (lf 3195235) (lf 3195235)))) (node (node (node (lf 43431850270731) (lf 756690503801831452) (lf 11141021734) (lf 43431850270731)) (node (lf 1378133375302656034) (lf 9298140884738121613342) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 981902380739747986) (lf 1056842) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 68727329366109) (lf 8781451897892126474254) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1252047977422454807) (lf 1080973869248479299) (lf 135255903092846) (lf 1252047977422454807)) (node (lf 12416639145) (lf 9298113875234985246772) (lf 12416639145) (lf 12416639145)) (node (lf 52232909905995) (lf 141303753916520) (lf 52232909905995) (lf 52232909905995)) (node (lf 3408145) (lf 950292) (lf 3408145) (lf 3408145))) (node (node (lf 51131384569877) (lf 6862900447727854010392) (lf 9224444009022999085138) (lf 51131384569877)) (node (lf 516153) (lf 747686057956655112) (lf 516153) (lf 516153)) (node (lf 1810649) (lf 108860778528776) (lf 1810649) (lf 1810649)) (node (lf 3350935) (lf 891795196571336726) (lf 3350935) (lf 3350935))) (node (node (lf 26940786663461) (lf 8043591149838238384156) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979607051) (lf 10066599958) (lf 58829979607051) (lf 58829979607051)) (node (lf 111225898279995991730552880) (lf 7748524300655548481548) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3457393) (lf 945840591928442906) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p30757 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5245a68bbf1852108461252658b120e8c1ce800f028148d62c183a3072e33cc0688190a3c7160c1d1839724f933ce1d1839d0b1204f265cc1c90292153491a81828e4f1f643934c438d861af412385ec9767044490e4185868a06125b8c60f24e11bfe65c8c67073a0e3c37f8c0e96871b7c0e58727026d1bfe16e86fe96832c643e74b278e46207c3e946dd8dba1c0a58cc83f0e792046414881095f7075c0ed8c4295c3014c9274acb8d861afc35e8acb16ce17045704acb8d861af42de85c315b92a8607a861f1821288630791e292cb0e741cb82a48dff0aec57943438dc21c1a12ed27b0d7a1b045a186bf168a1b0c5a083a1073a2b2c2df8cf30b32166c5938aa1043a005401a803112ca2ecc51092650d861af45a0896508aa1afc5a28acb0b7e2dc41a1825d0d66016403a8afb017a014c37f8b190db220cc3405281a346165a93fc0db001949f602981908fbb1f742cb51998092165c8cc840495f71b0435e8b430d7e2d141ce83970c1e0abc57d4b3b8e6e20d43904b198caa1af435f8b450b0615ec1cb838f0662147c58c865d167549ee1d08397044d2ece0bd821f0b7e016c03d8bb2a4f30364006527787c649d6410879d90021e72503c0e301c2281a58ac00f00192c4e1ce8397055d2bce64f86bd0d822c4c35f8b15073a0e5c30782af15e549ce068800ca4e30cfc343526f903649b641a8832a4d71b843944bfd97fa18fc5f952698b323232908d2111035499e41387dca4cb160c1d183970329498e1cb838f15160cba930c32901ae0a3a92fc3a9009a101292ec05502f11ef623986cf800a1ef43fd86cea4b706cc0b847918e9e1b9641386e48eb31d643c883c8a4b312f41ea525781b2495602a800ca4a70a8c0f249f38d7a159c2c849ef93de0cf419c89f293df27bc1a18a18a4a31ae426a85470ae5493e1c7857b0381058e0b1815f001949360298074a49707440c852498ae61a7c41e87ce82eb074429c8174a48f07441a5836b07494916240851aa487099411541758ab616420b9c175001605ca305c6c308ca182a920c6c30c1548fe5f18be1074948f63c18384a47717dc2ef523988b248e42c85231a4620e1291cc3e7087948de0298070a3d71b843ed4717a3d61c5a40ec6db103948d62b98737106a1f423e1c8350f851f5e36f87d70ae548ce2bb843ca4631e0441ec83f107948be4148716a45b41642839052a457056c3dd872f90261cba914c325059e0a22913c325059e0a3a5d0cba317420e9262bcc5718b20e92912c1d3243a16241d25223869e09b41d2413983a604e20ddc1cf037531ce0e781d312f1317e6398c710749317662e8c5f074948861b5832aa323464438b521f8b5a3bea5f4cbe717d20e9209fc1d309ea04fa90ec1d3027d486e0e7836f037548663d387baa42f48543c947a5a32a1e9290ac8130df9484e352863a8eef20fc3bb46a38d6a1a8a908c8350e6d483e35d85ff070a1ffc4008786a41b204c41547c7907e1f1a3d9c83f0f651fce41387f2a4171d440f647df8fbe165a662c7550e371fec38d4a8b83ce1b0c35f86bd07420e3c545866d09f217ac2f6841b049610dc6108cc5190216b464947978f9a1e5a662ccc503b2320402791c48daf1b5c3ac52098eb20f2c3c8c6d70f311b2636483a70f220f2a903c3ab23b948160cc815b01261cb437dc8290df5480e2c6857b01aa10f4900c4bd024547fe0ec91a6a3fb1e5c3e68756a3f71b3c00251f9802200328fac3ab093e47761e5847323871e448c8c8290f711e9e40987a695171afc35e8a8b0cd91b163628004951b07648ee474d8dae1d32545ca8b190e13e435f86bd0cde32346498397071e0cac0f383a1049a0e7410b81d90d861b0435e8c99193e46448c785f7151a18fc8fa8ca323862a52238c3ab08e146be00291af03c91c26413870882b3011c0be815883e307640f851f78756183c306827f23da11c23dfc7cd0f7d47d61d5861123e51f8e3f18596a3e7165c23887e38fc647c63fd87bc8ea3165c3a888290fbd47be1d58473050247b63df87cd0ed907c611a81f095171afc35e8a8b0cdd47ae4148768a3d308140f751e783b20af48e4c59723920a028f2c0130019478e0718bf8a3c305f407751dfa32a1da28eec2bd0501476e3f18596a3b31d9c8ebc8270e8547568e891d3a392165a8e8c29b04fd1bc641386f0a39f0ea42d686cca33346643d351cd853a472e2cb827f23931f8c3b5c7fb0ed51b2e40986caa38f02fc02880a6a38b46fc2044a8b872e0e3c19580db151632623d5c7cd0f552a2e8c8839d0742079c10b8397044e0e3c12686c3192630fc64685f7150e2a2c111823517522f2c557c01323552a3636186c10d7a2abc55485d31519470e14186348d9b101c3d386cd23831b2c00251bfa33e1e9a8ded1a10f4946ee36086bd097618ca8dcc0db051d46de1d48596a36b07c48d2d1a50ea11b4e2cb87e50da31b4c3688004a367034c00651b1800a46be3a188270d8946b60278223081e01a60be8068a357014400651a98796469e3c891a58d921b1e3638004a3471f7c8d0c8290f21465e8cb8c78a33f1b348cec7e10b2d466e25e8484a333204c3f05197883e32028cac8290ea133161d383a91989464e0ec8c5ea32332341028c3ea31f16a4649518d83b207c213ec1db04f911b61d5846ca3171144130859d0bfd) (ReplayFast.packedGroup 6 0x1af4361838f0af602c407983a3037e2a0c35f8b670d822d9435985890b06138c17d80f701ea2d6457984750996147430d8655020e183c583828312c9041e1a285310d0649bc32340b180d62ea405886bd0d8601ac1cb83a1045e2b741118c3e81631af436180b10db220cc35f8b670a621b045b286b316e202ca05ac05524e502c635e86c3016202ce5898b0681631e0c39f87210d7e1af43618b67068a072403586c116ca1acc2c683a307420bd408389c3016615b426a84df16b22cbc679810f02222a0c5798363070a06c403e80cb12ce02d436186bd0b120e741c0825f01622ab40d880371506043c90e40b58d7a1b0c3608b650166137c59784d516b215b4390810713860bd43c1873f0d7e2d9c1a281c900d61acc5ce810f02222a0c5798363070a06c412f80b5155a00dc5ba40b38d7a1b0c3608b650d7e2d9c307806b176a0e8c1ce86bd0d861b045b28721020e270c2c48113027a0bd435f8b670c1e1acc40d86470f061cfc1a281c900d616341d0817d01662d64087811115062bcc1b181a9070a01f4058816081671f4439f86bf0d7a1b0c5b38531039201ac3608b650d6616341d183a10c3e2bcc0868a830aa615cc0d5807d01660586065896682271af436086c316ca1afc1638b66820f0bd40e484e301be04ca035c6bf0d7a1b0c5b386c116ca016408389c30396138c17d86e1160e01ac380806b00261af436181131506041c4e181cb0b060e8c1cb81910286014c0b18185001a2c94418816106be1b8c5af873d0a9a06b20c2c6bf0d7a1b0c5b386c116ca1b84583860f067e004c359805302c60034592816116be149432e868280d71afc35e86c316ce1b045b286e1160e183c00981131506041c4e182fb09c60164359839d071e03cc07a8af300d60b8430d864710361b6439b818514621ce402986df001906160e5853101be061239cc58307460e5c0c8406b8d861af408389c302262a0c07b8b5901e61b84583801300d616242c1857b07460e5c50384cb01b6003402880530e72037c5ef819917751b864b280130d7a1b0c0898a83020e270c5508acb001a034c14286e1181d2b2e35e86c302262a0c2c183a3072e01440298bd9032230c40cc8a31177e303a550c06b12ca281c00986bd0d86044c541810713861afc5b386c116ca16242c183a3072e18345a9849301b600345578053032228c45a68acb028e05245928b5f050611d45798aa116b12b2e616863f186928865fe8bf8940f1b0435e82d30c691dd6068872380a60032177c81f0e4504562c683a307420274066411385de044c8f2857b07460e3c06980d7037d044e177839d071e04543ba82e1022647923bac11500d615ec1d1838f05b6070c55786bd0d860e3c2bd83a3022a01ac16d81bf020e270c36fc0d90dbd045635e86c10c6a045236fc6bf0d7a1b0c5b386c116ca16242c1839d072e0aa424986de822b2bcc177811523c91c06518853101be061459d81328dff1e141c242a59726049c5fc41158d7a1b043618b650b1215ec1d1838f054a187c5ac8115099603640df42ef8746014457042a58d7a1b0c08389c30b1215ec15280d101b230442658700854b15ec1d1838f037e1af436182ee80d71af436182a5002601ac00682ef820e1bfc4e1406b8d861af41d183a1071e014402982ef0496493c5788a830102259c036806b04ba2b2c64946ff8d7e1af43618b670d822d942c4858307460e741cb80d301aa0344154849303222c1c5a98a07058f183c5fc42a58d7a1b0c08389c318060b1c1778013001a1afc5b386c116ca160c1d18397054a2c1c3078bf90dfe037c06b8739832228c2380c0f916b10a9636186bd0af60e8c1ce8397071e0a9414280d715e606fc07a8a828dc303d457946df96a6288458342ef8d7e1af43618b670b0615ec1cb838f00a2014c5e28a8b0662147c5ee8b250cba2d7a163cc030d7a1b0c08389c30af60e8c1ce838f00fa070c54180f503322bcc16e82c723ca014c61042c78d861af42c183a3072e0a1406b8b0703222f7c06f8a308587072c09b80bd02131c8c40f8700820f33cc16180f30d861af449286bf16ce1b045b286b3020e48d4085810901a603540688a8314622d64579863909aa187c1778363186a33bc65e8149028e47dc592864724c6209416386e10ee90b0e9328cf301e6016436186bd0b0615ec1d183a1073a0e5c1c7800d00a2014c8f1924f14622a0c5a682c315e604445ac85530dbe05240a38b5f164a147c1958a8b05a2317236fc6bf0d7a1b0c5b383450a6207243598397071e060c39a87390dc61b7c39e8839035a1a0c1af865506622c92161c6bf0d7a1b0c5b383450a62072435985830af60d8c16181830e6a1ce437186df0e7a20e40d686830a9a195428f8b5e85870d8c35e86c10d862d9417786bf16ce0d1429886b30b0615ec1cb838f0292051c5af8b250a3e0cac32a8a8b04f21a0c16188310ee320fc3b84bbf8d7e1af43618b67068a14c41d1924f150603cc3608b650d66160c2bd8397071e30c45ec8149028e067c5af8b250a3e0cac32a8a8b04f21a0c633883105a21b8c579877105de0b0a5a6c6bd0d860e8c9278a830d7e2d9c3608b650b12160c2bd839d072e18343078b53160e124c1548b4d0246121416882830a3e2c94545814718352d3635e86c30746493c541858d0af611d425e8b5f087a)) (q (ReplayFast.packedGroup 6 0x288221fc4450af210fa41fc235084a1b2a39ec5af0e7905fe1d3817e8ec320fc3b04a31a3421d120bfc1d902fd0a060ed82b1050128be0ed91ee944314148ee4a1b8056028a3fbc5af0d2e1fda0efc1db03bd278e0078774938b46843b443c7a34e0f1a0efc29b03bd1d0e0eb8742938712941e546cb80961b2a39fc73f1919264631f86268e7f1b0c39f89910b3e166c59449918d861b045a4859d165525a61d383cb0c4e1e5440ac7fb102907960eb81e4905b1fec416473f8d861b0439f49678cb2346a4b2c1db050120de1d383c68e8707942cb92670e8520ce2c1857b0a3e036428c48318b52476a415c60d154d206e02786ce8f8b0e9c904918c8f271f143c947f990261fe23ffc5bd04b91fde33287e7a33e20aa3f0c1db23911f1640987f90bc11c9636186c10d7e1c923d0c12713211e7e06881b302451e0e1d391a88ebb1f8c23947598ea207ba39fcaa3154a166454e473d8d2e178239cc1b301551cde41487f68e531f9c2cb472596c62aac2cf8b2c8e432ad42e88ab28e0f2b0432d8ad68e0b2edc2078d108e0717642ea806a8e031f848db46fd83b2482a371c083010a291a370c59723460f1a36fc25d0d861afc59985d1158616fc59a46db8c7e327a365c1990126001436586fc8db3157435846b388d209dc066469186b21a422ffc45f0a6a16422a9c6bb0bfd13560e9810f0385123623380ca832b07440ca447981b6121223bc3450d09112608883010321104e2ba857908310e8e2268412867f15cc5a081b0854b0a6c1518f0484c30bec27181a98ae62c9c099419189d604f20bfc75903dd044e0bf807d0d7e1af43608b6900d60e8c2c685890b060e741cb81a902260cfc5aa84db054a16642cd8b3115620fc401a8031006e0054130800d12d227140e6845501760bec38188010e4a04dc07180e1161228cc15480d703210cfe1528113035205fc03e86bf0d7a1b045b4806b0b1a16242c185990b362cc455883f1075a0ed401a801504c22d140068969089e073405d87070f1a1f6c249847708f22d6c5b0852324a1044e0d4817f00fa1afc35e86c116d201ac1d1858d0b12160c1cb805100aa064c51981c9022616642cd8b3115620fc401a801504c200dc4b489c508aa0bec27180bb0e062004392833f026d044e35f86bd0b0605fc02883970746044a1f1c419077d044e02a8193022628ca0d4c3e3035105fe0d4817f07c71afc35e86c116d201ac1d0839d054a166c55882c787d20872152ccfb189a1afc35e839d072e1352107d1bb092505fe35f86bd074616342c483a1073a05fc0668969041e05044e2833f17362de40578bba841f1afc35e80590b1a0e841d1817f019a25a43608b6900d616241ce8141138a083c1f88b30841f138c22a8263039a166400c80bd07c6069e383878d0f410696009877482ff1afc35e86c116d201ac1d185890b0615ec1cb838f002a083c2cc859b16622ac41308037006a00c44e2896903960bec2718455089202f416187050e0e1c0c3ec878d10021e243ed8725026a03cc0e18a8501ee2d6c264817f054a1afc35e839d072e0b1a0bfc6bf0d7a15ec1c783a301e6070c54286b30b060e5c5cc8195034a069c519838502fe15ca224c05900d61af435f86c116d2083c2cc8b310b362ac401b89c507420e7410b833f0d7e1af43608b69073a0e5c5108bf9055e2f8c5038b0905362fb219fc6bf0d7a0e8c2c1839d072e0654163c2af1466037c584420f867e098403586bf0d7a1acc2c6857b17a6332c246820f0bfe112421e8b4e841f0cfc67d8261002a1afc35e86c116d20e741cb87ff100a20043c6875d058e271401b8ab105f2083c26acbf3055e0a8c58442c78e4a20845b78ccb0d7e1af43608b690d6616242bd82fb09c6192409a861b094a03cc163426180d61afc35e826104c62ac401a8968867f005435f86bd0d822da403586b31662114426f833f138a2f4c66583e30f3e1f64401848d0bfe462c1318ab1006625a2246c6bf0d7a16342bd85cb084a110c5a7433f867e03cc35f86bd0d822da459884df00d6114400a81cb05f604d4394878d0f420f8a19fc6bf0d7a2cc400a83a30af60e3c0e18a8519e6271460386bf0d7a1b045b484df00d6166422886b30b1215ec17d80f716b6133c30d92770c910bd63ec87048173098c22a80b8858f133c5ad41a98d7a1afc3608b69035201aa152c1910357014c93c41a9a4d22cc20c2c4bd023905861f4803e816302c45178a1b02a2278a058c0b114d605245914113976230b40be8bf2821b0fa41e840b387d200f2058c14d028e2a02035c6c30d7a160c1d1839700d602c40ca8a3081631af436086c316ca0e5c1ce86bf16ce02c430782af160d02c635e86c307420e3c1cb839d016203cc0599225054a270a059c6bf0d7a1b0c5b38531068a00540898b53021a05844e186c116ca138c17d818501be02ca0c2c1c90309043605880f30d861af42c4857b07460e741c78143037e2a0c0a38149164a04345af4113816203cc35f86bd0d862d9c1a285310d822d9435985890b0615ec1d1839d071e183426d81a9028606fc541814916be147c28d865508d61a0c41b86db0f8a1234070811283531af436086c316ca1afc5b380b101e60d14298858907460e7408984db03920bec0708185826e2cec0c04161816203cc679410d821a044e09e89c2821b) (ReplayFast.packedGroup 6 0x5bc03780a2a553076c2cb52a78a0a11ca577c5d115dd474e40a91da94af076c13e88e523a526be4d780f714ad019e022806699ff340c34b8cfe8b9b17342cb51eda3da11c2952c745194746540f74acf8fb6169a55bd1a503dd1c8641b86db8dde1e62343c6c30d7a1a1a34cc41f18f11a1e3438721156d1a1e38186c30d7a2b342e98ace8c8b1b6c651460184c611541a28531039220e440186850d0e17f430086450d320e12951c5e90d614a8600380cb019209cc01f529f8a66147a94ec26b0c114a6e1bb81c0a53300dc1858140a52f17dc68d85c6a52b145c06c8482a52718fc2d1529181560294947c269019d4a363df8472968b08c45a2528b883e1012944c49f07954a1e17e82e0a50b159c21d4c0787ae0f4a602cc07180a0e92941c6f70f5949f608d927989d6050293bc2b103f149ce15e81eea4e30b040f7526f892a121c24052698a2e03642425267857e2592132c34f04ca0e92932c6750cde14dc8ec52638c7e169a929c2bd04f9494631f8614a49f1184920524389e204f291ec8150ea948d61ed8836a463118c01e5225832e0412911c49f0791482e22d83d0a41348c435051f796761fd28f5c3d723d312541e9407b892a0f2a03bc07b000e01da8f2c483090212a48c551e3885a30a28d8d1b103c1477633a866d069a1a4a8ecc3530d2547461818650a393472403942e781b60a32171c2e707120b8a8e6c07304ca47261aa8226a36f054404951a9841207ba8d1c4f9092a12128cfc2170071462e28685130b213d463398693070e1ac268dc7f30fb934462108cf38f2e0f2a380c4050f4e1c02677c5072389332e90c8470997b17dc2d24cb982e207440c4859098cf12242374c35a4321022618c011007930b615f8be298530f941e84c258406078260dc41f07951d063a083849823106c0cb80aa981f46f4204481f903e205a5fec7410ef91ed63da87d08fb30c4c3ec4bf989d219425f6c4f908e51de63bc923c97c70a6c13e4bdf8722089a558cab10d412f761ed83c8978b0ac45dfc1fd03f12eee31f8616976f207c2cb4b9d884210148de83ca9733049c5c9c1030e3647ea5bcc6d116e31db413e4b6f8366028a5b4c1fb03ee06d45b3c2ff05c10c9e190832696cb09f4071846e96c30a7413e4327864e0e925afc54306b206525adc6a70bd52d6613e86170faa1d9a033c0af00cd2d56210878296a7127c2518f50969f116c13a9240969b082c0f04b45856207ea5a0c1fd03c12cee24a8b3588360f52598c50707a20f4c20d8495081248643fa4b2f83fa07da595c7bf0e952ca612381f6964f0d5c3494add85322b72592c489053a2c8e23791ed04f92c261eb8b0788360f42579c2310bea17ba578c487077d2b8614d8add84fa2b5e8ec81e495970b440fd4ac385a24982560c1fd046207da55ac05323c92ace3ef88110c4d2ac63eb8842906b1d8c36a48298c7e122430b48278652035c146481f8f7e11ba3f1c7e30fe9204e1f4803a9013103c202480792ca1dbc3d648018b3a171a3fdc0d3051d1fd628384728fd710841e547d989f219d23e6c1db2399041e35b810684c3072c130478d8a4e32e20b0c01102c102ce00880b2874714a41d144778d6e11da3bfc3052445192e35c864a8c931ae432441838392060a0c0c1c903011a7e35a869e8d431ad4350469d8d6a1a72323c6b90c8d1a0635b868083c3075c0f043c5874e0f121e4c3a70791078e0eb81e2817b073405e46018d76180209bc1cb026d04ce0e58132826b072c09a46838d6e1a0a343c6b70d0d1a1635b8684880b0ea420244078752101a201c3a9080510061d4840088130ea420445fd8d7617f239dc78d0e751d063ec8740800b1dfc002476f8efe1dba38fc77f0e3d1c4e3bf87128def1dfc37b46ef8efe1bba399c7cd0e651c763e6871c8e231f3438846f58f9a1bd2376c7cd0dd91ed640087b48f6320043d8476390021d8a3afc8010ebd1f2640f87c88f37207c3cd4773903e1dca3bcc8350ef11fa63fd88088e631fec398470f8ff61c3a3f2c8130fe91bce40986f28fb720a43f546e790521b9a3eac827100d1f4e41387e88b2f1f942cb45738fb615ca3e8c7d50ae51f3e3e985728f131f442b947878f9e15ca1c2c78907091b563c38384800b1b54002446f875611ba239c3ab08e506b60e381ac835f071c0d740bb839a02ea556c1db23a109fe0ed827e83df07640f741eb83b207aa0f6c1d903d90f2e1d383ca8363071c0d84a218b5e288226ac56509a91b6635e86d88d231afc348448d83aa12320c8c1d303212a961a492428173073405c478583ae494a067c1d5019d03260ea80c8818f075406340cd83aa0332065c1d50195063e0e8818e832707440c941c3839e070a0dfc1cf037d182636186088c0f1b0c30346058d8618120a0c1d3028104ee0e9813a827b074c09e46938d7e1a4a329c6c10ca51ac635e86b08ca31b04328464f8d82193a326c6c10c9906f60e781bc8383073c0e046af8d7a1aba356c6bd0d591aae35e86aa8d1f1afc347468d8d7e1a32345c6bf0d151ace0ea86b28893074c224475b870a1e1440f875a954719dc339478b870a15cc8f5878a8f031e041c24aa1870a1e343c54a9d83660292542c43707a92a0e02880bf00e92a0606881b324b929ae0ec91e8946716cc2d590d4944316a487d473980aa1ce2222c3a7093e))) (q (q (ReplayFast.packedGroup 6 0x456649810b0d861afc2c1857b07420e5c1c7840b2596004c1138c9f045632ac33c80310a3e0cc4610850b16ba17043834031872e0e8411380130d861af401885ed0bd616342c485830af6493408a809d087a0fa40d5825d89260efa115c6bf0d7a19b433781a700a6059403c410b99262ea4207838f0d7a1b0c01885eb0836042c1cb839d07421afc33781a70652317c33681db192616b427c83a90e05069e35e86bf0cde0c4c33684f90d8600c42f682310bd6106c2c1857b07420e741cb838f1516146c610832b18ba310c0e08bcb1692300a085c10b0e0a069c685840f1769069e6498679081e0e3c1cb839d07422e8411786c30d7e0abc5cd82a3157e1704582410b87521b0c35e80310bd6106c0858d030b6631345d881d72331042e2c685830832069c0858caa834f0e5c1d0822f0d7e281c564410b8b6616342c1841904ba1b0c35e80310bd6106c32c84010f46475c1cb83a1045e16342c184190d861b0461f8a07158a2b1c2cd81e080d71fcc3d14031821601ac1d7858307420e741cb821d006200d411381a7140e01dc926924a834f042c03583970742089c1ce821d075e069c10782f91931069e2c6810b00d60b1c2bd843b072e0e84113839d042e0ebc36086bd04561a1c0f98635192608ac2c6857b08760e5c1d082270d861b040d3864519be339c67585f70c7e2b62322c40f17624ae45d6422b8b1a15ec21d8ce31a0e08ac67b42c78742042c035839d058d189e925807687bb0b4408d410b8216320217cc58d0af60e841c78441049e1a1a107c00f1505069e2c6857b0876465c36f416b834e0f82089d1d703c5042e61f8c9900d607f40eb83a902261f748eb816b07420e7464f92c1140e08740858bf50d322fca085c0110b1a16242bd839d07a20f4c22080bf155e042c01d416b8752075c08987dd23ae2d0403541138b5a463c683406b9932324c5a3820f00d61cfc1e086c30d821afc35e8b6316962aac17c81130c3618cc1e68b2d0e4a137c32488210f3a05ac3138b3e82d711341ee41138b1a15ec35f86c3041e01ac5a584410e7e324c64c86c30d7e0e841cb8627167e044c02c840f045e31241118ada82271afc3618aab0d822d8c089816b07660fa41e68b5116ae2c4c30e8c5504162e520b5c1130d7e1af439283d3176233fc557816b0cd9189e36186bf075e0ee43928b1316a1083e39f8c931932463c36186c10ffe083c6248cdf19ce075c33c8ced0c8a33ac31f8aa91712189a322c6bd0d7e19bc189866d09f21b043198635237612541588cdd232647bc657420f993e3264649873f00d61ffc64683a9231e19e43228c5903ae46743ee87f90fa648ec11886c30d8216242c181f718da081455492930c1a34741078aa68c8b0ea48c786bf0d7a0e841ce8397071e19bc189864506522bec394876f187e2ab462f46458d7a1afc3378397071e0cac32286bd0d7e19b427c83a9231e467461087a71057013c20446458d861b04322891e8fff01ac6498c99231e1afc35e85f70b7a313466f8cfb03ae0ea433c8d030cda13e4381d1bf080101ae39f8c931932106c381806b25921ffa035c703159a106c39f8c9310560f541e883af07660fa4543806b02d62abc4198cfb1762103c577406b8d861afc35e83a1072e19b403583f30b86089c56a406b80d61b0c5778967167120ce361927b155e20cc503840f15892a1e3618a9f0b8649ec543482b8e063264566842308361cfc36186c117862f4c5ec83d107660fa44158b768e073264566870308361cfc64986c30d7e0e841c7811315da174455583d507a20ebc1db83b307d22cfc5a8840f07e62d74589816b001a20cc028824e90672e8c1058b7482d71afc35e85830af611ec419851b02d619ba589c6bf0d821b0c5b18cfb0c222c4c5824acd9932106c39f86c30d7e312456681130ba22aac5c483d0a3a71f942e24b8987d2337c1058b88959b312420d873f1926326436186c119be339c2fb83d107660fa45c4882b841620ac55447ff8ba21ffa39fcc99232e16342bd843b1926326436186bf0e7e2d1c5a5473f872e0e84113858d0af610ec6498c99159a170c36f83af0e7d2b361cb83a1044e16342bd843b192632643618b471599188e8e98622967b476c59bc76b04f92bbe36186c1167a183459b4aed82261b0c35f8aef15d94b2e03585bd02254b261d783d08ea307643a881f08ebb128c3ae5205a3ae07925a4c04b2409294e5308a5301f225fa5a3c5f719192cce11380708d331a642e5858d0af610ec1d485f7231e1b0c36086bf07420e5c5a58b49121a18345a3919d0ff248ec11882270d0e0ee42e18b3298f316b4380422b98f20e841cb822b1932107c36f92b98d861afc1d083970bee107c5a585c3044e2b328c9c6bf0d7a160c2bd92b8960f013c2d68b308c4f1b0c36083a1073a0e5c1c785f7160e247c490919d0fbe1fe43ed881107a648ec2d18495046207f431381f703d23172559c2bf1565042e085813c940f324c61f8223175119168c98a070c894b1e0098418a58b004492b46238d2e188a68dcd1b0b914b0e10281eca5830a8c0f147c588361f128f6d1ed04fd480e36b87f09807300c1689202a57f0ea436652bd85624aee148828aa57319bc33683290a354ade0ed919ca56b18fc31152b38f2e20da958c82d0cc94abe11a81eca55b012c36852ab80aa) (ReplayFast.packedGroup 6 0x197c53489630d820bcc1318a9a85e707445098585072a19543478b210a620d140e78a630aae0da435a81c50b1e0e7c1798aa1108a1a8c30d87051537490458e4705838a074c4da81d512c6162c1cd84550f16138c3288b1e85e7074c4da858b05f60bcc58f830915e91b762c7839f24811b062c283950caa1a3c0e781d10162197c5348a1316420d14531855706d207544b186b50b1e0e7c2e58609163a174c13184550d82074c4da81d512c6073c53181c5073e0e34126824f00fa1c1458581f31536005c17b86d581761b7436a470581ea0bb43a081b08cbf073c0e8865f0cb61c12534c1cf03a21964361c6c314d12cfe16986a50c6a07e418682d30d4a18d459f9212a4170bf41725203893e319a8f9d1930f3220da599c39f072a07440ea8b32a3df14e492551e58332392a1b7c0d301ae15a40df838707120dcc1b782af05111b3e3678470863b035c18e828ca39f156426451c58e5e055a8dfc307237713c40a044db89b618343235199823215940df43098612194a8cbc04b0009464e0ec8004a31f0b6c5a54cf78b62013467b518b87a611641ea4d1d83ae1e1415185970b76186226ac011077d043e26a84eb021e0e2409e4d1b8a6a1062685c01300e1341e3ed87449a0747ec387876b01de33fe0a6827e99f70fa41e94cf78752108c8e24ced8f5a1022675c009000e496a673c56b0d59057e004815f00f12b1622b826f090a2b142414ce389760f5266fc5a90fb9337638787489973003c8d54cafa33a1fe491d4cab875647ca5fec35f06362ff40d74c9f98be010c0e881d5002601c464cc395073e089a5cfc6c90f712e5e11181e0962307440e9899901c227b2586cb0d008a012c5cf4b0d972e011c5de4a798d4a17aa53bc5a9252d26fe0e781d3161a29dc07a89be9383073c0e98b1114f203d44e04c9389420aec5924c8d83aa074c0088038990f0a8c30c4185839e074c06a8184990331f40278c1e98db0aec6304c5f974e012463e47038002000c2d987028e6b19e468d46ff830206b458c873485df0bbc37f4c5987360e541cf838d17d131560098ba697630c145d844018a6615642004c4d8a1211ca4a8c333063a0b8249dc539032908b64a880f5127508a611483930459312601f803909ce119c19a4c438b624a2a268c26308aa154a084c2fb09c604d408480ba899b13442bb84cc987f02041b381b0984315ac0e14c0381b63084147921b06de070425c8c029843036c1b98aef0382300e2af848497eb14242384bf389da13941e94bd98aea16042204b4f86ea158c31886b08c17182c905924095b709ac56d8b4f07a12f4e2078406979703648594bc389d219325dac4a108dd2ec617e81f8975b119c0664af985ae07ea488c45b0c09243618081f891ab0f441ea84e7099523461bd856b0381214629b868e8bb3214457c88ba8bab175446888d50bb22432468c5d30ba2234246dc55d0cd61ab22eac911124a175446d4b2d86f22cb22b3c56706ea1ab25d4c5eb174717cc5cdc26b24812e561e883d50bff15642ff4b898bee171a5bbc56525352dd61a3833296c719e430c4b5d8a0a11c25abc6bd17752d4627284ce969f11943044b4b848e07ea5a4c4c5023d1d7e3af877a968f075c0ed901a968318d431d8b3f89d2194a59cc5670d5d2cb62b392a2962f0c2c08d4b13824e009256cc63f15b2169a582c50515f52bfe27a92988eb7156c2b08484841b1d6c10645ff89ce17fa57ec42308112bee204921908e52be600b887095df0dcc08c8aed8aca070a21fc3730ad210fc22081c308b204641e94aeb8e261f02574c1d718750f760e781d307b92b9e250920693730cb40b7498383aa073c0e989b91276020c4c14adb88b6179c94e4ad98f2e1fba56ac5790b0246e4930851a959b11943024ac98aca06f2563c10507961c7c3cc4ac589ca158419a4aa78d4a18ca54fc66b051d2a762f685f3169e07da549c00923421b9c8ca83c9004a07bc24a81250562047a545c36f0abe05a40df4a878b66142c2044a8387524712536d19523420f2430f81ee9483076415d8ab6947f014405f800f041e01cc1aa924a946f139423a84ca943f035425f8480940f0c3432949e58ac62792502c0a9014e159408c837300aa06fa4f2c3750c621ab24b3c277019d20ce10485a7240607ba27bc4f70279208600781948fff13141ea479d89ee194a3bfc98d152603844f2426f8a6a14ec241426580f201cc13780cc806300c41324759806232e239fc03123c91c96018918a864f00c419345ff806217fa0bac03102e91c1e018877e8b2300c492343a5806248e219ac0310b210cce01883a4855b0ccc1c3833485570ab41c882aa8e0b042c53f46df95fe26ac0708a048d87052450c46c195d22bac32c8ae68d7f186423886bd8f7e202a34ccb2b08e11a1e2ab836924910ed61da84808c8b1f7c3ed8cbc8b1b20f43504589943e29b40a38b168b07036428b81708af7271c520814d147d100623a851a874302fc01d41a7834e2bf21cecaf90b7a2bf21cbc1d70da50e3e0ec875885f308240f642c7946e2a5c07b898e84570aec13e411580aa2a72085cb21028e28b2018cc81021604541ce839707420e3c5f48c930d861afc0098031187e089c64f82af03560ee41518c8709122bf457f81a78b7e2aea08ac1151926069c6108cab009e142c61f81d7239d)) (q (ReplayFast.packedGroup 6 0x52405e810b821625c4084805b0d82138c17d81d503a205244a2845504c61aec05c854d038a0e542c2839f0f161a4c11389ee82170e340e881490d820e6c0e78395073e074c28182591412048407a8c09181617dc60240bd83aa07440a4894508aa1aec2a686c1038a172c2f48a0f0106042405e89710a0609645048a1101ea135c19f40bd89c602f2084c1d1072a16142928693143102f60ea81d1128a115413186bb0b1607142c787d70f0e15cc40187b30686154c21580bb0b320f0400a83f1141902e60ea81d100b605244a28885029e1b0405b8ae9039e0e041b4819f03360d9c1b180b113ea28242538503142a25c422a8109002e1b444f4875709b607cc0f584fd18d61a94297405b80b6163c1cf8a9b03a6016c4da8135163e042c0e88a1303aa258c0e78a63038a0e542c280bd04c6138c17d83450172068c0d0819d070a0bd4393831681730d14298845504c6138c17d878b0ae6067c0cd8343017205f4130410b80b6163c1cf86bb153502f6349810a80b702dc0ea81cf038a074432f8133028e0cec4a9805b0ada15c426b84e314ea29f405e825901620b0c17982ef15410bce2c581cf05ee281c51e42c38b160e6c422869f0c36194212cc58b073618ac32840bd839e07441ad836114aa140c058405b839e04cc0a381d512a60cec32f80b7073607441ca82f3147a005c12f82f7017a02c412c8a7b08aa016c16180df055e293a02dc1cf03a20e541cf805900b608bc2bd425983aa073c4a981c50b1e0e7c30485e3094e29bc0548a4708961b8c1ae8b6b0da902f632f82f703aa073c0a3895304be005c19d81c50b1e0e7c35a836104b22a841c2817d108a0bd405e856f08aa1a8453d85cb0c110bce0e78133028e07544a9865f016e07140e883950b0a0bcc1c1837f05da0bec52a8a7d0dba29ec22a85030162162430d862f14ea154434f88430fae1a4c35145898b160e6c32845038b160e6c3168650870704cc0a381cf016e07441c1835d06b60d845238a55016207cc26d84fd0a0614be2be838d0ce61ab2281c6a5194d13f61cf838d0499136e1ca85850d25129e2c7839f0bca18221c1c133028e07540e7895307060bbe13182ee870704cc0a381cf038a0bcc19d86dd14f62a8441d83950b0a1a4c0998147016e073c0e88395073e1a8c53f847706bf16fc113857a862b00642298137826e05f405e42f3839e1aec177c6dd14f504ce0e883950b0a04cc3498a2c84b3005c12f82ef026d04ce0e781d113b60d7c32f833d026a28ac33b82fb09c6096433886b703a207544a4857d038a163c1cf838d248228a4131845515420e1441282f50e4e04cc324920f0c36172c3584133907607441cf858f248228a405b81cf0b32287409986810d0a18342978a25075a1622099c1d1073e163c9208a290b32287441d81d51292115427182fb0d6e223c0e789db016e2ba40e285bd0b6a162417986830ae6183430781a1033a1ca405c81330e264782179c1d10a560bca12cc6b703a207544a481cf13b602dc2be81c50b1e0e7c1c68d0f062a1ab4058855704b2490451482630bee482212cc1cf03a2276c2ab86b703aa25240e282591452098c22a8aa10f16209433f864a84b3073c0e889db0aae1adc0ea8949038a163c1cf86090b961a844208843108a2074550864b04b219fc4fc87d70bce112c51143158c3602dc68786b703a207544a481cf038a163c1cf92411a0228a413185990b7a2a8450e8589104a136c179c3ad144904d62c5839b0ca502de2be81cf03a20e340e9865505e61ab418a862d0c56048405b81350cbe0e0c0a38a27141603ec6004383839e074c0908a5514ea03e46004135839e074c0908585072a19543478a6316422c6c58580fb181219e460640b78caa15f41c686ad0c361abc2c283950d1e073c0e281d309fa142428183830d821b0c35b80b702921c145298a6109ae1f3c3e484a6816f1adc0e781d3024207540e281d1139e25145048a1101ea0bb41b184d7094e30243e587c70cfa49ac3c08787016e04d21c1c1cf03a2191a18ac2f30b0a0e5432a868f039e074418a83830c8f05440a6865d13c10e0e32a857d071a1ab430d86af03aa07444b883830c8e1c140a4894508aa112c50a85e3141d191e36084e305f616141ca86550d1e1b0c35b850309fa07540e281d10b1e0e7c3eb88232482191c33d878b100a05244a28263142920160ea81cf129e098c53243838b0a0e5432a868f0d861b042be838d0d5e172c356861b100a0e0a4b8c1cf03a2299c0a48a168d87073c0e886c2900b07540e8870502920d9c4a289f508aa179450a470583aa073c4a78455089629942f18a5e8d83073c0e881d312e205244bf438387020dfc1c1850309fa073c0e281d10b1e0e7c27187d71046200c92086470cf217f4532814914290c5632a857d071a0bcc35785cb0d5a186c2c283950d1e07540e781c50b1e0e7c0e99241100a0c545318963164226d458f8b1d0d6e0d1417d84e304c61154360834324d62a840cf819b062f02e40be8132862b07540e781c5062a0c5c32f814714fa29fc4a9870514f520160ea81c503a2074c5098a2d145625244b98a29062a0c5c382c6b705f6138c131845515421b0641288050c8e19e42fe46a3828e14c453f465f839e07440e98985028e25ca179c585072a195434781d5039e07442c7839f0162) (ReplayFast.packedGroup 6 0x1e720a8c63f09f904ce3eb813313960534527413382a204ca3ebc9fb15ea052452443eb87d60f4a3e7c34b24951f2e2548bf309011f260fd826704391f1e25289908f7b16c473947b385962c5c0fc479d86da07ea3c5c6a50cd91e1e10981f88ecb157c0de47358e6a293407a89a28eb30c0409e473581f603e44be435580e60d5403a4727934203dc525470582762682381c9e5063e0cca371c26901991af635e8e1f05323a0236ec1e30dab2cdc3a446cd8a6e1a2a361c43d0ab6158423c468781b61a1a360c74d0ede1a3a35ec29b0546385a351c29b0d1d1a8635286348d3b141c20346918e961db4347c1e303fa49dc13e468785a60a2a342c2db0d4a484c0fc86350966281a341c2d104c51a0616980d7051519f602786d28cf7036c145465f89520f4a32ec49f09ed192e3a581e28c93081431646478c5e1f043fa46458e9a4b04710462f809e0012316c2c103de48f44c846238536494a300c533066917f631e8aa68bcb475c3b38aac8b9b141c02786cc8b6b1eb4203422b853608aa2c4c29b03c515ee15d852487ef0e8439443f587ea0fdc36745718a0a16cc655456f8c7a18da2b6c4a10aa70c642848a2e8aa31af430b454b9cf216ac73845478aee1472297c0ef0f0a05ec10f80788a4b076c59e45038b5232ba27ec1db156513de1d58bb689c716bc31144e1809e2cc226dc1db0f79135e1b5895089a301345aa44a783ae475223bc1c70d0d11562d486448897014c3ac442b83b6465a213c1d710610f760eb86d0878b01345ce42618d72098212ec45704b90e861d3919282bf002c0af4385801e0e8210dc3a71385053e271814e8433086c1cc8218870703548cd43818ab228da1bfc0d307b90df60278a86833f034c0cf415386e2054a1b4c37323310d9e1bd8ce686bf0dec610434589e6281a1a1c30f0f390cfe2348966867b036c2404317861e13da18ac37111b50bde2a1869085eb29b42d342f3801a00ec06882ef861604f2176c45d01950b0e1a382ae84bb16042c3845904b9098e069828a84b31224655423b894a0f220f5c7f90ea5068e16d81fa833f0b54145419b89be166432441538cd61574357414f85f6192209bc4c507a504d68ef81ee8267051c4ff410b8faa1862084c41b150502f625d848481731a5c31440b78e064afa058c5ab0e69016e0e781d102e6307c2c5839b03aa073c0e281d1072a16140e980b700b602e40a8814d12d624f436e89dd0d76115405e810b0b960424058867506c21a3c35089e1107a14943c384e30ca6277a084c05b017205440a680bd03a2073c36e89dd02a602dc08481d103aa073c49e84550d7621f457481c5072a1614368869313c2149419e85970f1216d49368684821702f40e8805b017205440ea81cf029a24f436e89dd08aa098c35d81d312d602dc1ca85850d262784292833d033602c433883611a1e16f44e9810b09ba13844eb83ad13a1042e0e781d303a225ac2c581c50f0e1e2c41e82ed05f61a7c4e689df0c364742084c1d1039e074c4b584d709c6276412c89de817b016c0e881cf0afa0e542c2838d0a9602c40a781d100b602e40a68151039e0e542c280bd067a1a4c4f040bd8172016c0a8814d039e07442a580b10a9227542f489c906ba172c0e9896b0a8e276412c89df05f6075449e86dd13ba1154131887d02a602dc0e2920f0b3227441e6813313ca33540fd83c523fe31aa05cc1d5039e163c1cf80b9129e042436e805b0d8204d44b884e3038a073c0e880b9139e149c05e810b0162152c3eb88031072210c0a581d5129e226c05b8ae9072a161453286d1033e04dc2e586750d421a74347837d0c7e1a0c361419f8b9a134209bc1cf03aa02e44a7805b0d8207444e7813512e2138c05e8527038a042c058854b14ca1f5c05b83950b0a04dc33a868e826f073c0e880b10d8619c430085f71a2d042e02d86c1026a25c427180bd039e074405c89cf0296149c44d80b715d207141ca858f0b0a0e7c0cf87d71072042c3048a650d261b0c23b85b50da5042e2c7839f2482073c05c810b14be172c05e805b0d8204d44b884e303a2273c29381c5033e15cc93583430f0e1ecc3eb880305f6052c0ea894f11362ba42c5858f14ca20142fe8315026e297400a83f10782109c0d0c5ad0da5042e2e580bd00b61b0409a897109c6073c0e880b9139e149c0e2819f0ae61f5c40182fb03aa253c1cd839f0216299440285530b3628e409b8015043904de9358343026d067e02d81cf03a202e405b83950b0a0e7c2a48a5f02162994099868f1a1e0d7c3614133872a1614099419b8afa0e542c2838d029f1abc099c6930ce5042e2c7839f0bc6182205ec1cf0172163c1cf86bb0179042622a80bda482299205cc3950b0a1a4c05c81d100b6052436e8a15017a02dc3388d0f1a2e17dc68040b983aa074402d8149128a1b7450a8455039e02f405886b50172153436080b70b160e6c0e283950b0a172c35088430cea1a3c36185250fae138c3298970817b074402d81490b1e0e7c05e9241142902f605c81d100b6052436080b70b160e6c0e781d3017a042c08489710a060964504812101ea304c35286508213172c0ea81d1029225144fa808108aa098c35d8885029e15343608ae9038a138c08487d70f0e1d944018b190476154c61f859b01ea2ada085c05b0292042a05ec0b900b6)))) (q (q (q (ReplayFast.packedGroup 6 0x29f67f380d11ef529be5378a7581a6035c79f4a6f9eca03447e64a6d84461e12534c7090ecd20ee1238a9c8fcf076c28483190b561f9c41d427184e24902532c4891769298e877907914c30a6c3484a5f85360a6477f4a5da0f6088c6f04a558f7e282c83c4a538456477c4f44a4f8df6023a526cfd301ae42ca399c15b0e661db2524c63f094a0afc4b44a47894a0afc5634a3fa54a28aa41fc3a7107d28f6252810494731d5c8c64a378b521b4a516c74d14570a640f14a298576289e1018a25a54a078a511c04b0da528760fe80ad0079286631e85a6942f1fa41898a1589f2284e551861894230e9c9564a0f81de052c3684a0d89123472505c2990d2127a610289e8941307ec17f81f693ff09cc4ec49fb874e465a4fcc0d11d9127d60688ec693d30aec0f749e19d86034476a49df8522078a4edc9db1f6505fe15e817e92a312844a8896293bb049407649db81a23d3a4ecc1f703f60bfc10e49c3938616a42d790689387418c2d5906c9073081496045c79072171a4dac2db03f1261618c85ab239525468e1847286df0a8c244836e905f33740764805853a03b2370c3190b56129a2ddc76f105d16e62388cab0d7e1edc2dd9204840f001468187c108e106be4a881af040e035c06d85b9207644bc7888feb1b2e44f489d83a9009e0a8c367c20b0c970f7432545b981a6035c10383ab203a075c36786e10b723b2c4028f148b7316e47a18f811efe25fe2838489041611c44b8cb2b258116e609389711fde16e47f64971824e075c1d580090016141c02789ef0c5e0f743629143228e1eb43a586e5041616b42038b4d003e102c4e146e183ae36746a18d6112e2366a367cf0f1b2a3df489a91310c8f049c2dcc2a30912082c1b7c0ed19ba4b02103c0d701a60dbc41141af92a2035c06986cf104606bc06d80d3074e035c4d081d7040e16e47ca8f451d7a27646aa45b981b6034c4d0820703ae0e9c06b86e10b723b3c4028f288b7316e40278fff13a63fea2dcc1d7074e1b1437289cb21bd081e8ab8f191b3e3e0c4e99150835f034c06b89510d9e208c1d380d701a606bc0eb829f040e16e4759804f000a3afc2d687288b730a7c0eb83a701ae034c2dc86471e963d1c7a4820b0b5a1ca436dc74d2581191e0eb83a7009e27bc3688f9b1f421d2c3f7820b07b62d342d685a50b8217322dcc1d7074e356c4f78d4c840f075c1d382070b7210747688ed307b616b494089628b7312840eb83a70c8e34ea103c1d70b72278420e8207200516e625081d7130a107625083a70c8d0f2620589b4853f034c7b481d7074e0a7c6a28f1b1e3a082c1ed89630f1e46848eb87d30fbe2d342dc85a4853f36044f09161040f0f6c4e586db12c506be06b80d31ad2407c7a684a1035e3b1c28384730f7246845ee8ee2835f1284005812712fe107420f83c91f82306460a8fbf091211bc3dc87b70dce48bc38480ff020603b40cb836305620a7c15080a5035e2d2c0568b191f5e007c1038780879312843fa87b923420f241ed902292ff277c4fa8fc0904725fc2ba8577147e0ebc390c0bf0012276a367c6cf08360e9c06b80d301b60dbc4d081d70dc2208c3908f951e8a3af44ecc04f0da21d2c960820b1f211c860eb83a701ae036c3908ecf0c5e1e6491a8f268e43036c39090de90473c647c191510e430f6c39089ca8dc3036c6c1436f86de034c4ec46cf93ba075c20d80d701a60dbc4ec89f913f61b3c75d8ebf1d6616b4283804f15051b3e0eb83a710461b3c7d08f4b0b5a27a2367c3a709121b3c7a48f470b5a0f6c37046cf8a0e013c36748239f0a3e2c10583db10464b024fdc1d7074e27ec4ff89df1da616b494089c893ff3bd44fdc9e113f645844ef900293f7272c36d89c893f3075c4fc8d591ab634e46a989711a9927e60eb89f91a76277c6a249f9894227e44ef89859aca26146b349df8942277a4fccda713eb12244d149ef8a0e013c24486ce93c3049c4f049e9809e33ba4f0c48905462ed457580ec93bf141c90349dd8836035c0698f4d1f6212844e4879523e21fd480f49d98012002c05f80a313b2115c1d78385007a0c2c1338217027a091c2bb843a93b70e14177c2ef0079276605f80090016473410749d78aea160421d49d38416272c422c845258127462d490e083d7177c0f592c2939f049c4ca497f801625fa4e6c6a5174629e24e5c3db04162c4a4e4c4a10795270e10f80ad00e926d61eb83be8a5f002400582a30a5d268e2508b9f1769268606d902092ff02fc8e380a512cf0ddc0df495181ae036c4a88e4b03ae259c7218e8d009e068474b49679c96075c06b897f1d16386471f8e850912141c4b38e8892ff392c0eb80db12a2035c069897f1c62388c7168e3512e2383a4bfc1d701ae12844bf8e451c82391c70889858b5a122427b497f83ae210c39484f70c5e3a442448e1a92e3122428389678b5a32aa236c5070c5e1f04236496389420f224a9c39917bd25461d383ab1d0d253e151877e827304e409e84f5007925262ba857f099125162ad929e91b7013c71e489b897a0f4a447c2051cdd22161a7822680e307440ea8070908b1bb43a548439cd620f62d68e70907719e433145c983ca172441cc7e50e8d209606d82aa904728c441b481d8f320f22402c5ad0cf9200e31886750cda0d3491047d783f62d9c0fb479d86d6) (ReplayFast.packedGroup 6 0x47c47ac852f891211c214fc1a1040e268414f852f009e16b40d082070782128428389f5035e11cc3dd87a717a63762297c1a101ae081c7d8429f840e407a0d0c20703be2d1c81885ad0342276c7a78edd01aa40cc2838259206d06860ef8207168e40c414f903301b206847d9429f840e077c81885ad168e128476e84f7091240da103c1df0782081c14f8a550cfa036c0698f8316422c2c29781af1b9e1bd4536467d904619f237ac6f52359208e0ef8a488cfb077c7b2452f8546295402785ad03ae0e9c0048421142227ec36291af0e961e643d68709044620dc2028af507ae102c578852e853f081c0eb83c1053e034c53a867d104616b402785070fc606bc12c8dd113f3103c8d68963a506101a411c67d040e0a7c53a80d303ae0f041d38f8b054612245068711142247840d78dcc8cfb081c14f8a7501a6075c0d08eba853f081c0eb829f034219f23f1c04f084227ec676467d840e077c14f867d03ae0e9c50791188cfb081c0ef829f03ae0684783429f83be29ba103c20713f20a7a1cbc0db21bd0a7e14f8a1701b6434214fc20703ae0e9c250829f0b5a1f8a14fc207142e0f041d38ef5072e06bc41181d7074e0024704829f008e088c0be8b6b0da21b141eb874b0de2078450e8062872f075c1d38a11141a4362103ca1703be0f041d3867d040e16b450983968cfb285c06b81df12c60e9c33e88231fed0c0e1818652942f28b44fc8a16945b077c51681df12c60e9c88c8207104619f2531c2052361295658b80d901aa036c7a04a4981aa42ca516cbcb1541285e0ef90b09427013402481af154527e60eb81a093eb108460787ea92c716b40eb87e683d717dc0f547e789421f9a411ca650f7e283233ecf0701ae3b32103c20701b2036c7f14207a222035c7f941df83be081c81242b9a04203547a6420783be076c1d3901f0b5a19f40ef820701b23ec2103c20703be4082103c1df204a077c0ed82070342407a103c82303be0ae4103482383be407c2d684a103b61f9e1d385970f2e1efc4e4847307f61b4a15cc5ad03be076c1d387e7104603444fa8259057214147e248238b5a076c75a8259057214147ad47e79eb203447e042b9853a12240ed91db04b2285c3e642079ea603447db41df83be081c5cf81db074e0ae43f3882313de081c4b1898581a23f5a4b1c20703be3dba411c20721a91f9e10390f685733bec103c7e701a203540ef82b9040e16e414d81db074e3f4c86885ad009e1f9439483a120ed1f9e0ef82b9040e16e414d83a71ed226142d687e583b61ca4292874d16a916e675b80d51ded081e15c87e50fce0a6c24481db074e28342dc871101de052c10347e78fca0ae414d81db074e3bd42d68507009e1f9c2cb852515061efc158841f0fea125424f8f011e06484c77e47e583be1f9440085ad1046261406881db074e3f544b18fc6930b16b40ed83a71eba3db44b1c205145a1ca2411c1df05720a6c3f288010b5a12240ed83a714161efc901847109f2141441180d11faa3f7c7ee868503463f64118841f0a05208e0ed83a71eee1f348ed83130fd2284a400cf6901a23f423f2c1df0f5f27e475b479b963a03547a542b98572077c0ed83a71ee603447ed90d920fe16b402783f68efb3dcc06a90e485733bfc0f383a721b216b45df41df83be1df415c879b20f6294c875479ba3061d3c85242b98efa1e6c15c81df03b60e9c50586d1009e2e723cdc1df0efa0a643cd876d141609f415d907a8f371df425082b903be076c1d387bf0da211cc53283ff1812460a3bec1df1df515ee35d86b90b450f663cd87ae857343540efc1db074e302c14d88230b5a15ec39491db0a4a1d348f882b103be28ac532862f03fa07e4559907683bf208c2d683a703b61ca431781de856b12843fa41df9816208c4c28a9b0b5a0e9c14d8525056a0ae40ed87df234246743f291db23e21ca43a6871f094e12844b1847313921fac1ec83db0a0a13fc1f981df04420c6c5fe877d168603fa0efc80103bd2616605829b104616b42bd81db074e261402786d114c526166058ef9130a437c06c8fd4930b122452a457b874e15ea411cef518160a6c07981db07820e9c8698a5320ea282c3cb86ed0f7e1b444e58a651b02434406c8fd11422011c4c28e6b1bd64374411841b14920f2c41b90db092a0f5c39083850b0e15dc1a18aa70875304e2d490d6981b16a484c46b78d6e1ae430a4c0b9dfe43642d690ef18131d3c1d38bbf8532076c39485250e9a0ac45158bbf20fd30163b2921b06be19d25e2d04701b23eda5dbced101b23c9a0c1d21103052e8e0e481cb01cd2e7e87080d51edd2e7687080d91fad29566498a5517692a6e54d8ec896d70e9c8d389628343013c0d0442b874e10ac21087ad24bd2d9e352866e8deb1bd43a54b55978a28aa59ec2991de906861d381a0966f40cc0698f549663447c06b8ffc947b066451e4b219d7a034c7844b1fa23e034c7c94b1d9f2a03447ff4b1ba166034c7b54b17962e03440698fe4962f3d1406b8f7896173e54069912095eb2bd406a80db1b952bd66fd80d31b9d2ade2b481be80f7106c03d474f93d208143a791d714552ace06c8fc695472a8c6ea80db1bad2a8e06c80d71bf52a867e980db1f992a6e06c8ef6950f1a9433a4a0f8546283424485b90e22283a506c80b0e96283253fc2a32255)) (q (ReplayFast.packedGroup 6 0x24f20b3c1cb0392071c8d9816302ce05b44b5844908f125ce1808bb28cb3072c0e4897312ea19644bb4f9387561b426e7c489053a373c5b0417f893e05fa5d9c4eb17652d6615d8b589b2f012c6cb4f9182d2300a67fccff08e13e067c08fc51f7214147db4f81a45a142c28490469ef70b3c16881be9ef32d4c25090429eb3036c2414f5581b612fc16a8122915b034c3d948a385a618ea44fc8ad113e17444514f4fa372482c1734a7d94fa04122a3c5330a8e124a7a5c4cd0996139c1e84f4984ea07da55bc0a3156e029a7a2c3371e893d1e29f924a9e8b0bc43c0420d83ae07641064f4189e619325adc43316b53cf6553830324250f1e1ed83c69e5314cc272855906693b7676e8dbc9e4f01146ec4b4387522d0a506c3a9141920fe0ec883e9e2b0e9c368462f875218ba26dc3ab09b53c261d391f288ef1ad423b4f0780124aaa50bc5ad142d236e02688da902700444094d1d90163472772ced70db93b8e27c81789dbb011470a4ed785323bca673c2991df1324e0ed8ce696f3012c7344a7da45e1ee4239466383b62de22ddc27f0b76198a1ffcc9314f90ff685780d31ecd07d615881f487f312841fc83fd07fe2b9a1fcc1db0f060fe426d4ed38eee0c6a768c1c9039603a2767cfcf01a23d9a16cc4e50c6d090e16c824303f53b360e381cb01f93aae75585b11d292c66027850709b506c658c81b09d8f433c2d990c09d7f1284282841f240d111620f84449d7b142489c4eb58b6216cc8964eb38a0e20aa74bc0491ba53a2e13980cc9d13158c3554e878a0e1f043d691f71055391e2d890b89c8b16cc7bb4c9381a6324a721c5bb0cc92c465888aba9c7f16c48714e3186f61ac2711c5b31e050986130802496470afc2518b229a7716bc69d4e1f857a07c270ccf6d01a23f524c2c9851edd384609381029bf740240688fa29bbb3e7406890048213165c3df81089baf146c02d41098fea141c02781089bab0a6436047178e2e09f2382c0f3002a049c3824aeb95d611ba6e8ca6904f9373e53480ec9b9743a42d790e29b8f411c2d990589b3b013c0258e8c9b3743442d990e89b2f06640ad4d6fa1ba16bc86b4d67946643ea665cccb0b6616c48c34ccba2da16bc8b341a18a0e332c0d04d65861648726acc1db1ab1042624a810907a92dd61b68b749ac303443ff4d5b9ab616cc2d78f889ab73e3c2d88fa88b8f171c0f0482f905e078a4dec12713791b5636a8a2a9ab31b043944d55809606646a691fa9047012c0cc882323f50e5e1cb86329aa73b5c0688ec49a9b1c6c0824d3ba3b6205405c4d179f6203447a64d0f83120992681d0bb01ae3f6a08bc11703f12d8e14e8b629a030aec5e54cab86e21ac2607c04d1cd91c8639083849447076451147ff981e068c65587ff0ad24a6a677c5ad21b933b618c902c99cf0aec8da4cd5898a12ec06e4caf853a4102655c7ff181e02840d14ca7898a2a12578c1d7040a2bc2649cf4901ae3dea635c0d91ed530fe262863685970b2c3c34c21a1be03547b64c15a0ee03547ae4c0f85b61314607813698270c4c4b24c0f83f22bfc0904c0d8fb616925bcc2bb16f1302e11a8092981312ec1e983450c6d0f8693a83e097a72ea44e6856309952f2e14e8524977f0c4c3e64b9d8b5248ea1f9c40b0096002400583f296d72c2465e41eb8b5207aa1f9c07500f202b40bd808f07e6055a5aac74d0ede1a8a5a1c5b10e512ce609380ec966f013c8584b3182b242ba590c04f21b12c7e50b90d4963b16b46094b17841628aa585c5ad18192bd625d92129417075c3688a0a95e346949574ab3886a10bc19a4aa3898210d41ea472189d61c82550c0d920ed1f9614c87e494eb0a642d487e494ab15940524a49a5823b22516ce57086e41f250ec15920e51cce399896485e70bcc01e4a178b6243d2509c4c1141f10cc1ea4a0d8b62165a502c159218d27fe0ac90af01ae3f3a4fac5ad1de927be77880d71d91276e0eb8eda93472a1421b824716962ca44d189ff1409268e5428437048e2d2c5948a05006a0f42411c73102b5207e25182bf1037207c4c843eb895e0faa27ec63f094613f23e3d22b08e11bd60ac901c8d3b128c27b467d82b23f3a1cbc63706ea2ce215ac2bf01710a7e25783d2840f0f6c0efc127041200920d0c04f0d3905660ac82070342077c0698f5682b3081c0ac89a103bf081c0d081df2069056610381a103be0f0400484a1206a035c82d906520963ef4027850715ce25443fa842107ae0f6c3dc87bb0f6e06bc6b788110e5e1c246ee8ee5091205f48f0815902ae03a4148831301ea04941448991007600fc17f8273042e0b4c81542078342077c103829f056a036c58f42b583be3dec06a8b1e853f0684103829f01a63e8415a80d703ae0e9c7c389ef1e910ad614f80d31d7d0a7e0eb81df1e1a44ac1d391151ef603444f78fe6840f068414f8207056a036c794917b03ae077c1d38b31009e0e5c31786c51032475c96081fd040a426c0fc82b105a61f1c8be42b583be42da14fc20703ae06840ef83a7056a19f489580d7053e401a33ec3a7091229943f389a30f820ff400242b5840e075c0d083a7056a035c14f8ed2856b077c786429f90360ad2103d0d50343077c1e082070342036c06980d7053e2cdc75a8f531e7a141c2d6804f0cfa10242038421081e06bc6e3467d8f52) (ReplayFast.packedGroup 6 0x98c7a690290b46276c3c38d69024e00c481581f9061a0c2c43a863f204500c624a81d704c63d3401889db2052122423787b9245e168c00087871ad2049c08180ff06c61edc3848b3905420a4439b82e907220e2461e8c39168e076c0ec85950c361a0414482c51f620cc43b88773033a195459f81fb0f0221048138231204617e434f85dc8003075c01889db205212242d18b470b2a000414882af068e0d441a7813d092a11bc3db8709051e002c00480d71f6247846ec80790816068480f413d80020a440eb82631e9a00c44ed90290912168c09e902b0c6e07e431e83450c2e0f4c405901d0f7e2ed209ec0010522075c1318f4d0062276c8148489094611bc3db87d51776408a000c13d03ae098c7a685a3168e2ba41918641050e0ccc9148000827b098c2d18191062e04f431b84f507a62462191c5a30cc90a1e2d18b4715d2035c143866506460cca000c1d7205a00c44ed9029091211ac7d88bf50a121eec39780010a8e47bc2ec464183ae098c7a685a3168e190406b869b051100064ed800111da21bc47180f501be055a34dc1d71f6200c44ed9029091211ac5a3800106260c7c1a5902d0bb214242a3886f0f8e03d447646418b460a2c5a342638b462d1c06986411762168c1318b468c830a2c5a380d3055e0d1c14745d993b621ac46f80df1115168e0eb9023168e0b4c0eb902b00620b447a684a3056240a44ed80310912206a1b8c3d307a215842654369a04618fc815403183b200c40eb900a84a725ac09e423788f23d642728561099d05ae34686930a1a14f47ac40318f9e25d45a380db006208dc169868702d61ea211bc65117f213bc240416b968e0b4c33240318f9e25d45a38ae900620b4c343863523720d1c1b8870280631f3c0eb902312ea1cac5a38ae920560da41489025006222140b581fd0f520b3c199835106a6276c814863f10ea232444989290b7e03842d18bbb041b1fa43f6416b83ae2214812902312ea2d1c57487a903ee0b3c1998353205218fc46489290b7e170c48f890708c22e6a018c1d70f9e40941b4902304a60e2c0eb902b187a30e44ba872b168e2ba433282d102d63d3411b81f7047e00c41358269204e1b642fb88f3124a247c46288bb0bb21a6c3208339041908de12981d7187a30e40ec826704ea09b41088d69113e19044ed812710ba21c442f823710c9227e0ec887511ee235c48f88c9025a08de1ae85f7067220d411b47a992ea2d1c57491b916ea07ea381c3330ccb07e413381fa8bab084411e81f686d3075c4ba8b4701b62ba4173867b0d060dac7a68703203a199420d83d107aa1ea4413816d1f620da419985d5047e07dc13a85ee8bab2d1c0eb90270db22b342ea889f047a47923d4c1d70e064074332841b07aa2d1c33d902b204640b44f288a70f52409a453cb470cf6075c381901d0cca106c1ea89e50be617ac11f860a8ccb075c381901d168e19ec173836b0d0640ac811897501b62ba43e58665104e05b419988a7134608f481386d903ee09d42ea8ab3085e143439f853d0cd9229e0eb8fb11e9a229c725466583ae1c0c80e8b470d063d3433d82e706d60c4c815902312ea2ba4816901f0cca3ec426b892d047e07dc13a85ef0bda10cc356492d83ae40b45a3867b05ce0dac81590270db21ea634b8977125919960eb859506fa142c3d48731105a365c3328e4b0d2e268c81348a7837606644bb88a68e07075c5a386831e9a19ec158902b20461294381896912ef18fc814470383ae106c4bb8703204e107c80f4703968e19ec173836b12ea2ba41238b290be617bc18a82750e0611e24bbc1d71c96108480f46d98d621b642b1847892eb2d1c164867b060a07e2395cb470e560b2449dc3070cf51cae5a380db12d605045a380db12d604f416891b90d060d1c49d8ae904221cac199496b89d613c4240491983ae40748158f4d2052408c252863f123124ee5a381f905a2490c224833c8f9f075c810472b86da2be2067c273019d1c36272853d066919661c382ae863b0dcc08f81bc850718dc356416b85064a1a05dc4df0036167c0b580ba82db0c7c146416782ce3fa475e912e82cf059c89f850b1fd5059e28385051fe105962a1869281d7141c0ab402982ca2ffc0148c8303960ac464d8be51872373c24482a318de03ac16a8ca081d7072c0e480eb0e22202c5dd8c8882cb00a464182b117ca3b3438a87091da204062448c9a805304040148c6f17ca046614e8c9a82030ac40148c6f17ca072c0e480659ba2039a014cbe5056200a41488ba30e1648bc0808119174a1c3437981c9039a31ec0248065081e323a08cc1cb038e278c07e8bfe82032f94014829117461c3439780db039607240e38c1d0232055c27c84791eb20da4224896b06a23d1a014c0db0392071c17383130052307408c81550e561c2408087cf0a7225d208cc04700962e9465c8bc682032f9401480db02320da4080411997ca036c0e581c9038e25ac22481018902121c768402985ce036c4138ca5020204640b681690052003208cc1cb039207140e681c708f23d644f2844909ca24cc4b5865915de159429e80c3066904065f282e7063a04645ff81cb038e0ac40b284791eb2125424381010e2a1c24768411993c6059c08c8029032a24ec4bac53f1eb104660d981191f2211e2014c1cb039207340e3896b0052))) (q (q (ReplayFast.packedGroup 6 0x76a0e2c6e50b4506b610181e2830b0e9c36181ec8293108c098c5b11d65017663e8131035a01442c7857d00ba162c0e787ed0896074c08e8495008605240c28c7709a22f220a4cc1f02923212098c131174d06b60988c99035a01c45d341ad826231520a4c50705bd04c63f6805d00b60e541c68131035a0cac1bf8149038a00448d941c5872a017402d838d0fda04c40d6832b06fe05240e9839b03aa0e7c003919e835b073c0e888de8293073c0e987ed02360ac402c8c5f07360e541cf838d18fa31745c18c3b0752080c43a41319792217464c805d01e60e6c0ea81cf038a07441ca839f071a074c0ec824b042a2db462e8b831876080c0578959127e24dc4a5895712aa149c1a081490a9a095411986ff035a04c43a041d983b21b2242ec1d9073607541cf81d3002200e410b86c986fe31c2131c6c904c6318a3fbca8912ae00644c547c598c223cc5bf46c98406082462546c383b61d5a249c85d192d0b7e1d5849280bb21ac06981cf03a601743fb811d092a327c27c84931909017663e8185193221ac069837f193e13e40e7858f073e0e340e98c770f8a1b0c1258bc900ba1b2416f405d83aa0744205805d00ee2e9a3e2c38d07360e54435837f073e31740c28c7701a6327c0e7858f0b0a074c08e811b092a11d415887c5000e01442da83d707c524660ed8a388f8b07540e780a30f8a0292483d1a105d121ae0ec8c7089271dfc239444393da25b407189f083b3124c0c281d918ed09465e78c610afa07540e7858f073e0e346678251088608d443548f783b62dc2437cc9900ed208e14d8bf683b3124c06a81d90022074c0e7811b0562075401c81fd07360e341ca839f18762fa436ac2990da916d61d385b483b3162c24981850b1e0fc40ec46c9892a04720ecc49301aa09e40e781d303b2010c08e811b05621b2441183a703b61db447b827c9047001c1ca858f0b0a0e3402a80510656208c1f146c9892603540ec8007039e074c08d811d0562125402183a710de108448386c90626016c27c8401077e102c16f49078926163c06a83a703b2074c0e7811d02360ac44378421000e161402983e308ea016c18986c9892a2594364876890df010c5f78ce510de2d82432c49509a10b7e21087eb237a100a0ecc49301aa073c0e981d9097e04720ecc86503b2124c06a82790736073c1c681d305be046a0ecc493030a03540e781d30236047400682b1092a004c1d381d9161a00140ed87990eda09f447b890705321fac62349078fd62fba47bcbb905322f02432c49304f22192445c88b051123ce1ed8c628927124c64248ed8406192a249c49302b2124c0e781d3023604741588495074e327c26d81db09f21db4609805a91c7297c61d487599461762249cbe7092621d40688c850756073c0e881d302360474158849504fa1db43df847309f205c402181da8927307c642849310eb0a7414c8c528eff00143e0449384f20e541cd82a90b0a162c24981d503a20e7c0e98875091233444098b9111c625bc4a18017043a1dfa471c57d039e16140e980e112fa052428d89a490eb073c0e889fd149605240a391ec90df076c3b6481d940603844d445b5800a2072202c0050b6901861d4840f10de101202ec1d5039e21d402e88e300c22534046895a91c707540e781d11282023449e405d839e074402f808300ba271a43ac8e300ba21d2471c1d503a22574030894691bf01540b848d790de1022464c4a5051123164d889ad0c3a26ca45dc2bb058232ea3d0c58b0b1e0fc40e98cad170a32c45f583db04121e82453c63f1065227e4c88893902a0da2445c88b19822104667488b8842109467047c584621f1200ec01d003624e2442c0f901f625ea43ac1cf03a227dc04089d490e320dc002879890df1e9c2cb47ed81aa1fb2435cae312be020c5214865839e07441ca838d01b2160c4dc485f8a3e016a3f6c57d072a16141c680d301a21fb242ec39b072a0e7c1c6823518b9210620f8423179d20c62108836904711d402d481b8546082c3bf47f787560ea466c47ed8656375a3f3c3a7075233023f1c1db0e9500060008f92878f00041e3465d800219723efc0011a750fde00083f6821300040844571800215c234ec0010d391f760008b428ebb00043ae47cf800235523e3c001146d1eee0008a0c8f5300043f147838002298a3b9c0010fcd1dc600091968e6f00048d7472b80022842394c00113f51c0e0008f148b9b00042e6446d800211b2317c0010c5d1076000841c84b3000412c40b1800202c21fac00107e91b4e00086d289a300042684701800233da368c00119bd140e00085028d97000454146c7800220c2362c00118f11156000845489ef000427b44e38002138a34fc001257d1a6e0008a768d0300043fb464180021c022fcc001172517760008b988bb3000436345a380021b122cbc0012381165600091fa8a8f000439443698002476a1b1c0010fb90c8e000919c862f00042cb42e980021f7a002c00100090b1600086ca851300043c142878002208a131c20b041230da0edc0010da107662be81d5039e163c05180a5048e10ea0ebc4f90626016a0cec32b00b502de00085b3016d00060ec81d70002402a09ec30b032100c6278813a800300c400081d704c63d3481485a313b61e1c0fc8d69061a0c2c09388750c6e0da2018c00103ae) (ReplayFast.packedGroup 6 0x202407b89c115ca2c3c54b85d30b3633d207bc58b073619441c6857d0d62073c07b8a4314b629642e9861d1a2903de2c5839b0ca220240e980f70e8223144c7859b19f9089e40481cf03a6089c4d789be8657163c1cf8608828b20240e781d3028a24fa128c80904a23192141c809039e074c4e080fb01f22622128c2c11a29089e40481cf03a626fc07d80f9130d051640481cf03a62212097c0410afa01742c5805b09960f540e981d510260e7c4ec8b2d124a0e542c286930a3619b202dc39b072a0abc0a281d303aa204c020805d07360e542c2839f071a016c7ac82af0cf60b944ec83b30d260f44596866c825b16142c78419073e0e54113839b055e0e3463e8c3b193a2e9c5f48c91054624a202dc05b08ea0ecc1e9405b99320e7c2c792410b1601041cd865103a60754409805a80e32c7458f405b872a1614349839b055e0e7c1c68c3b193a2fa4151812c8083162c1cd8395008201c402d812f097611e415782e70cd624e2097c04100b60e6c1ca812f065611e2097c05b193e010403887e701b60cbc45180050f5a076c3ab858b0736194c14182b109f204bc12881d5039e0e7c1c6824d015218e460f918d09262f445eb87bd108220aa197c39b072a0cae24a82af008201c402d812f04a21f9c40481d5039e0e7c1c6867b0d0e0ac412680a912962f22128c58f139904be3f388090b1615f41cd83950b1e0e7c21d8b3f0d4a094410b82af193e3cf40ed867b2482125423a8757056217b4118892d18b2323409792c30bba2dfa16ec2231699016e60f8c8500e201042be85850a36320402d8251872a1614349878a80b731f41d5850700b6106c64b85b111ad016e02e858b0afa0e6c0ea81cf073e0e340e9805b0152093416981f904a21324409821c84a30b4c2c5839b0ca618da02dc3ab1012016c1898507050e2f220d3c907139105161ca838d10d504be0e881d319f22e2c5f88263129d01c61ca838d11be01042be839b072a16141c6851d055e21aa020c14500820e6c1ca82a703aa07440e98071002200ec1d78c99076601dc638839b072a0e7c1c68c9117d230ec471812f174d0516020857d0b0a146a020c041072a1614349838d00b61e2c19740718082162c2be858500e23cf428f407180820e6c1cf83950b0a1a4c1c6832b00e205145b38c56828b11d4083804107360e7c2c79241072a1614349858b0ca60a9c1c6832b044e01c40a28b671a31051614d8be7025b20242c581d103a6207436f8705034e2e32083c39b073e08741ca82a703a2074c5c28c41196232dc40d8bea80e319542be85850a3d0106020861b0afa0e542c2838d00e21954197885e80e301c4083801103a60754409839b072a0a9c0e8803b001a00e41eb83af19320ecc02181fd00ee04b46208cb3196e2fac5d582a3025f088c588412d825a05143a5812f0e0633220a2ca2b1046078a097c7450e961f6c3818ccf197a3332096c39f0b1e49041cd81d1072a0e346278c1718963144629923f174217dc14e817d1401041e1cf858f24820e542c2869307360a9c404838d03a60874083812d025e313c6258c5116fa48fc2fb829d024e269a097c39f0b1e490440481cf03a2074c14d812f04a233c46158b8b17e2049c4be89ab134e25bc43185bf028a1cda128c29b039e07441058b7b171a2e3c2d485f711ca29445008147094d04be40481cf03a6263436e80f5146904b61cd839f043a163c920880903a62e146208cb1196632d45f5820b0bee273a038c39f0b1e49041ca85850d26162c1cd8653054e07540e9800b001209440fc80390562041c0388b85188232c46598cb5041617dc54a8aab0c1e2aa2083c39f0b1e49041ca85850d26162c1cd8653101207440e98c531a12344c67c8b910bee082c4ca89eb15562aa4096812f020d01c61cf858f24820e6c1ca82a700e2313c6258c510b5217dc37f8a5680e30a6c57086dd043e01c416e820b175e088c67842dd96e6088c5c6425182b200241cd81d5073e074c0fe821d102600ec6678cd1188a32b46648ccd07ae32f45aa87f080830e341ca832b00b6327c27c858b0736194c02e82dd0c6e12540208c7109b63212020c39f071a0e54195805b008209342c5839b0ca6017416e8635193e18dc24a81d5039e163c25d928501522f2444582508083327c2c5839b0ca601741c682dd0c6e12541cf82170b1e4904404857d0b0a1a8428e84bb008233446228cad18c2294c6644041901207540e983a70b6a0a241eb841b008217bc3e2823119261e82128c05d07360e3416e8809195a31b412843b589760ed41e9494b8f9e307a4a3cbf117ee18fc5fd463987360e541cf838d18b90a0e2be838d051e18e43358282928747a407f49418b520c5a49fca4501ea267a49ec5ab062d055640485950e620552494c40f04462ae2437c1d503a221ba451c8a305a62a7a0ebc4a1051105560cc815503ae24a249cc6530c6510162828404924b0e541c68331124924de25182de925b463461b4929833247142cb492580b615f42c28518923f16cc58248f389420b7a46fc33100b521d63a6854690d70cc4173481d83a2074c36f860d1039217664c92369013017460047ed81ae49523a0c9b101ee2c3a37fc29d17c10ed600483b48d930a6c36e454da32a0ba2293c0490b5a20221bfc2bf18d10d062d68cca8467475c96041d9808e)) (q (ReplayFast.packedGroup 6 0x125420d80ff0e321c5490a86e5003e07f40fc81f712e608c404e8091126a02845e3486b98b604045ff87911702072c0e681c71872080c00f86eb0e36250a216c43308591e4661c8be51912072c3c88c5b040a045a3c8c029039607e4379c1fd022f0dbc64d41018202034c5f28c6f0de60fa409b8ca102321c3c38887490eda30e414c8a2b24a607f408b8c5a8de704040698c6f17ca2e0437986eb0e5b1c3c08cc11917451bce0e581cd004e007c08081fd0e5a045e08b83d2804f072c0e683d7004e32241058c3882af072c0e6820923521e44013410182ae12540808be482af257460e8157002630e45d280470de5055e0ab8c1c8e5b257c6444157801a010c0e481c70e5a2e9463d850702ae1cc4435472d808607240e681c700a22f1c63d850702ae1cb437d8b35011d040608081cb03922bac07446c5881e1b124afc20918b5257661c8ab5174a25740248c7a92bb2ad45d286f3875607240e685970de6018c1118c8e92b716cc2108380813b117404e49598756072c0e384a11033176491780fe8e3f2644082871f1031255e6c089558b5a361a122c245153a0dd40fd44b3823612cc0a047398e7201ec3cf494f8b0e48ca4a6c04d0e05252e02685b115f9157e2af929a928f293c2ec4945832e1254091493f8976073a49dc55b08ae085230fc61f0c2d0b6627782d892731dfc237492d8a0e11c402783ab0efd24a612e8c28924b09f45348b3889e3094c278875912751b8e3db87bf23ae347210dc21b138a499a04ec09d0dc5241e31f8acf05d1238e2d9850b0d3d031e13980c691bf0af48d446038d4a29e45d48603249d083631f9251041a169a46bd29b02450b5e57c82d706ee046a462cd070b4d229e15e88a6917716cc882433b883e4acc3dd4181867606020aac4bf02aa287a451c4bd039d222e3ea8362910b21bc7c684bd226d21be25d84bf1ef9073e0e7848490d70eac023859481630ea420780b08cd709a45d6437b86f619aa42fc6a50bd921762b58367104e3dea0c0c147030106a60e5852d01c206a2300c4e7079a1802420c3250cea0dd4147482b84d2032a411c55b088120761bc86ac90370e2c3564809809e1f9e0238dea8f8b013c28585b30d951d461018741857a28fa39fc49108fa1c941e68f590b0215fc2ba848301aa056406c84cf13ae10f439f874120e61d4475c8f171dbe3c145298f128ea31d448179109221e443415283a9009e081432547519ece0aec3a89039208240f43d0c3a9053a16b4292475185321d3c89883a9009e198a3a0cecb1e863ed47f68fe10e9e3f2239fcb4b048e18c454e4725877e0024241442989ce08521f0c34d03a9066e2cc83e103350f0e1e184288e47157c0e040df81be26640708aba81bf039406f899a8cd715ac0df4315862a19ac16982ac8e1b33ac05a47078a76117c10a47058c562fe237fd01d218e088c6f446dfa18a431c2fb90c88c7312dc2424633846a39e22e3c5b10446103c2fb85c68c3b12d45074609891e0852300c45907e117fe1d389072445173622e80ce8b7f4ac41b4458f8366046a2c5c299057a352a2c2c2051a7d10b621682148afb0ea4369431d863a07022a1c2a31de1147679082992231136e26d829914fd136e786829b1e71135e08e812301f713c407d4493836604720b4cf55097e05340b48478880f157c2b28478878b46346628104874b16bc3a8439f8ed21ee45b24213a2d20a6c82542118422084c0ea439b8a860d649254395876601041e9438d8902251424243818a0a1b2a1bfca3319de359a19ac04d0842247a199c1ed23fa0f2a197c45908ca29e2195c28f05161e741a381d480830104386432780823ca2181c04115650b360208b94858f010426b42a980823122141c0410bfd098e0208ac484a3010439f424d80821c92125c041064d08ee02089f2845b0104383422780820e9210ac04106690756020833283a7013400241d18c760c0c31941cf80820f542ad918b09021f2c300419d89de0d0c32982cd023d055616d81f90c6e0c342778652829b0b54147414580aa06dc948400f801e1c8a097c5070d3d04b60d9879f020f047407dc301028103e62d886ca80bb0fa444d4041808207440ea812d0026217202dc4bb24d1010602d87e7025a004c437840b01f203ec0208bd117aa013c2d686d2808303ec02d87e700821dc43d6805d19d2334c68684210b5a497a02ec80900b61f9c07d804b0bb248bc0ed876d02aa1dc43d687990afa163c21e80410b1601742678107198233342d685cd080e331c27c814d08f2499c6564107901207540e781d3147a129411d822d09a2260c1eb801900762e1a07dc05b008220246198c23184e30bc5de84a50b5a0f1207cc01300a22cca07bc5ad0ee5016e02d8395071a06741c6805d00820e6c02d82e103a60754409858b03a20e541cf8651055208740fc822701ee0e0408380f913ce2a644c78a8f01be251a07cc80911760dfa07bc14501f2202202dc57d00ba162c020805b0996074c0ea881307360e7c1c6812f05ca085407b8a85049603ec0a2822784c62e0a0a2c809039e074c16340fb873e0e6c10a8809028a093407cc22701f603e4639424d83d2098c5bf42279012073c0e9899301ea28ea07bc39b071a0174172857d073e1ac4126832b044e03dc14182510ba6051207bc58b073619441c6857d0d62) (q (ReplayFast.packedGroup 6 0x13f2013c3a7004d037e06f8442833711440cd43c38a9e0f0a096c0d1025905162bc814488a703cc7bc40bb88a602ea49dc3a9163121761d383688d33122434c40eb809e03aa3d8c2d310b91c1e1d389408cd30c143d8416981a605a2249c0d10925195e21b83d08b9f0d34334456b8a6a24ea2aac4ed0e0d14ae2b58e3088cf0194641406380c631d21fac3a907e90fde1d383f686cb0e9c4c88bbb0c7e4a4c92892b50b4e1144295836509b20f2c1b185cf0aaa195c5584229845209b48e4403588ce00d47454939875624e2193c4c9064d258e76e8029801600a4948495f8016091c055495d84463092202c3ab0b56103c024840485ff087410c82ff03f50c461558310905b10c441687d08193032401d495988b617ca26fc2bd057e3d8a0cdc4df03351f4605284390fa10d7e2578214855315947a5835f0c69032610a84eb0196032413982a88623086418842a5914e443c152902e928f0aec36a4943890e13da49aced30f0124ce24f84a31ecd229e76b8caf1dbd214602690b0905b11a42f54819875600049544805849a12123e8c43104291ee62b18caa8f6309b410e47958a6a156410a475d87561d722c2c5850dd63b6a3c8d10b207644ec788874f2119146e29a855b0a351d4e14d822315ae2ab2396c1170d0f145410a41538b522e220a6c0db05aa053425f81530c75071e34382d3038d1c662ac84cf0afe147a38ace4324cd1a6e1d4840f0d351a6634c8784825f013c09745df884a4abc11a87530ff2177a1e3c3a7078d1c2e1d386d28df302944b380a680cf088c207806686ef0ddc57646eb8406082c77641218242047c06881c08d6b09d410b45859a8e161469e43a38a5213643e887b10745185610182051b09163614d83630faa18521b0c6b506c216347a246698cd22142374c0d505a21afe0e3828a899315e42c384c88cf7012434f463785462eec10286db1019116668f844b809215f21fdc3a900921f1a1a5c42f07ca0f3a184c20514490b661d58362839b035445141a78756069a0e5c67b038f03c48dc419f874e0c5a0cacac10a0503c61a3879d0cca03c20abc3ab0c1a0da441686608233036c25e84d70679045e2428483020312d4248821481ff122415186be81e32ec40ea409187ca0852014c45908ce0292013c941084a33ca010c02100c631d467d802100c631d40328c83039a071c5c0802917fe03540788c5b07a60f54013841b0dd2485407f812303f602841188091178d03fe0318c75170200840788c5b07a6009c375876b00522ffc64d82b105a2040463740f18042018c63a802917fe322464d8b8101fe03c415883d307ae055a07fc065190600840318c75067a287c6378ca1180e229a078c02917fe00840328c8301aa047c5c08c890412326c0e581cd090e46fc5f2867b18de007c3858804805300840328c830396071c014871501fa0ac40788c5b05820aec6508c6f01b60cf4145863705b20c22078c1c7039600a438a80fd05621be4079802100c631d41e983e70f2100a65f2802100ca320c3848ed10232121c19e8c6e8043008463d83a901e100860328c8300c631d425e8bff092a072c0e380ff0e2a1c240108029170104065b08be481e3018c63a8065190612f40788bfe8043018c63a8065190612f45ff8015096a12a424a81cb039207340e380ff0e2a1b9401083d702020fec5e38303085e31ec024804f174a307406c850f031204ec225809b1265040603183d118e900a6014806519062f9461c8ba305220a640ca40f1892a072c0e3881880c7067c5d280f1020200440328c83039207340ac8483022e323c61c84f918f6088c20785ad12c6018a0cfc19f06962f1a0cfc19f07f7013463d419f87f6067c63d43fb874e07340e3834b128e2f1a1a5c10100220144435419f98720404644841b0842107c5e38c95238e091c1188c5b040a06120cac67b18dd03c60788c38822f01946418043008e003406c8c1c81e3326c5f284870202072c0e482a301e21c3c3a492c1191207f4014820503f2316a080c1cb039a2e0464d8c8918720f6c10580210dce1d149608be481cf1c34540808f86960652032c1cb00ca2ffc0cf81c7020231d407f871b0f2a27244ac922f0f7211cc1fd8c7a80cb019462d808f18de045c0e581c9039a00445f28b811872080c14c801f0e16039a08bc10118ea0564006804317ca023c63783ab0e5a1652047c117002246cc02183ab0b2a1cc463d8117002246cc021819f020231d40758c1d016a2f1c210808e81d707240e380ea822f019462d81cb17022f9461c8203022d023e0e681c7011e485c1e546f38b660e02032cbe518721bcc0fc81cb03920ac41688c6f05320192379c1cb0de5067e0808c750942127c5ff8ca1033e26d40fe871917c9067e5f281cb020231d462d8935170230e410181cd003e1bac387849f194212845ff819f174524d661c810118ea127c65084a117fe0eac0e581c900222f940cf80e70e1e1654021886b82b2003238ccc39039607240cf81e319ba039a0cfc2910532067c637470b8dce1c2a080c1cb038e04045ff871907ae0fa41f38c891702009c37486eb0dda485438d87ef01fe03f424a84a3056232843c88c5b0412286431b4791839607340e383d503f207ec20d8231013a02445e380a11aca24d238cc10117fe072c0e681c70f222e0443583d307a2) (ReplayFast.packedGroup 6 0x60a186d0ef00f208a4102830d0a3a0eac238874f10ea16b47fb80d11f1511c628e83ab13c227a48ca847105d1147628e874f1e56036476a451d8f36034406c8f94861b0c343be874f1dfd0c36235814304f203741d5820504520564186851d05620af42b78f17229a21d42d485ab2292484c8a7456f84520814186827905560eac67d83d304320f5c1d7856f053221d45158a910e8a16dc606456f875611c40848f208a3b1b5477f430d875609e40ac830d057a1b5478b84710a4a042428e44718b5a3c82186c4950756056418688a71e2e453443a8a2b0b5216ac3a587492292453c3df876b0d4a11cc3ec827e861b0eac2628f3b10ea16b48b94229a1ee08a4875807914a6081409a82b1057a0c3477d4359942a11c2186c29b091228ac3a587490f7e1fa44b68c670c2e15bc6fd4229861a01e41ac829b045245e406c80d520023e5c331839d809e4572114c22906b10e6e1f48136861b0eac03c830d06b3460c8bd80d51e721d3c7d0430d87520eac8ae822994a62e7a03cc9ad00eb09e403c84db00ea01c411490d480f3297c03c41c389d6204a03cc07902b23bcc03c807504f20aac135830d0b523be42fb81c2861b01d403c8efc82cb0d640b2416391ca238446e88630b7a0384474839b110501e603a807904d6058c14c8279055629d41d488e50bee434a135cacd049724441e8407982c616a40ac807901b21f940ddc3ab218501e60b185a9053201d413c82ab133a06ec33e8079049609ac303424b81aa0a642d481591ab20eac47285f7227506ee0ac823d0dbe181c0e1407985321b044068163037609e415581591cd23d9c03c8199180a092a0e1c8e51ab106ee0018a7482c701d40ac90c903760a6403a8279055643f486b804f0d8226747ec87c1101a2b6c06c816321c506ee03a8a0b0752435a0b1c48918ce186424a83d3075e0ecc1ce415f875e0f4a03ac1630286057c4d180750532091413c82ab0d8220340dd80dd1ac2070c86990d921a220a486d41c38f82070c743898705e716b487b41c3875225bc87041bb85321b040a180d50376070c7b489751edd070e14c81c31cd6012c0cc824b9132282a0e1c3a9009e282a0b1c15f134601d40b180d91fa20aa471e416380ea0a640b180f3100226141d485ad1ab1058e0af89a300ea0a6412282790556037417986c10f82058c125848918ce14bc24a8cfb07a60f541f383b3086604ec0e187271ed214147bb41638532268c17986c1101a1f048f1816321a2303c1d489a682c700242448c670a5e186424a84f90cee0f4c1ea866d0ce60ebc1f383b30476058c2a242f3a1b239d4154c3a9009a282a125d0d1181e0ea4505415f80ea0a6413c82ab02b2431486586c10f82203403c824b1ece057c7e780d921861224633881f0c2e12542fe90cc8497056486590c501aa1a1486188292199057e13c82ab00ea0a640ac86c1101a01e47b3815f03fa1b5415882bf219a1a94350830d1681057e0ac8f6702862ca40fc8e690562012c0cc897b11ed01e60ac90cb218e0a6413c80090016433c33c86190912430c06c8fcf055a0c643a98af71bd20bdc346868b0a820d5c03c407582b23bcc13c89a300ea106c2198ef50752487c52f8efb1df23bfc70a804d02be3c0431f84a70d96163418984f90cee19e43398f0282bf268c70a804d1df20ea48f1800900161b3c6a083e919f60fac24a84bb19aa08541798ef7123e3c0c3528511153a19b433a823f105615040af8953049508a61d48d5880eb3bd41e883e907ae0ea490f80751df23bfc6a08f010416241a03ac3a923c62ea41e883e9075e0f544d180090016358467186310c560aa40fd81f90cd608a403a89631a823be452f86ce935b3bac13c82ab135e41ec83f9079143a0a644dc8b0b135a2c2c14c89b1137e1b448eb84dd210241dc4d58d74937f426484e90a901b212ec7e58cfb009e1b3c6bb49b9875226e448888e50bee42624dcc3a907a2426456685f711c926be4d78a1c9367122429784f91776186484886770cf21e2c84949afa0f609e483a83a9053226bc4d990791542335467d8a8511b61b3c6ba49b3a0fe16b41d4908113632f2c15f8c14935f41fc83a85ad075226b6244854705321c4c3a680ed145641e409281fd041605846ba49ab897633ea4d4c5ad1d0d264e15e81348c7b08144c945518912484c35084950c7a154463349a7941640824d2c5ad1d6526760fb899d03f5267e02285949327264c51547c787561f1a0cac4890329267615881fd0da921d643a8a2a92e325c4297456f892a15ba097c5ad081e04ba4cdc205029526661d585b10211265624484f693270f743a54991986a14ba0cac3ab0b521b4427b87d3092a0f4c1ea83d70836065465e498f800a3a1a4c6c04f0af9262e2d6896093130ea40ed87ba930f141c2974983892a13da0a5c2a325821d2c38887bf091214bc077814b000125f615183a90e6d25ee4bd889906e606ea4bdc285055525de15e8205026b04d45f14975875225be2d6854692db1d243b5874b0e22122467f80ee92d30ea402788f692cf088c39b49618c5e3a1a3fbc5950e1e2ce200ec04d03b5005e3fb801d12c2005c4ce4871853613722aac0f1051d0bd61ed82090fb60bd2209c5350826147a28dc55b0aaa120428d44fd85b6048a26ec20b03c506a626e81a888a30e9c43844438756)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ec14e80f301b206f44128025038a125423d84bb050a08a45df813302ca19ca142c5ad063219e428585ba845341840a8906e838b048402780ff075206ec14e80f301b206f441281c4835f00940d78eda838b0f4c67d83e702761cd447b41af853a03fc06c812111b60ea401288f705620afc0fc8c09205503fe012902101fe0486012901e81ff00941d5807900ea16b481490231db6392c14e8489088601343fb902b1ad20fa467d83d1092a106c592891f05621544816407984d601e407f81af030604840ddc0251db5048603a85f704f20a7415588e5024106be0129022834307e40fd81fd046208a20c1c025205103fe012902680f3009403c80ff202a3b9c835905d1f7e0aec5b080d90ed2415c8ca8b252352125467d8d7081ff01d42d480ff00ea16a401283a90306405c7d780d90d8e3b6480791f10fd20a743e6848916ba0c4c1ac90188307009481482bb00ea16a40128bcb1db503fe012900d209e2f1415d83ab17963b8203cc26b00f2013c07f814b804a413207fc025201a03fc8274079804a01d403c8ee7202a41ac15d87a1209901e6012826b00ea16a403c902901ff0aec03a82790556009476d85a9053a2f2c1d488e50bee412203cc2790556009403a90171db2404414e89b90da501d68128025804a0564779802500ea05641fe802502b2432c012807502b201e486180db215d01e60d08183054603cc07f8079028600940ac846b029603740fe81af03f20ac416482d3050a193c26681bb229618fc2518b0083770eac0798b29219a39a449987ce835f052c10280f3028611ac06e848907560a8c0128159211e06ec389877123c206bc1ce41bb8f8220344d941a1804a28120c1c02502b2431c07f8079004a05640d081c501b6060c1ce81af00961f1c861418381b60a8c03c802502b206ec0c1439d9bc6266c6ff41c5804a01d459841a1804a01d40ac90af00f200940ac80db218616a4151802502b20eac244814b0e86151c34e81fd04461dc40fc81af05a6380207fc159004a431203cc02500ea27fa012c0750342035c01280791a0627bc5378fd506de191c6af4079804a068406d8075149900960d080db004a43440d080db004a439477b82a301a63dac86f80790752013c2d686cf1b060fa41e8841b01fe087c1118ded08aa39b40cc87710b2a165c3d68731242a0fcc92f40ff8342036c012804f21ca25f477b4025873a01e40d080d3038a16a401283ff01fe138486c43ff93323da20e2c39d00f20684069802507a2106c0e28b071ed107160e280ff86de03fa0e2c3ab21fa436432b89a51cea1dc43d6402587560f5c1f483ff01fe43bc6c58b21024e082c0e2802487ff3da47b68d5112fe3dca07fc3ab054612240a583ff1b0216b428380fe87ff1fdc105804f21a50e7603c89f512c23bd203ccefb00f20e7487b836f1b0d0e760d080db21c101e60d080db21c243dc1d581a100f2034c151848907fe0e743fb8f9687ff068403c820b029501e606d80d700ea01e480083ff0c8e3ff21b7c50319f506861b781a100ea340c4f78fcd1afa036467d90b30a071254281436f834201d468190b513de29bc7e6820b024e03641b790b28b6f09cc55b458d8b1a16dc568861315bd16de308860f15a5163655f8abd0c1a2aea1cdc57f09d60e141f141a1834201d485a90b72176399c858858d1afa0fa467d865704d642e44cc85f72166209425d84a91de242f432682a30735163603a90bb21620ea459b90b50a861b3a0d0c0750b6e17f485b90bb0b5a16347b280d52166141c24480ff8d3203fc2e181a08b1b17f403a90bb054616dc85b85ad216a0ea402581990ee21b3c2ec85970e6e060c3d68d7d0df61cbc10f858d1bcd17f603a8ef08b6f01d4858458d87d20fcc1e8841b24bd16268f183d507a20f9c5e9456f891224b2298ce3b009e396a281c4890546319c23887b703fa1c244ee816088e34b045958c66853f0f9c14f445587d21c8467d439b8c7e2c0a0decac9037a15a41ea430d861624320e9c1d30fb908a62818b0908a901e680380d7225501d603a8078829f07ec50489d907160b8209ac5f703322292090c5a90da214943e982b103f607e411881fd16d6140a03cc15902423bcc090814f00f208141868a5305360564515874b0f7e3d9c76780d512da430a090c47100f20c340a7829b040a04d415e8a53045209e4090826b0a621d3403885470556239445a85f7043245c41cd8f888a63053c03c82050b120c32238c14f00f208141868a5304520ea42d685470e9a28ac3d781090b7104860a7830d00f2294c7b48079061a053c14d8205026a0af4158822901aa03440908ff922b23c8c238896d145504862628a13187e329c31d83430d520482110c417077d060e0238966829f01e41868159030608ac15d8769245e053c36a81fd218a18541108160829f0c340c182bb029e0a6c4b48f1a8a3b125467d41839df23084186822908e2319c24a818288e312241d586e28307053c186829b02b225b44c38a2b040644c467d8da0829f3864186822904f205640c18fed01b23c4c0a7879083070c341158769245e0aec0c18bb70daa07f4101822102c236b406c8d62844303cc0928103092a0f4c67d83e70275060e18682291df2053e11587670faa475c3b6871105760a6c2448dcf15ba29b45ac8b2301de1864110814f0a62) (ReplayFast.packedGroup 6 0x2ec0fb80171ff205f47914163875245748b090491e360a8c0b142fb87ca135422b8c2882cb0ea41cc83910c0e08bc17d81a9060e0bf418280f102c20e747c2916302ca425416088c2873b0ea426c850320a240347a9839d1ad5140e281822322d6425c3248f868a07373470586491bc9136646388cb0b3622c217dc391073208bc30383a922d245848b7904f1c1217dc11188c683530ea42c6815702ca18fc8b590510446382a0b2d15d2092088c7024157922a239c309892a81eb11b425a84bb099a145c2548215097a4764593869302d60e1c1c98391037e0b8423684bb095219442e7816508ea111c25e83a90c0e0f940ca819109b21ae406f80f50b32244c49388a511ea23940ab889081eb1ae4482886711fa227444388eb0aae0bec07a81a881bf45748248e051e36088c06f44d9924222a447c892f122a239c44a89010d76055e2ab8156899b47743dc8f5086bf13041af44b1909e1844306884b23b2215a24bc009090512361d390c088f70fb410a446d874e0ea486044559c220a6438b4451840a1d02221c69710f510361d48d6b1b52369c6d082a30c7e245443b88e701c20aac44a85391eb1017e1d4805f1ad636a46d3840d1b41017e1d4805f209e41247a990510c7e049c43b405f8752110c02f8f8b1f0a103620692c080bf0ea40938b1310d2216c37380cf0e8a211c0f092c100be3822221c3a9074e22148b988451625097e1d483ab21a1005e6908e071b72379411a801681770e9c43f8887112a21f4440825f010202ea206c63f11890ffe25182a309122d5c63343fd896208521f9c5ad0af90f86708919118cd0f16305881b17510e7e18c8f0286db11cc8c88e10851f0a3c1a3828a85f30be4579836c873b0824316437b90221f6c31f92b50b421a542fa85ea86db08242d2434d920e47ac44f4325864a46e4173837524c90a1e24f87ea83e70d046b7413980121d6a04ac0090f9e468c14340399be200240d780e905620b3c16482d3007207dc0448df71bde37d432781390cf218fc2d581f3051a0c4c1a6892b01fe025434a8a9c83e718fc148835324a224ac445413985a637dc0048dd91bf205b41a981fd05620c7c33786951bea37bc6de863f258218944088744807303a416481af007102560048df71b9237cc3ef80950d0100e60f98009002200e4006409589f2125425184851bd900e601c80070eb204e42c3809510550dae95e81e286b316cc2a3432b8012073a172c36b05ca0e441984311851a0a3c7a782fd0cb10ae626e8a3117b90ad615880e8854305ac336401d87520072142c04d08421142134c009127d00e6003803f00720254134848c82d7036c0b5835302d9099624a879e8493127c0cf87bf189908a64f2856707a9077e24f84891271072628b80bc838b0664250810483771f8c61241af85a203a20cac013082a0efa0c6c2231be5060e2aa828a82af14b40ab418186da0f820abc1c909b203942b9873b0301052e019811a82670c1c0a0412180aa02aa046c38b0b6d022e2f28870811308440fb4087874e021c1e28105158e1c6c0458594810f0e9c0438799079602340448918810f1b5c1d08087231904264e685871e79040e16980e881ff18fc449862481d31994004832b17620a2a03cc16d05160b240ea4075851e19cc146835305fa0752014c3130435009615a881710221c741cf81028013056403c8025203e00240128d170052002401282b88053262c03a4009804a00a40048eda805301d42d68120801303fc01280090052035c06d8fc11f72122407481091ab903a601480d7001200947e080db1f7212244c18127002a04cc01480d7001200947db8fc101b63ee424483ab183203fc079807507a60f5454283af07ce0ecc20d81bd1c7204ec4c0804d137626dc2d187f71322125c206840f0e120a843c680e882670094004802901ae3f0406d8fb909123eec07f80f300ea09ac7df85f70d3a13dc7e18495053e0f4c67d813b076626f46ae4109930633ea004c009005300a4012901a80170f9c32f4009804a2684012800920be15bc8244009875603fc01280090212413a004c009075603fc012848912c2403427b8547092a1bbc1e98cfb07ae077c6b5400981fe009400489a3001641ac4cc904e801712240c1892d0295002601280091ca215bc726400980ea0094004800b026612240ab4133a09e04bc6ef4009833203fc0798143037a0024235892900ea009413581330bee060c8278507084629ec4118a708307065403a4133804a413483585070265002e02580ff004a002c244904f0756263a005c19901fe03cc0a181bd001211ac49480250016055c8278507030612541e983d519f60ebc1f383b304ca05d45394183875611b20abc0f3028611ac06e80250266141c7c08b3f0d3a4142099c04b07561dfc29740ff804a1bd203cc025203900a60ac8025203a09e4079800b00f2478c07f89a3150a10dc32b8ba9075e0fa41f383b30ac6085409980d908f612ec1bd813b05c61934055802906220924120881d03aa1a240c685448267060c03c91e301fe10dc5d486950cae0fa41eb89a301e600942c4837f0266408480f900b204635a4282857102ae0aec4194133a0a640646b9906107520aec2a691a881ff00948148075024216b41d480ff01b200940d781bb026634047d7413381fe04841d480750b5a)) (q (ReplayFast.packedGroup 6 0x49c5e182cd10ee18fc8bb867922d5006643c80191205085e1d480171b56368c33c8da91786085c6d043458752215c4238307024e36ac33c8da2860f3e1c33c8f8e860b0ea47488da71c120bf4057884681bf037c427422187523c747928dbf1a8a386c33c8220845f066c1178041096a12a41f2821500ee00241db8483001a143c02b422f80ee01040cd820d018e04a411782ff808212f409e8009002e0ef41e884831786086436682f708b603d217bc3a904da0b3417b887710ce166443942f787520bf417b890110aa242449080190b7a368a17bc60d05ed0bf67c58da7024e3c8217bc9130b3223f2166d16522ba19e48b0426d875221e449588571206248c00c85991b4108be00483bf04de0f4422b83e2841b00441f482fb00120efc13783e2833704a402081fd07520e9c89b819b045e44c41369135054e2f0c31f83d7006e245443b820d01c63c3a136c3a9074e44cc00b826d227108be0cd83a9074e01dc6fe8e852266005c89c8d95018e02bc117885704db19e489a422f909e005c1d483a705ee212478780e501c2212c423830524f1066e094819a844302bc42b419b87520e9c89980172272010489a867909221a2c15383a9074e44d489b8f4105f904a603b8041002e0ea41d3861b097612dc25f84ab10de44e48998dfd044212440b29135042a1a2c787813d002a19e41f68879120604a40fe83a9074e164c50390391256088c5cb819b23a61d1a110c3a9074e01dc02084bb1bfa44cc00b9139095644d450386790012120c81c86cd044624ac48b88cd0c2209b4117834f11d1020e1d483a7226644e489a867910ae1b3424b40778082005c1d483a700ee12ec25b84bf095621bc89c91331d0a44d433c812b02ca02142c0868b0105021610a83f10439020e48b81950c0200d41a2890f10ae020c042837711b105961d383a91b2a44cc89c91350cf21244018868b02ca3c3a095c3a9074e010425d9133002e44e425b84ab226a19e443784bf00b200541108475092208543458f0f027a111c20a83ed123a21e448589030256148c1ef83d9082108861d483a7226644e489a867903fa164c5038009090640e427c86cd122e24ac30881e30e8e483433086950c6a0ac451286dd2116071c88440778082088403b80c5035612e4256826b81aa0e9c1d491372266005c89c91350cf20b3410a821d04d63d0429b82fd842e44c2166c3ed054d09ae248848283570e9c1d491372266005c89c82c309ce133c89885751e8209aa062c4a9097a12d41f4821d042a031409e881280ef01041d483a71b2a01dc0d542218082005416682fd035706ac10ec013092208820d5c3d1002606ac25484b5042a10548f1845d060e087417f8389049d0c1e1c9826d0c4d0bf602082cd002a01de01a84b509520f9410a8101082e0024241853900ee09b45ef821c859b005400b83a9074e44e4899913722620b0c27383f10b022f0c135d1350d1609aa161c041054f0e9c1d49131226e44cc00b9139178644d433c863f12561b34345853d0a821c92135c679042f18fc49541938d1644d4787867902cb049c43c4163902e1c74708404187520e9c1d5912f02c60fa4020915922a2454c00b915b22ae2f0c33c863f12561a341c983910439058e1d583a9008245648a89153002e456c8ab8bc30cf218fc495868b0a7a1a341c88216827f17dc34b89268083005c1d483a7075644bc26284af140e05948a9915b22ae19e48a8804122aa09ac2fb892112461a2c346858106a6058c4724041802e0ea41d383ab225e13142578a0702ca478c02080f50d6901061d483a7075644bc8f1835f095e281c8a9801722b6455c33c8041124224ac2a0868d12120d5c2e088ca80830ea41d383ab225e478c1af8017098a13042578a0702ca454c8ad91570cf23e0c8a88cdb19ae190c0b182a7079a0fa409f8d9f0326121c02041938a420b0c0c9868c85870eac4918917121e23a443c85fb0cd2049c466848b0b821f0c4858789059a152448e42a787520eac8a9801722b6455c33c915103fa411c0f187490fd2186424382171246166448142178a821a3426a8193872608720b1c3a9074e0eac897835f22a6005c8ad86790c22058c0c98599124614f44894193920614f447e416387520e9c1d5912f098a3e0c26083e9027e367c020c16310da010443c416587520eac8a9915b22ae19e47c19151074e44bc1cc839106161a3443c892b0c16248c2cc890307d2367c0b1c1271e3103d69208b9b1e91005e1d583a921a211b400b84a9096a03d40abd1e3042904d609a89211202167445f4135826a22dc2cc88bc826b167c2cd88fe802f005c07ac50d0b0211b42548009022d020e05d808301bf21543068856817722a430688aa802f11b425484b5042a12ec2668017169e1ee43588ad5070e0e24153846d002e2d3c25a84bb0d620de40fd83890e0a0e2c1c384cd0cce11d428b84a9042a12f41d4860707ca0bec0ca8217243a064c11781a901be45a48278e090446136200bc46d096a12ec26684750952085425e83a9092a03d433783e5178606540b282c3002e0d240d490d8802f145c23a846d097a12a425a8215092a12ec5e183e5032a059416182fb243a2a2c17d83e5032a0ea4614826b0606117422b8163002e45a48b78ff71f1604d4748401783260ea40d4815709622a94117826d0c7e) (ReplayFast.packedGroup 6 0x10dc32b85ef08ca0f12083c0d5240103ee27684e70679000e001846c81bf0f9c5f984d480ef0fa40b083430269000e12f800304620ea4005807707ca0fa400483b3039a12042418251003212d425d83cd0d9a07dc10a864d0bde02cc8af40bf81aa135c2b49258816704ec04180bb0b0a082c2064077800608c403b40af89220404402872d071a0f3a03bc1cd0012002c1d483d304d2005c00c84b5178607dc09a8f85212a457c8b182cd23c617b41608117042a279429b88f08007097c118800300ee10dc54291e319c6005c25a83c480ef01dc1a586048007097c1d4800321ad01de1d4915f092a006425d84bd03ee45c47c4909922de192482640038c3a478c05783e90d6601dc0058215092202cc1ea833d02ca11f42f1850f0a6e09a400180d500be1c8c18e83890281017e0838122800713e43b2823107523d040a782e30326017c7fb917522e6446418c800280bf037c040805e8167478c0578017079a12ec1e240af8016006c1e984b5097612f4080860b04e2085426a872507260e6413b821d0c9a14dc90e82af03520c1203bd1e307523a3c05783d31c9a125425d84bd01ea3a4c71680771cb502be1d48e8f0016478c00d83e91a6602bc2198601042a124439f8e91067a05942878e4d1cf63a547208319011502be1d48e8f23c60f5492c8495097638b407a8e931cb6393403bc6491d21006e12f807708da006c22f80bf0061006e00d846d01f60ea40958019097602fc20a846108c602cc7488e09178645846d380af0335006e0958019003504ae03b846d07a600c606c813f08be0eb41f3868708fd006e23683a9002e12ec05f801b08be11845e181350599006e23684bb006202fc2c0845f08c60bec345890310ae006c10b403188da12f425484bb0a760eb4080868b08c2118c0598bc3006209b2001c00303320afc399407788da057c09e80fb032a057c56484bb0032005c1d480770b0211845e1868b026a3a3c7fa8f85059a04aa141c0090179064e1d48f8d03263e347c2863f1f15065692c80d5097a0f4c1d6851b08fd063e06a84d681f703ec22b80bf04be063c21c819504df002424041958a7618220c7c0fb08ae02fc12f83b908ae002423f855b0ad6002c21d40fb81f6097a0b2c24d08f903ee23680fb07a904fe29a853b08fd03ee07d83a9074e005c0ca813f095a12e425e91332272059403b82150762150405a91351fd219e418c82ad11f5059609f84bd00320ea41d3858108be118c618818f1b2904fe00b83a9074e0594442886f1efa3e3c7c384b5017e3e1423091e30d5604fc7c44195802e03ec1d483a72212445488e8ce3096a446c05f911308c2478c88b86ab027d05960b28c29017d05f609a82fc82cb05940be8195017d09ae093885a832b0ea41d3858108be118c0c792c51b29059600c801707760eb40b2923100ed05f6004801702fa01dc0ca8413090505f61418482827b117c05f40fb82fa09ac22f83d102fa4b14137833d24d203ec249813c84df0ea40be826b074e4b146ca845f054e036c137818f874e0ea400b9139003244cc89a868b0cf2063a135c05504d505f60be826b02fa0a9c2368579069612f437c417d854e01f400380510586111c22f83d102f90bf6166826c82fb036c13783a9074e44d4899817d002e006489c868b007a19e46ca818f90ae240c00dc01b118105f61d483a7226637f489a8fe9198632fc06d826f08f2104c0b5818f1e1e05f4444888d110e225c2a784d3078619fc3da42c380a2036c1378418854f036c1378463054e014420c42a788c609ae93f80db04de4b1a07dc0db067a46fc07d828a845f1a5c38a4221801212120d5c87310f6174c430419b90a621342cc8854832724bc48d862111dd04ae0cc88aa8083010449140bf875e01da05dc3a91172230445f885b0c1a0bf2042c20b208d01de1dc807707a200241d483ab074e44bc24182a709561e5203bc3a900ee0eac8a9801722b6411c2b0801922ae19e404282150d1613a446089031256167c8a8408588160ea41d58593082e380c11185c905463c6203bc00904de01da041c3a920a63d4c6b5904f1dc2049c43c8679209501de2b08215095212ac15340419262174448740198082006425484ab09ce0b0a02fc0bb114100de1d4819a803301dc00c80410976064c2c0812b017e00dc0fe83a900122abc1378a0701060f5c02f8ef4810702fc0c9858100ee00640048aaf019e010413784bb09220bfc1df40198082064c24885810aea02fc01b801707520e9c89c91331b2a02140678009090644d404183f10d9a19e400c4193875204ac1d3804100ee02fc0d58f7d1b2a00dc00b83a9074e44cc0c99138835712d41818c290429066e17e83a922e6005c8ba8e89088645ba09ec3a9074e05947be412b80820ea41d3812a817f00dc03b804107520e9c0618129017e04ae25e90c08253004427384e5073502fe03b80370186010405f84910202085425b81aa817f02fc020820d08d9030e00883ed018600ea05fc077006e01041c280510256031405f84e70252133c2b08a54825312e41354037861613ac0a08041027a12fc0948037054d04a625e813c818f475c5cb40778082066c25484bd045e040409e807710261174086407783360104254822f02020f9425e813d002e1244345812900ee0ea4063830504420d1410b8019060e))) (q (q (ReplayFast.packedGroup 6 0x8c4909807b0be50fc6021808087b313dc320840b090e135205ec4bb07b2036c05e43ef90e20fb63a6830687cf4b041f2c74d0fb90f8e8d082e8817b12ec05e8481091e0f7494f42838976002c8c5824d05050f7e11a80ba87bb15740e843d981e20cf20d5c2b10355069e20f81a6879b1dcc7e743c58532055a1e1c04d12b50ef614c827c8777076c3ab43b9897604f21acc22306c9000e0018358869b000c1a641bb800606ea04ac00301290ede001863c876b000c4cf43b38006192a07fc00301fd0ec600188748343000c0d043af80061b3a1d6c0030fed074e00181d282a3000c0a843ab8006227a1d4c0030dc10e9e0018940874b000c2df439d80060e921cdc00311ed0e66001893c83b3000c0ec439180060fe21c7c0030cc50e2e00187de870f000c578438580061f3a1bcc00314450dde0018bca86eb000c3c1436980061dc21b2c0030e6d0d8e00192b686bf000c3684357800629021a9c003084d0d3e00184e28693000c3404345800617e21a1c00307b90cc600185dc8647000c2ec431d8006168a18bc0030b2d0c2e0018594860f000c2a3430580060da2180c00306c50bfe001832285fb000c18b42e980060ba2002c00300090b1600182c485f3000c3a142f780061f82177c00323cd006e25f801a85570aac7e342e38cf2321a169c0db051d0b3610481748587127c16f42ab9f623f44001824b1fb63f542a382050e9a2922153c00311d90a3e00185470e9a080c1b581b8823b04741f1427787a609c624a92a683b7000c0ed426d8006129a135c28f06620e24157425f8b663f7a11dc4f90475092e2d68fd68477125423c4217840a05d20dcc20302e906ae1488a268353046c5bb811e82c70f6c2ff40b982c602e20cdc2d30305065600182030a8e05d43a682b1257613720c9cad9244505f60f187450e92475c8d087db10221fa41b2417580060e3a0afc0031ab10536001820310e9006e23c833d029a0b547aa92130035055e00185248277000c36181f08273036c45141359836107c3c9412388360be208ec3ef08f503c63528aa709de0742072cb3b05bd038e14c882e81c30bbc01d40878582021a066c559085102ee00186fc816715841fe843c814333cc0cf409d85323b22042c31d0239020e169868301e21fea040c0030da501068108f4d0706407201bc96b0275006e203929e802f1a2c36684911eb1000e1d4848d04be000c25d81228007006c12f800b013a028408084b5042a02cc00b8e89010a020401e800302760ea40048117006e19343028537042e02ec041820b22be0b3402040a1810a30a204ec3d5010b097c19580a10036097c39f85370b02002c1268491010200f4001813b01660f34326860505ee04d404e81f70109028600d825f0016020401e800302760ea40508017096a0f34345821508ba116c326817c8143097c005918b02720852001c0b30036097c040803d001612f409f92590ad2000c8c582148007097c00d800b010200f409f9259097a000c2c0849117b21cfc19e80a102ea0aac0fb88b311a6233c44080e50b0902ce12f800b016610b41ea825f001602cc25a81568167006c12f8081007a002c2ba8581092203340708a85086e195c00b84bd1e8204ec04280b30d1a0e1c3568ba881c3033400d825f09221604040803d0016038c39f824d0a1e14dc0ba80e10abe04cc09f80850c9a02ca09fc4bd01aa017a099c14102760c0408340e18036097c040803d0016000c45988d31102161407280e1119e04cc43040e3819a006c12f8491010200f4005800324b204ec09f88b310c2234c2c280e101c6220446785391eb20aaa09fc3d50aea005c40e8581175103362c0808103f203341ea801713ca2ea2066c58101022ca400d825f007a07dc11f80cd03f21244005873f0bce093429b91d1024612f41e6897305ed048e195825e8103020412f4077898a048a01ac31904fd000e001846c8033002455740038036006401a803d001608c40fb8009039a04ec042800307ca0ecc08b848104a212ec25a86cd1e8202cc10a4003803208c40fb813f003600d401e81cd001604ec0428003075201dc09a864d09760d2c0c940858752425478d90491b423e14101826a80ef006c00c8035007a002c0e6813b001204fc11881f70006172c1d48117015e093436683bf0902020c1da80371786085c09a80bb0406425201ec00b002204341f4803d0012117405783be806b04fc00c83a9075600d403b9150806b04fc00c800307520eac01a91511b3e021445e403587520eac8a885f722a5006600c815f046207ec15883d503fa000c2e583a9075600d421a80811e32066c1ba86b105a606520cdc3a90756006467d80811b3e057c1e9823103f60ac40fe813f00062bfc78c81ab024e3e0c5658195a2221b54823408180320caa01ac15f046207ec00c83d307aa462c1f3803519f604fc00185cb07520eac4118bd908823a34699823b08fa2bfc05f8e1b0356049c71640358006172c03e843f006a2f6411d81950ba6216404088ae832b04fc42980811149064e735823520e9057e00c8cfb043104fe00185cb027e057c00185cb0c0e0e4c1cc819307520e9c8459131207244d41028f0f055e0a8c45a41938326000c2e5824a8327000c2e58acc82cb035425c81b909ad057e11881f70006172c09fc2750c0d04f606d81ce8257) (ReplayFast.packedGroup 6 0x12c16ac3a3216109ee6d084ed1b2107a6352895910bd051e13d82d5009603ac1919195089a0f0421084d108be12542d885ad0902121c2338477091a024c79689e902123b02049c04b03b61d2c19186fb06161dac3878299145603bc1cd827f028e07a40494477809611da226c04b06464654226848d093226ac25789e9076e3ae2257c04b06161dac7bf822b228512660258323232a12644f483b71d8912668a28f9d070e1532246c04b06161c3c0a1846708ee12fc50f819d090a121c2718513053227740424477a1e20edc7804467809611361919195057a49cc1cd820519cd09ee16a827b00960c8c2a890d70a0211320cec4bf143e0674553444d80960f7e77a853b21b509ee07583df218209ec0e743df839a430216ac2d501d60f7c215c04b2162108422f85ad216d0f7e16a804b01d60f7c210845f09da0fd62d690ea87bf012c1d1c4ed21a50b5607582d500ba0f7c134804b09da07341d143df80960c8c8ca90b51eca08149388269217907c60f887a512950e8e7b690f1095e0e1e24a81ce85ab012c85784ed218909ee24a84bb1ed212bc86d41b1a1ca294c7b541099e7a253c084410d840a0f7a075c0eb1cda06c413d810d01d643446ce83230c36195485990df0a060a1426884d306461bec1d087fd084238fc87187a9085608d416a427b836203ac6ce827a85ab024c2f0844d09f611da13dc30b0ed6146a0d8c0eb1b3a13b486f414980f60e1a075c10d029239ac027832301d60fdc2d885ad1d46140c74c415b9d3639fc2468ea881d7013c185873101d600043ab874b07421f0428382c31d3e2f6c10284e914d64b0c1d981e11d060acc15b8255052a09ec20e87f50f02056c24c81b082930434025872906160c8c3cc87ad0e620b5423384d108420a1c1428507029203ac2af8499134a0f5c201840b07ea121c87c83a300f6081410184d51b5d0e8e226804b0ace34141d144678ade119a1c3d15f076e3c7a144d1130a06445a09dc04b06461bec2128235107e0e1c09d82890126153c7c2456f80960c8c2a890d70a03158c03d44678caa119c86d85012161153e15889448a031cac40b876d0eae012c24f82c30a02153a2afc5070f510b5602584ed0e521e642af90d321da13441438495094243c47b682d5242513b60ed84ec821b04346ce90d10aaf0fcc87044ed8eae155a086c10d09da39aa277c843010113b6421898c821b13b402584ef021a0fcc025856f21d5043602580050f5a00043ab855721d626942d6841b021a15ce1478d8489df012c000875721a608142ab83b3167a42c2276c04b09da13ba2abc2050aad0ff61fe8b968adf081426d83b28acf04bc00287ad029200043a59129230208145158f368ac70814869428da4ca0a322afc0050f5a05242a8455783de155695e83b28aa30e1c869448d840a12322a7c2bd1c3e49cc54692530c5207fc1b0454d85760e122a4c495095e40aa2a3ca930e8906ae41381ab24c1151606891f88a83049408f8f4c83830e240e04333883608c4199453580f60c8a0ecc1d90e9614d229dc2990a6f0af41cd45358a6a08141db8b97216d14d685a90eb05320d62296c1e70b0a3ccc03d8f2e8a4b2e5c77d45239a8e12e4797452194da3be228dd0b321ce188c8724503840a01ea25bc04b096d138e77c8efd09c6385227bc29b054d13be85790c5076e3bca276cb79218a13a610280010766139e3ab829103de0ac414544e380960e1a09dc04b027513661dd81ee8973080c25bc3bb255d12be160838488c70124365433b87b60cea22dc339126910a62d8825e81c7049407143f985220ac418443c5857e0f120bec2a3040a18dc937817c85db082c2e342ab893e116a12fc41f08bd092e2d9843481bb0f6c14240c580122c5204ec3f9034100fe7e882ab007e3ec404e825f020610a204ecfb1018a00fc15584af08c63f4479f82ed08d609e404e804911b6374c00980dd235502767ea8fd704f2092c04e8d5f07d233ec1e8849508362bec27c880303421e1c5a086a51fb1027604e83ae88c712bc7e88fb10556092c25b804911b6374c2318aae896f092c04044b194be057a257c03f0556040c7e640c5855600fc7e88fb101060312253c2bf05ed1186946819e884f12941e6cd11033d00fe7e8803f1f623f34155824b08c10bb612583cc807f0aac01f8fdd035e3ec479f8fdb1d920ffc7ea403f85563f4401f82ed084d125e14d8156884f3f3412584611f610bb67e98fdd01b606bc79f84a5084e0ac435f403f9f9e3f441558fb1007e03161258428807f3f4424b82aa8077036c35f813d001600441f4927f0eb20f4401d803f04e6025c06282ec892f3f4c06d813d0d7e1254158849684a3478c0808250892f092c24b44278496109a24bc4271fb9123614d83b28917128419a447fa3e20c1223ec04d01cb039436542718b6609c223dc29b08db0d0c34842718de60bf420d87bf04e20f52232c5050eb9118e21f8a9a88c310fc764445f851211768d186ca88b70f8c60d444785620eaa221c3070e9a0c143b586a2887f0a640af443d8b5a10d6026808088670a6c00e869088530c1c3a683050ed63f6c3518fcc884f3f541d58fda88330a6c15f804d0735105620f88c8882711742204411929a067a206c2bf07350ff60ed874a87f30ac40ab41ed85460d9203dd19523421a940f781ed0562)) (q (ReplayFast.packedGroup 6 0x36f465c805b17ba35020ecc0bd01e60eec05e874f040a0d5c032804f1535007e093801e817b00240ec80bd0471076605e90b1009207646be83430e96257485b41d9817a0a5404992c503b200fa14ac295017b0adc0be803f012602f427683f9089902f615b84e302fa00fc05e809289c70adc0be803f008e0c74378817d007e434c77c91ad21d502f616a80bd21a50ade03290d107f2437a153c2c121790a5603290b285271b9418e4255807e145c9349295092a0cca11cc42b0125076602381d91de107be28b80e72529078603290de835736cc65c8e0c830b434485890c102723da20bfc0c30429019600481ab03c205fc0c28391012601f403281310086012402791f9007e2abc1028d1f1b9236f41ed81ee830b05fc0d58093030a47e4153418582fe078402183a112ea43aa0bfd0d3040a07840d580930a0236041ed817f21b606142718ef5077607be5158547016907860498aaf00ca140c27482050356024c03e8131009236f41d885ad1be104c610283b303b60a4c14a874b0eae1fbc3dd81e1258607bc12a82b704721d84098450381262abc0d584e91bd6430410280931dea0eec1db87410daa011c86d82b108b600fa280d1f900860edc77a44e98356024c86984e9054f2abc77c8299054e13ee0248dee89d3024c0d590d323f2010c02a803f1276125440c85b1218a2a1487644e7809226220c2c081030a0c8c784807b0bae435a16acdef197236120d5c093035642d48588aaf1bce01241ba8223216d06ae0d583f901262abc6f7804905aa00fc02a882723f20a44153c2a71b090b5609790ea8357024c16a804323f236040d584e3889a00fa1fcc4ed009e0fe2230c49f08c10fe601f882707f2498226bc05523f10dee24a83d706f61d12269c835047112e60388080896f107c283804f0d9512be52f815689331c0c3b6448d82f60aec9128582866701540d980b50e1a039c03780a306660292073c70d0a7e039a1c8c3910ee511de0248467955e37b222fc0491b91116e262879e889b011c1f1442b955e379a209cd51197237221f1caaf1bd50f7e5578df68127002404942f5809a4342159c0d118d509f60228dea84031284268409381260bd4737820510860ec470a41ff857a076c29b87570eda0a54939918d151a07fc040835d063616c411c87630ef5024e10082f50126013400e876d000a195401083df05362f8c1b283b3056607fc1028c8b04f90f7e4ba90f6874713dc881420185ea024c01f8201008a37ac0098b3d07450eee86c90d314a63da2100cb3d0401016e77b8f0100b63bca112c339044a1d7c18d427d84fa09fc15b845a8747014c3ba8b151ed228a46c0420183b61db432a8365076609f413f820103fe0adc19c831b18f631fc3bc438f832e3b8a0eec20503ba0c261c78f6c85eb0bd473382f505130a2485842f5812600fc41382910612210c17a4309812600fc413829124c20ac418490d3087a43aa17ace6f040a0fb40f14289809a0fcc85b4287809a391c040427b87c60a1a115c071086905f628b832902d619ca0adc071060d04ee283804f01f3107c07c40938012024a098c57b0f010466027898881d7107c09840bd809e080c0ed84e7054d024e049815b027603ac05e827b009e10a40ed83230eae1db41448119045601ec102817c845738cc73f874f1d3505f6717822b1cf9056e04980bd01d604ec735804f078210a40be84bf0212056a0bec6bd05ea05f474f83b71d0505f618e8709174614dc5e68e7d02fa3a0217ace170a6e388205ec093017904ee04980eb027639a410180150286052405e827b009e076c3a58757051228ac0ed874b04064b0474042899c1e385c4f48e1c84f7386c7168e8f0e9e39ea05ec0bd1cd505261c184bd0a26120404284d723760e24391413b812603ac09d8d311a66013c69381491a5e34d43a781cd1a5105262768d348233052408c81db06ae1db4102822b84563a720a4ce2b1c5e38dc4bb8e34828f38bc71b83ab1c6904ee07580930022050c734805d07d200340e787cb00ae0f4425a80e1043a10b420941199d0639f47158205077649c205ec04f09da39ba04ac4d70901024e09d8147009603ac0f380050646076c3cc91950e96025405e842108ce1fac418845f092a16c424084870126161429681ef03c60f6c158858b2426352205ec04b03b61d2c1919195017a080c08c887113d20edc78b81cd1d8504660ed874b1456078c14d8f30817b012c19191951b0a27a41db8d43039a34e204ac04b0646465409d814701d60254210845f0b5a02f410183c7054e07bc14882b10516449205ec04b085613b46c2409580960c8c8ca814703ce086407580bd0406052404a811923520ac48578af5039a012c1919195040642f49388f648233076c3a58f0b2582449a04ac1431806012c27690c502320a9c148828b05ce0ac418980951ed9052602584b92172012c25c82030286300c27691410a4604647cc8199024e25e44b58132817b012c0a3814904f635f40258323232a051c0758143180613b46cc81191aae02f46d9861524e109ee6c984ed1b61052630a84b68277051c02580eb089a09ec191813b07be11dc101814884f703ac0a3844d00960c8c09d827b0746444c14482f522351136025844d0646076c8ca874b08ee080c5158f0f1e3607344f48eba88ef36841db8d44889b) (ReplayFast.packedGroup 6 0x4c401d82c1111e05d2001c085027208bc06d803b0006394c7288e551c4a393c2d982c1070e0eaa001c22f0076000c7568eb11d3e16cc1028645060d000e1178085027238a401d8003007e002c14a4003809e0b04317800303b63a843ab8a6a827f16b48c141338b6640b2098c5b31d55017625e918b24b211042bb856900ba04fa042c131039a051c7144031897a283c92c889b01aa12f402e800b0062021409981c10281051e7228434826309a401d813105760a9a098c37f086a098c733403d9b1a0cc4780403b807600f4098817d007e08a406d8183056204f424a8139127e01c40a3817b1ee60eac7ba417b81b6060c158813d092a24fc0b58e75075639da0a3c03d026200ec09e80db02fa00fc0c182b1092a04e40d5411fa30a0e2c8c4403b845207cc098803d01b6060c158813d092a04e449f819d007600fc115811f028e08fc7d6817b1f4d08fe1d58fa507163eaa08fc19d009e08a4098803d01b6060c158813d092a24fc0b5823f1d62394c1a18398807708a401e813101b62ad4082803b027a036c0c1893f0562125409c811e820b01240268db6807704c401e8229027a036c0c1893f027200ec0ce81f3056212541178105047f0eac754838b1d5d08be00e82668453094401e813101b6060c49f82b311b608a409e837f0952036c8f1811709f21b2c20d8ba88113075411f80888457036c0c182b1027a125409c893f045605ac11742b3807a04f42548295a3c6038a117cfa307563e82115cea707563a92098c131007a05f411783f320f502fe25e833d07064a7c02e80be83b307ec0fb82b103fa0d3201ec03d03b208ac733822b04a20a1a115c22b04a21ef414a422b84560946004832b001609420ecc03d03b2399c73c85b3052b06b4725426382ae39d414d8e4a83b3098c0ec803c84cf0dfc17e4263886a09562d990be83b300743b6874b009a02042d9910503b21a3c81641d985360a7477440f181e209ba01ec1d9050600f472b4149897a035402e9269029100f601e804d010216b4809403d83b2095401e804d000a25d4843403d809a099c855829b075e35e41f483b303fa0f4401e8009001615ac1314267809a0074002876d101625d4852829b155a2f8c6168bbb24a20c4c24386770cde3d84158929511a2041a12ad011210a428484f804d053610340e68f5e83b3395c0ec824b097624fc06c83d5007e106c02686cb0a16420a0ecc1d9033a09542d990191cca4224026805d1af642b414d83ae84ab06740ec83070e9a10d472c8e4900ba34ac4388e60849716cc84141d9849616b40ec84351c4d076612585ad03b210d4731424ba14e092c72f41d984aa0bf415f801d02ae076472442559cb2092c844423988360df2117c04d0a6105ae09e81cb092a0ac41c240bf897a02fa03ac84100e90236133808c802f05ac00b4101891e0402094c587025101e69138078844f036c2784169809e3a5a00dc169003507fe23a832683bb161c41640e381b2038a0cec19d20f2077425e83d507a600c401f804f216a408c23d90ee83bb42d487981ff007e1f1420d8ce303b907fe06c893f03b9078618c880706f9077673790231eda43c420c90ee83b30a6470941c98a1608ba0d6c43f1c29067683c80db0dd204f435f849509520ac40ce81ab007e478c07141ab9cde0e147b6419d81b61afc158813d127e125487990ed071643c20bdc50b0e0104c672b824b2105047e7bb8f7107163dd2082cd3706623882079c0f3020a0e2c7cf8db506623cd2082cf9d1e660cc46d940f39f3236c41988f2e81df04f425480db1852038e396850f022d00c625e805d001600c409f8569044e143c39f402f816a131409b8493005e13d409640bd885e30a2049c021203d0196010901a80b74084010c02121a6016c01080bd0126019407781430a2e49a494a80d9092a3be414c80e300920b541018a3f06660aec7b640e380fa19540ed832303fe10a43a580e281df019402d8021017a00fc02781db06461d2c004842919ce14dc071d0f121da01ec0f2819d03b901de02481ba80b7008405e809300ca01dc02a8517252a036424390c51df20e0c14c8f6d00b60aec024892505a901de0328021017a024c01f804f03b60c743a587091df20a6429b830901aa43141c184bd127e14342899245090e47840d681aa80cb00840f0405b86161c6c18e8709252a121c9348495053214dc077848d01b23dfc0e48f9c8043008403b8ef48043081405e809300fa0194079802100b6038c12a40f380b6019405e809300fa008407983830a2e038c01f40f380ee3bca02dc07700b63ada032c07700ca3bda071c04f026101de082805b017a01dc079817b040a114414c8a3f076e0ac402180e3092a221425f82b923f236a2071c481023e121c071417b877602f2079c06521a201de03b80bd040a28ac3a5871108a20a64082805b01260edc0278049007e145c9349295092a121c077817b0e1a3dd420981c905723d9a03bc09300ca02f402d810501e600fc228820514563dac0d98745232a468451f92c3056208c487380770e72430a082c05b00ca16e405e8065020a434406a83ba820b016c0328105056600fa082c0bd01e7013c1db405b817a03cc1dd81d9017a27a43aa876b0eae1c743cb82bb040a0d5c3a780650126013c024803f1dee145c9348495020a065c92e831324ce)))) (q (q (q (ReplayFast.packedGroup 6 0xdbc90f405b800642cc001810100b6408487290e1075243a2080c3e902020f4432b841b000603ec1f483d3092a050c736902121be41dc872810721ce1ffc0b08f6a820f013c1b181d904da1b2c90a8231236d0406083810d0201045e14c81aa821b0fa41e983d1001247e404f809703f611244094107800600441f483d307a2158412e84408203000c4c685b10202016c84e41018b6616c48bf40fb8b5a4382079c5ad20f503be001902081c7095c1b04041809e010201dc04f00750176180830523ae1dac01a803da032428c26e8d7a80070734001400b881e19ea001c003001612ec1e98a8519c62a8c141839709e6074408686528017002c86d80fb00ba002c06d8003155e05ac080803c80170174001800b023e12a4071842f01dd002e079805d01b6000c557803f0fce03ec080805d01b6000c09e89a30306002c05e84950562045c1268119020d03ce07980fa823f000c19e834b091e038a07dc05d01b6000c00580bd0262038c08b824d024903ce080805d01b6000c557813d1346060c00580bd092a12d415880e3022e08540b484f90a1a0d04079823f07561a7c07d840f023d040602e80db00062abc10683e90922123c1138303018604041e7403d839e12540c182b1007a3dd20c8d0db02d701246fb40fb81f60cc46e083ab1b8505260248de082573534185411982320e2c78f83311f11046679283311f1d041e6d5838b1b4903ee69283ab1a4502fe111900a80bb01741288003150a12d421b91e31752207409540858266407a032c8bb21b1017602e90b900ca050c0de8a2102d5019602e90b900ca3f3202ec05d017e06f400192c5033a021487f90d709be0d040c84085944203ec15d8149010a43c488183ef1b1903ee7b98f6d1e9a0fbc6a840bf833a041c87f8fd921ae03ec8808341017d041e0ce81b5144204640e481068233046479f41c99442087486990f31faa0c640e4421d94420af42538175040a33b401f41b5833a008481582bd043a3da47b985b103690876010901f0b6205220dec00324d24a5405e8100833b017483e805d1eba017484082bf20fe067483a41b586ee3ada0cec5b106ee3baa0c8c2e902ea465430a8d692352408a083cfdd220e0aec0834185931a00fa02ec05d1346000a02ec05d217201747b8805d21ae43fc87e8a17057e055c14d902682d73f3485880d9156a112c6f3405d800602f400580e300ba00fa0a8c2e1036a05e208cca211ed23d947ba8f7706321a5c28583a480bb01742e580711eca3db475b8f6f1ee60a7404e405d80ba288408c9107217a440c18c826d2055046602e8a21023242c459b90bf216a42ec285863f0d962cec1a7411980ba288415f84a7060a0c643b5910516c23c0a02ec05d00cb42c459b898880bb017408c806480bb172c03882bf02ae0204027805c82930afc18381570ede297c76d813996c240a2070c09701c104361c486ae815f0c3490e403781b600da032c28321b5017677a829d21b100c602280808007098c10e8149000609a402e80312236036c010917722c6081405d917122d616ac1478da900ca02ba018c02104d2000c8bb9163040a02ec8b880311f1a294c8b9405d82920084001805d006204347c78f851f163e1c10285ab060e1b6c75d410d80420b041bf856302e90176001814900ba04e401081511f123e146ad810c82a3008486b819121b905260018149033a054400181bd001609e4001846b078208a414a818502d600fa114c003027a072c158849500e209ac1c590d6837b072c158813d092a1ba40be8251007e05ac0388f8507563e2a0a8c21d00ba000c0a4c26921b50176004814900ba000c0188ab51bd606f43b583b480bb08a42e581490c36000c0a890dd0b5e172c001805d060e1dbc0ded0b121b230b47b44151a4d2145c94a8491096a13320a4c03f0292012c001815100621954156861b000642c486990d91ed20c6431f8199001606f43268a6682a319541334149800609fc86e80030292073c128849500e245bc88b915f02a23e2213fc5cb007e012c25c426ba2ca0eac8ba42679ade0202131c0031cd508d601090dc845f076c115c74b0eda2cf434740bb846a16bc05d42298006435a10ec003203d07c6038843f1de9070614c8034835709fc3b58304833b000c83a419185820e720bdc369060d05861c28b450589051e1868190815f0fa410691e3001602ba092c2e5024904c606d8310824b09ac145410786320bda05fc31905dd021681182cd1ad101961f4800b07a2087421640418632142c399403b86820202001c03b0006008472580850076000c07d80bf00ca000c0be8c030076008423583c11e9a010408384f9056207c205fc03b000601940be803f0332013418b9215017e021407dc021204d02fe026842318150216001803b010a0084725409184ae0d7419b82f109a50216001803b00ca02140e680211e9a05f401f80210a920caa032c03b0006008402681cd00ca0fcc7ab40658042019415d8091003a12543ab9023235233ec6b44091809a0aec1ab801d068a07f43ab8125204646a40b08d68810b12ec0784003810a0ee41178e4b045e39dc1178003010a051c098803b01b60bfc14787a702f612f41c1833d09f214cc05f8515033a102420d83cf01f602420cec10513c634b20bdc03b1c5e38cc71a820507ce383a0a3c22f0006) (ReplayFast.packedGroup 6 0x406c6b481b1013a407c80590230012082455a8dd900920d5c0ed8f4d0eae00bc0e4409da03635a40d8811f039a050c03e8655203e16c476d81511a2e408c0939025074e02740d083070e3a0a5c158876f12ca384407e849d17f907661fd8dd883a306cc16d84fd0f6612ca0e7c0032039073607790468393237c815411fa03606c480f89c301de3b6c816850504b240a2080c101023d070e29c8518837b00c46ec41b7802206d6004800c836304c480e41ab8cf2265a030c04900c1068e026845d09a1048e2528122805300a40d14025857e00920d1cae7071e291a0cec5590a3215fc263418b9eb22d4423c40e781ce120a0c4c2b1039505ce11881f4805b0b6c0d189b502e6199401682d70366093a0b9c2db136a046e016811a826304c4813416b897e12120b0c1ff099e15940b8415f85a206cc3cf88ad24f904c60048131203e10a402680491c962abc6ec41518b622abc0a3c44b1bb104f60248dd8826301c480f90252042107c38381a70f56149c0758dd91f62345c55a4123857e02e205bc48916c502be2129288815b123c40240478a12011c16140a187e247e2045c3db0115027e1ed82fd06020c1c3cb87d30dae022e091883680e7106c050403d87b616d200fc03d04f2027c14f8081009e00fc00f89a31426478c10a81310209007e024801f027a37ba00fc03d04f2027c14f80af016e022c0218049009a082c0a38aa3017a08540a88b17017e1d147b88df30dce004c20b8189003e02b40394151827a04da0a3ce15017e36ec09ec009156904c60098053082e343a05bcd6105b62d22057c0af061a0b6c3e489b4811709e404f843f1a8100f601e8021011616cc88385b300420af405b8203024b1b5478140b7804209e404f8d8e8117022c01e8279013e0204021804f009202dc1018125200a383455a8f33128e3772092c21707620aec6a9800d0026371205bcdb3040a0ec46a5408b807a0af40dc803d04f2027c6c284511a8100f601e9081007a022c2d880b7220610cc73b40b7934643fa045c43f007a3c0202ecdd50f8100f6098808b024a03bc13c809f016e0a6409e824b05320bf4183805d0762055c3df874d007e082c15882bf007a39747af8265254d04f602683af04e2428a05bc1310116049412580ef05fa0ba437687bf0fb63bbc953849b09461bac77692a7092a15c4282827707aa0f5c20d85a70b4a02dc294844f04c104c60458131087e0aa40a34131811604c409e81478a96268c1a0413d811603bc4b0803f010204dc7818ab50a0a1d743d741318116388c21a408b8262022c092815101de0a64244815f028e16c409e415f809a00741cd89391016187a0a8c08b20fd051e1d8820b20f104f672b907920fa28b4438865706f62a12098ceeb0117022c14c80ef02be1b042d8880d055204f42448bbb026104f673a89a321f904de0248dbc826339bc4d190ec81173be409280ef04163bfc14d808b0d820c4c3e087f1101a498c92883d70cee0f4c24a8bed0ce504a65af852b0ce104960928279013e2552092c279013e350414c83b102ae07f415881f91ae9047e02a8a8102a1046602780008223012468f41018a3214e40b740ef8006408400180ef020241dc0018279013e360c1018111181e3bdc14c87410daa28a487382b108b63daa080c1e7020103be0019021007e03bc0018279013e013c83b8d83022313dc87240ef81de00fc001804f1dee043e14c846c8203000c83b9021020239b44d180031c7e02ca080c003009a155a070cd9b0101032e1f68b96817f0f9458b40b3887e3bda02bc0b32162002402b803f002200340218ab507d202cc1e8841b1bce1b1485b40b3813e407c04f81011dea0dbc86c409f8166027c086801107d2002467d83d1001a125420d804307b102ce04f83e9000602cc09b8ef721be408422890e68167027c00190df0362408204fc09f00ae00fc07080b31dd603cc805829905f202fc83d405b80220fa40018cfb00b60f42059c04900b200440018009001a01541f483d307a2158420d849502220b2c49480b30882091404483930316032c4098449021e07ec2f4811906fe144419086748233247c57d84f902e60c4c190902d04da4412088c0110006002400683e907a6051c49492a11025038602b803f013e00240078dd91bea0dbc6de409f80ae027c1f4800320ee40841e8841b21ca4384293829b0f561a4204fc09f0012000c0078dec81930124379405b8ac20dc42c3805a813f000c7e9409380aa000c08a83d5014a06dc7a5405b89d615fc064405780ae016c858405780ae016c08c809307d2195c0388cfb05fa12543df8c4d046a407a049c05700b60494049837e80af0fa402b801100b6027c1f5813707a20024070800c813f41d404bc01107d2000c1e983d100121584094800d0996027c04b81fb0222204a02bc11900220fa40a1813119f60f4400484950982003402b811f090e100423787bf05fa01c41bf91e3072a1e2a098c05b02860464092907500220fa41e983d1001212542b0800d00e20dfc02b91e3023e0e5424384010ce619b42378313165a1f040fd876f0501049608c801107d2050c1e983d10012125400680571286047e2b0801107d20bec1df8441082e01b40e1842c8233016c080c00321a1016e080805a821b16cc2d68107a04a008487d410187d213842d6902521ee)) (q (ReplayFast.packedGroup 6 0x205a095d0d305723602075c00103360094038812b21fe436c17e81a70f563dd40758ac3007d04ae0128001019201c418091d705fa1efc24f8137007e1fd432e812b21b104de9139261104e0ca402a82c90522078c0fe81f7047a07541a88bed02ed032680e8001035e407c7a680f7204900060048000816704dc77a4001800242cc059800120422ca40fe8b4b05621b2487240b3800242cc00080c921c643442d880b280d7054c0358c42811f2abc26b808e827701246f34001800204ec85890b72036032e2d690b7165207f455780cb1bcd04ee00090af000242c485c90b7083e1c1c3d5852708550006000813b165207f45a582b102973b9480e413b80e200040e6901c826b431c37f869b1bd104ae2448ef4800304ac0128135048e000407ec6a51539000607e803f0002013c283898d0b5a0b0c87c400181fa00fc59481fd16960ac4557880900021b743a5829b04262e5c6fa40fd824604ec59481fd16960ac436a824714120154051827301fa13e490f84611e0104ee0918b29169607f415886d5048e282402a8b4b1652028c13980fd09f2048420d91f51e4504d609581f100e210fc17e8aaf026e0d0a096cf6f0a4e3722094c05502ee04a492e4123848e048a095c13116960ac40128247203e40942d68a9d0d2a1a9442e902b102a127c314412383662da208dc02f207d010618c896500821db40cb87ab0472257a012c009004903be85980ef21a103961ed820b03250326098903a81830954858408f848e017604781b300b902e627d90d2813b156c0a2408f83f61f5c1b9805d80aa048405185cd03ed009601289a300ba438c86884771312434202ec0251346017401f809d004a017401f89a3011e35bc86e850904b2436202ec02500ba066c4d1811b01723c0477a8f031d6e0d0423240b980ba009408d819b134602e41a080c10192141408d819b155e135c0a8841b01ca040623183de81cb1414251891f04b201246fa40c9955e135c0a88dc908360322060d101155e139c6fc40b98236066c7b490d721b6437425184d71b020ad405c409d9dea023e1a0896080bb017401289a31dea3c0c1a0850501ca2abc09b405d804a017485890bf04aa1414072804908550176012805d1346023c1a0801e811f268c6b7843e80bb0094019c9a3005e409a012c0252186009476390c1219e14140ec8ef2804b009402e819b007e00cc81090d11dee43a4859804f09320702019c02500ba00fc0cd808f013a2d2c594918f056207f401984a1018214242a98b3705bd030620e90dc813b027428480c1009e040407c8efc820304643b681c10f7642e204ed0dd02764402047c131205a406c5a5918f056215b47a6405d804a01746cd803f131a434202ec02500ba00fc0478b4b165207f404e805f1e02441c2d9841d087e3dd416890bc813b437477a850912e24362047c08f21b643746b78248811f0d0402f84b721fd017e283804f0585017601281311f6240ac816901f1696127c158855320360b4420e8f4c805b3bd436a90b0804b01548fc819d004a091c5a58b29056207f4016819b231e017477b86d52165017602a80330942017402f8ef11e0614140b58a2f032e0c4c090817902de10e40e1405f8942017c28292a702021f046be876f0779017e36a90be80bb3bd46c08455216100ce7b286d51d6d00b60128b4b0562091c02a819d0066057c01690d121ce3dac23b809c805b2d2c167815f0562091c5948055005a017402f8505011e05aa02fc4a105623c0c6c783e12209017625082b11dea36041f090d8805b057c59481fd1eea3adc24f84711ee500960ce802503360724012802d0336067402f84a10182048c75f92a71dfa017485c40c19ade3bd421f90b080bf3da46ad8f771ee2141420f8463155e3722012c02502be017c6e590d121ce438c77b90e91b063dac252869701722d1409a405f8182017c09185051d7e23cc0248aaf1be5048e880841f03ae01245578df880bf030425090d721b6437477a8d81017200a61588182804b015402f802521ce438c77b90e92166360c0918f6a804b030425080250052141475f8d891dfa43fc85c82bf020100a68809107217e107c0144025a1ae436c86e8ef5004a42c2060cf691eea3ddc2228f70813b12944648c110255023e0cb81210146173406081a0805b090c02a81b303a20b6c4da802d09fa08440a584c3014a10ec4eb84570a320d54047405f8366015402f809d1502023c0b881870259068616482c703aa061c0bb816f09f2065c0b5419d82622ca41238055203e408c55784d71bb227646b4804904e60f1c20d80a6820312841b64033848e28245948b4b00aa053c2ea803303420b84163843906e60402019c055036603f4051819d0066124a0a7cb29048e01544ec814f04e62dba0ecc259219507266e581c8839f3bec1118dbc805b00b40e841cd887e3bca0e4cef7087e42ca0d0cb69024105ae2508a7c825b1e7419640fd82f216440b8409d833a14642bb812c811f06cc02a8a81011e05c202fc5750afe131c02f402f805e000c2e581b0805f03f481085cb036200bc04e803e805f172c01787ed002640940ec901e82a30f540a28f4a82371fb406b815f05a206cc08d81f8823f03540b5402f8262073c0178057036100be01780fda03e074c725402fa03606c4017803f039a02764cc901e805f) (ReplayFast.packedGroup 6 0xd941d9839b086a1db412d85b30b5a2ab41ad82248183025c05e80130eea019414d801f21a23da4250812a817b019400f8097017a0a6c0a183c10182013400e836507660e6c3b6825b05d62ab41ad833900c610d42d980c9995224d2060cdeb008a02fe3818a60817b195414d8143078202f4026801d06ca0ecc1cd876d1016096c1758aad06720d6c031831b0eee1adc3c040bd853637ac05890d480cb007c05e90d9009a1084872910500ca0e0205ec3c121ca436487b801d0b5a1c1c13d90fd0082440a058c04506b1025e04b8fcd012e399c04b801f1afa42c4210804b078e42d204bc0971cd6236c23d8e74814b00242144097803e00fc39580938eda1d2c52f868e811f108439487ad125a141c243840307920a12039c1fb03520c340a0857709d6235a033c5272506019a034c435218100c60188de880bb14142d9847c80af082c1a640418d4a1a140848949099247744e6894f239d007e00f90af003e399c85a90bb2162015c6be901b009a150c1d7401f8012007a016c1d32191007e00f901d000640847258057203e01346b48edb000a007418e87c10eda1c248148c6716c20a742448495056203b41d68540803f007c7348ef30552430200fc01f1c2a3bd4026847b0059007e0208e6b1086007a020c10f00860134022800d002637aa01dc0451bd900ce863843d218100b6179801e804b0024012800b000200cc016842b217242c42d88049008100ce0048025007610ac01280332162012459481fd07fa42da01dc001004a2abc01d8de700923ad4020c25f217100ee01290b08067406c012c00b004a00b4098802d00e212c2016c24701f900960ac802500662ca40fe8b4b05622abc016803b0daa36f201dc04903b60e6c3a582990a4900ce01281f3096100960008131203e009406c803f205a2d2c1588040804b04c480f8b4b05622abc09e8edb0e061db409c400b80120004001800b215e002c019901b0076032c85b400b8002002c59481fd16960ac403980030295002e0398001001600cc0128cb900ba01a401f402580e6002c0198025007e00045578069800637a402786ff218e25d420786f700d23bca012c08f0002000c93492950a2e495c012807115020c4c08b8ef2811f0004001811a80e700cc01d8b4b16520ac40fe80731972024c04b808f0b5a136c36e409780de023e17e81690e0501ce01d8b2903fa2d2c15882470066023c01f804f00e61b7414d89d904ea17bc20d898d027e0f1c4aa4073809e0204037c5ad204900ee0058033000200ec02e8a170309017665c800324d24a5428b805524ae07bc09484e5099e05841908575104100ee0058033142e0614000800324d24a5428b9257092a01c401281ef0e1a01bc0398114804b139402a84cf02c215942b080a500de0512005c001004a000c85780330002002c06c803f004a013c01d400b804a000400190af00660174049803f004a0304557800b217d0176012803300ba32e409d803a80bb009401990b91afa0cec85a400b8a1642dc0058de680770304385402580ba00cc000800308d600ec06c80d5007e009476390cd1de60f147b34025804a091c5a58b290fae0ac40fe837312be106c0f08124804b013c05880970eda00940e08f008163440488384151eed025e0278702807700ec59481fd16960ac402e8093007e0dfc36a839f05ed00ee0198097007600fa04bc03300ba000400180972192431409a8cb91de602fc6bf409780660d0417f87f9060e1d3402e8a5f03ca078c0fe80bd016243e487a90f71df6025c0b983768163297c0f28223155e135c0e780b11bde02fc68f40bda1f643cc8808223067637e465c8d8e816343f46f990f5031a02c204bc41f0e79017601980010006017406c80d5005e00fc04b824716961f5c158837312be106c67689650eda1eac1be906f208a086c7ad4097826240fa049cb29048e000402a9257029e048c50d405d8066000400181b116960ac402e803f19da25943b78133060d01760008003011e06c2019c009216200cc59481fd16960ac486c86c9203d00ce00090d9000600cc0ad874d21aa3bd453683e2806704c481c402583820c6493385b8800300040128033020603ba019c0250002017401989a3012e437c8718d8304163bdc1f390e480bb4344012c009000200cc4d18aaf019200940818057216242d485c8de7216e0bb46be4025804a00044d1807100662abc04b80bd019201740d7806105fe25843d3803f06520544094841b09f204b43ae810080c301c4183874d00c1017600089a3217200044d190b100e20bfc4b087f9007e0174118928f0126106c85a8b9d216d03260008033134601c400f8001134607c2030d0d51bd6434c16e8d80806700cc000c0c9004a00040308b4b167e06bc15890c321c23dac87390d1094a16b4075d0df07564392030c0090192438c86190e113a2434420f806108cd032600480c916960ac400081af048e066c07590cd218e43047b384a30b5a2a7409bc69501ef18a440882e8819300040cd80eb0192009486490cd218e0d4c1af91f123ae43040d78f6709461fd4862803f026a209c007829109ba35fa075c00901d600040648025048e2a740d7819b026e43e486d80f71ee904de34a8b2903fa2d2c158849f0c52203c8eb89df0d2a2d2c1588247165201e43d882730152106c24f862919e6))) (q (q (ReplayFast.packedGroup 6 0x2be1d083230f321fc48ca808a80d7103c0354097841e39b2037c06f1c2901b60368638811f19e42d5810b0601022603f8e1480a301448d9408580ba495c02d408388be3da2039c5050a5d01be75b80b51d9101b62bb855907b901a61fa90d280cb12ac1268431065e180c1df4061a18e16b4860405d901205a47e8405b820a09f47354059800603ba02bc0d101cd012e001818a8073052483a4033800608da012c025001d002e005800e805b268c00740018002003a014c58103b9007e725901f00de10d2007c01f1c96003c0168103005100b6001801f001e071c80e86e91e9a40ac25280ca805300a400f8e4a8053007c8108029003e40aa014c029003e003c01680330072021413d901e8073007c80e403381ae2b0c9308329008a2d4c019402d801e007c01681af1e9900b60148009003e114c00f800f03060ac41c28fb08053007c0228057003e40ac007801f005a00a2019c2b1026e0a32016c0d7156a01140de4029801e00b400f800f00663d3400484a3007e00a41c2401f8062003c00f80db000600e4025817d0a9639a40cf8059156a041202cc0030e0639a2025c0390062007c0018e6911b6016201cce6b0063003c00f81c7001e007c374803101b600e40be804b00c201fc7b4404b801e00e400f817d0062012c02d8495094a0cf423c90db220e13e4026842108121e8c3ea848721f2440c1718f0080b7012c007801f00620f3486d90d30396111c86c404b801e00e400f817d06fd00e6007801f0dd200c406d803f00723da40608f6e8073012c01c8495094a11e486d84f908421b2c2d690f8807313440cc90db21b2434c0c4871e8063007c007803100063b1c0018068806305f401f804b0062000c1f990c68063000c860401f803e00c4736800f0206003c02d80970071016e0d78f6a8073439c21390d08063007c018805b001e040c00880391086023a01cc039001e0dfc02e4039801e004400480e9035e21ac91382b10592010c0448393063e05b403a829109f2019455a803911e602c47b7406589f2010c01f82c3064648bc0e28f7480bb0c1c394803f01ae0282018c01f001e016c0188083167e01746968e6b1c5239e473783db0a0a254202ec00f167e0dfc0078083086a36047b490d30942019401e4031803e00c4421806d1ced00c600f805d0062436c6c680dd21e101760078957035e01cc02684210b5a0172039d0db21a6039486c40619eee16ac7b7405b80c2007c02d8e7721fe074c86d405b80b601c473982ab1cd501b669681631cdd016e038849f00b501760eb8f6e80b70f3417e8797015d00c624f83cd0bfe36041ed90d2805b06bc016401f803e0032016c05b07d233ec062837101be13ac0368812801b00242778043001a004c0828e6a803f00b48618061005a007c01881af001d00c6007805d01ae2ad4763803080bb059c01f8f67009624dc866402d801e040c016801f05ea0382016c07300ba003c01681af1ed101ce00f800f00e606bc7bb4073a20e43cc88283ff1e050186081800e80af0bd4040403381a60b44039401f803e00cc0078b3f035e478c07a8b5b11aa03a415880b700c2437c873809721ca03ac02b849519f6360a05bcf6d1ede3dd47b98f690b5a015c1d5851d1aa1018659f802d009a0074030874b007e209c194829124ca078c2f48b2e80c300142838937135243e2016d0d921b6434c1ff8ef4803f007c01690c0803f003c0818071035e05ec01f80d7156a016c21a8060801f007c007901a803f003c00f8e4a80831a9405e8482803f007c0078041008a0044047c3f110d50116037901e8083010400f800f02b2407c037807e80830104022801f001e411c6e38410808b01040228013003e003c05b8775203e00fc46d808e816f02dc80f804d08421bcc1e38f5b09420cd483040b79ae635ac2458d4e8083003c00f80411ada411c210804d016d010600f800f01aa04c41e0804120a210f405f40d5893e032e268901e816f0f1c82a4045803e011400780b6817f007c00781310782010483340b7809a0c5c3d384211ad237641e380bf20b50116022800f1e4e003c810801f0e06202c0078edb205a40a405b9024808b007c00790471bb6011418591f11dc2413c09881df14ca41443428f528193002403f40c18b5a01fa057d0d721b602bc86840bf8842149a04bc0fb21a1003e04b800f1ccd025e007828880b3210c385400f801e016441e81ac8127046417e4059801e0074049400f9cd6016404b80bf0012003a05fc01f007e1cac115409784fa08ba033c043036d016602c8e6700ce02fc02c801f04aa1042033c0bf00ce025c00f886524d1019e00f8059017e030403391230b661042033c01f017e016404b84211afa08047b280d1156a42dc0338de6818301648598059003e02fc1e08287008242dc85e85ad04f502fe02c90b080ff10840d1406585fa1e5c376820b07b6008e011807f106d016602c80651ce902f63c5853d23b90196421844280b3007c032809700b202f414d804d02860f04208801d06ca0ecc1cd85b30eda018c12d82eb09a22ab424a833906b649a406440bd803e0194210804d1b160f1c877406580b2007c86c80bf008a37ac04b80d91569016602c8e6d012e016473a8e6b00ca11ec0248db7034a38a2032c059003e0e447354059817a0164032829b012e050c060804d003a) (ReplayFast.packedGroup 6 0x2ec0228e7900fa041c21281ea817702ec06c408fa0fa081405e8efc80630064018808f20f6006c83a408f840a021e05e806f018e3bea018cde1040a02f46de4027804e04c403791d7003243bc87585211bdd009e87681311cde43bc875803120f2011477c90f30546023c0438026806700cc06840db8032003a05bc4071516012a038c00300e23bca035c15500d501d67788d7d2176080c05e406b80ea42ba008c13100d6004403d406b80d606d203dc0290032008405b80db1b1601ec6c640db81b606441d140db84061d444c98efe81b302f470a409d80d606da04bc04d21b500a613c8029004a01d2043c495090e09ba03ac003203a0274014c075000641cc001901d00520aec0438ef280eb01d406c80971aea0324050ce57014241d206cc03900eb00a415d827900ea00d204bc02904f2036404b907f1dd6274c83c4097857609e404b803480533da406d8279004a00a206dc0031ecd036601a900a8067000c38c803281af101c0df408d96962ca4123927f059e023455b802b13b10356152808e810319e40404071857a021a00ac0790e9a0052020c0710f0900260048040802b002400a405180120142069c00909ad0256004809481a300241c640cd8012094a065c009235503260048cb881830024913407d808a18ca018c07d006102fe0049254813b000c04e8ef2817b08cc03740b1822601ba01ad01f006a406a014c0291eb901ee15e807a810f0a6404340af800642ba056c13b2161015e1608096802b005402b4051802a0142055c0150895027e00a809e81430054064409d802a10fa04cc0150299025e00a81b8812b00541474093802a0eaa048c0150bbd022e00a83788113005412c4087802a055a042c0150d95020e00a82fe810300542e2407f802a176a03dc015092d01e600a830680c7018c6334039802a00e40404077802a0fda03ac015095d01ce00a8434802f005413c801680e3475c037c015060101ae00a83f080d3005417e4063802a11fa030c01505f1016600a831305ce46e414882b124a2196c07f404f802a2632022c021003d00f600a8080805b01ac8394015805a00541bf8071008a01644218b291346091c030804f000200940be8b3f035e436c7b484a513b2434c04680430079013e2d6804f1be20124038804500b2210c4d1806106fe00b40128b3f035e43e47b784a5007a01a2027c04500b200644214045808a013a02cc07d001d014e2528086805b00b4022c04506fd00b6027807106fe255c01680610002003c01280db0dd22d2c59482471972175419280790592084454e8253068e1a9c03a80c3016a143468d8053019a1352029c0ad0901013e0799074806f00048054029821a00a40278037006a043402980b30101014e0a68458809f00d4086830123ae013c52f861503c5013e014810d019200d4040804f007e4b144f18e29057612ba014c035021a0c048eb80291dee28ac10290de805300d4086802901021dcc021805d0166020c0a68545022100a60868093005200d408680591e063f7c0a680531b1e1dcc2a28f7680b3004c086830523e20f0c95384a100de141401a810d0762096410290ee806b00a4086902d060a47c401a90211db601cc8144035805240b408683050ed6007c76d902906ee0a7415e82bb006a40ac7a6803f258a02da014c10d00b200840149021026230f41e080630b96007c03e865505d20c148d091f100fe40ac352807b02b201dc15882bb242618d47a6849507961fd4239841b007e13e42f9858f150e1e2c120830f030101de174919505ee01dc0ab407f860a1dac1749195057a118424f82ef24e6494c8c684ff01c603da014c021021a016461e83c100c604c42e5801f00fa00a481582bd05de055c0ba82e9232a01de048918c8053016401083c10052007a02cc021003e1954086827900d601640179027150a125476d899520510116010804480db013c2d689f880d7407401090ce80cb013483a401b8092088c03540178036005c860800907ee010c183874d00ae47e42b9401b802e006c032800901410196004857300a30b648eb80568037005c00d8051004201b486190e921be08140328a4d009e142c47183750f52102c10f809680cb32e4607806480db036c65c8077218a3bcc102806c80ef036c044806d040a01fc737406d80ca0134738806d1ce901460288d7f05a6430a028c01300ee437c6c18ef7015e303c0288f6b13961bb437287570fde1e3c04540778c2a036c1478d411b0e362c036d2c10e9a25d200dc017003600dc86f8ded21c2081402483fc806f004404280808037005c00d8de91afe1bfc03b401b8036036c5268b1b1dee437c6c188090161006e30a806509f606540884017a03e005c00d8009155e007a00dc037204640746ec813d0036082429a902c806f35a40048dd9003e135c812812f007d006e2029024802f407c03690210036079c00a8219204608247a68015003e00a401b8edb204a40b48148017024e06aa036c1472042007c06d8cb91ad101962aa84d880af08141b582168083135c02a8057036602742878095095a08543e88431067e02ac40e85ea805300840d886a50012010403680f10a2e11d425f84ab00ca0934003843103d200a404c86f8816f287c25f811f02ca063c0d9929e816b089c248848f02fd008e1ed87970dda008a058c293040d)) (q (ReplayFast.packedGroup 5 0x395c034801d20e9002e00180012182430c0168ef30a0a02248654009801600640f380090caa00840168d69203e034c02f8fb0801300246bf8d8f1b02127c282811105bd002600490c121ba37ac0698047007d00260f3800d203a00b46f480d30012141401f806d218d003602f80d3007d002e6c680c9036e01546fb90db007e04bc87c4009807e013c77a40079dee000e001800d001e022c01f4003807a006c006800f00160134004800313c600c4428800c80070034428800d009a001c00780110006005c7b48053012d0026004805a80370274005800f0036350414c86150161006e006800f000e002c101803d00d202640118ef8801b00240064007800e02bc001800f001600548624007800e000c016802504f200a400d8a1f090e0354865401b8036003a012c0091ce201cc86a400f8006001c839800700120282005c01f001300640048dd90156407a004c025001201dc01540098012006402e4009804a008400c80110006034c03d8075004e002c02480170012003a013c0951a3d002e01280d3004e002c11181bb1b15002e0138223004a034c03d807503da002a015c01900061bfc86580411de5009e81280250006431c00c8df121ee021c101807700ce361a012c019000e00e2007d0db203e360402b8f68801702546a04007800e0094013800b000f0044003817d03960b2437481c7001e2ca41238055017e00cc1b38045014e17c401584690032033a022c0070022071c37481cb0592003c5948247017e00cc203804b02ba13e416780b705ce08b414881fd00aa106c04d8d0b0162011409e901e808b021480f403380aa04840518431005609cc06782c71e0d001e0e582cf00221ba40e380d7001e2ca41238007006602a41398045248217c44f286ad0aba0882003c011001e091c0e582c90dd2071c06680db011a20ec00386a70096143418a82e7055e0e4c4ec80c3016a0472022c5810af2147c0254031812a3602013c003038e01aa008c0030022431c86490c52196009c839835f203a3bcc8eb8838804f000c86380db1bd21bfc34d90c08037000c86680712039004609880270022036c018806f23ae006c87a8df314da3bf200dc06f23ae009406d81c7008a03040be86d900ba016403e801b01f237dc27c806480fb37ac5368ef480cb088424a81890125016686a80f909f20a82022c06f0faa011487c90fb0c7e01641a7823b0691011604187f900de1fcc2fb80451bf237ac6fb8697083e01fa022c5f70036088c04090dc806343f487b80db1bea006c86c4011806241fc10290fd21ee17dc0488e750022005485d4031811e00c40228e5720ea01940524045840a) (q (ReplayFast.packedGroup 3 0xd2003c001005d001600b80088003000c000800d000e0044007820500f21d340098a2b015a0012009c079002202cc002400f802202e401e4007801e00446f78003000e00040068051007a0124869400f8006000400a800c800f000c00380131cda00446f68079001e1bdc6c180d31fa643448d690e08027000c008803b0079003e0018001001a080c00740118026032c0088e1500d2007477a40118006004c0658001001a00447378205017a39d2008c03d000600040068043009a031430a80bd21b1003e05e90e4801b41ec001907520ee00346f08a5d080a420c83f8061009e0a4414d8fc7104e41c2006c0130196) (ReplayFast.packedGroup 1 0x3000a00048104005800600340008037003e001c81490271db6018c24a8a850016002404f8004801b000481140098002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30757 : (runProg 6 (evenMask 217) (s30757,get4 s30757 0) p30757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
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
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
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
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h74 h85 h98 h101 h114 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u114 (R u113 (R u98 Z2551 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2554 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2556 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2558 98) 113) 114)
  have good : Claims4 f s30757 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R (R Z7474 u116 116) u118 118),(R u1 Z13 1)⟩,⟨Z991,Z5123,Z991,Z991⟩,⟨Z1892,(R (R Z6246 u21 21) u85 85),Z1892,Z1892⟩,⟨Z2866,Z7007,Z2866,Z2866⟩⟩,⟨⟨Z308,Z4135,(R (R Z7576 u21 21) u85 85),Z308⟩,⟨(R (R Z1280 u9 9) u57 57),Z5306,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R (R Z6464 u21 21) u85 85) u101 101),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3180,(R Z7125 u122 122),Z3180,Z3180⟩⟩,⟨⟨(R Z535 u9 9),Z4579,(R (R Z7684 u21 21) u85 85),(R Z535 u9 9)⟩,⟨(R u96 Z1445 96),Z5640,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2308,(R Z6670 u116 116),Z2308,Z2308⟩,⟨Z3394,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3394,Z3394⟩⟩,⟨⟨Z694,Z4930,(R (R Z7833 u116 116) u118 118),Z694⟩,⟨(R u32 Z1629 32),(R (R Z5981 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2478 112),(R (R (R Z6821 u21 21) u85 85) u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3614,(R Z7367 u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3862,(R (R (R Z7505 u21 21) u82 82) u85 85),(R (R Z163 u2 2) u3 3)⟩,⟨Z1113,Z5164,Z1113,Z1113⟩,⟨Z1990,(R (R Z6304 u21 21) u85 85),Z1990,Z1990⟩,⟨Z3018,(R Z7051 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z346,Z4227,(R Z7621 u116 116),Z346⟩,⟨Z1326,Z5389,Z1326,Z1326⟩,⟨Z2204,(R (R Z6485 u21 21) u85 85),Z2204,Z2204⟩,⟨Z3235,(R Z7162 u116 116),Z3235,Z3235⟩⟩,⟨⟨(R Z563 u67 67),Z4711,(R Z7715 u122 122),(R Z563 u67 67)⟩,⟨Z1502,Z5745,Z1502,Z1502⟩,⟨Z2348,(R Z6723 u101 101),Z2348,Z2348⟩,⟨Z3433,(R (R (R Z7269 u74 74) u101 101) u122 122),Z3433,Z3433⟩⟩,⟨⟨Z739,Z4984,Z739,Z739⟩,⟨(R u96 Z1656 96),(R Z6046 u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6857 u101 101) u116 116),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3660,(R (R Z7389 u118 118) u122 122),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3883,(R (R Z7536 u82 82) u122 122),(R Z192 u67 67)⟩,⟨Z1184,Z5217,Z1184,Z1184⟩,⟨(R Z2027 u101 101),(R Z6358 u82 82),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z3061,(R Z7074 u101 101),Z3061,Z3061⟩⟩,⟨⟨Z382,Z4307,(R (R (R Z7652 u21 21) u85 85) u101 101),Z382⟩,⟨Z1380,Z5459,Z1380,Z1380⟩,⟨Z2232,(R Z6570 u101 101),Z2232,Z2232⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7184 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z617 u74 74),Z4754,(R Z7783 u116 116),(R Z617 u74 74)⟩,⟨(R u32 Z1533 32),Z5813,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2388 112),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3465,Z7296,Z3465,Z3465⟩⟩,⟨⟨Z774,Z5046,Z774,Z774⟩,⟨Z1765,(R Z6114 u82 82),Z1765,Z1765⟩,⟨Z2750,(R (R Z6911 u74 74) u116 116),Z2750,Z2750⟩,⟨Z3706,(R (R Z7408 u82 82) u122 122),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z267,Z4067,(R (R Z7556 u82 82) u116 116),Z267⟩,⟨(R u32 Z1219 32),Z5262,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2070 112),Z6414,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3126 u57 57),(R Z7104 u122 122),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z472,Z4443,(R (R (R Z7668 u21 21) u85 85) u118 118),Z472⟩,⟨Z1409,Z5508,Z1409,Z1409⟩,⟨(R u48 Z2260 48),(R Z6614 u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3339,(R (R (R Z7207 u74 74) u82 82) u101 101),Z3339,Z3339⟩⟩,⟨⟨Z651,Z4816,(R (R (R Z7805 u101 101) u116 116) u122 122),Z651⟩,⟨(R u32 Z1576 32),Z5868,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2432 112),Z6784,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3536,(R Z7327 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5071,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1843,(R (R Z6178 u74 74) u82 82),Z1843,Z1843⟩,⟨(R Z2813 u51 51),(R (R Z6959 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3769,Z7435,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R Z7481 u118 118),(R u65 Z21 65)⟩,⟨Z999,Z5127,Z999,Z999⟩,⟨Z1897,(R Z6274 u118 118),Z1897,Z1897⟩,⟨(R Z2890 u118 118),(R (R Z7013 u101 101) u122 122),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z315,Z4159,Z7587,Z315⟩,⟨(R (R Z1302 u81 81) u121 121),Z5330,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2146,(R (R (R Z6469 u21 21) u85 85) u116 116),Z2146,Z2146⟩,⟨Z3194,(R Z7140 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z541,Z4611,(R Z7697 u101 101),Z541⟩,⟨(R u96 Z1452 96),Z5652,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2314,(R (R Z6678 u118 118) u122 122),Z2314,Z2314⟩,⟨Z3412,(R Z7241 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z706,Z4936,(R (R Z7847 u118 118) u122 122),Z706⟩,⟨(R u96 Z1644 96),(R Z6000 u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2482 112),(R (R Z6825 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3618,(R Z7373 u101 101),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z178,Z3868,(R (R (R (R Z7509 u21 21) u82 82) u85 85) u122 122),Z178⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5183,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1999,(R Z6320 u101 101),Z1999,Z1999⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7056 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z351 u67 67),Z4243,Z7628,(R Z351 u67 67)⟩,⟨(R (R Z1356 u74 74) u122 122),Z5412,(R (R Z1356 u74 74) u122 122),(R (R Z1356 u74 74) u122 122)⟩,⟨Z2217,(R (R Z6491 u21 21) u85 85),Z2217,Z2217⟩,⟨Z3255,(R Z7167 u122 122),Z3255,Z3255⟩⟩,⟨⟨Z568,Z4721,(R Z7723 u118 118),Z568⟩,⟨Z1511,Z5764,Z1511,Z1511⟩,⟨(R u48 Z2359 48),Z6732,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3439,(R (R Z7273 u74 74) u118 118),Z3439,Z3439⟩⟩,⟨⟨Z745,Z4988,Z745,Z745⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6056 u21 21) u85 85),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2682 49),(R Z6861 u101 101),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3666,Z7394,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3979,(R (R (R Z7540 u82 82) u101 101) u116 116),(R u1 Z201 1)⟩,⟨Z1194,Z5236,Z1194,Z1194⟩,⟨(R u48 Z2038 48),(R (R Z6372 u82 82) u101 101),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3077,(R Z7082 u82 82),Z3077,Z3077⟩⟩,⟨⟨Z401,Z4357,(R (R Z7656 u21 21) u85 85),Z401⟩,⟨Z1388,Z5479,Z1388,Z1388⟩,⟨Z2237,(R Z6578 u116 116),Z2237,Z2237⟩,⟨Z3320,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3320,Z3320⟩⟩,⟨⟨Z622,Z4763,(R Z7791 u122 122),Z622⟩,⟨(R u96 Z1547 96),Z5832,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2403 48),(R Z6760 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3493,(R Z7302 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5059,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z6122 u21 21) u85 85),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R Z2759 u50 50),(R (R Z6920 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3719,Z7414,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4087,(R (R Z7560 u82 82) u118 118),(R Z272 u2 2)⟩,⟨(R u96 Z1235 96),Z5266,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),Z6442,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3141,(R (R Z7109 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4463,(R (R Z7672 u21 21) u85 85),(R (R Z481 u2 2) u9 9)⟩,⟨Z1413,Z5540,Z1413,Z1413⟩,⟨(R u112 Z2274 112),(R Z6622 u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3353,(R (R Z7214 u74 74) u82 82),Z3353,Z3353⟩⟩,⟨⟨Z660,Z4903,(R (R (R Z7809 u101 101) u118 118) u122 122),Z660⟩,⟨(R u32 Z1582 32),Z5872,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2436 112),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3555,(R (R (R Z7335 u21 21) u85 85) u101 101),Z3555,Z3555⟩⟩,⟨⟨Z941,Z5077,Z941,Z941⟩,⟨(R u98 Z1848 98),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2833,(R (R Z6973 u21 21) u85 85),Z2833,Z2833⟩,⟨Z3793,(R Z7453 u101 101),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3852,(R (R Z7495 u82 82) u116 116),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1021,Z5142,Z1021,Z1021⟩,⟨(R Z1946 u34 34),Z6288,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2962,(R Z7038 u74 74),Z2962,Z2962⟩⟩,⟨⟨(R Z325 u3 3),Z4175,Z7603,(R Z325 u3 3)⟩,⟨Z1307,Z5343,Z1307,Z1307⟩,⟨(R u98 Z2167 98),(R (R (R Z6474 u21 21) u85 85) u118 118),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3208 u118 118),(R (R Z7149 u101 101) u122 122),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z548,Z4645,(R Z7705 u101 101),Z548⟩,⟨Z1463,Z5697,Z1463,Z1463⟩,⟨Z2331,(R Z6688 u118 118),Z2331,Z2331⟩,⟨Z3418,(R Z7258 u74 74),Z3418,Z3418⟩⟩,⟨⟨(R Z720 u74 74),Z4942,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1648 96),(R Z6018 u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2487 112),(R Z6831 u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3644,(R Z7377 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z183,Z3873,(R (R Z7514 u82 82) u101 101),Z183⟩,⟨Z1148,Z5189,Z1148,Z1148⟩,⟨Z2013,(R Z6340 u122 122),Z2013,Z2013⟩,⟨Z3044,(R Z7063 u118 118),Z3044,Z3044⟩⟩,⟨⟨Z356,Z4255,(R (R (R Z7635 u21 21) u85 85) u101 101),Z356⟩,⟨Z1360,Z5417,Z1360,Z1360⟩,⟨Z2224,(R Z6510 u116 116),Z2224,Z2224⟩,⟨Z3262,Z7172,Z3262,Z3262⟩⟩,⟨⟨Z579,Z4731,(R (R Z7770 u101 101) u116 116),Z579⟩,⟨(R Z1516 u85 85),Z5788,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2364 48),Z6739,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3446,(R (R (R Z7280 u74 74) u116 116) u122 122),Z3446,Z3446⟩⟩,⟨⟨Z749,Z4999,Z749,Z749⟩,⟨(R u98 Z1751 98),(R Z6080 u116 116),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2693 49),(R Z6870 u116 116),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3675,(R (R (R Z7399 u21 21) u82 82) u85 85),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4033,(R (R Z7544 u82 82) u101 101),(R u65 Z221 65)⟩,⟨Z1199,Z5243,Z1199,Z1199⟩,⟨(R u48 Z2047 48),(R Z6386 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3101 u122 122),(R (R Z7092 u82 82) u122 122),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u65 Z443 65),Z4389,(R (R (R Z7660 u21 21) u85 85) u101 101),(R u65 Z443 65)⟩,⟨Z1400,Z5491,Z1400,Z1400⟩,⟨Z2241,(R Z6590 u122 122),Z2241,Z2241⟩,⟨Z3325,(R (R Z7196 u74 74) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z634,Z4778,(R (R Z7797 u101 101) u116 116),Z634⟩,⟨(R u96 Z1557 96),Z5848,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2407 48),(R (R Z6767 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3500,(R Z7311 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5063,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6138 u101 101),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2795,(R Z6929 u122 122),Z2795,Z2795⟩,⟨Z3759,(R (R (R Z7426 u21 21) u85 85) u101 101),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z294,Z4105,(R (R Z7567 u21 21) u85 85),Z294⟩,⟨(R u96 Z1242 96),Z5288,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6450 u21 21) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z3155 u117 117),(R (R (R Z7113 u21 21) u85 85) u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z485 u2 2),Z4507,(R (R (R Z7676 u21 21) u85 85) u116 116),(R Z485 u2 2)⟩,⟨(R u32 Z1424 32),Z5583,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2281 112),(R (R Z6654 u116 116) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3372,(R (R (R Z7227 u21 21) u74 74) u85 85),Z3372,Z3372⟩⟩,⟨⟨Z666,Z4910,(R Z7813 u101 101),Z666⟩,⟨(R u96 Z1602 96),(R Z5934 u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2466 48),(R Z6802 u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3572,(R (R Z7339 u21 21) u85 85),Z3572,Z3572⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5095,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1869 u116 116),(R (R Z6210 u74 74) u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2838 u115 115),(R (R (R Z6977 u21 21) u85 85) u118 118),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3800,Z7460,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3857,(R Z7500 u82 82),Z159⟩,⟨(R (R Z1038 u82 82) u116 116),Z5146,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R (R Z1974 u101 101) u118 118),(R Z6295 u82 82),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7044 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z334,Z4203,(R Z7608 u101 101),Z334⟩,⟨Z1315,Z5360,Z1315,Z1315⟩,⟨Z2200,(R (R Z6480 u21 21) u85 85),Z2200,Z2200⟩,⟨Z3226,(R (R Z7158 u116 116) u118 118),Z3226,Z3226⟩⟩,⟨⟨Z557,Z4681,(R (R Z7709 u101 101) u122 122),Z557⟩,⟨Z1485,Z5724,Z1485,Z1485⟩,⟨(R Z2342 u101 101),(R Z6706 u122 122),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3425,(R (R Z7265 u74 74) u101 101),Z3425,Z3425⟩⟩,⟨⟨Z735,Z4953,Z735,Z735⟩,⟨(R u96 Z1652 96),Z6032,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2645,(R Z6850 u116 116),Z2645,Z2645⟩,⟨Z3651,(R Z7384 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3878,(R (R Z7531 u82 82) u101 101),(R Z188 u67 67)⟩,⟨(R Z1172 u21 21),Z5197,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2023,(R (R (R Z6353 u21 21) u82 82) u85 85),Z2023,Z2023⟩,⟨(R Z3050 u115 115),(R Z7068 u82 82),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z377,Z4287,(R (R Z7639 u21 21) u85 85),Z377⟩,⟨Z1372,Z5434,Z1372,Z1372⟩,⟨Z2228,(R Z6524 u122 122),Z2228,Z2228⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7179 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z612 u74 74),Z4737,(R Z7775 u101 101),(R Z612 u74 74)⟩,⟨(R u32 Z1521 32),Z5807,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2378 112),(R Z6748 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3456,(R (R (R Z7284 u74 74) u118 118) u122 122),Z3456,Z3456⟩⟩,⟨⟨Z768,Z5030,Z768,Z768⟩,⟨(R u114 (R u98 Z1755 98) 114),(R Z6102 u74 74),(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨Z2738,(R Z6893 u101 101),Z2738,Z2738⟩,⟨Z3699,(R Z7404 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z247,Z4047,(R Z7551 u82 82),Z247⟩,⟨(R u32 Z1209 32),Z5255,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2061 112),(R Z6400 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3108,Z7096,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z450 65),Z4415,(R (R (R (R Z7664 u21 21) u85 85) u101 101) u122 122),(R u65 Z450 65)⟩,⟨Z1404,Z5503,Z1404,Z1404⟩,⟨(R u48 Z2253 48),(R Z6602 u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3331,(R (R Z7202 u74 74) u82 82),Z3331,Z3331⟩⟩,⟨⟨(R Z643 u9 9),Z4794,(R Z7801 u101 101),(R Z643 u9 9)⟩,⟨(R u96 Z1561 96),Z5859,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2428 112),(R Z6774 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3506,(R (R Z7317 u82 82) u122 122),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5067,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1826,(R Z6160 u122 122),Z1826,Z1826⟩,⟨Z2807,(R (R (R Z6947 u21 21) u82 82) u85 85),Z2807,Z2807⟩,⟨Z3763,(R (R Z7430 u21 21) u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z298,Z4115,(R (R (R Z7572 u21 21) u85 85) u116 116),Z298⟩,⟨Z1254,Z5302,Z1254,Z1254⟩,⟨Z2116,(R (R Z6460 u21 21) u85 85),Z2116,Z2116⟩,⟨Z3163,(R (R Z7117 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z522,Z4543,(R (R (R Z7680 u21 21) u85 85) u118 118),Z522⟩,⟨(R u32 Z1431 32),Z5618,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2295,(R (R Z6662 u116 116) u122 122),Z2295,Z2295⟩,⟨Z3382,(R (R (R (R Z7232 u21 21) u74 74) u85 85) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z670,Z4921,(R (R Z7818 u116 116) u118 118),Z670⟩,⟨(R u96 Z1607 96),(R Z5964 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2474 112),Z6816,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3591,Z7346,Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5110,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1885,(R (R Z6224 u74 74) u122 122),Z1885,Z1885⟩,⟨Z2847,(R (R Z6981 u21 21) u85 85),Z2847,Z2847⟩,⟨Z3821,(R Z7466 u101 101),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3831,(R (R Z7476 u116 116) u122 122),(R u1 Z14 1)⟩,⟨Z992,Z5124,Z992,Z992⟩,⟨Z1893,(R (R Z6248 u21 21) u85 85),Z1893,Z1893⟩,⟨Z2876,(R Z7009 u101 101),Z2876,Z2876⟩⟩,⟨⟨Z309,Z4139,(R (R Z7577 u21 21) u85 85),Z309⟩,⟨Z1281,Z5309,Z1281,Z1281⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z6465 u21 21) u85 85),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3181,Z7126,Z3181,Z3181⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4583,(R (R (R Z7685 u21 21) u85 85) u122 122),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5647,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2311,(R Z6672 u116 116),Z2311,Z2311⟩,⟨Z3395,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3395,Z3395⟩⟩,⟨⟨Z695,Z4931,(R (R (R Z7834 u116 116) u118 118) u122 122),Z695⟩,⟨(R u32 Z1631 32),(R (R Z5982 u21 21) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2479 112),(R (R Z6822 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3615,(R Z7370 u101 101),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3863,(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),(R (R Z164 u2 2) u3 3)⟩,⟨Z1114,Z5167,Z1114,Z1114⟩,⟨Z1993,Z6314,Z1993,Z1993⟩,⟨(R (R Z3020 u51 51) u57 57),Z7053,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z347 u67 67),Z4237,(R Z7622 u116 116),(R Z347 u67 67)⟩,⟨Z1327,Z5393,Z1327,Z1327⟩,⟨Z2205,(R (R Z6488 u21 21) u85 85),Z2205,Z2205⟩,⟨Z3236,(R Z7163 u118 118),Z3236,Z3236⟩⟩,⟨⟨(R Z564 u67 67),Z4715,Z7717,(R Z564 u67 67)⟩,⟨Z1504,Z5746,Z1504,Z1504⟩,⟨(R u48 Z2350 48),(R Z6725 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3434,(R (R Z7270 u74 74) u101 101),Z3434,Z3434⟩⟩,⟨⟨Z740,Z4985,Z740,Z740⟩,⟨(R u96 Z1657 96),(R Z6048 u82 82),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6858 u101 101) u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3661,(R Z7390 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z194,Z3885,(R Z7537 u82 82),Z194⟩,⟨Z1191,Z5223,Z1191,Z1191⟩,⟨Z2028,(R Z6360 u82 82),Z2028,Z2028⟩,⟨Z3066,Z7075,Z3066,Z3066⟩⟩,⟨⟨Z386,Z4323,(R (R Z7653 u21 21) u85 85),Z386⟩,⟨Z1381,Z5473,Z1381,Z1381⟩,⟨Z2234,(R Z6571 u101 101),Z2234,Z2234⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7185 u74 74) u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z618,Z4755,(R (R Z7784 u116 116) u122 122),Z618⟩,⟨(R u32 Z1534 32),Z5815,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2390 112),(R Z6755 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3488,Z7298,Z3488,Z3488⟩⟩,⟨⟨Z775,Z5053,Z775,Z775⟩,⟨Z1770,(R Z6116 u82 82),Z1770,Z1770⟩,⟨Z2754,(R (R Z6914 u74 74) u122 122),Z2754,Z2754⟩,⟨Z3708,(R Z7409 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4071,(R (R Z7557 u82 82) u118 118),(R Z268 u2 2)⟩,⟨(R u32 Z1221 32),Z5263,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2071 112),(R Z6426 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3130 u57 57),Z7105,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z475,Z4449,(R (R Z7669 u21 21) u85 85),Z475⟩,⟨Z1410,Z5524,Z1410,Z1410⟩,⟨(R u48 Z2261 48),(R Z6616 u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3341,(R (R (R Z7209 u74 74) u82 82) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z652,Z4854,(R (R Z7806 u101 101) u116 116),Z652⟩,⟨(R u32 Z1578 32),Z5869,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2433 112),(R Z6787 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3540,Z7328,Z3540,Z3540⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5072,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R Z1844 u34 34),(R (R Z6180 u74 74) u82 82),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2821,Z6962,Z2821,Z2821⟩,⟨Z3771,(R Z7436 u101 101),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3848,(R (R (R Z7489 u21 21) u82 82) u85 85),(R u65 Z28 65)⟩,⟨Z1005,Z5133,Z1005,Z1005⟩,⟨Z1924,Z6278,Z1924,Z1924⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7014 u101 101),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z316,Z4161,(R Z7597 u101 101),Z316⟩,⟨(R (R Z1304 u81 81) u121 121),Z5336,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R Z2158 u34 34),(R (R (R Z6471 u21 21) u85 85) u116 116),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R (R Z3205 u118 118) u122 122),(R Z7142 u122 122),(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨Z542,Z4615,Z7698,Z542⟩,⟨(R u96 Z1456 96),Z5658,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2315,(R (R Z6680 u118 118) u122 122),Z2315,Z2315⟩,⟨Z3413,(R (R Z7242 u74 74) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z707,Z4938,Z707,Z707⟩,⟨(R u96 Z1645 96),(R Z6006 u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z6826 u21 21) u85 85) u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3619,(R (R Z7374 u101 101) u122 122),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z179,Z3869,(R (R (R Z7510 u21 21) u82 82) u85 85),Z179⟩,⟨(R (R Z1145 u85 85) u118 118),Z5184,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2002,(R Z6326 u116 116),Z2002,Z2002⟩,⟨Z3031,Z7057,Z3031,Z3031⟩⟩,⟨⟨(R Z352 u67 67),Z4247,(R Z7630 u122 122),(R Z352 u67 67)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u122 122),Z5413,(R (R (R Z1357 u74 74) u82 82) u122 122),(R (R (R Z1357 u74 74) u82 82) u122 122)⟩,⟨Z2218,(R (R Z6492 u21 21) u85 85),Z2218,Z2218⟩,⟨Z3258,Z7169,Z3258,Z3258⟩⟩,⟨⟨Z569,Z4723,(R (R Z7724 u118 118) u122 122),Z569⟩,⟨(R Z1513 u85 85),Z5765,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2360 48),Z6735,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3441,(R (R Z7275 u74 74) u122 122),Z3441,Z3441⟩⟩,⟨⟨Z746,Z4989,Z746,Z746⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6058,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2686 49),(R Z6862 u101 101),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3668,(R Z7396 u122 122),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3999,(R (R (R Z7541 u82 82) u101 101) u118 118),(R u1 Z205 1)⟩,⟨(R Z1195 u85 85),Z5240,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2039 48),(R (R Z6378 u82 82) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3078,(R (R (R Z7083 u21 21) u82 82) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z403,Z4359,(R (R (R Z7657 u21 21) u85 85) u122 122),Z403⟩,⟨Z1394,Z5480,Z1394,Z1394⟩,⟨Z2238,(R Z6580 u116 116),Z2238,Z2238⟩,⟨Z3321,(R Z7193 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z627,Z4768,Z7792,Z627⟩,⟨(R u96 Z1548 96),Z5833,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2404 48),(R Z6762 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3495,(R Z7304 u122 122),Z3495,Z3495⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5060,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z6124 u21 21) u85 85),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2787,Z6921,Z2787,Z2787⟩,⟨Z3724,Z7419,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z276,Z4093,(R (R Z7561 u82 82) u122 122),Z276⟩,⟨(R u96 Z1236 96),Z5267,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,Z6446,Z2083,Z2083⟩,⟨Z3147,(R (R (R Z7110 u21 21) u85 85) u101 101),Z3147,Z3147⟩⟩,⟨⟨(R Z482 u9 9),Z4475,(R (R (R (R Z7673 u21 21) u85 85) u116 116) u118 118),(R Z482 u9 9)⟩,⟨(R u32 Z1418 32),Z5541,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2275 112),(R Z6624 u101 101),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3355,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3355,Z3355⟩⟩,⟨⟨Z663,Z4904,(R (R Z7810 u101 101) u118 118),Z663⟩,⟨(R u96 Z1599 96),Z5883,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2437 112),(R (R Z6798 u82 82) u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3559,(R (R Z7336 u21 21) u85 85),Z3559,Z3559⟩⟩,⟨⟨(R Z958 u51 51),Z5084,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1853,(R Z6190 u74 74),Z1853,Z1853⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R (R Z6974 u21 21) u85 85) u101 101),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3794,Z7454,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3854,(R (R Z7496 u82 82) u118 118),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1023,Z5143,Z1023,Z1023⟩,⟨(R Z1950 u34 34),Z6290,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2965,(R Z7040 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R Z326 u3 3),Z4177,Z7604,(R Z326 u3 3)⟩,⟨Z1309,Z5345,Z1309,Z1309⟩,⟨(R (R Z2185 u74 74) u122 122),(R (R (R Z6476 u21 21) u85 85) u118 118),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R (R Z3210 u118 118) u122 122),(R Z7150 u101 101),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨Z550,Z4659,(R (R Z7706 u101 101) u116 116),Z550⟩,⟨Z1466,Z5706,Z1466,Z1466⟩,⟨Z2333,(R Z6690 u122 122),Z2333,Z2333⟩,⟨Z3420,(R (R Z7259 u74 74) u116 116),Z3420,Z3420⟩⟩,⟨⟨Z721,Z4946,Z721,Z721⟩,⟨(R u96 Z1649 96),(R Z6020 u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u49 Z2500 49),Z6835,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3645,(R Z7378 u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z184,Z3874,(R Z7515 u82 82),Z184⟩,⟨Z1165,Z5192,Z1165,Z1165⟩,⟨Z2020,Z6342,Z2020,Z2020⟩,⟨(R (R Z3046 u115 115) u121 121),Z7064,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z357,Z4259,(R (R Z7636 u21 21) u85 85),Z357⟩,⟨Z1362,Z5423,Z1362,Z1362⟩,⟨Z2225,(R Z6514 u118 118),Z2225,Z2225⟩,⟨Z3264,(R Z7173 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z588,Z4733,(R (R Z7771 u101 101) u118 118),Z588⟩,⟨(R Z1517 u85 85),Z5792,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2375 112),(R Z6740 u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3447,(R (R Z7281 u74 74) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z761,Z5001,Z761,Z761⟩,⟨(R u114 (R u98 Z1752 98) 114),(R Z6084 u118 118),(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R u49 Z2698 49),(R Z6872 u116 116),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3680,(R Z7400 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4035,(R (R Z7545 u82 82) u101 101),(R u65 Z225 65)⟩,⟨Z1201,Z5247,Z1201,Z1201⟩,⟨(R u48 Z2048 48),(R (R Z6390 u82 82) u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3104 u116 116) u122 122),(R Z7093 u82 82),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4395,(R (R (R (R Z7661 u21 21) u85 85) u101 101) u116 116),(R u65 Z446 65)⟩,⟨Z1401,Z5492,Z1401,Z1401⟩,⟨(R u48 Z2247 48),Z6594,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3326,(R (R Z7197 u74 74) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z638,Z4779,(R (R Z7798 u101 101) u118 118),Z638⟩,⟨(R u96 Z1558 96),Z5849,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2408 48),(R Z6771 u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3501,(R (R Z7312 u82 82) u101 101),Z3501,Z3501⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5064,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6148 u116 116),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2796,(R (R Z6934 u21 21) u85 85),Z2796,Z2796⟩,⟨Z3760,(R (R Z7427 u21 21) u85 85),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z295,Z4107,(R (R Z7569 u21 21) u85 85),Z295⟩,⟨(R u96 Z1244 96),Z5293,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6452 u21 21) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7114 u21 21) u85 85),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z512,Z4537,(R (R (R Z7677 u21 21) u85 85) u116 116),Z512⟩,⟨(R u32 Z1425 32),Z5597,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2285 112),(R (R Z6656 u116 116) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3375,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3375,Z3375⟩⟩,⟨⟨Z667,Z4916,(R (R Z7815 u101 101) u122 122),Z667⟩,⟨(R u96 Z1604 96),Z5954,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2471 48),(R Z6805 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3575,(R (R (R Z7340 u21 21) u85 85) u122 122),Z3575,Z3575⟩⟩,⟨⟨Z967,Z5100,Z967,Z967⟩,⟨Z1873,(R (R Z6212 u74 74) u116 116),Z1873,Z1873⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z6978 u21 21) u85 85),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3810,(R Z7461 u101 101),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3859,(R (R (R Z7501 u21 21) u82 82) u85 85),Z160⟩,⟨(R (R Z1039 u82 82) u116 116),Z5147,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1977,Z6300,Z1977,Z1977⟩,⟨Z2999,(R (R Z7045 u74 74) u101 101),Z2999,Z2999⟩⟩,⟨⟨Z335,Z4211,(R Z7613 u118 118),Z335⟩,⟨Z1316,Z5368,Z1316,Z1316⟩,⟨Z2201,(R (R (R Z6481 u21 21) u85 85) u122 122),Z2201,Z2201⟩,⟨Z3229,(R Z7159 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R Z559 u67 67),Z4683,(R Z7710 u101 101),(R Z559 u67 67)⟩,⟨(R Z1490 u21 21),Z5738,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R Z2343 u101 101),(R Z6708 u122 122),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3427,(R (R (R Z7266 u74 74) u101 101) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z736,Z4959,Z736,Z736⟩,⟨(R u96 Z1653 96),(R Z6036 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2646,(R Z6851 u118 118),Z2646,Z2646⟩,⟨Z3654,(R (R Z7385 u116 116) u122 122),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3879,(R Z7532 u82 82),(R Z189 u67 67)⟩,⟨Z1173,Z5202,Z1173,Z1173⟩,⟨(R Z2024 u101 101),(R (R (R Z6354 u21 21) u82 82) u85 85),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R (R Z3051 u115 115) u121 121),Z7069,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z378,Z4297,(R (R (R Z7640 u21 21) u85 85) u122 122),Z378⟩,⟨Z1374,Z5436,Z1374,Z1374⟩,⟨Z2229,Z6526,Z2229,Z2229⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7180 u74 74) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z613 u74 74),Z4745,(R Z7776 u116 116),(R Z613 u74 74)⟩,⟨(R u32 Z1522 32),Z5810,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2385 112),(R Z6749 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3458,(R (R Z7290 u74 74) u122 122),Z3458,Z3458⟩⟩,⟨⟨Z771,Z5036,Z771,Z771⟩,⟨(R u98 Z1756 98),(R Z6104 u74 74),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2743,Z6897,Z2743,Z2743⟩,⟨Z3701,(R (R Z7405 u82 82) u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z261,Z4059,(R (R (R Z7552 u82 82) u116 116) u118 118),Z261⟩,⟨(R u32 Z1212 32),Z5257,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2064 112),(R (R Z6401 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3109,(R Z7099 u101 101),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z452 65),Z4417,(R (R (R Z7665 u21 21) u85 85) u101 101),(R u65 Z452 65)⟩,⟨Z1406,Z5504,Z1406,Z1406⟩,⟨(R u48 Z2254 48),(R Z6603 u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3333,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z3333,Z3333⟩⟩,⟨⟨(R Z644 u9 9),Z4799,(R Z7802 u101 101),(R Z644 u9 9)⟩,⟨(R u32 Z1573 32),Z5862,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2429 112),(R Z6776 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3510,(R Z7319 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5068,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1828,Z6163,Z1828,Z1828⟩,⟨(R Z2808 u51 51),(R (R Z6951 u82 82) u101 101),(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3764,(R (R (R Z7431 u21 21) u85 85) u122 122),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z299,Z4119,(R (R (R Z7573 u21 21) u85 85) u118 118),Z299⟩,⟨Z1255,Z5303,Z1255,Z1255⟩,⟨Z2122,(R (R (R Z6461 u21 21) u85 85) u101 101),Z2122,Z2122⟩,⟨Z3165,(R Z7120 u101 101),Z3165,Z3165⟩⟩,⟨⟨Z531,Z4547,(R (R (R Z7681 u21 21) u85 85) u118 118),Z531⟩,⟨(R u32 Z1432 32),Z5624,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2304,(R (R Z6664 u116 116) u122 122),Z2304,Z2304⟩,⟨Z3384,(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),Z3384,Z3384⟩⟩,⟨⟨Z671,Z4923,(R (R Z7824 u118 118) u122 122),Z671⟩,⟨(R u96 Z1608 96),Z5970,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2475 112),Z6817,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3594,(R Z7348 u118 118),Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5116,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1886,(R Z6226 u74 74),Z1886,Z1886⟩,⟨Z2852,Z6985,Z2852,Z2852⟩,⟨Z3823,(R Z7468 u116 116),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3832,(R Z7477 u116 116),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z993,Z5125,Z993,Z993⟩,⟨Z1894,(R Z6270 u116 116),Z1894,Z1894⟩,⟨(R (R Z2887 u116 116) u118 118),(R (R Z7010 u101 101) u116 116),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨Z310,Z4147,(R Z7582 u116 116),Z310⟩,⟨Z1283,Z5312,Z1283,Z1283⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z6466 u21 21) u85 85),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3182,(R Z7137 u101 101),Z3182,Z3182⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4587,(R (R (R Z7686 u21 21) u85 85) u122 122),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5648,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2312,(R Z6675 u118 118),Z2312,Z2312⟩,⟨Z3397,(R Z7239 u74 74),Z3397,Z3397⟩⟩,⟨⟨Z697,Z4932,(R (R Z7843 u118 118) u122 122),Z697⟩,⟨(R u32 Z1642 32),Z5986,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2480 112),(R (R (R Z6823 u21 21) u85 85) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3616,(R (R Z7371 u101 101) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3864,(R (R (R (R Z7507 u21 21) u82 82) u85 85) u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1119 u21 21),Z5173,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1996,Z6316,Z1996,Z1996⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7054 u82 82),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z348 u67 67),Z4239,(R (R Z7624 u118 118) u122 122),(R Z348 u67 67)⟩,⟨(R (R Z1354 u74 74) u82 82),Z5394,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2209,(R (R Z6489 u21 21) u85 85),Z2209,Z2209⟩,⟨Z3248,(R (R Z7164 u118 118) u122 122),Z3248,Z3248⟩⟩,⟨⟨Z565,Z4717,(R (R Z7718 u116 116) u118 118),Z565⟩,⟨Z1505,Z5749,Z1505,Z1505⟩,⟨(R u48 Z2351 48),(R Z6728 u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3436,(R (R Z7271 u74 74) u101 101),Z3436,Z3436⟩⟩,⟨⟨Z741,Z4986,Z741,Z741⟩,⟨(R u96 Z1658 96),(R (R Z6053 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6859 u101 101),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3663,(R Z7392 u122 122),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3886,(R Z7538 u82 82),(R u1 Z195 1)⟩,⟨Z1192,Z5229,Z1192,Z1192⟩,⟨(R Z2029 u101 101),(R Z6366 u82 82),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z3067,(R Z7077 u118 118),Z3067,Z3067⟩⟩,⟨⟨Z392,Z4353,(R (R (R Z7654 u21 21) u85 85) u116 116),Z392⟩,⟨Z1382,Z5477,Z1382,Z1382⟩,⟨Z2235,(R Z6572 u101 101),Z2235,Z2235⟩,⟨Z3317,(R Z7186 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z620,Z4757,(R Z7785 u116 116),Z620⟩,⟨(R u32 Z1535 32),Z5816,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2399,(R (R Z6756 u74 74) u101 101),Z2399,Z2399⟩,⟨Z3489,Z7300,Z3489,Z3489⟩⟩,⟨⟨Z777,Z5056,Z777,Z777⟩,⟨(R Z1787 u3 3),Z6120,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z2756 u50 50),(R Z6915 u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3710,(R Z7410 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4077,(R (R (R Z7558 u82 82) u118 118) u122 122),(R Z269 u2 2)⟩,⟨(R u96 Z1229 96),Z5264,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2073 112),Z6434,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3131 u57 57),Z7106,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z478,Z4455,(R (R (R Z7670 u21 21) u85 85) u122 122),Z478⟩,⟨Z1411,Z5526,Z1411,Z1411⟩,⟨(R u112 Z2269 112),(R (R Z6618 u101 101) u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3351,(R (R (R Z7210 u74 74) u82 82) u118 118),Z3351,Z3351⟩⟩,⟨⟨Z654,Z4875,(R (R Z7807 u101 101) u116 116),Z654⟩,⟨(R u32 Z1579 32),Z5870,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2434 112),(R Z6788 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3542,(R (R Z7332 u21 21) u85 85),Z3542,Z3542⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5075,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u98 Z1845 98),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2822,(R Z6963 u101 101),Z2822,Z2822⟩,⟨Z3773,Z7437,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3849,(R (R Z7493 u82 82) u101 101),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1010,Z5138,Z1010,Z1010⟩,⟨Z1927,(R Z6282 u122 122),Z1927,Z1927⟩,⟨Z2958,(R Z7025 u116 116),Z2958,Z2958⟩⟩,⟨⟨Z320,Z4167,Z7598,Z320⟩,⟨(R (R Z1305 u81 81) u121 121),Z5337,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2159,(R (R (R Z6472 u21 21) u85 85) u116 116),Z2159,Z2159⟩,⟨(R (R Z3206 u118 118) u122 122),(R Z7145 u101 101),(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩⟩,⟨⟨Z544,Z4633,(R Z7699 u116 116),Z544⟩,⟨(R u96 Z1457 96),Z5694,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2327,(R Z6682 u118 118),Z2327,Z2327⟩,⟨Z3415,(R (R Z7243 u74 74) u118 118),Z3415,Z3415⟩⟩,⟨⟨Z717,Z4939,Z717,Z717⟩,⟨(R u96 Z1646 96),(R Z6010 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2484 112),(R (R Z6827 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3620,(R Z7375 u101 101),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z181,Z3870,(R (R (R Z7511 u21 21) u82 82) u85 85),Z181⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5185,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2009,(R Z6328 u116 116),Z2009,Z2009⟩,⟨Z3032,(R Z7060 u101 101),Z3032,Z3032⟩⟩,⟨⟨Z353,Z4249,(R Z7631 u122 122),Z353⟩,⟨(R (R (R Z1358 u74 74) u82 82) u122 122),Z5414,(R (R (R Z1358 u74 74) u82 82) u122 122),(R (R (R Z1358 u74 74) u82 82) u122 122)⟩,⟨Z2219,Z6498,Z2219,Z2219⟩,⟨Z3260,(R Z7170 u122 122),Z3260,Z3260⟩⟩,⟨⟨Z573,Z4725,Z7729,Z573⟩,⟨(R Z1514 u85 85),Z5784,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2361 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3443,(R (R (R Z7278 u74 74) u116 116) u118 118),Z3443,Z3443⟩⟩,⟨⟨Z747,Z4996,Z747,Z747⟩,⟨(R u98 Z1749 98),Z6068,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2687 49),(R Z6863 u116 116),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3670,Z7397,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4011,(R (R Z7542 u82 82) u101 101),(R u1 Z207 1)⟩,⟨(R Z1196 u85 85),Z5241,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2041 48),(R (R Z6380 u82 82) u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3099 u116 116) u122 122),(R (R Z7087 u82 82) u101 101),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨Z404,Z4363,(R (R Z7658 u21 21) u85 85),Z404⟩,⟨Z1396,Z5484,Z1396,Z1396⟩,⟨Z2239,(R Z6582 u118 118),Z2239,Z2239⟩,⟨Z3322,(R (R Z7194 u74 74) u101 101),Z3322,Z3322⟩⟩,⟨⟨Z628,Z4769,(R Z7794 u122 122),Z628⟩,⟨(R u96 Z1549 96),Z5834,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2405 48),Z6764,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3496,(R (R (R Z7308 u21 21) u82 82) u85 85),Z3496,Z3496⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5061,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,Z6127,Z1796,Z1796⟩,⟨Z2789,(R Z6924 u101 101),Z2789,Z2789⟩,⟨Z3756,(R (R Z7423 u21 21) u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z277,Z4095,(R Z7563 u82 82),Z277⟩,⟨(R u96 Z1238 96),Z5280,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2105 u9 9),Z6448,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7111 u21 21) u85 85),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4493,(R (R (R Z7674 u21 21) u85 85) u116 116),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z5564,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2279 112),(R Z6628 u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3357,(R (R Z7221 u74 74) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z664,Z4906,(R (R Z7811 u101 101) u118 118),Z664⟩,⟨(R u96 Z1600 96),(R (R Z5907 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2457 48),(R Z6799 u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3560,(R (R (R Z7337 u21 21) u85 85) u116 116),Z3560,Z3560⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5089,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u98 Z1857 98),(R Z6192 u74 74),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z6975 u21 21) u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3797,(R Z7455 u116 116),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3855,(R Z7497 u82 82),Z141⟩,⟨(R Z1036 u82 82),Z5144,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u98 Z1963 98),(R Z6293 u82 82),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z7041 u21 21) u74 74) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z329,Z4179,(R (R Z7606 u101 101) u116 116),Z329⟩,⟨Z1312,Z5348,Z1312,Z1312⟩,⟨Z2189,(R (R Z6477 u21 21) u85 85),Z2189,Z2189⟩,⟨Z3211,(R Z7151 u101 101),Z3211,Z3211⟩⟩,⟨⟨Z551,Z4663,(R (R Z7707 u101 101) u118 118),Z551⟩,⟨Z1476,Z5707,Z1476,Z1476⟩,⟨Z2334,Z6694,Z2334,Z2334⟩,⟨Z3422,(R (R Z7260 u74 74) u118 118),Z3422,Z3422⟩⟩,⟨⟨(R Z723 u74 74),Z4948,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1650 96),Z6024,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u49 Z2501 49),(R Z6848 u101 101),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3647,(R Z7380 u122 122),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z186,Z3875,(R (R Z7517 u82 82) u118 118),Z186⟩,⟨Z1167,Z5195,Z1167,Z1167⟩,⟨Z2021,Z6344,Z2021,Z2021⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7065 u122 122),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z359,Z4263,(R (R (R Z7637 u21 21) u85 85) u116 116),Z359⟩,⟨Z1363,Z5427,Z1363,Z1363⟩,⟨Z2226,Z6518,Z2226,Z2226⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7174 u74 74) u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z590,Z4734,(R (R Z7773 u101 101) u122 122),Z590⟩,⟨(R Z1518 u85 85),Z5794,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2376 112),(R Z6742 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3451,(R (R Z7282 u74 74) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z764,Z5007,Z764,Z764⟩,⟨(R u98 Z1753 98),(R Z6092 u122 122),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2736,(R Z6873 u116 116),Z2736,Z2736⟩,⟨Z3684,(R Z7402 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4039,(R (R Z7546 u82 82) u116 116),(R u65 Z231 65)⟩,⟨(R u32 Z1203 32),Z5253,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2050 48),(R Z6396 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3105,(R Z7094 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z447 65),Z4405,(R (R (R (R Z7662 u21 21) u85 85) u101 101) u118 118),(R u65 Z447 65)⟩,⟨Z1402,Z5499,Z1402,Z1402⟩,⟨(R u48 Z2248 48),Z6598,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3327,(R (R Z7199 u74 74) u122 122),Z3327,Z3327⟩⟩,⟨⟨(R Z639 u9 9),Z4784,(R Z7799 u101 101),(R Z639 u9 9)⟩,⟨(R u96 Z1559 96),Z5852,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2409 48),Z6772,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3503,(R Z7313 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5065,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6150 u118 118),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2797,Z6935,Z2797,Z2797⟩,⟨Z3761,(R (R (R Z7428 u21 21) u85 85) u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z296,Z4109,(R (R (R Z7570 u21 21) u85 85) u101 101),Z296⟩,⟨(R u96 Z1245 96),Z5298,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2110,(R (R Z6457 u21 21) u85 85),Z2110,Z2110⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R Z7115 u21 21) u85 85) u122 122),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z518,Z4539,(R (R (R Z7678 u21 21) u85 85) u118 118),Z518⟩,⟨(R u32 Z1426 32),Z5603,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2286 112),(R Z6658 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3378,(R (R (R (R Z7230 u21 21) u74 74) u85 85) u101 101),Z3378,Z3378⟩⟩,⟨⟨Z668,Z4919,(R (R Z7816 u101 101) u122 122),Z668⟩,⟨(R u96 Z1605 96),Z5956,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2472 112),(R (R Z6806 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3579,(R (R Z7341 u21 21) u85 85),Z3579,Z3579⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5104,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1879,(R (R Z6216 u74 74) u118 118),Z1879,Z1879⟩,⟨Z2840,(R (R (R Z6979 u21 21) u85 85) u122 122),Z2840,Z2840⟩,⟨Z3813,(R (R Z7462 u101 101) u116 116),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3860,(R (R (R Z7503 u21 21) u82 82) u85 85),Z161⟩,⟨(R (R Z1041 u82 82) u116 116),Z5152,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1988,(R (R Z6301 u21 21) u85 85),Z1988,Z1988⟩,⟨Z3005,(R (R Z7047 u74 74) u116 116),Z3005,Z3005⟩⟩,⟨⟨Z336,Z4215,Z7614,Z336⟩,⟨Z1317,Z5374,Z1317,Z1317⟩,⟨Z2202,(R (R (R Z6482 u21 21) u85 85) u122 122),Z2202,Z2202⟩,⟨Z3232,(R (R Z7160 u116 116) u122 122),Z3232,Z3232⟩⟩,⟨⟨(R Z560 u67 67),Z4703,(R Z7711 u101 101),(R Z560 u67 67)⟩,⟨Z1498,Z5743,Z1498,Z1498⟩,⟨Z2344,Z6712,Z2344,Z2344⟩,⟨Z3428,(R (R (R Z7267 u74 74) u101 101) u118 118),Z3428,Z3428⟩⟩,⟨⟨Z737,Z4969,Z737,Z737⟩,⟨(R u96 Z1654 96),Z6040,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2647,(R Z6853 u122 122),Z2647,Z2647⟩,⟨Z3656,(R Z7386 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3880,(R (R Z7534 u82 82) u118 118),(R Z190 u67 67)⟩,⟨Z1180,Z5203,Z1180,Z1180⟩,⟨(R Z2025 u101 101),(R (R (R Z6355 u21 21) u82 82) u85 85),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z3052,(R (R Z7070 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z379,Z4299,(R (R Z7641 u21 21) u85 85),Z379⟩,⟨Z1375,Z5440,Z1375,Z1375⟩,⟨Z2230,Z6528,Z2230,Z2230⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7181 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z614 u74 74),Z4751,(R Z7779 u122 122),(R Z614 u74 74)⟩,⟨(R u32 Z1523 32),Z5811,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2386 112),(R (R Z6750 u74 74) u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3460,(R Z7293 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z772,Z5038,Z772,Z772⟩,⟨(R u114 (R u98 Z1757 98) 114),Z6110,(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨Z2748,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2748,Z2748⟩,⟨Z3703,(R (R Z7406 u82 82) u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z262,Z4061,(R (R Z7553 u82 82) u116 116),Z262⟩,⟨(R u32 Z1216 32),Z5258,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2065 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3115,(R Z7101 u116 116),Z3115,Z3115⟩⟩,⟨⟨(R Z455 u74 74),Z4435,(R (R (R Z7666 u21 21) u85 85) u101 101),(R Z455 u74 74)⟩,⟨Z1407,Z5505,Z1407,Z1407⟩,⟨(R u48 Z2255 48),(R Z6604 u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3335,(R (R Z7204 u74 74) u82 82),Z3335,Z3335⟩⟩,⟨⟨Z648,Z4805,(R (R (R Z7803 u101 101) u116 116) u118 118),Z648⟩,⟨(R u32 Z1574 32),Z5864,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2430 112),(R Z6779 u82 82),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3515,(R (R Z7320 u21 21) u85 85),Z3515,Z3515⟩⟩,⟨⟨Z894,Z5069,Z894,Z894⟩,⟨(R Z1839 u34 34),Z6168,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R Z2809 u51 51),(R (R Z6954 u82 82) u118 118),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3765,(R (R Z7432 u21 21) u85 85),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z300,Z4123,(R (R Z7574 u21 21) u85 85),Z300⟩,⟨(R (R Z1278 u9 9) u57 57),Z5304,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R (R Z6462 u21 21) u85 85) u101 101),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3167,(R Z7122 u116 116),Z3167,Z3167⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4563,(R (R (R Z7682 u21 21) u85 85) u122 122),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5634,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2305,(R Z6666 u116 116),Z2305,Z2305⟩,⟨Z3385,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z676,Z4924,(R Z7825 u118 118),Z676⟩,⟨(R u32 Z1627 32),(R Z5974 u82 82),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2476 112),(R (R Z6818 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3595,(R Z7362 u101 101),Z3595,Z3595⟩⟩,⟨⟨Z989,Z5120,Z989,Z989⟩,⟨Z1887,(R Z6228 u74 74),Z1887,Z1887⟩,⟨Z2864,(R Z7001 u101 101),Z2864,Z2864⟩,⟨Z3825,(R Z7469 u118 118),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R (R Z7480 u118 118) u122 122),(R u65 Z20 65)⟩,⟨Z995,Z5126,Z995,Z995⟩,⟨Z1896,(R Z6272 u116 116),Z1896,Z1896⟩,⟨(R (R Z2888 u116 116) u118 118),(R Z7012 u101 101),(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨Z314,Z4151,(R Z7583 u118 118),Z314⟩,⟨(R Z1301 u81 81),Z5323,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2136,(R (R Z6468 u21 21) u85 85),Z2136,Z2136⟩,⟨Z3184,Z7138,Z3184,Z3184⟩⟩,⟨⟨Z539,Z4609,(R (R Z7687 u21 21) u85 85),Z539⟩,⟨(R u96 Z1451 96),Z5649,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2313,(R Z6676 u118 118),Z2313,Z2313⟩,⟨Z3399,(R (R Z7240 u74 74) u101 101),Z3399,Z3399⟩⟩,⟨⟨Z705,Z4933,(R Z7845 u118 118),Z705⟩,⟨(R u96 Z1643 96),(R Z5998 u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z6824 u21 21) u85 85) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3617,(R (R Z7372 u101 101) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3866,(R (R (R Z7508 u21 21) u82 82) u85 85),(R Z166 u3 3)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5178,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1998,(R Z6318 u101 101),Z1998,Z1998⟩,⟨(R (R Z3023 u51 51) u57 57),Z7055,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z349 u67 67),Z4241,(R Z7626 u118 118),(R Z349 u67 67)⟩,⟨(R (R Z1355 u82 82) u122 122),Z5399,(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,⟨Z2212,(R (R Z6490 u21 21) u85 85),Z2212,Z2212⟩,⟨Z3251,(R Z7165 u118 118),Z3251,Z3251⟩⟩,⟨⟨Z567,Z4719,(R (R Z7720 u116 116) u122 122),Z567⟩,⟨Z1508,Z5760,Z1508,Z1508⟩,⟨(R u48 Z2352 48),(R Z6731 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3437,(R (R Z7272 u74 74) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z742,Z4987,Z742,Z742⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6054 u21 21) u85 85),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6860 u101 101) u122 122),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3665,Z7393,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3975,(R (R Z7539 u82 82) u101 101),(R u1 Z199 1)⟩,⟨Z1193,Z5230,Z1193,Z1193⟩,⟨Z2030,(R (R Z6370 u82 82) u101 101),Z2030,Z2030⟩,⟨Z3075,(R Z7079 u122 122),Z3075,Z3075⟩⟩,⟨⟨Z400,Z4355,(R (R (R Z7655 u21 21) u85 85) u118 118),Z400⟩,⟨Z1385,Z5478,Z1385,Z1385⟩,⟨Z2236,Z6574,Z2236,Z2236⟩,⟨Z3319,(R (R Z7188 u74 74) u82 82),Z3319,Z3319⟩⟩,⟨⟨Z621,Z4760,(R (R Z7788 u118 118) u122 122),Z621⟩,⟨(R u96 Z1546 96),Z5819,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2402 48),(R (R Z6758 u74 74) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3491,(R Z7301 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5058,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z6121 u21 21) u85 85),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R Z2757 u50 50),(R Z6918 u82 82),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3716,(R (R Z7411 u21 21) u85 85),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4083,(R (R Z7559 u82 82) u118 118),(R Z270 u2 2)⟩,⟨(R u96 Z1232 96),Z5265,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2074 112),(R Z6440 u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3134,(R (R Z7107 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4459,(R (R Z7671 u21 21) u85 85),(R (R Z480 u2 2) u9 9)⟩,⟨Z1412,Z5537,Z1412,Z1412⟩,⟨(R u112 Z2273 112),(R (R Z6620 u101 101) u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3352,(R (R Z7211 u74 74) u82 82),Z3352,Z3352⟩⟩,⟨⟨Z658,Z4900,(R (R Z7808 u101 101) u118 118),Z658⟩,⟨(R u32 Z1580 32),Z5871,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2435 112),(R Z6790 u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3553,(R (R Z7334 u21 21) u85 85),Z3553,Z3553⟩⟩,⟨⟨Z936,Z5076,Z936,Z936⟩,⟨(R u98 Z1846 98),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2823,(R (R Z6971 u21 21) u85 85),Z2823,Z2823⟩,⟨Z3774,(R Z7439 u118 118),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3850,(R Z7494 u82 82),(R u65 Z62 65)⟩,⟨Z1015,Z5140,Z1015,Z1015⟩,⟨Z1934,(R Z6284 u122 122),Z1934,Z1934⟩,⟨Z2959,(R Z7037 u74 74),Z2959,Z2959⟩⟩,⟨⟨(R Z322 u3 3),Z4171,Z7601,(R Z322 u3 3)⟩,⟨(R (R Z1306 u81 81) u121 121),Z5340,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u98 Z2164 98),(R (R (R Z6473 u21 21) u85 85) u118 118),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3207 u122 122),(R (R Z7146 u101 101) u116 116),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z545,Z4643,(R Z7702 u122 122),Z545⟩,⟨(R u96 Z1458 96),Z5695,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2328,(R Z6686 u118 118),Z2328,Z2328⟩,⟨Z3417,(R (R Z7257 u74 74) u101 101),Z3417,Z3417⟩⟩,⟨⟨(R Z719 u74 74),Z4940,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1647 96),Z6014,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2485 112),(R (R Z6828 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3642,(R Z7376 u101 101),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z182,Z3872,(R Z7513 u82 82),Z182⟩,⟨(R (R Z1147 u82 82) u118 118),Z5186,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2010,(R Z6330 u118 118),Z2010,Z2010⟩,⟨Z3035,(R Z7062 u116 116),Z3035,Z3035⟩⟩,⟨⟨Z354,Z4251,(R (R Z7634 u21 21) u85 85),Z354⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),Z5416,(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,⟨Z2223,(R Z6504 u101 101),Z2223,Z2223⟩,⟨Z3261,(R Z7171 u122 122),Z3261,Z3261⟩⟩,⟨⟨Z574,Z4727,(R Z7769 u101 101),Z574⟩,⟨Z1515,Z5785,Z1515,Z1515⟩,⟨(R u48 Z2362 48),Z6737,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3445,(R (R Z7279 u74 74) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z748,Z4998,Z748,Z748⟩,⟨(R u114 (R u98 Z1750 98) 114),(R Z6078 u116 116),(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R u49 Z2692 49),(R (R Z6869 u116 116) u118 118),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3674,(R Z7398 u82 82),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4023,(R (R (R Z7543 u82 82) u101 101) u122 122),(R u1 Z212 1)⟩,⟨(R Z1198 u85 85),Z5242,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2044 48),(R (R Z6382 u82 82) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3100 u116 116) u122 122),(R (R Z7089 u82 82) u116 116),(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨Z405,Z4371,(R (R Z7659 u21 21) u85 85),Z405⟩,⟨Z1397,Z5487,Z1397,Z1397⟩,⟨Z2240,Z6586,Z2240,Z2240⟩,⟨Z3323,(R Z7195 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z633,Z4773,(R Z7795 u122 122),Z633⟩,⟨(R u96 Z1556 96),Z5837,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2406 48),(R Z6765 u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3498,(R Z7309 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5062,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6134,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2790,Z6925,Z2790,Z2790⟩,⟨Z3758,(R (R Z7425 u21 21) u85 85),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z284,Z4101,(R Z7566 u82 82),Z284⟩,⟨(R u96 Z1241 96),Z5287,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6449 u21 21) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R (R Z7112 u21 21) u85 85) u116 116),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4503,(R (R (R (R Z7675 u21 21) u85 85) u116 116) u122 122),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z5582,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2280 112),Z6648,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3359,(R Z7226 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z665,Z4908,(R (R Z7812 u101 101) u122 122),Z665⟩,⟨(R u96 Z1601 96),(R Z5930 u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2458 48),(R (R Z6801 u82 82) u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3561,(R (R (R Z7338 u21 21) u85 85) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5091,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u98 Z1859 98),(R (R Z6202 u74 74) u101 101),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R (R Z6976 u21 21) u85 85) u116 116),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3799,(R Z7458 u122 122),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3856,(R (R Z7498 u82 82) u122 122),Z158⟩,⟨(R (R Z1037 u82 82) u116 116),Z5145,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u98 Z1968 98),(R Z6294 u82 82),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7042 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z330,Z4183,(R (R Z7607 u101 101) u118 118),Z330⟩,⟨Z1313,Z5357,Z1313,Z1313⟩,⟨Z2193,(R (R Z6478 u21 21) u85 85),Z2193,Z2193⟩,⟨Z3222,(R Z7153 u118 118),Z3222,Z3222⟩⟩,⟨⟨Z554,Z4667,(R Z7708 u101 101),Z554⟩,⟨Z1482,Z5720,Z1482,Z1482⟩,⟨Z2340,Z6698,Z2340,Z2340⟩,⟨Z3424,(R (R Z7262 u74 74) u122 122),Z3424,Z3424⟩⟩,⟨⟨Z724,Z4950,Z724,Z724⟩,⟨(R u96 Z1651 96),Z6030,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6849,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3649,(R (R Z7383 u116 116) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z187,Z3876,(R (R Z7519 u82 82) u122 122),Z187⟩,⟨(R Z1170 u21 21),Z5196,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2022,(R Z6350 u82 82),Z2022,Z2022⟩,⟨(R (R Z3049 u115 115) u121 121),Z7066,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z372,Z4275,(R (R (R Z7638 u21 21) u85 85) u118 118),Z372⟩,⟨Z1371,Z5430,Z1371,Z1371⟩,⟨Z2227,(R Z6522 u122 122),Z2227,Z2227⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z591,Z4735,(R Z7774 u101 101),Z591⟩,⟨(R u32 Z1520 32),Z5798,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2377 112),Z6746,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3452,(R (R Z7283 u74 74) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z765,Z5022,Z765,Z765⟩,⟨(R u114 (R u98 Z1754 98) 114),Z6100,(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨Z2737,(R (R Z6889 u21 21) u85 85),Z2737,Z2737⟩,⟨Z3697,(R (R Z7403 u82 82) u101 101),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4043,(R Z7548 u82 82),(R (R Z244 u85 85) u101 101)⟩,⟨(R u32 Z1206 32),Z5254,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2058 112),(R Z6398 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3107,(R (R Z7095 u21 21) u85 85),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z449 65),Z4409,(R (R (R Z7663 u21 21) u85 85) u101 101),(R u65 Z449 65)⟩,⟨Z1403,Z5501,Z1403,Z1403⟩,⟨(R u48 Z2249 48),(R Z6601 u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3328,(R Z7200 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R Z640 u9 9),Z4785,(R (R Z7800 u101 101) u122 122),(R Z640 u9 9)⟩,⟨(R u96 Z1560 96),Z5858,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2411 48),(R Z6773 u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3505,(R (R Z7315 u82 82) u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5066,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,Z6154,Z1818,Z1818⟩,⟨Z2803,Z6939,Z2803,Z2803⟩,⟨Z3762,(R (R (R Z7429 u21 21) u85 85) u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z297,Z4111,(R (R Z7571 u21 21) u85 85),Z297⟩,⟨(R u96 Z1247 96),Z5299,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2113,(R (R Z6458 u21 21) u85 85),Z2113,Z2113⟩,⟨Z3158,(R (R Z7116 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z519,Z4541,(R (R (R (R Z7679 u21 21) u85 85) u118 118) u122 122),Z519⟩,⟨(R u32 Z1430 32),Z5606,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2287 112),(R Z6660 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3380,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3380,Z3380⟩⟩,⟨⟨Z669,Z4920,(R Z7817 u101 101),Z669⟩,⟨(R u96 Z1606 96),Z5960,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2473 112),Z6814,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3589,(R (R Z7342 u21 21) u85 85),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5107,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1881,(R (R Z6222 u74 74) u122 122),Z1881,Z1881⟩,⟨Z2841,(R (R Z6980 u21 21) u85 85),Z2841,Z2841⟩,⟨Z3820,(R (R Z7465 u101 101) u122 122),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3861,(R (R (R (R Z7504 u21 21) u82 82) u85 85) u101 101),(R (R Z162 u2 2) u3 3)⟩,⟨Z1095,Z5160,Z1095,Z1095⟩,⟨Z1989,(R (R Z6302 u21 21) u85 85),Z1989,Z1989⟩,⟨Z3009,(R (R Z7050 u74 74) u122 122),Z3009,Z3009⟩⟩,⟨⟨Z342,Z4221,(R (R Z7620 u116 116) u122 122),Z342⟩,⟨Z1323,Z5386,Z1323,Z1323⟩,⟨Z2203,(R (R (R Z6484 u21 21) u85 85) u122 122),Z2203,Z2203⟩,⟨Z3234,(R Z7161 u116 116),Z3234,Z3234⟩⟩,⟨⟨(R Z562 u67 67),Z4709,(R Z7713 u118 118),(R Z562 u67 67)⟩,⟨Z1499,Z5744,Z1499,Z1499⟩,⟨(R Z2345 u101 101),(R (R Z6719 u21 21) u85 85),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3430,(R (R Z7268 u74 74) u101 101),Z3430,Z3430⟩⟩,⟨⟨Z738,Z4973,Z738,Z738⟩,⟨(R u96 Z1655 96),Z6042,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2648,(R Z6856 u101 101),Z2648,Z2648⟩,⟨Z3658,(R Z7387 u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3881,(R Z7535 u82 82),(R Z191 u67 67)⟩,⟨Z1181,Z5211,Z1181,Z1181⟩,⟨(R Z2026 u101 101),(R (R (R Z6356 u21 21) u82 82) u85 85),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z3054,Z7073,Z3054,Z3054⟩⟩,⟨⟨Z380,Z4303,(R (R Z7642 u21 21) u85 85),Z380⟩,⟨Z1376,Z5441,Z1376,Z1376⟩,⟨Z2231,(R Z6569 u101 101),Z2231,Z2231⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7183 u74 74) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z616,Z4752,Z7781,Z616⟩,⟨(R u32 Z1532 32),Z5812,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2387 112),(R Z6751 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3462,(R (R Z7295 u21 21) u85 85),Z3462,Z3462⟩⟩,⟨⟨Z773,Z5043,Z773,Z773⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6112,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2749,(R (R Z6909 u74 74) u101 101),Z2749,Z2749⟩,⟨Z3704,(R Z7407 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z263,Z4065,(R (R (R Z7554 u82 82) u116 116) u122 122),Z263⟩,⟨(R u32 Z1218 32),Z5260,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2067 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3121,(R Z7102 u118 118),Z3121,Z3121⟩⟩,⟨⟨Z471,Z4441,(R (R (R Z7667 u21 21) u85 85) u116 116),Z471⟩,⟨Z1408,Z5506,Z1408,Z1408⟩,⟨(R u48 Z2259 48),(R (R Z6608 u101 101) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3337,(R (R Z7206 u74 74) u82 82),Z3337,Z3337⟩⟩,⟨⟨Z650,Z4814,(R (R Z7804 u101 101) u116 116),Z650⟩,⟨(R u32 Z1575 32),Z5865,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2431 112),(R (R Z6781 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3531,(R Z7326 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R Z905 u50 50),Z5070,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R Z1840 u34 34),(R Z6176 u74 74),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R Z2810 u51 51),(R (R Z6956 u82 82) u122 122),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3767,(R (R Z7433 u21 21) u85 85),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z304,Z4127,(R (R (R Z7575 u21 21) u85 85) u122 122),Z304⟩,⟨(R (R Z1279 u9 9) u57 57),Z5305,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R Z2131 u97 97),(R (R (R Z6463 u21 21) u85 85) u101 101),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3175,Z7124,Z3175,Z3175⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4575,(R (R Z7683 u21 21) u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5636,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2306,(R Z6668 u116 116),Z2306,Z2306⟩,⟨Z3393,(R (R (R (R Z7235 u21 21) u74 74) u85 85) u122 122),Z3393,Z3393⟩⟩,⟨⟨Z690,Z4926,Z7829,Z690⟩,⟨(R u32 Z1628 32),Z5978,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2477 112),(R (R Z6820 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3613,(R Z7364 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z990,Z5122,Z990,Z990⟩,⟨Z1891,(R (R Z6245 u21 21) u85 85),Z1891,Z1891⟩,⟨Z2865,Z7002,Z2865,Z2865⟩,⟨Z3829,(R Z7471 u122 122),Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30757 ok30757)
