import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s24730 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1135039055815114787) (lf 286725) (lf 286725)) (node (lf 100617327796375) (lf 88519812939784) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1071964470836232204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056893) (lf 8781713137456840015942) (lf 1056893) (lf 1056893))) (node (node (lf 14228553884) (lf 7895918115857467949080) (lf 14228553884) (lf 14228553884)) (node (lf 12684992669) (lf 141300532297754) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 747687700647411738) (lf 8523604055) (lf 8523604055)) (lf 3162407)) (node (node (lf 303139) (lf 8855419025868775440412) (lf 303139) (lf 303139)) (node (lf 47834058006599) (lf 141303619682408) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104127393965) (lf 9076545771971115532324) (lf 139104127393965) (lf 139104127393965)) (lf 3424597)) (node (node (lf 1071961176731410598) (lf 9150404810258172526636) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7583965263) (lf 9002902895471056437256) (lf 7583965263) (lf 7583965263)) (node (lf 16712130775) (lf 9224443984833743274022) (lf 16712130775) (lf 16712130775)) (lf 711647908310794256))) (node (node (node (lf 40134926016521) (lf 8043483056850111528976) (lf 40134926016521) (lf 40134926016521)) (node (lf 8120639541) (lf 10804740108) (lf 8120639541) (lf 8120639541)) (node (lf 16711885001) (lf 1126015363751493644) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 1108015258624950376) (lf 3318163) (lf 3318163))) (node (node (lf 117659959230615) (lf 7379409283991684235292) (lf 117659959230615) (lf 117659959230615)) (node (lf 12819325087) (lf 801730904430362660) (lf 12819325087) (lf 12819325087)) (node (lf 761945) (lf 1062940778772611098) (lf 761945) (lf 761945)) (lf 3195187)) (node (node (lf 1324087979945549858) (lf 8043564129339985739806) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 114912455614661) (lf 945830694041518088) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175194319) (lf 891802893152731172) (lf 16175194319) (lf 16175194319)) (lf 3309923)) (node (node (lf 11879653521) (lf 7600977388355065577518) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 891795194289242124) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812229816) (lf 9224263847445717893170) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 783713199668355102))) (node (node (node (lf 24740957921293) (lf 7527055287578597376016) (lf 24740957921293) (lf 24740957921293)) (node (lf 67624059232283) (lf 141303082745868) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003676356819) (lf 6567779563046216957974) (lf 138003676356819) (lf 138003676356819)) (lf 3293455)) (node (node (lf 1270064574955225115) (lf 7600842270470639566876) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564861) (lf 1157555957258895398) (lf 1564861) (lf 1564861)) (node (lf 2105561) (lf 1071964470836232218) (lf 2105561) (lf 2105561)) (lf 3408193)) (node (node (lf 92919941079177) (lf 9150422816960100646942) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436448781) (lf 1125974681820807176) (lf 5436448781) (lf 5436448781)) (node (lf 1153054011731837104) (lf 9224471005331995918372) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3506545)) (node (node (lf 11363464596172608782372) (lf 8043708259921224646714) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 119311307530437) (lf 134148203429900) (lf 119311307530437) (lf 119311307530437)) (node (lf 2072701) (lf 8707755023276515573828) (lf 2072701) (lf 2072701)) (lf 1080958476085461027))) (node (node (node (lf 1140957193) (lf 7822347307946563190800) (lf 1140957193) (lf 1140957193)) (node (lf 4094124077) (lf 88520753217558) (lf 4094124077) (lf 4094124077)) (node (lf 8389369885) (lf 8707745990788493377558) (lf 8389369885) (lf 8389369885)) (lf 3195163)) (node (node (lf 6375596059) (lf 9297996768450533867548) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 107762944901188) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 134148204068890) (lf 66527500509225) (lf 66527500509225)) (lf 3342663)) (node (node (lf 11068532865974057410596) (lf 9150566932148176764958) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 6375989319) (lf 7231925392399170682888) (lf 6375989319) (lf 6375989319)) (node (lf 138555110105300) (lf 9224254833649393369126) (lf 138555110105300) (lf 138555110105300)) (lf 3244411)) (node (node (lf 16443154597) (lf 9372026965513663807564) (lf 16443154597) (lf 16443154597)) (node (lf 65426780905495) (lf 1062940778772611084) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243729007) (lf 9003074065242245660740) (lf 69827243729007) (lf 69827243729007)) (lf 981894675969933347)))) (node (node (node (node (lf 4630585349) (lf 5756068777307456864272) (lf 4630585349) (lf 4630585349)) (node (lf 135801968320663) (lf 747686057956655112) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 945864778902454284) (lf 5973385289) (lf 5973385289)) (node (lf 2105597) (lf 9224444002425929318470) (lf 2105597) (lf 2105597))) (node (node (lf 47830836387863) (lf 8043537104443686584344) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 129753177489434) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 945846087204503578) (lf 14967070927) (lf 14967070927)) (lf 3309863)) (node (node (lf 29139809902597) (lf 6862945487022662680606) (lf 29139809902597) (lf 29139809902597)) (node (lf 179226167328839) (lf 1157559260491448428) (lf 179226167328839) (lf 179226167328839)) (node (lf 138554371571884) (lf 7748434241857140441124) (lf 138554371571884) (lf 138554371571884)) (lf 3318163)) (node (node (lf 3288702993) (lf 7822347323339725979692) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 8781596009781667708936) (lf 7583965257) (lf 7583965257)) (node (lf 17114783927) (lf 7748515314347014651954) (lf 17114783927) (lf 17114783927)) (lf 927820693310300176))) (node (node (node (lf 9740205152083657170948) (lf 7379409277394614468624) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12416639157) (lf 91270269943820) (lf 12416639157) (lf 12416639157)) (node (lf 6241869907) (lf 1108015258624950284) (lf 6241869907) (lf 6241869907)) (node (lf 3449251) (lf 9224444023316650246252) (lf 3449251) (lf 3449251))) (node (node (lf 84628054252200188107210760) (lf 7895918118056491204636) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325175) (lf 891802896977936420) (lf 17114325175) (lf 17114325175)) (node (lf 1056857) (lf 1125991174495322138) (lf 1056857) (lf 1056857)) (lf 3391797)) (node (node (lf 12282355879) (lf 6863008537417445982238) (lf 12282355879) (lf 12282355879)) (node (lf 119310502109321) (lf 1107960283042775048) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507191861423) (lf 9076689887159191650340) (lf 132507191861423) (lf 132507191861423)) (lf 3309929)) (node (node (lf 32439284441139) (lf 9371873826633658515502) (lf 32439284441139) (lf 32439284441139)) (node (lf 185823505596499) (lf 1071939182068416524) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827377979483) (lf 9224317890641246437426) (lf 69827377979483) (lf 69827377979483)) (lf 927828389891694622))) (node (node (node (lf 42334217805837) (lf 7896026197850478526480) (lf 42334217805837) (lf 42334217805837)) (node (lf 11585104751533025091634) (lf 135250735710220) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 137453719216338) (lf 8707601875600417259542) (lf 137453719216338) (lf 137453719216338)) (lf 3522833)) (node (node (lf 33537051025421) (lf 8043591149838238384156) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105535) (lf 882803394304573490) (lf 2105535) (lf 2105535)) (node (lf 9445732885817342951584) (lf 945864778902454298) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522881)) (node (node (lf 101716168319113) (lf 7896107270340352737310) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551661581) (lf 7305649318299359805448) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 7748434242956652068902) (lf 2007157) (lf 2007157)) (lf 3277173)) (node (node (lf 101716973740197) (lf 8043744288718243676218) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916741) (lf 801730896981164044) (lf 14295916741) (lf 14295916741)) (node (lf 114852675792889672658419772) (lf 9224263857341322543172) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 963865983540641827))) (node (node (node (lf 114910844559497) (lf 9298122862643030704144) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094074909) (lf 1098966829831716886) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 9224254824853300346902) (lf 14832853149) (lf 14832853149)) (lf 3326235)) (node (node (lf 122056529404054) (lf 8043699236229295472668) (lf 122056529404054) (lf 122056529404054)) (node (lf 46734412128261) (lf 1071964474259128388) (lf 46734412128261) (lf 46734412128261)) (node (lf 1941613) (lf 1126029657402867738) (lf 1941613) (lf 1941613)) (lf 3260747)) (node (node (lf 12684992677) (lf 9372026940224896368670) (lf 12684992677) (lf 12684992677)) (node (lf 909391) (lf 9002812823478508863496) (lf 909391) (lf 909391)) (node (lf 2023543) (lf 9002902911963730853926) (lf 2023543) (lf 2023543)) (lf 3416479)) (node (node (lf 65424633258023) (lf 8855419053356566134862) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068499) (lf 1125991174495322124) (lf 135804653068499) (lf 135804653068499)) (node (lf 115457138711701987074490430) (lf 9224444001326417690692) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 1135019264605519907)))) (node (node (node (node (lf 1122313) (lf 6862873421732043227152) (lf 1122313) (lf 1122313)) (node (lf 9076626847213796245654) (lf 945844441561317384) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901657) (lf 1098987168514752524) (lf 8120901657) (lf 8120901657)) (node (lf 3187075) (lf 1071972167417921618) (lf 3187075) (lf 3187075))) (node (node (lf 1252047977422454807) (lf 9371873814539030609944) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8523341883) (lf 134151224066074) (lf 8523341883) (lf 8523341883)) (node (lf 17114587351) (lf 1098968476816801818) (lf 17114587351) (lf 17114587351)) (lf 3457321)) (node (node (lf 99517413531813) (lf 7527046288075924013086) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430101703) (lf 1157562559160598638) (lf 14430101703) (lf 14430101703)) (node (lf 69826572574767) (lf 7305793448880598712356) (lf 69826572574767) (lf 69826572574767)) (lf 3473761)) (node (node (lf 7583703057) (lf 7896161321232462676012) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 9224434961141814099976) (lf 16174948559) (lf 16174948559)) (node (lf 2039929) (lf 9002893911361545863218) (lf 2039929) (lf 2039929)) (lf 981868287690563608))) (node (node (node (lf 92369178460297) (lf 8043492064049366286352) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416622761) (lf 107762944606220) (lf 12416622761) (lf 12416622761)) (node (lf 6376087635) (lf 738672804676976662) (lf 6376087635) (lf 6376087635)) (lf 3178761)) (node (node (lf 14563877015) (lf 9297870667660967264284) (lf 14563877015) (lf 14563877015)) (node (lf 9371806279240076607646) (lf 1125990077601628196) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1827025) (lf 97863514603546) (lf 1827025) (lf 1827025)) (lf 3473719)) (node (node (lf 57727112241189) (lf 9297978755151535980574) (lf 57727112241189) (lf 57727112241189)) (node (lf 972891882211803272) (lf 7231799291609604079624) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1144046262788145326) (lf 9076743930354720194596) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3162479)) (node (node (lf 1378133375436873762) (lf 9371864822732938641460) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14631469267) (lf 91262015455244) (lf 14631469267) (lf 14631469267)) (node (lf 1702429936633724986) (lf 1125997771565629490) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 1116979577059827742))) (node (node (node (lf 5301854225) (lf 7600896307069098344464) (lf 5301854225) (lf 5301854225)) (node (lf 16845873339) (lf 88520752578582) (lf 16845873339) (lf 16845873339)) (node (lf 6241869901) (lf 9224110709665224228886) (lf 6241869901) (lf 6241869901)) (lf 3293463)) (node (node (lf 10478164998020239958028) (lf 9150404801462079504412) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105533) (lf 141299190399026) (lf 2105533) (lf 2105533)) (node (lf 1958055) (lf 1098987168514752538) (lf 1958055) (lf 1958055)) (lf 3227973)) (node (node (lf 828759099802157192) (lf 8043708244528061857822) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1062970472298815684) (lf 9224110701968642834440) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1675407239156768852) (lf 9002812839971183280166) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3277175)) (node (node (lf 12685058227) (lf 9371927876426256826426) (lf 12685058227) (lf 12685058227)) (node (lf 9003002018649834406084) (lf 1071946878649925644) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139105067245805) (lf 9002956971651933814852) (lf 139105067245805) (lf 139105067245805)) (lf 981883680853491747))) (node (node (node (lf 936845490254913672) (lf 6198808653873847435288) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8389107741) (lf 90168610816026) (lf 8389107741) (lf 8389107741)) (node (lf 16980353229) (lf 9002902903167637831702) (lf 16980353229) (lf 16980353229)) (lf 3490077)) (node (node (lf 270367) (lf 8043708243428550230044) (lf 270367) (lf 270367)) (node (lf 1459212463857246212) (lf 945864784204152902) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 68726792233005) (lf 1126034055449444378) (lf 68726792233005) (lf 68726792233005)) (lf 3162451)) (node (node (lf 1433647) (lf 8043618178033072422952) (lf 1433647) (lf 1433647)) (node (lf 122059751022790) (lf 7748515291257270468616) (lf 122059751022790) (lf 122059751022790)) (node (lf 69826975031351) (lf 8781596026274342125606) (lf 69826975031351) (lf 69826975031351)) (lf 3359103)) (node (node (lf 93696104730989123407855654) (lf 9372062995410194464846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164759) (lf 97863514603532) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204578824415) (lf 945864780378947654) (lf 140204578824415) (lf 140204578824415)) (lf 1080977167783411747)))) (node (node (node (node (lf 40133852209157) (lf 6198808649475800924176) (lf 40133852209157) (lf 40133852209157)) (node (lf 3825655849) (lf 1107974028146950152) (lf 3825655849) (lf 3825655849)) (node (lf 16711885015) (lf 1062964968028782604) (lf 16711885015) (lf 16711885015)) (node (lf 3252619) (lf 9003083080138081812562) (lf 3252619) (lf 3252619))) (node (node (lf 118209782210711) (lf 6420178592157042720796) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341871) (lf 747687700647411745) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 882796790993436698) (lf 17114587295) (lf 17114587295)) (lf 3359023)) (node (node (lf 12080971941) (lf 6862972508620426952734) (lf 12080971941) (lf 12080971941)) (node (lf 40136939708425) (lf 747672307484426248) (lf 40136939708425) (lf 40136939708425)) (node (lf 1648386740367253550) (lf 9002893903664964468772) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3162467)) (node (node (lf 16174686383) (lf 7600869301964008489006) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 738672804676943884) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955258445950812216) (lf 891810589734125618) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 918820090991108124))) (node (node (node (lf 900812294652559497) (lf 7600815242275805528080) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16711622825) (lf 115459526115340) (lf 16711622825) (lf 16711622825)) (node (lf 6107586587) (lf 82470351618070) (lf 6107586587) (lf 6107586587)) (lf 3178765)) (node (node (lf 50029859676187) (lf 6862963500321660567580) (lf 50029859676187) (lf 50029859676187)) (node (lf 499761) (lf 945847192018108454) (lf 499761) (lf 499761)) (node (lf 1810641) (lf 891820483057057818) (lf 1810641) (lf 1810641)) (lf 3473723)) (node (node (lf 89464347826477860678582308) (lf 7822257243650597011486) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 22146564172) (lf 801715503818293256) (lf 22146564172) (lf 22146564172)) (node (lf 111225898279995991998988336) (lf 9076861023945032040484) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3309935)) (node (node (lf 12483723443) (lf 8043681238323460374586) (lf 12483723443) (lf 12483723443)) (node (lf 64327403610181) (lf 115454224056332) (lf 64327403610181) (lf 64327403610181)) (node (lf 139654890217658) (lf 9076870038840868192306) (lf 139654890217658) (lf 139654890217658)) (lf 981877083783626787))) (node (node (node (lf 148439304486928) (lf 7600977371862391160848) (lf 148439304486928) (lf 148439304486928)) (node (lf 16845856947) (lf 801729254424723478) (lf 16845856947) (lf 16845856947)) (node (lf 8389369941) (lf 7305712376390724501526) (lf 8389369941) (lf 8389369941)) (lf 3424537)) (node (node (lf 2080595991) (lf 7822257242551085383708) (lf 2080595991) (lf 2080595991)) (node (lf 1450145) (lf 1071954578654478386) (lf 1450145) (lf 1450145)) (node (lf 135255903748262) (lf 1071972167417741338) (lf 135255903748262) (lf 135255903748262)) (lf 3211591)) (node (node (lf 1532079) (lf 8043735266125826129950) (lf 1532079) (lf 1532079)) (node (lf 129757137707204) (lf 7748380183268449107976) (lf 129757137707204) (lf 129757137707204)) (node (lf 139104933028053) (lf 882796793409601574) (lf 139104933028053) (lf 139104933028053)) (lf 3449251)) (node (node (lf 16443154611) (lf 8855365009061525962828) (lf 16443154611) (lf 16443154611)) (node (lf 65426781003847) (lf 882796790993436684) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445872513900345000124) (lf 1071964470836527172) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 918836583665713187))) (node (node (node (lf 14295670941) (lf 8043483061248158040088) (lf 14295670941) (lf 14295670941)) (node (lf 16980091067) (lf 141300398063642) (lf 16980091067) (lf 16980091067)) (node (lf 6376087639) (lf 1098960780235964438) (lf 6376087639) (lf 6376087639)) (lf 3195173)) (node (node (lf 1319071) (lf 8043735265026314502172) (lf 1319071) (lf 1319071)) (node (lf 13691846853) (lf 1157555959406379078) (lf 13691846853) (lf 13691846853)) (node (lf 1639378441399271468) (lf 7305658340891777351716) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3293523)) (node (node (lf 16040468655) (lf 7895990184446622285868) (lf 16040468655) (lf 16040468655)) (node (lf 130856783569094) (lf 9224254817156718952456) (lf 130856783569094) (lf 130856783569094)) (node (lf 1684415537855774774) (lf 1107976775717945382) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3473791)) (node (node (lf 101717107859607) (lf 9298276037806919712880) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1125997771565187084) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445881521099733975230) (lf 9076743949046417866822) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 1080983764853276707))))) (node (node (node (node (node (lf 17314365444) (lf 1144046255204073507) (lf 17314365444) (lf 17314365444)) (node (lf 135801968418983) (lf 725162012505718792) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 1098986069003108364) (lf 1777753) (lf 1777753)) (node (lf 1056889) (lf 9224434995226674561094) (lf 1056889) (lf 1056889))) (node (node (lf 116560313417880) (lf 8043492068447412797464) (lf 116560313417880) (lf 116560313417880)) (node (lf 16980091053) (lf 115459526115354) (lf 16980091053) (lf 16980091053)) (node (lf 8523604047) (lf 801730896981164058) (lf 8523604047) (lf 8523604047)) (lf 3211559)) (node (node (lf 319523) (lf 9150566931048665137180) (lf 319523) (lf 319523)) (node (lf 1468220762757857351) (lf 137449758998632) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 138554573168844) (lf 9224119724561060380708) (lf 138554573168844) (lf 138554573168844)) (lf 3490133)) (node (node (lf 1450033) (lf 8043618180232095678508) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 9076689871766028861448) (lf 5436465169) (lf 5436465169)) (node (lf 16712130743) (lf 9076897053841562697766) (lf 16712130743) (lf 16712130743)) (lf 774698303698001936))) (node (node (node (lf 40134926082057) (lf 6198817656675055681552) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825541145) (lf 17247191052) (lf 3825541145) (lf 3825541145)) (node (lf 14564270233) (lf 129749620686860) (lf 14564270233) (lf 14564270233)) (node (lf 3326211) (lf 1126029657402867816) (lf 3326211) (lf 3326211))) (node (node (lf 117659959279767) (lf 7526983236581629083676) (lf 117659959279767) (lf 117659959279767)) (node (lf 17114325179) (lf 801730902282879012) (lf 17114325179) (lf 17114325179)) (node (lf 761937) (lf 1071947978161569818) (lf 761937) (lf 761937)) (lf 3277107)) (node (node (lf 1324087980348203042) (lf 8855220868584682405918) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 110514274869385) (lf 74773770108936) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194287) (lf 8707755005684329529380) (lf 16175194287) (lf 16175194287)) (lf 3342691)) (node (node (lf 16174686377) (lf 8043708253324154880046) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 945838390622994444) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153058410315055288) (lf 945853785262669874) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 819741997224189982))) (node (node (node (lf 42333143965709) (lf 7600842263873569800208) (lf 42333143965709) (lf 42333143965709)) (node (lf 67624193450011) (lf 130852689133580) (lf 67624193450011) (lf 67624193450011)) (node (lf 122060556427474) (lf 7231862349700968775702) (lf 122060556427474) (lf 122060556427474)) (lf 3440913)) (node (node (lf 1270064576834273307) (lf 8043564128240474112028) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1564857) (lf 1098969579348983846) (lf 1564857) (lf 1564857)) (node (lf 1777825) (lf 1098986069003108378) (lf 1777825) (lf 1777825)) (lf 3440961)) (node (node (lf 97318121824393) (lf 9297996769550045495326) (lf 97318121824393) (lf 97318121824393)) (node (lf 7315497029) (lf 6125057697579801018376) (lf 7315497029) (lf 7315497029)) (node (lf 9445818464107209818288) (lf 9224480012531250675748) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3539313)) (node (node (lf 11363716799950966136882) (lf 8855364999165921312826) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14564368595) (lf 135247849275404) (lf 14564368595) (lf 14564368595)) (node (lf 68727732084845) (lf 8781541999571487998020) (lf 68727732084845) (lf 68727732084845)) (lf 1135001672419213347))) (node (node (node (lf 5435957261) (lf 8043708236831480463376) (lf 5435957261) (lf 5435957261)) (node (lf 4094124061) (lf 141297311350806) (lf 4094124061) (lf 4094124061)) (node (lf 14832853205) (lf 8781532967083465801750) (lf 14832853205) (lf 14832853205)) (lf 3244315)) (node (node (lf 52231030431771) (lf 9371783744745506291740) (lf 52231030431771) (lf 52231030431771)) (node (lf 46734412161093) (lf 107760797417540) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621361844068098088) (lf 135247849914394) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3162443)) (node (node (lf 11068532865974057410572) (lf 9298140884738121613342) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7449731143) (lf 7305712368694143107080) (lf 7449731143) (lf 7449731143)) (node (lf 138555110105268) (lf 7748524314949199642662) (lf 138555110105268) (lf 138555110105268)) (lf 3309947)) (node (node (lf 9002857885867424759972) (lf 9372062994310682837068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 1071947978161569804) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138711704186634747966) (lf 9076861041537218084932) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 927853678659469347)))) (node (node (node (node (lf 2483134469) (lf 5829855753602429288464) (lf 2483134469) (lf 2483134469)) (node (lf 7010591510958326464662) (lf 801729253485199368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901717) (lf 108858631045132) (lf 8120901717) (lf 8120901717)) (node (lf 2105593) (lf 9224471024023693590598) (lf 2105593) (lf 2105593))) (node (node (lf 47832447000599) (lf 7600896311467144855576) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 141303082745882) (lf 4228341815) (lf 4228341815)) (node (lf 17114587355) (lf 90166933094426) (lf 17114587355) (lf 17114587355)) (lf 3326247)) (node (node (lf 10773096719422698307588) (lf 8043537107742221467678) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 118211393167559) (lf 1126029660020228204) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135039063399170220) (lf 8781451909986754379812) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3375457)) (node (node (lf 7583703085) (lf 7896134299634698403884) (lf 7583703085) (lf 7583703085)) (node (lf 5436416017) (lf 9076743914961557405704) (lf 5436416017) (lf 5436416017)) (node (lf 140204310192311) (lf 882803390479368242) (lf 140204310192311) (lf 140204310192311)) (lf 963849490866135056))) (node (node (node (lf 110511187435657) (lf 7526983229984559317008) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416639145) (lf 141298384551948) (lf 12416639145) (lf 12416639145)) (node (lf 51133398278171) (lf 1126029657402867724) (lf 51133398278171) (lf 51133398278171)) (node (lf 3482023) (lf 9224480052113669275756) (lf 3482023) (lf 3482023))) (node (node (lf 10330573028833030774792) (lf 8043492070646436053020) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819226783) (lf 945846092506480676) (lf 12819226783) (lf 12819226783)) (node (lf 106390194915959185433296928) (lf 882803388063301658) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359031)) (node (node (lf 100067236446375) (lf 7600878300367170224158) (lf 100067236446375) (lf 100067236446375)) (node (lf 972891882211819716) (lf 1125974681820692488) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114718415) (lf 9224263839749136498724) (lf 17114718415) (lf 17114718415)) (lf 3342697)) (node (node (lf 11289668611578937106466) (lf 7896161322331974303790) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 120410953392339) (lf 1107967979624251404) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827377979451) (lf 1062947375842918450) (lf 69827377979451) (lf 69827377979451)) (lf 963857187447529502))) (node (node (node (lf 9887797121270329483268) (lf 9150404794865009737744) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11585104751533025091610) (lf 141303753916428) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 137453853434066) (lf 8781388851895389683734) (lf 137453853434066) (lf 137453853434066)) (lf 3211543)) (node (node (lf 51129237069837) (lf 6863008536317934354460) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548473) (lf 891810593559330866) (lf 1548473) (lf 1548473)) (node (lf 2900002) (lf 108858631045146) (lf 2900002) (lf 2900002)) (lf 3547567)) (node (node (lf 6789194545579406164104) (lf 8043681222930297585694) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100344827939109294114897932) (lf 7748371176069194350600) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727597867093) (lf 801732000116785190) (lf 68727597867093) (lf 68727597867093)) (lf 3309941)) (node (node (lf 12416622771) (lf 8855419042361449857082) (lf 12416622771) (lf 12416622771)) (node (lf 16443416787) (lf 882795691481792524) (lf 16443416787) (lf 16443416787)) (node (lf 114852675792889672658288700) (lf 945863680867319876) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 981880382318559267))) (node (node (node (lf 96767761850504) (lf 9371909838938003128336) (lf 96767761850504) (lf 96767761850504)) (node (lf 8389107765) (lf 1107974029086474262) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 7748524306153106620438) (lf 14832804045) (lf 14832804045)) (lf 3391773)) (node (node (lf 999903581619609750) (lf 9298077833243826683932) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1459212463857270853) (lf 1107993268392067105) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 68727060930637) (lf 1108016358136594458) (lf 68727060930637) (lf 68727060930637)) (lf 3293515)) (node (node (lf 15906218149) (lf 9298275992726942973982) (lf 15906218149) (lf 15906218149)) (node (lf 7449731143) (lf 9076599799773481287688) (lf 7449731143) (lf 7449731143)) (node (lf 69827109511255) (lf 9076689888258703278118) (lf 69827109511255) (lf 69827109511255)) (lf 3441021)) (node (node (lf 65424633258007) (lf 9298140911126400680014) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976631447) (lf 882803388063301644) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578889967) (lf 9076897070334237114436) (lf 140204578889967) (lf 140204578889967)) (lf 1144026463994478627)))) (node (node (node (node (lf 13745036271621) (lf 7895891089861657165840) (lf 13745036271621) (lf 13745036271621)) (node (lf 9076653869361651826838) (lf 88519813693448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103972048106303450790821912) (lf 1107994367903711244) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3195139) (lf 1108000964973756498) (lf 3195139) (lf 3195139))) (node (node (lf 1252047979033067543) (lf 9298122867041077215256) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228309023) (lf 135250735710234) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 1107975676205760538) (lf 14967038111) (lf 14967038111)) (lf 3375405)) (node (node (lf 98967590600869) (lf 8043555122140730982430) (lf 98967590600869) (lf 98967590600869)) (node (lf 117661570236615) (lf 675614712372756488) (lf 117661570236615) (lf 117661570236615)) (node (lf 62129856700463) (lf 7748515306650433257508) (lf 62129856700463) (lf 62129856700463)) (lf 3490145)) (node (node (lf 11879702701) (lf 9298122878036193493036) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 9224443968341068857352) (lf 14027448465) (lf 14027448465)) (node (lf 66528440393833) (lf 9076680887656518287410) (lf 66528440393833) (lf 66528440393833)) (lf 1134990677302861848))) (node (node (node (lf 109961364504713) (lf 8855148803294062952464) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416622745) (lf 141300398063628) (lf 12416622745) (lf 12416622745)) (node (lf 8255168603) (lf 747680004065935382) (lf 8255168603) (lf 8255168603)) (lf 3211529)) (node (node (lf 12416393353) (lf 9371657643955939688476) (lf 12416393353) (lf 12416393353)) (node (lf 516153) (lf 801732003941990438) (lf 516153) (lf 516153)) (node (lf 2105567) (lf 1071954575231434778) (lf 2105567) (lf 2105567)) (lf 3522871)) (node (node (lf 57727112241161) (lf 7379535385880762466334) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107553869) (lf 9076473698983914684424) (lf 6107553869) (lf 6107553869)) (node (lf 1974385) (lf 9224317882944665042980) (lf 1974385) (lf 1974385)) (lf 3211631)) (node (node (lf 102816619602099) (lf 8043618185729653817398) (lf 102816619602099) (lf 102816619602099)) (node (lf 14631485651) (lf 97859890528268) (lf 14631485651) (lf 14631485651)) (node (lf 140204713140411) (lf 8781713126461723738162) (lf 140204713140411) (lf 140204713140411)) (lf 1134993975837745182))) (node (node (node (lf 5301985297) (lf 8043618164838932889616) (lf 5301985297) (lf 5301985297)) (node (lf 12819325107) (lf 738678859641421846) (lf 12819325107) (lf 12819325107)) (node (lf 8389369947) (lf 7231871356900223533078) (lf 8389369947) (lf 8389369947)) (lf 3326231)) (node (node (lf 14832607389) (lf 7379535384781250838556) (lf 14832607389) (lf 14832607389)) (node (lf 1515697) (lf 1062947379399721010) (lf 1515697) (lf 1515697)) (node (lf 2023623) (lf 1107994367903711258) (lf 2023623) (lf 2023623)) (lf 3293509)) (node (node (lf 12550791341) (lf 8855364983772758523934) (lf 12550791341) (lf 12550791341)) (node (lf 120960239378628) (lf 6567788562548890320904) (lf 120960239378628) (lf 120960239378628)) (node (lf 1675407239156768820) (lf 9076599816266155704358) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3309943)) (node (node (lf 134702859460787) (lf 9371864833728054919240) (lf 134702859460787) (lf 134702859460787)) (node (lf 1761367) (lf 1107975676205760524) (lf 1761367) (lf 1761367)) (node (lf 139105067245789) (lf 9076743947946906239044) (lf 139105067245789) (lf 139105067245789)) (lf 927841584031383587))) (node (node (node (lf 936845490254913672) (lf 6715317487938654404632) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12685107381) (lf 91270269943834) (lf 12685107381) (lf 12685107381)) (node (lf 14832738461) (lf 9076689879462610255894) (lf 14832738461) (lf 14832738461)) (lf 3522845)) (node (node (lf 270365) (lf 9298086840443081441308) (lf 270365) (lf 270365)) (node (lf 117111747322053) (lf 108862456528966) (lf 117111747322053) (lf 117111747322053)) (node (lf 1639378441600868428) (lf 1126035154961088538) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3195219)) (node (node (lf 7449468967) (lf 9371864816135868874792) (lf 7449468967) (lf 7449468967)) (node (lf 130855844044998) (lf 8707745983091911983112) (lf 130855844044998) (lf 130855844044998)) (node (lf 1684415537923154006) (lf 9002956955159259398182) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3383707)) (node (node (lf 101717107957927) (lf 9298122900026426048596) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 1062947375842476044) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204578824383) (lf 8707809067571555745862) (lf 140204578824383) (lf 140204578824383)) (lf 1117005965339246627)))) (node (node (node (node (lf 40134925950981) (lf 6862891436130552741904) (lf 40134925950981) (lf 40134925950981)) (node (lf 3825655833) (lf 1125988426656464904) (lf 3825655833) (lf 3825655833)) (node (lf 14564384921) (lf 1071972167417741324) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 9076870056433054236754) (lf 3260675) (lf 3260675))) (node (node (lf 100066162573463) (lf 6641539521041959993372) (lf 100066162573463) (lf 100066162573463)) (node (lf 8523341855) (lf 747687708901818404) (lf 8523341855) (lf 8523341855)) (node (lf 9371950412022486253726) (lf 891803990382395418) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3408175)) (node (node (lf 12081004709) (lf 7379481342685233922078) (lf 12081004709) (lf 12081004709)) (node (lf 57730333745223) (lf 801715503818178568) (lf 57730333745223) (lf 57730333745223)) (node (lf 1648379043718479918) (lf 9076680879959936892964) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3195235)) (node (node (lf 11879686313) (lf 7600896323561772761134) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 747680004065902604) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955258445145505848) (lf 8707755013380910923826) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 927827290380066844))) (node (node (node (lf 15944059559941) (lf 8043537100045640073232) (lf 15944059559941) (lf 15944059559941)) (node (lf 16711622809) (lf 141301337702412) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694811) (lf 1107967979624284182) (lf 67626072694811) (lf 67626072694811)) (lf 3244301)) (node (node (lf 50031738724379) (lf 8043555121041219354652) (lf 50031738724379) (lf 50031738724379)) (node (lf 466993) (lf 91270270484518) (lf 466993) (lf 466993)) (node (lf 2105565) (lf 945863679390810138) (lf 2105565) (lf 2105565)) (lf 3506491)) (node (node (lf 89464347826477860678565896) (lf 7896044219945569435678) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 22146662476) (lf 882780298318921736) (lf 22146662476) (lf 22146662476)) (node (lf 111225898279995991730552880) (lf 9076870031144286797860) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3375473)) (node (node (lf 12483739827) (lf 7600977394952135344186) (lf 12483739827) (lf 12483739827)) (node (lf 12544308436063486623812) (lf 6979534860) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1144052860663316666) (lf 9224443991430813040690) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 918828887084204067))) (node (node (node (lf 148439304618000) (lf 8043699229632225706000) (lf 148439304618000) (lf 148439304618000)) (node (lf 1126004373065261234) (lf 882794047717539862) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241820701) (lf 7305793441184017317910) (lf 6241820701) (lf 6241820701)) (lf 3473689)) (node (node (lf 34636696870935) (lf 8043618171436002656284) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105521) (lf 1107983375673507890) (lf 2105521) (lf 2105521)) (node (lf 66528037642313) (lf 1108000964973576218) (lf 66528037642313) (lf 66528037642313)) (lf 3227975)) (node (node (lf 12483674284) (lf 8043744273325080887326) (lf 12483674284) (lf 12483674284)) (node (lf 1062970472298815684) (lf 9002758780282980319240) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104933028021) (lf 8781532975879558823974) (lf 139104933028021) (lf 139104933028021)) (lf 3539321)) (node (node (lf 12416622757) (lf 9298086866831360507980) (lf 12416622757) (lf 12416622757)) (node (lf 47834326425623) (lf 891803990382395404) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872513899808129212) (lf 1098986069003403332) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 927843783054671907))) (node (node (node (lf 12080873624) (lf 6198817661073102192664) (lf 12080873624) (lf 12080873624)) (node (lf 12685058221) (lf 108856349040666) (lf 12685058221) (lf 12685058221)) (node (lf 6376087631) (lf 1107967979624923158) (lf 6376087631) (lf 6376087631)) (lf 3260709)) (node (node (lf 1319069) (lf 8043744272225569259548) (lf 1319069) (lf 1319069)) (node (lf 14228717765) (lf 1157562556476244038) (lf 14228717765) (lf 14228717765)) (node (lf 139104396091597) (lf 7748380198661611896868) (lf 139104396091597) (lf 139104396091597)) (lf 3342675)) (node (node (lf 12819226791) (lf 8855220876281263800364) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 891787499989942280) (lf 1712209) (lf 1712209)) (node (lf 17114800375) (lf 8781713119864653971494) (lf 17114800375) (lf 17114800375)) (lf 3506559)) (node (node (lf 135802102669463) (lf 9372081028500401651824) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 891820483057057804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099197104318) (lf 9224317901636362715206) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 1117012562409111587))))) (node (node (node (node (node (lf 872488965) (lf 1135043453861691427) (lf 872488965) (lf 872488965)) (node (lf 135801968418967) (lf 88519813054472) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401685) (lf 1107993268392067084) (lf 5973401685) (lf 5973401685)) (node (lf 1056881) (lf 9003083073541012045894) (lf 1056881) (lf 1056881))) (node (node (lf 1237015) (lf 9297870665461944008728) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 141301337702426) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 882795691481792538) (lf 8523603999) (lf 8523603999)) (lf 3227943)) (node (node (lf 417827) (lf 9298140883638609985564) (lf 417827) (lf 417827)) (node (lf 179225630408775) (lf 141304022384744) (lf 179225630408775) (lf 179225630408775)) (node (lf 138554573168812) (lf 7231925407792333471780) (lf 138554573168812) (lf 138554573168812)) (lf 3539285)) (node (node (lf 3288719377) (lf 7600977387255553949740) (lf 3288719377) (lf 3288719377)) (node (lf 5436448841) (lf 9224263824355973709832) (lf 5436448841) (lf 5436448841)) (node (lf 136905775308983) (lf 9224471006431507546150) (lf 136905775308983) (lf 136905775308983)) (lf 783705503086960656))) (node (node (node (lf 9740061028098951421956) (lf 6346391609265000529936) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 8120639529) (lf 90170758299660) (lf 8120639529) (lf 8120639529)) (node (lf 16711884953) (lf 130849266532364) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 1126035154961088616) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 7600770212876601507868) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 1157522971775352868) (lf 12819292335) (lf 12819292335)) (node (lf 1056861) (lf 1098969576328445978) (lf 1056861) (lf 1056861)) (lf 3309875)) (node (node (lf 100617059377319) (lf 6862999530218191224862) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614601) (lf 1062924286097981448) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203907735759) (lf 8781541981979301953572) (lf 140203907735759) (lf 140203907735759)) (lf 3178857)) (node (node (lf 16174686353) (lf 9150512897748741242926) (lf 16174686353) (lf 16174686353)) (node (lf 185823237144659) (lf 82470351585292) (lf 185823237144659) (lf 185823237144659)) (node (lf 1153058410180837560) (lf 8707809056576439468082) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 837756396002107422))) (node (node (node (lf 42334217707533) (lf 8043564121643404345360) (lf 42334217707533) (lf 42334217707533)) (node (lf 67623924949019) (lf 141303216979980) (lf 67623924949019) (lf 67623924949019)) (node (lf 1126021967399051474) (lf 7305649325995941199894) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3457297)) (node (node (lf 1270064576834289691) (lf 9297942725255005323292) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1564849) (lf 1107976778603741222) (lf 1564849) (lf 1564849)) (node (lf 2105553) (lf 1107993268392067098) (lf 2105553) (lf 2105553)) (lf 3473729)) (node (node (lf 101716168335497) (lf 9371783745845017919518) (lf 101716168335497) (lf 101716168335497)) (node (lf 5167947789) (lf 6567779555349635563528) (lf 5167947789) (lf 5167947789)) (node (lf 1153054011731607728) (lf 7231925408891845099558) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3178869)) (node (node (lf 11363716797751741530148) (lf 9150512904345811009594) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14832804051) (lf 137447140966412) (lf 14832804051) (lf 14832804051)) (node (lf 68727329366109) (lf 9002902928456405270596) (lf 68727329366109) (lf 68727329366109)) (lf 918829986595848227))) (node (node (node (lf 3288473609) (lf 8855364976076177129488) (lf 3288473609) (lf 3288473609)) (node (lf 8389107771) (lf 1062938032812687382) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 9002893895968383074326) (lf 14832853197) (lf 14832853197)) (lf 3277083)) (node (node (lf 86441664369572614550798358) (lf 8043681221830785957916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 42336097181701) (lf 1062957275004371012) (lf 42336097181701) (lf 42336097181701)) (node (lf 1621357445551554600) (lf 137447141605402) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3195211)) (node (node (lf 11879686309) (lf 9371927861033094037534) (lf 11879686309) (lf 11879686309)) (node (lf 647239) (lf 7748434226463977652232) (lf 647239) (lf 647239)) (node (lf 136355885252788) (lf 891803992664358950) (lf 136355885252788) (lf 136355885252788)) (lf 3375485)) (node (node (lf 1499191) (lf 9372081008709192351820) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 1098969576328445964) (lf 119311441748119) (lf 119311441748119)) (node (lf 115457138711704186634616894) (lf 9003083072441500418116) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 981896874993221667)))) (node (node (node (node (lf 4630618117) (lf 6198790635077291409424) (lf 4630618117) (lf 4630618117)) (node (lf 9076653869361651925158) (lf 882794046778015752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385241) (lf 1062958370958917644) (lf 5973385241) (lf 5973385241)) (node (lf 2105585) (lf 9224480031222948347974) (lf 2105585) (lf 2105585))) (node (node (lf 47832447049751) (lf 8043618169236979400728) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341807) (lf 130852689133594) (lf 4228341807) (lf 4228341807)) (node (lf 14967070879) (lf 1062939679260966938) (lf 14967070879) (lf 14967070879)) (lf 3375401)) (node (node (lf 10773132748219717271556) (lf 6715389548831227346974) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893181639) (lf 1157562559026380908) (lf 13893181639) (lf 13893181639)) (node (lf 1957999) (lf 9076599815166644076580) (lf 1957999) (lf 1957999)) (lf 3408225)) (node (node (lf 3288670225) (lf 8043708252224643252268) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 1062924286098735112) (lf 7583965201) (lf 7583965201)) (node (lf 16577650871) (lf 8707746006181656166450) (lf 16577650871) (lf 16577650871)) (lf 981863889644052496))) (node (node (node (lf 110512261177481) (lf 7600770206279531741200) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416639129) (lf 97867339808780) (lf 12416639129) (lf 12416639129)) (node (lf 8255152219) (lf 1099009158747635724) (lf 8255152219) (lf 8255152219)) (node (lf 3514795) (lf 9224480053213180903534) (lf 3514795) (lf 3514795))) (node (node (lf 10268893321) (lf 8855148809891132719132) (lf 10268893321) (lf 10268893321)) (node (lf 17114325167) (lf 90170758856740) (lf 17114325167) (lf 17114325167)) (node (lf 1827037) (lf 891810587452260378) (lf 1827037) (lf 1827037)) (lf 3408183)) (node (node (lf 1384489) (lf 7896026205547059920926) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 6124994647185017716744) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114718383) (lf 945846088681275428) (lf 17114718383) (lf 17114718383)) (lf 3178861)) (node (node (lf 1378131176279400482) (lf 9298239972726016966702) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 119861130461395) (lf 1125982378402168844) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727731871803) (lf 1071954575231877170) (lf 68727731871803) (lf 68727731871803)) (lf 981871586225446942))) (node (node (node (lf 9887797121271134789636) (lf 9297978747454954586128) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12685107379) (lf 137449758998540) (lf 12685107379) (lf 12685107379)) (node (lf 1810525) (lf 9002749780780306956310) (lf 1810525) (lf 1810525)) (lf 3227927)) (node (node (lf 10478164998020239958042) (lf 7896026204447548293148) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548465) (lf 945853789087875122) (lf 1548465) (lf 1548465)) (node (lf 2023663) (lf 1062958370958917658) (lf 2023663) (lf 2023663)) (lf 3178821)) (node (node (lf 828759099802173604) (lf 7600977379558972555294) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 130306155323589) (lf 8781388844198808289288) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727597867061) (lf 8707664934791293583398) (lf 68727597867061) (lf 68727597867061)) (lf 3211639)) (node (node (lf 134702591025331) (lf 9150566947541339553850) (lf 134702591025331) (lf 134702591025331)) (node (lf 14832804037) (lf 891802890870751244) (lf 14832804037) (lf 14832804037)) (node (lf 114852675792889672121417788) (lf 8707809066472044118084) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1080959575597105187))) (node (node (node (lf 114359947894920) (lf 9372080975723843518480) (lf 114359947894920) (lf 114359947894920)) (node (lf 4094009373) (lf 1125988427595989014) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 8707754997987748134934) (lf 16980353237) (lf 16980353237)) (lf 3440925)) (node (node (lf 122058542678175) (lf 9371864809538799108124) (lf 122058542678175) (lf 122058542678175)) (node (lf 1459208065542299652) (lf 1107993269130674244) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 68727060930605) (lf 1126030756914511898) (lf 68727060930605) (lf 68727060930605)) (lf 3342667)) (node (node (lf 130304007577765) (lf 9372080983420424912926) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 9224173752363426136072) (lf 7449862223) (lf 7449862223)) (node (lf 69827109511223) (lf 9224263840848648126502) (lf 69827109511223) (lf 69827109511223)) (lf 3506557)) (node (node (lf 65424633159703) (lf 9371927887421373104206) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 891810587452260364) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578889951) (lf 9224471022924181962820) (lf 140204578889951) (lf 140204578889951)) (lf 963883575726948387)))) (node (node (node (node (lf 22541129293829) (lf 8043465042451602014224) (lf 22541129293829) (lf 22541129293829)) (node (lf 9076653868811560468630) (lf 1157555955245629448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384981) (lf 1126008766681628684) (lf 14564384981) (lf 14564384981)) (node (lf 3219847) (lf 1126015363751673938) (lf 3219847) (lf 3219847))) (node (node (lf 1252047979033116695) (lf 6198817663272125448220) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341879) (lf 137449758998554) (lf 8523341879) (lf 8523341879)) (node (lf 17114587343) (lf 1125990074983677978) (lf 17114587343) (lf 17114587343)) (lf 3391789)) (node (node (lf 98967590600869) (lf 9297933719155262193694) (lf 98967590600869) (lf 98967590600869)) (node (lf 1646665) (lf 74768535617544) (lf 1646665) (lf 1646665)) (node (lf 69826438094895) (lf 882795693897973796) (lf 69826438094895) (lf 69826438094895)) (lf 3514795)) (node (node (lf 11879702697) (lf 9372026947921477763116) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 9224479997138087886856) (lf 14027432137) (lf 14027432137)) (node (lf 66528440393817) (lf 9224254840246463135794) (lf 66528440393817) (lf 66528440393817)) (lf 711654505380560924))) (node (node (node (lf 109962438246537) (lf 9297870661063897497616) (lf 109962438246537) (lf 109962438246537)) (node (lf 16711622837) (lf 108862456250380) (lf 16711622837) (lf 16711622837)) (node (lf 6376087579) (lf 882787994900316182) (lf 6376087579) (lf 6376087579)) (lf 3293449)) (node (node (lf 7969822190145161576584) (lf 6862945485923151052828) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516145) (lf 882796797234806822) (lf 516145) (lf 516145)) (node (lf 1826977) (lf 1107983372787269658) (lf 1826977) (lf 1826977)) (lf 3359035)) (node (node (lf 57727112224777) (lf 7527109338470707314718) (lf 57727112224777) (lf 57727112224777)) (node (lf 181425459019852) (lf 738665108095582216) (lf 181425459019852) (lf 181425459019852)) (node (lf 62129856946281) (lf 1071946878650482724) (lf 62129856946281) (lf 62129856946281)) (lf 3244399)) (node (node (lf 102266796671155) (lf 7896125297933001785398) (lf 102266796671155) (lf 102266796671155)) (node (lf 1744981) (lf 107756703137804) (lf 1744981) (lf 1744981)) (node (lf 140204578660539) (lf 9224434984231558283314) (lf 140204578660539) (lf 140204578660539)) (lf 1144001175226703902))) (node (node (node (lf 5301985311) (lf 7600959357463881646096) (lf 5301985311) (lf 5301985311)) (node (lf 138001528610995) (lf 738672810918182934) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241869853) (lf 7305658333195195957270) (lf 6241869853) (lf 6241869853)) (lf 3375385)) (node (node (lf 120958896832669) (lf 7527109337371195686940) (lf 120958896832669) (lf 120958896832669)) (node (lf 1515681) (lf 1157554858552557618) (lf 1515681) (lf 1515681)) (node (lf 2023591) (lf 1126008766681628698) (lf 2023591) (lf 2023591)) (lf 3342661)) (node (node (lf 1433773) (lf 9371873817837565493278) (lf 1433773) (lf 1433773)) (node (lf 129756332400836) (lf 7231871349203642138632) (lf 129756332400836) (lf 129756332400836)) (node (lf 1675405039931916340) (lf 7305793449980110340134) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3342711)) (node (node (lf 12148170917) (lf 9298122893429356281928) (lf 12148170917) (lf 12148170917)) (node (lf 48934106587207) (lf 1125990074983677964) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664527069) (lf 9224317900536851087428) (lf 139104664527069) (lf 139104664527069)) (lf 981884780365135907))) (node (node (node (lf 12147990681) (lf 6862891440528599253016) (lf 12147990681) (lf 12147990681)) (node (lf 12685107373) (lf 97867339808794) (lf 12685107373) (lf 12685107373)) (node (lf 16980353181) (lf 9224263832052555104278) (lf 16980353181) (lf 16980353181)) (lf 3359007)) (node (node (lf 270361) (lf 9371873816738053865500) (lf 270361) (lf 270361)) (node (lf 116561924391109) (lf 1157554859894734918) (lf 116561924391109) (lf 116561924391109)) (node (lf 1639378441600868396) (lf 6567788577942053109796) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3227987)) (node (node (lf 11142328850567662002214) (lf 9150512894450206359592) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 130856783577295) (lf 8781532959386884407304) (lf 130856783577295) (lf 130856783577295)) (node (lf 1684415537923153974) (lf 9224317884044176670758) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3408255)) (node (node (lf 101717107957911) (lf 9371909876321398472788) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 1071954575231434764) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099734106334) (lf 8781596043866528170054) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 1144027563506122787)))) (node (node (node (node (lf 22541666230281) (lf 7526974222785304559632) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825639465) (lf 88520752545804) (lf 3825639465) (lf 3825639465)) (node (lf 16711885013) (lf 1098993765584617484) (lf 16711885013) (lf 16711885013)) (node (lf 3285391) (lf 9224444009022999085138) (lf 3285391) (lf 3285391))) (node (node (lf 117658348617879) (lf 6715326497336932417564) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819325111) (lf 747687706754334756) (lf 12819325111) (lf 12819325111)) (node (lf 778333) (lf 945847186716147738) (lf 778333) (lf 778333)) (lf 3440943)) (node (node (lf 1368103) (lf 7527055295275178770462) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 882780298318807048) (lf 57729259986953) (lf 57729259986953)) (node (lf 1648386740299874350) (lf 9224254832549881741348) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3228003)) (node (node (lf 11879686289) (lf 8043618181331607306286) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 801723200399654924) (lf 14027399313) (lf 14027399313)) (node (lf 113643749955257345633878072) (lf 8781541989675883348018) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 981870486713819164))) (node (node (node (lf 24740152582149) (lf 8043555114444149587984) (lf 24740152582149) (lf 24740152582149)) (node (lf 1531963) (lf 10805379084) (lf 1531963) (lf 1531963)) (node (lf 8255135771) (lf 1125982378402201622) (lf 8255135771) (lf 8255135771)) (lf 3211535)) (node (node (lf 50031738740763) (lf 9297933718055750565916) (lf 50031738740763) (lf 50031738740763)) (node (lf 1056825) (lf 1157554857747251238) (lf 1056825) (lf 1056825)) (node (lf 1810593) (lf 107759119400986) (lf 1810593) (lf 1810593)) (lf 3350935)) (node (node (lf 97318121824421) (lf 8043618172535514284062) (lf 97318121824421) (lf 97318121824421)) (node (lf 22146662478) (lf 74773770223624) (lf 22146662478) (lf 22146662478)) (node (lf 111225898279994892218925104) (lf 9224443983734231646244) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3457393)) (node (node (lf 1482805) (lf 8043699252721969889338) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 129749620047884) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 138555311210682) (lf 7748524331441874059332) (lf 138555311210682) (lf 138555311210682)) (lf 927836086473162787))) (node (node (node (lf 148439304618014) (lf 9298077826646756917264) (lf 148439304618014) (lf 148439304618014)) (node (lf 1548349) (lf 891801246972297238) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 7748515298953851863062) (lf 8389369933) (lf 8389369933)) (lf 3490073)) (node (node (lf 52228882915351) (lf 8855274910680699322396) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105505) (lf 891820489163980868) (lf 2105505) (lf 2105505)) (node (lf 66528037642281) (lf 1126015363751493658) (lf 66528037642281) (lf 66528037642281)) (lf 3260743)) (node (node (lf 1417261) (lf 9298122870339612098590) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 9076545756577952743432) (lf 1695823) (lf 1695823)) (node (lf 136905641074869) (lf 9002893904764476096550) (lf 136905641074869) (lf 136905641074869)) (lf 3187075)) (node (node (lf 12685058213) (lf 9371900864724097204300) (lf 12685058213) (lf 12685058213)) (node (lf 65426781003799) (lf 945847186716147724) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445872510601273245884) (lf 1107993268392362052) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 981886979388424227))) (node (node (node (lf 14228357272) (lf 6862900447727854010392) (lf 14228357272) (lf 14228357272)) (node (lf 12685058205) (lf 108862456250394) (lf 12685058205) (lf 12685058205)) (node (lf 8523604059) (lf 9076861016248450646038) (lf 8523604059) (lf 8523604059)) (lf 3309861)) (node (node (lf 1319065) (lf 9298122869240100470812) (lf 1319065) (lf 1319065)) (node (lf 14228750533) (lf 1126015366369067090) (lf 14228750533) (lf 14228750533)) (node (lf 139104396091565) (lf 8781397866791225835556) (lf 139104396091565) (lf 139104396091565)) (lf 3375445)) (node (node (lf 16040452263) (lf 9297942734051098345516) (lf 16040452263) (lf 16040452263)) (node (lf 5436465229) (lf 8707754990291166740488) (lf 5436465229) (lf 5436465229)) (node (lf 140204444672215) (lf 9224434977634488516646) (lf 140204444672215) (lf 140204444672215)) (lf 3539327)) (node (node (lf 105015642841255) (lf 10805583884) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076770979996205891734) (lf 945863679390810124) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881518900173848766) (lf 1107994367903989830) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 1135026961187029027))))) (node (node (node (node (node (lf 2483101701) (lf 1144052852273938467) (lf 2483101701) (lf 2483101701)) (node (lf 105015642742935) (lf 738678858701897736) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401625) (lf 1126007667169984524) (lf 5973401625) (lf 5973401625)) (node (lf 2105599) (lf 9076870049835984470086) (lf 2105599) (lf 2105599))) (node (node (lf 30238650343447) (lf 6862945483724127797272) (lf 30238650343447) (lf 30238650343447)) (node (lf 9298010295745849426076) (lf 10805379098) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14967070935) (lf 891802890870751258) (lf 14967070935) (lf 14967070935)) (lf 3260711)) (node (node (lf 1351717) (lf 9371927859933582409756) (lf 1351717) (lf 1351717)) (node (lf 179226167279687) (lf 1157555961956515948) (lf 179226167279687) (lf 179226167279687)) (node (lf 131957301805228) (lf 7305712384087305895972) (lf 131957301805228) (lf 131957301805228)) (lf 3342681)) (node (node (lf 7583703087) (lf 9371864818334892130348) (lf 7583703087) (lf 7583703087)) (node (lf 5436448785) (lf 8707809033486695284744) (lf 5436448785) (lf 5436448785)) (node (lf 17114783959) (lf 7305793456577180106802) (lf 17114783959) (lf 17114783959)) (lf 918813493921341456))) (node (node (node (lf 9740205152083120300036) (lf 6862900443329807499280) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8120639513) (lf 141298250317836) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 1099008059235991564) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 9076870070726705397868) (lf 3416479) (lf 3416479))) (node (node (lf 10330573028833030774806) (lf 7822131141761518780444) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819292319) (lf 882795697723179044) (lf 12819292319) (lf 12819292319)) (node (lf 729169) (lf 1107976775717404698) (lf 729169) (lf 729169)) (lf 3326259)) (node (node (lf 12282306727) (lf 8043591150937750011934) (lf 12282306727) (lf 12282306727)) (node (lf 114912455598217) (lf 1071931485486940168) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735727) (lf 9002902910864219226148) (lf 140203907735727) (lf 140203907735727)) (lf 3211625)) (node (node (lf 1466419) (lf 9298086850338686091310) (lf 1466419) (lf 1466419)) (node (lf 185823505580115) (lf 1062931982679457804) (lf 185823505580115) (lf 185823505580115)) (node (lf 2056315) (lf 8781596032871411892274) (lf 2056315) (lf 2056315)) (lf 918821190502735902))) (node (node (node (lf 42333143932933) (lf 7600869285471334072336) (lf 42333143932933) (lf 42333143932933)) (node (lf 11584834534455804051482) (lf 134151224066060) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 137453853442267) (lf 7748371183765775745046) (lf 137453853442267) (lf 137453853442267)) (lf 3490065)) (node (node (lf 1286173) (lf 6862999529118679597084) (lf 1286173) (lf 1286173)) (node (lf 1564833) (lf 1125991177113255974) (lf 1564833) (lf 1564833)) (node (lf 1712289) (lf 1126007667169984538) (lf 1712289) (lf 1712289)) (lf 3506497)) (node (node (lf 97318121808009) (lf 7600959365160463040542) (lf 97318121808009) (lf 97318121808009)) (node (lf 7315496973) (lf 7231862342004387381256) (lf 7315496973) (lf 7315496973)) (node (lf 1153054011597390000) (lf 7305712385186817523750) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3195253)) (node (node (lf 11363716799950966136868) (lf 8043735281518988918842) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134704470319301) (lf 747687700647411724) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672658419804) (lf 9076689904751377694788) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 927837185984806947))) (node (node (node (lf 82209907429036952849055752) (lf 9371873810140984098832) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094074925) (lf 1071945232067444758) (lf 4094074925) (lf 4094074925)) (node (lf 16980353243) (lf 9076680872263355498518) (lf 16980353243) (lf 16980353243)) (lf 3293467)) (node (node (lf 104464343359638) (lf 7600977378459460927516) (lf 104464343359638) (lf 104464343359638)) (node (lf 46734143692805) (lf 1157554859760517188) (lf 46734143692805) (lf 46734143692805)) (node (lf 1621361843598065704) (lf 1108015258624950298) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3244363)) (node (node (lf 15906250925) (lf 9298239963929923944478) (lf 15906250925) (lf 15906250925)) (node (lf 778319) (lf 801715507442368520) (lf 778319) (lf 778319)) (node (lf 138554908508340) (lf 8707755006783841157158) (lf 138554908508340) (lf 138554908508340)) (lf 3391869)) (node (node (lf 30239992635415) (lf 7896161339924160348238) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631495) (lf 1107976775717404684) (lf 122609976631495) (lf 122609976631495)) (node (lf 115457138711704186097745982) (lf 9076870048736472842308) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 1080976068271767587)))) (node (node (node (node (lf 4630814725) (lf 6715299469142098378768) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651925142) (lf 891801246032773128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973286937) (lf 1071965570347876364) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 1062964968028962898) (lf 3162371) (lf 3162371))) (node (node (lf 1252030385236410391) (lf 9371864807339775852568) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228341791) (lf 141303216979994) (lf 4228341791) (lf 4228341791)) (node (lf 14967038159) (lf 1071946878649925658) (lf 14967038159) (lf 14967038159)) (lf 3424553)) (node (node (lf 10773132750418740527108) (lf 6862963501421172195358) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14430052551) (lf 1126030759531855982) (lf 14430052551) (lf 14430052551)) (node (lf 69826572574799) (lf 9224173767756588924964) (lf 69826572574799) (lf 69826572574799)) (lf 3440993)) (node (node (lf 7583703081) (lf 9298086849239174463532) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 1098953083654569992) (lf 14027448525) (lf 14027448525)) (node (lf 1144050661371592886) (lf 8781532982476628590642) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 1143993478645309456))) (node (node (node (lf 110512261243017) (lf 7895918111459421437968) (lf 110512261243017) (lf 110512261243017)) (node (lf 16711622839) (lf 141299189956620) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978075) (lf 1108016358136594444) (lf 67626206978075) (lf 67626206978075)) (lf 3547567)) (node (node (lf 12416393367) (lf 9150296715071022415900) (lf 12416393367) (lf 12416393367)) (node (lf 17114325151) (lf 1157554857613033508) (lf 17114325151) (lf 17114325151)) (node (lf 1827033) (lf 945853783786012698) (lf 1827033) (lf 1827033)) (lf 3424567)) (node (node (lf 22542605918217) (lf 8043600158137004769310) (lf 22542605918217) (lf 22542605918217)) (node (lf 972891882211819656) (lf 6567716504954852261896) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140203773255855) (lf 8781596025174830497828) (lf 140203773255855) (lf 140203773255855)) (lf 3309933)) (node (node (lf 1378133375302656034) (lf 8043618184630142189620) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14363033811) (lf 90162369609740) (lf 14363033811) (lf 14363033811)) (node (lf 69827243499579) (lf 1098976173398753330) (lf 69827243499579) (lf 69827243499579)) (lf 1080950779503992862))) (node (node (node (lf 3154370577) (lf 7527109330774125920272) (lf 3154370577) (lf 3154370577)) (node (lf 138001394393267) (lf 141304022384652) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869909) (lf 9076536757075279380502) (lf 6241869909) (lf 6241869909)) (lf 3277079)) (node (node (lf 85837127663781805736280076) (lf 8043600157037493141532) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548449) (lf 97867340251186) (lf 1548449) (lf 1548449)) (node (lf 1958087) (lf 1071965570347876378) (lf 1958087) (lf 1958087)) (lf 3195205)) (node (node (lf 828759099802173576) (lf 8043699237328807100446) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 130306960629957) (lf 9076536749378697986056) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528305913909) (lf 8781451911086266007590) (lf 66528305913909) (lf 66528305913909)) (lf 3252619)) (node (node (lf 103915996995749) (lf 9298140900131284402234) (lf 103915996995749) (lf 103915996995749)) (node (lf 16443416773) (lf 945846087204503564) (lf 16443416773) (lf 16443416773)) (node (lf 114852675792886373586534460) (lf 8781596042767016542276) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1144009971319816227))) (node (node (node (lf 114361021759633) (lf 5829873772398985314328) (lf 114361021759633) (lf 114361021759633)) (node (lf 8389107757) (lf 90170758299674) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 8781541974282720559126) (lf 14832803997) (lf 14832803997)) (lf 3473693)) (node (node (lf 1318945) (lf 7822347314543632957468) (lf 1318945) (lf 1318945)) (node (lf 1459212463588810756) (lf 1126007669787672644) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 62129722466349) (lf 1108019656671526938) (lf 62129722466349) (lf 62129722466349)) (lf 3457357)) (node (node (lf 1062952877965025444) (lf 7600878305864728363048) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 131406606491847) (lf 7305793433487435923464) (lf 131406606491847) (lf 131406606491847)) (node (lf 66528440148023) (lf 945847188192903206) (lf 66528440148023) (lf 66528440148023)) (lf 3539325)) (node (node (lf 93694038668630720082395158) (lf 9372026966613175435342) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 945853783786012684) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578889919) (lf 9224480030123436720196) (lf 140204578889919) (lf 140204578889919)) (lf 981897974504865827)))) (node (node (node (node (lf 40133315338245) (lf 5829873768000938803216) (lf 40133315338245) (lf 40133315338245)) (node (lf 1515577) (lf 1098966828892192776) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 115455700910092) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 9076861049233799479378) (lf 3227907) (lf 3227907))) (node (node (lf 100615985504407) (lf 6346391615862070296604) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243487) (lf 141304022384666) (lf 4228243487) (lf 4228243487)) (node (lf 14966972575) (lf 801731996492808218) (lf 14966972575) (lf 14966972575)) (lf 3506477)) (node (node (lf 11544101029) (lf 6715398556030482104350) (lf 11544101029) (lf 11544101029)) (node (lf 57729259987013) (lf 738665108095467528) (lf 57729259987013) (lf 57729259987013)) (node (lf 1648386740367253582) (lf 8781532974780047196196) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3539297)) (node (node (lf 11879702673) (lf 9372080991117006307372) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 82465117093900) (lf 16174948557) (lf 16174948557)) (node (lf 66528440295513) (lf 7748524321546269409330) (lf 66528440295513) (lf 66528440295513)) (lf 774704900767768604))) (node (node (node (lf 109962438312073) (lf 6862945479326081286160) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416524441) (lf 141300532297740) (lf 12416524441) (lf 12416524441)) (node (lf 8255135827) (lf 891795194289274902) (lf 8255135827) (lf 8255135827)) (lf 3326217)) (node (node (lf 32437673631771) (lf 8043537106642709839900) (lf 32437673631771) (lf 32437673631771)) (node (lf 499769) (lf 891803996489564198) (lf 499769) (lf 499769)) (node (lf 1810649) (lf 1125997771565187098) (lf 1810649) (lf 1810649)) (lf 3391803)) (node (node (lf 89462576903014139050622984) (lf 7600896314765679738910) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 181425459019852) (lf 747672307484540936) (lf 181425459019852) (lf 181425459019852)) (node (lf 62129722695761) (lf 1125990074984235044) (lf 62129722695761) (lf 62129722695761)) (lf 3285391)) (node (node (lf 12215287987) (lf 7896161326730020814902) (lf 12215287987) (lf 12215287987)) (node (lf 64327135158341) (lf 108856348983308) (lf 64327135158341) (lf 64327135158341)) (node (lf 139654890217690) (lf 9003083062545895768114) (lf 139654890217690) (lf 139654890217690)) (lf 927833887449874467))) (node (node (node (lf 148437157003280) (lf 7896107262643771342864) (lf 148437157003280) (lf 148437157003280)) (node (lf 16845889723) (lf 747686058896179222) (lf 16845889723) (lf 16845889723)) (node (lf 6241820749) (lf 7231925400095752077334) (lf 6241820749) (lf 6241820749)) (lf 3408153)) (node (node (lf 1302559) (lf 7600896313666168111132) (lf 1302559) (lf 1302559)) (node (lf 2105529) (lf 1071954575231434785) (lf 2105529) (lf 2105529)) (node (lf 1630375) (lf 115455700910106) (lf 1630375) (lf 1630375)) (lf 3162439)) (node (node (lf 1532077) (lf 7896161313535881281566) (lf 1532077) (lf 1532077)) (node (lf 129757137731789) (lf 7305658325498614562824) (lf 129757137731789) (lf 129757137731789)) (node (lf 1675407238955171892) (lf 7748515307749944885286) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3424633)) (node (node (lf 134702322573477) (lf 8043708269816829296716) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254355) (lf 801731996492808204) (lf 65426915254355) (lf 65426915254355)) (node (lf 9445872513900345131196) (lf 1062957271447568452) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 1135007169977434147))) (node (node (node (lf 14295670937) (lf 7895909108658213191704) (lf 14295670937) (lf 14295670937)) (node (lf 12685107357) (lf 107762944606234) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 1062931982680129558) (lf 1826911) (lf 1826911)) (lf 3178789)) (node (node (lf 270353) (lf 7896161312436369653788) (lf 270353) (lf 270353)) (node (lf 116561924391109) (lf 1071965573770756166) (lf 116561924391109) (lf 116561924391109)) (node (lf 1639371844329504812) (lf 7231871364596804927524) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3277139)) (node (node (lf 11879702695) (lf 7896161319033439420456) (lf 11879702695) (lf 11879702695)) (node (lf 1071978771065200838) (lf 9076680864566774104072) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1684412239320891446) (lf 1098969576328986662) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3441023)) (node (node (lf 135802102669491) (lf 9372081014206750490710) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 1107983372787269644) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099734106302) (lf 9002956972751445442630) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 981902372551442467)))) (node (node (node (node (lf 40133852274697) (lf 7600761199080276983824) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825639449) (lf 141297310679052) (lf 3825639449) (lf 3825639449)) (node (lf 14564368537) (lf 1108000964973576204) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 9076897078030818508882) (lf 3293443) (lf 3293443))) (node (node (lf 963870386419859607) (lf 6862900449926877265948) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325103) (lf 801730896981164065) (lf 12819325103) (lf 12819325103)) (node (lf 778329) (lf 91266444738586) (lf 778329) (lf 778329)) (lf 3162419)) (node (node (lf 1324083581899038754) (lf 7600842271570151194654) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 57729259970569) (lf 891787497707765768) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114734831) (lf 7748524313849688014884) (lf 17114734831) (lf 17114734831)) (lf 3260771)) (node (node (lf 16174686381) (lf 7600959373956556062766) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 882787994900283404) (lf 16174948497) (lf 16174948497)) (node (lf 136905775554777) (lf 9076689894855773044786) (lf 136905775554777) (lf 136905775554777)) (lf 1134992876326117404))) (node (node (node (lf 42332338626565) (lf 7379481334988652527632) (lf 42332338626565) (lf 42332338626565)) (node (lf 33539064487963) (lf 129753177489420) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003542139091) (lf 6125057705276382412822) (lf 138003542139091) (lf 138003542139091)) (lf 3244303)) (node (node (lf 1270046982769180699) (lf 6862972507520915324956) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 96718788214909369626001440) (lf 1071947978161569825) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777873) (lf 1062957271447273498) (lf 1777873) (lf 1777873)) (lf 3375425)) (node (node (lf 101716168335525) (lf 8855274911780210950174) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 1107960283042889736) (lf 1679437) (lf 1679437)) (node (lf 132507192107185) (lf 9076897052742051069988) (lf 132507192107185) (lf 132507192107185)) (lf 3482023)) (node (node (lf 64324987412517) (lf 9371864826031473524794) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262711230532) (lf 130849265893388) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139654822838458) (lf 891820485338775620) (lf 139654822838458) (lf 139654822838458)) (lf 981879282806915107))) (node (node (node (lf 1187857) (lf 9371864802941729341456) (lf 1187857) (lf 1187857)) (node (lf 4094124085) (lf 945844442500841494) (lf 4094124085) (lf 4094124085)) (node (lf 6241755165) (lf 882787997316579350) (lf 6241755165) (lf 6241755165)) (lf 3522841)) (node (node (lf 4228112411) (lf 9150422815860589019164) (lf 4228112411) (lf 4228112411)) (node (lf 9445588753034933305504) (lf 107759119400993) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 62129453998121) (lf 130849266532378) (lf 62129453998121) (lf 62129453998121)) (lf 3293511)) (node (node (lf 11068316686594672459788) (lf 8855419026968287068190) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 663631) (lf 9224119709167897591816) (lf 663631) (lf 663631)) (node (lf 139104664330421) (lf 9076680881059448520742) (lf 139104664330421) (lf 139104664330421)) (lf 3219847)) (node (node (lf 16443220149) (lf 9371927886321861476428) (lf 16443220149) (lf 16443220149)) (node (lf 65427317907527) (lf 91266444738572) (lf 65427317907527) (lf 65427317907527)) (node (lf 2089087) (lf 1126007667170279492) (lf 2089087) (lf 2089087)) (lf 927851479636181027))) (node (node (node (lf 14228553880) (lf 7379409281792660979736) (lf 14228553880) (lf 14228553880)) (node (lf 16980091061) (lf 108860308766746) (lf 16980091061) (lf 16980091061)) (node (lf 6376087583) (lf 9224480004834669281302) (lf 6376087583) (lf 6376087583)) (lf 3326245)) (node (node (lf 1319057) (lf 9371909845535072895004) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 141303082745960) (lf 1630279) (lf 1630279)) (node (lf 132507057627309) (lf 9002758795676143108132) (lf 132507057627309) (lf 132507057627309)) (lf 3391829)) (node (node (lf 16040583343) (lf 6863008545114027376684) (lf 16040583343) (lf 16040583343)) (node (lf 5436465225) (lf 8781541966586139164680) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672183) (lf 9003083055948826001446) (lf 140204444672183) (lf 140204444672183)) (lf 702640709056036880)) (node (node (lf 105015642841239) (lf 10805583898) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061472918) (lf 107759119400972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056895) (lf 1126008766681907270) (lf 1056895) (lf 1056895)) (lf 1144034160575987747))))))
set_option maxRecDepth 524288 in
private def p24730 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ac33580d08e9b1d7c3a6488f82020414552461b8c36000a0d6c1030359217e05680a08d5304040078e408c93183430486070c921aa44fd47eb82023902354c4ef132d1926306860709d613c44ca4643879e0bf20e3c2f11dd20432039c0731db6181c30489e50c1a278425d82dd05b60b440b789871d1a071a313c62f0c91071e42f8ef301aa23b203cce39099501ce083860b0c0e278c30689e10fd6136c26e89d312e601cc42f807901ee277408889b10c16181c4f182210c122794135860d13c213744b984db13a6071c35486270cae190c008802f111e104405549dd80f2181c30689e11db618244f2898709da3a4458440798c0e182c4f1860d13c21fac26d89d309ba25cc039885f1db618244f2854d0a9626c44ee8111130e3bcc03c4073898a0b7416d802d00e51fae76d86070c12279457f87eb0c16278c4ef8b010a9a170c58286090c0e16e411e82590996397456849df8c12182c77047198e32132a38ec4cb0e3a0ce203cc07911d919ae33587690cad1cf6315873c937f26fc2d689de9de713b40208a4086a30bcc1a84643898a130416d82d7065e135c0a7462980ce190c314865901553bc6088816e9ddf390c36b4eed83220e3429e4eeb84d6173a3b3c7690ecd3ba633e86d38e121b4a773c42707a60eca772c7590ed5197e317865e9dc704440a64ee183c2158a76fc2ed0d9b132c3668edd8eba1c6237bc0030dee1cdc30d4e87804e1a04318c75d0c611a2e3458e87060d3b6e30686090a053b6623480d49daf0a8407648bd9dae099413088bc9daf22e413788e09d9b3b340684ed5859212cc0764ec989563b241df4ed3875e110a4cfc4b3096a0b7a2a3c60d0a8d1b0636082be928f14d428d491b928e014c028891a928f251c027899e9d8f3b1c15f4ed182220542767c62f0e2d1d5e31487569d9b12ac33587690e191a563b486949d9703ec23980d49d931c3437fc7690dfd1c4e316871309553b1e35f87718ee61dc2330c6610c971d7c3254ec5887234ca75fc2bf1d7e0702761c7690d513b0615f8ebf8d521da43604ebd8842168a75dc0c50dea198e3a786629d7309540fe81ba944f289c51282de9d6f044413d81e281cf03e40734eb585e60cc2759c4710bb93ac623084f89d5f076c09f81189d5b07540dc4eab883e3aa2211c1d500f502d607e842301693aa607e80b49d4f0d946de4ea581f20a84073463d8c7a1d7c3724ea38dce1bd23b1c7090ec53a8602e863f0db53a7e71886e48d6b0174342863f8e9e18fa2f4c7730d69120e2ff84830bd13a762ff85e89d37180423082bf01a21b0474cc7690cd53a5e302853b1d2b0afc39e873f0d893a4e1e483b08c3b0314332861d0dd20cf2396c75d0e593a460f0811a9d1f1a0c08f471b8e36132a327c7370c9d3a3626282dd05b601ba741ce8306091b7e38486de9caf395c19e46178c2e000a745c1e501451886001861f8c42187a312c6250d153a2634583091d0f18943704e8581b2031402e86611d031d7c31e41ab8356183430486071d0214c40ac85b88c2b0d944d64123820618540914e838dbe1c243444e81835613142598e7f899e0dc273ec3d91cf70c241d48e798db21d7c37946e78e9e1b9a0d5c6090c0e06ac2db4e7385e2184636686110c1f183c0014e71801e043a737c1031cdd19fe312867e8de3390c3784e3d800638f40874e69825a045a0d5c4bb096606ac2214e4d82063932733ce5b074d1be638486f88e3f132c1d3871f1cc71cdc37b468389961a0c3af871a9cb71be438486a49c9b05cc0914a4b82620482519c10303d2132c72d81b0945f393450fc369067906ae30486070b72096421381030c1a06ac50f8ad51cc6140a50fc427020639dc51746198a6a27620d5c6090c0e16e412c84271cce28cc0d581bd1cf1185634186150d4206c20d5c6090c0e16e412c84270c32399c5198e71075e08f408184c5096605640ab8375022e04b47398a1f07e2292c0f48e69035539ce08181e71ce5287e50f8e77868e3942738c4270c32399c51983ab1cee39c473cc157023539de0ab81169ceb38c43504e71837a08f4081860b0c0e1314259812d1ce20dd473a858f03ca39ce73981aa9ceb040c52581e9035b06b4739c6a10c2a1a0c0904a4b89d212ec262835714960da40b98347134139c611e810302e2047c34186150d4206ba519c10305ae0b4472f81e3146539be0f481b09cdb1c7c2654a3389760b4416e80d51ca20d1c1a18e6114651a7e34f8e6b8eba19da733c60d0c12399c19f850314820d1472a8ae69ccb3994734ce5b0995399e0818e509ccb06fc0d74619884e040c73186188c731d7431c4e63867e3942730c3c901011c7671986e68c33109c081860d0c12140c58384cb0e3a1864373833b068e291272fc60b0c120f2c2b04e5d835e396e38f86a38e6e1a8a72cc33b1caf000c373874f0c2d39561e482fc935b393419e497b8c1a18244d6897a9ca71c243754e519c9a0cea727c1031c9b269c3734e4b867a39261848e479c6e1b92722c6e31c871d7436649ad8c1a182427784f1135925ee4be84eb12f539060868e3f800638f633b875d0c1d38ee26583091c731c6c71bc75f0db1269e30c89a58e3a132a4ccc60b0c1226644d2854d134d38d61f783b29c671d3c38e4e318ebe1a0a717c10302450e2608281ac831f0e240c784df0a75) (q (ReplayFast.packedGroup 6 0x181429e40ab81ea02aa053c0f5014d02a607a80a88b9718042e545cf8c02173a2e3c6010b8d173630085cc8a73181429c46738d9619ca001c6bd00051a9e35e86a68cd31af433446538d7a194a31bc6bd0c6d199e38486668ca31c2432846358e1218d2377c73f0ddd1c063ac87008d5f1d6435746b78ed21ada38bc7370e91199639b86648c771d3c31d47118ebe1c9a319c75f0c651c3e3ae87448e1b1d7439244cb8e42132a255c71709551c2e38884aa8e0f1c3c25546c78e1a12aa362c70b0955104e3838412857f1b1c15f46238d8a0afa001c6230005184e309800281cb03c407241af820a06ba090c1030241047e081811e8c0f181c71c46098c1227ea305c60b1d79290607f8e8c946f03fc5684a2b8c0a3bb250ac0fb1db1276e07c8ed69377182475949a784623ada036c0ff00d901ae07f806a80df03fc03740d581f60352075c0f901d5151630685448a8718342a145418c1a15020c7c605031d177630485dc8b4b182c2d245fd8c0e17f22d1c60b0b45168630585a081d303e407440ed81f203b22fdc6070bf517e630385f88bef181c2fb45f58c0e17d22edc6090bb5176630485d88baf18242eb407181fe01c2361c2811d951a3e15f86c30eb21a3a364c2bf09563b3c36446bf8d7e0afa4d0c2bf0d961b2239ac10314951bae1ec86ea86f3132c719873486e70de425883728ee70d0c72846998ee61a624ccce370cf11a2e081868a836304140f281b0930b0d8c725476386d638ea375c4371cf516c62d887630dd513162f084c492f71ad471746418e1219024a6c3e10611247e4aa804f10cd23062c98576911f0c242bb86dd0ea31cdc3a84865820239c2423c05300aa20ba420c10503611b663af86d9060919de2658edd0ced071e08081c68a370c2428d883d8e661b6a3b0ce831c5d1cce3a787348c3f10e473e450b887a0cf2262c5b1134e1d82260c0030c3e1a2225dc5e10e9e1cd428e44b38996000c30f872085bb080405142db8612000c36c875f0c250b462f0851c85931d7c3994073898a12cc03981ab9cfe0dd2039c6070c1201cc2dc81590c1a14c40ab84c5097614141ab82dd1daa0b6c03782c905ae06ac5208a450a1625ec1b4851110c906ae16d82dd098a01bc76a86070c1201cc2dc8159097618340ab850506ae06ac16482d70a6212cc2db8443084e096426082d1022e0d1c1a28abd15ce135c0a0832f05f10b5e420885900aa20aa168c60d0c12141416b82d1111e397c0f18e77160e2abc56a8b0906d206fc42342c98c0e182403985b902b218342988157098a12ec282835705ba3b544608a41148a0b241b4883d12f52306303860900e616e40ac860d0a6206ac0ab84c5097614141ab84b30b6e110c213825905ba3b5416880d500c2253408b898506d2247c02789a1008623024c2cac1028228524a6c60d0c0e14c4304850505ae0b444478e5f03c639dc5838b0906d2266441ec04f123d0b261b4898480e70b7476a82db098a01bc30686090c0e12ec25984470592134426783710a6205540ac850506ae26ec25d82d105ba03544ed8073129a10f441e885b009220824ddc2c90c1a181c26284b3099e0dc429881550c12141425d835702b2134422382dd1daa26ea511c1031d1d26ee25d82d105ba03544dd89db9446293c5158a37087a040c30a49bb80e6253421e89db131a23c402489d6929b2bec5868365068e275c47380b9129901ce54b8a8115160d941a3807313ae16bc4dd49db86ca014457a8347129d0b2625d84b3088e0b7476a82db098a01bc16489db06d20d945478b1115f210f426b8181108b27a44188055108927a602880531241276e25984c506ea12ec22382dd1daa0b4406a82db00de182430389db151e2914588843d13d623c44f6886312a216ac020804f138226340a989a293b712ec259844705ba3b5416880d505b6131403789db152e29e40aa8157123e27a442880b7103d29e6527860d0c12131425d850506ae2c341a3898493d3247c02788c10172268a48fc60d0c0e25544a98511123d276e4f4843d086e2a14749843d1446182426284bb06a629e41a280730b52276a4f4c60d0c12181c4f489eb13da14442d589a302b227024c2c0730c1a18244ec850f130a13b44ed48559236215276dc0f3044602aa74ac01f031201043144e8d833a01ba72ec51b0672390672987389c73122c2fe4b058a8a0d342a04b0183fe06ec150809a80e30e7c0d2807095ff0e5423284c88a77181429d4ad1873a01ba552c1870a7127ee2af846d0bb1279630482350ab616824f1c2710b99278625684b106ad034607b804308be03424efc0f304da010406849d387960ec2322c227082212ac32280a68d171a2c09047238d06048238ac723099504ee112813a8c8f1c543234997879e0bea471c461132e238c2e749d187de0272285c60d0c12142c039490786460be2471c76d0ce31c5433848b393a2241c47180bd116527464e98945017227424eece950a79274e05d80b712c9192619180328a17142c3248a40936303cc06846918e7e1a42335c0f50cd51c0e15f80a90d8619663ac86588d671b0c15f462981ea18a2316c62d0e0518be31786b28d571dcc355465d8e2a19724cbc27101a126562a68eea930f18b407a865d015525ce25586458cb21d64387462b8c56191233ac7730ce923b677287008cd7) (ReplayFast.packedGroup 6 0x18f619e863d00b91f4e0828101020633d47a980ed055e3e7421384d11a160da419e84d709aa1b9468383731a1a38dc74787d30ae21fd27cecf5315a60404082810319ea134468583691f361f6c3f78f270f8e03b416082c5055e1fd42d785111a1e1fc42dd815b09fa05ba7cdc101020a040c67a84d11f33135c1b94f978b7e343a7a9c101020a040c67a84d11a16125c249849906d21fd43f687d30ae213546864ad3820204140818cf509a2342c4ed8f6b1906125c24683690fde10e41d98d0884eb066c13a82de8fb3294c501877f81fe03f43bf478381f203f47a9435b86b63e3a3bfc14100610d6e1da835b07921f64211877f020a2b3425a80ff01f203ec25e878314e91f661ad83c9076a12d416a80ff01f203ec16784bd05b20b1c0808aab144e29bc3c1c44308721e343d6879d074e014473180430dd20ce21adc2d5059e0b64163810106b6289c3bfc105084628b21adc0ff098e12f4082877f0f06108c564816b06b62b4c1a487d90f0d108e07d80fd08453e4e7c982f08fb303e43d38155009e1f123c1c77f02022a9c07c80fb0f06055c53783450f4e1e6405b87d88f2f09642224783898e12f41a9477f898e12f41a980ff01f61dfc3dd878300861e5a3bfc0ff0efe01247cac0410f0d1dfe07f80fb0f3201143bf4f938de20e9a7c8c3db1cf53e3e07d80fd00f93e3607f80fd00613e2e13f84fb0c120bf27c4c5050a0e09fc23885d89f0f0e4429481990a893e1636f87289f0714242828f81872e15127bfc3c905fa0bec1d783b10652121c57f4f7d812a0c2432986e09ef738c471b83070ade04827bcc10303ce3cca7bbc22f0b493dd620c85a29ee70fc41d74f71847216927b7c69502c50886110854d0b313db624882a90b1617e2395c13309ce1cac090406380c61c4a7b5c49313b53b66232846b076101ce0398ed895ff01cc57f44c980e6132216fc07305bd3da67aa896291c302e44704f678da61d2a7b2c6a7035d3ba600782ef1dd204327b1c12d02313d8614d85e69ebf0edc3b44f419e820bc274dc71b0e223a6a43bc8a9010e21da439c89d011221ca489c8e9129e02dc4de490f912e244c05d890e9ebb0eac22140cd8ce203327adc62b0cdd1c8e08187229eb304cc08f438983ce0e227abc31506090fd61fa820c9eab273c05b89049ea7080404d4f5188720e9a1bcc37905a13d3e7368f4d8d460e22330c0d9018a198404a4f4b82061a0c7264f498b5225127a3c3cb075d3d161b286d8951707ac5454ed79dae13e27a1c131023d3d0672181010e31399e73381ae8e5718943954f3f83ca06f40db4f0b825a3c2a3bcc7790a7115ce2c985729e7b05cc08f4f3b8ece1b1a79cc10313493cde007810a8cf319e471881209e6b1c442734f338982048236cc3390db21b923bcc73d0ef13cc632c80aa930f261c15f4eef862e0bb477783049e5f14bc2fe4f2d845e168a036c06f00da068401b4f2b81aa09f403f441b896e12bc20f841b1da509de237827701a93ca623184469e4f0aac0764f258a6a3b5c27b4f238b26138a790c5910aed298e5318a6105bd3c7e3b386c09e3b0d0c178833b1e370ed421383b09e3307a40904f1783da0482734c4e302ba39a278ac1eb10813bae2e08552947716fc2dc84671dd528e651d8a3905bd2a165428a8305bd3c4e2af85bc9e2307a41c445538b26154a787c34706862f62786c19f0a853c2e0de81189d9b07a4090812d1d993c263a886869d9b3b3408c4f07815a01fa782c53309c93c0e09681e502413c061ec83069d8f3b1c2f34eff8dce0cea77ec231029d3bee21383a69df30f4c1d24ef7876a0ec277ac34305e138fe71f810a9de716f42dc82a90c0d3bb62368eeb84fe177276dc22f0b410bde1d883af05ee110476d49fb86ca27ea10ac33f05ed084610a82c3042127ee4fd83049dcb04cc0904ee1878a0ec276ec3c705f93b6e20b83fe9db310fc22084c89daf1cb438c4ed5878e0eba767c3650dbe0c22766c1bd07113af618a82f49d6f0cf4759cea3074d3a6e29a84e4957b10e455e4e45867239141764e9586460bea747c36306110c0e1b183029d1b001c3104e7783da38ba738c7510e89292e525875280f301e41834e5f867e39261da82fc9c7b0d0c38e4e3b8d6e1b0271cc0ad006d38ce7228338962306fc1c44b0d862a0ed417d44e18aee13840904b09863a0c1a583c5930aa92c1652584ca95f70d94724833895f339e41d24af5815a00c2573c0090c412b56352838895a3077408d404b80c2012a560c74f1a0d2af619e8ea30eb12abe373833c954b0e9472d83888c77018400286170c76012a34fc1bf07121a7c0874a97840206ea547c00b02152a2e38d8a818e9a15da53cc0ad00f9293e389877a94971be41d24a459c8e0ce24fdc33913c70c544cac33f05f1238e3098e37060d1da61d286f105e11d7e1a383388ebb210435386ec8eb310e41d4474f86ca0c223a4c5390e7a1c2a3a2c5790752177c21385be8e7f040471e473781e63b321c5c38b1d29191607a86448e4f03cc471472581e63a6a390c40d1db51c263028aa48c1b183458246cb8c02278a35ec60313291676301859c8b37180c2cd40cf81e6033a066c0f3019917962ff85e48bcf17fc2f345e38bfe178a2ccc6030b31172630085c882170404085410f8202043a086c1010219019e07b80668a7b))) (q (ReplayFast.packedGroup 6 0xc6e1cd8545073e00d2016c3db074900a6016831b02ee0d6c0bd80290a6e1f0416f81550f111e162eb85dd095a119c2fe85be8a6f00b418d817b02ee00a41ad813f10010c6e016810509a2135c18d83df86d20d946ce431b805a1344014878502b605ac0b2854102ba135c1b984d5020a040c3ed87c70fe20a340c386050f6e1f7c6d68ad717ea36e46ce81750a6e0d1c34c83390fc63d1457d86e30d860c6c1ef872d0f363ac436247df8fe204143e2853515822fc40a4834700de0e643f147b78a821fc40168029020a36ac6d987c5158205240358a3702821f7c26f87b695830abc24c80ec93b7119c2ed4785805a0d6c3c2817702f6054c3c4880190020b7a3c4c029005a04fc0ed81128f0b00a40168eaf005a00a40ab8785022e04f40a0806a8f0b055c016802906b6045c08d813d04e60b7c150878189ae13441b981498f0a1ea40a487808f0b276c3c280550f11276e02781490f8d0bb618b82ec90070edc7c947cd8b5616bc3fe47c58f8a200c3e685150fe1200e288850f0f8d1fce24585b50bf11f163fa88030a261f3a3dec7f50f6a01443c74787890e2bfa306c34505d914ce0b5850889ef124c793414980a601443d0402d820a040c0a48d4f005a133c1b28d4682930da4016404b886e3ada016c149020a040c5eb8e331a8a012c0168d4d068e0ce43748e63020a040c27b83c91a9113de0828103074e10e464b436f9e76172a016c103020a05245eb8e331a8a00a40b5811702363cbc0de836f0f7a00b419c87e30dca1b8c7cd87110e1e35442ab85c10a0a00a4082810302d6045c0d18533025a352c3068f23099a354a238c437074d00b619f8ac1008a0be40d18789005a053a1b7c029020604140a48e331a8a05ac797811b022e0d6c1b7833f0a0e14240d18f8b04fe3e1c16f825702b50dbe0818105029238cc6a2804b06721ba47318c9707923d446a44149820a040c1da804b1a8a2f5c1a28e4502922d4c18f8d4a82930414081802909ee05ac1da804b1a8a2f5c1a28e45062a052408b81471a960c5c6a3836f08e20c4c26784d31f063dd427d87f309b61fc2238c103020a0ed40258d4517ae0d1472284f7005205ac08b81471a960c5c6a3836f071e0d4c2388505099e15121b7c02902d61f8c28383911f0e15143e2815b06de276c03787a7009e1e1a27bc3b50096040c0828d4517ae0d1472283390dc61cb4372871109ee351c18b8d4a89ef04140818d4d076a00a427b8e9103c2057427c85c10acd13de0148103020a352c6a88fa109ee14d42678d4e89ef39a427b4fa18a96136c2794e4580023912025c10502060bec17e8315067e0ce437286e31c6e18cc31c83051a8e040c082832316a60c540008bd71f4205740254fa1820a040c5eb8b530052000408b812d0fa538ce00083451c660bc27cdce9100513cbe08d8231022d05260a4811699eb076c0a4811895a30c7c1764ac180520414081833f068e3534557c16b0a0d200601487e782d22b423e9c061004d0e6e1cd85448f83045c13d81188c6f05a4166811b04fe3e0a1acc38f06e90d561ac84b906a913c627887e70f7613b43f444f189e213bc27587c289e31f04278880080530404082810319ea135401441f98c6e1b52014c1f90051147624a8f2e83f30414080810319ea05f4685817102b2320c1b481f900ba3d4c3208427087a1ce4687851d0bbe16fa0fcc101020a040c67a817d1a160da4641815903f21f4c06c8c4101460f4c55e8d0907de0dcc56087db0db602f455740298202041468681f90fa6040c67a84d71a0e3e6c0958c83179213445608afb06ca0dcc36b833f068a1ea43188d0501b20be4620802901353e76027878e9f3707e43e9810502020f4c1f080a318813e5e0a2812a9f0b164c7c284e6968b10dc7cb4aa38912123c1d94a9f862e0bba0fcc1050202040c67a84d103f1081e02787ac83f30404082810319ea2a7c62082091a1a081c0fc8b451a0e1f4c685836b013a0dcc3f683d91a120ecc303841b0fea15ac79687f2953f2d1454f8aa29c770ebc79483b2954704140808d0706ca040408287d3020633d455187a8953f040408280d9190507e6080810503f2320a347c10102060074111868f026d07e60828101168a341c1e98f9d06121b6c31f8a9f02e201740fc80d918812a7e0808105020633d42688101020a2d1468383d31f3a0c2436e8751153e0dcc08281010fa6040c67a87a90f8e1fd4027878909a2342c28887f1073e06942a24a9f87a6079408081050bbe162c2bc8d0c83f30f4c0808105168a07940818cf5041234340fc8a9f154713441b94a9f820a04040818cf51a0e134408281010fa6342c1b583090f8e1ea436e804f0ea21e242bc85110fe2223e1cf851b834a01ba0fcc101020a040c67a82091a1a07e410383d3168a341c0f28aa3153e0d6c0b8817702fa049416f8d0b04ba0dac184851b111e1b6c31f873300ba016c16880df0322343c12883730fb61edc12482251c752bfe20b8afe9f2f0cf4751cea307512d16082810102062b4e26b8cf4805304b418a8101020a0004052802f00522d123e9cf9b0fa502661538099092603aa3e9c7d3054e03b47ce8ad30fb63e842138105020212643fa85af1f2d3e860828101020633d42688f991f3a1f4c15387ef1f3f12340764f9d820204140818cf509a20da46854f5386d2) (q (ReplayFast.packedGroup 6 0x18141c6851d051624bc2bf896109ba18a4111818d003a03e407d82cf05b2010448780ab02de196c083869102751476111851c8b8b03fc07c8831098e0b642a185250b8a24164f489508b37220c11180ff01f202dc418826301de17fc148851c847f03e411080b701fe20c444189c901de03ec16784bd0b3608fc159821b044e087c4978961124e3ea44af838d0afe22cc47285690b0a256c24085e50ef61c4c52789038ab61772472c4c305aa168a2bfc4c305aa15fc2d1423f844202dc07c80fb047e0a341458291124224bc3bb88b28fb712d416387568eef12d4163852d0eb716242fe47578b7a17ea2e2c4c705b2149c2a1423f844202dc07f80f9106208fc2ccc1910b3108fe11080b70b3603e413189c9098603bc4d0876f047e249c2e289611ee215242ad8a4f0bd3172c4b145c5844202dc07c823f124e220c07f883101de166c13186b30cb20afc2ce8fa912be19c435f85e913421c143b7835b059e12f42e285dd0a92157c4ac845b0bc508fe0778221016e166c13186b30cb2220c11f80aa8bc702ac06883bf00263b7a2e2c22104c602dc4e480f901f6293c4b186cb0b9615342768549124e243c4d381a70491167600f80aa8b3703e430285999f52257a11fc0f9044202dc26382d9047e18142a3895e847f088407c80b7110603fc418801f129606f413180ef01f6131c25e82bf0ce20344489823f06a2256211fc0fb01fa2bfa110c0fb059e12f407e8221120a177411f854b8ab61564041451d803a06344c3423f897a0b3c07d8221120a177407c88ab051e220c26382d91206151c480854b0a3a098412f823f117623242cc88b709ba2b3c0eb816e8b330b3c16c8ef08a3b03ec07f88210322104411386030a9203e445580ef058e26843ad87db0ad2013c02888c30a3a23c22a5c0fb0442241425e82cf07a316fc2ed422181f203ec455828f110609947d789030b82089c20882210b76180407d80ff104212d407784c705b20b1c2a3890103220e344d082bf0eb619741e8859b1d2e15a428685fc87a31dbc07d82d9098e151c48089c901f212f426d88e507a217242e6854b08ba23e41a8891287a303ec16c84c70a8e240426d88e501fe20841c68411044e180407c88ab01de13ac48983d10956102e06e80a687a303ec26384bd08b20d4447c42218c0203ec07f882101f222ac4e484b501de131c16c82c7161608842fc88b3090a0f442a38901032214d476343d181f203ec45584850c0203fc41080ef07a224040c8838d13421b243ad85c50b390f4607c80fb1156121430080ff104203bc26382d90a8614342f387770ef61df43ab89a10b3a06142e288c30e2614a41c188f0844315a44e48b0b0c0203ec07f8821098603e407784c7097a0b642a38b03120214d40c884db09ba13ac27689a111ca22dc48988bb0efa1d6c2f1859908160884459854911f223244d382f307a23ece0dd858b07653ebe13286010b8203e407d88ab051e03fc41088831392130c16a80ef098e0b647d785bb11662c2c2a385a30b4a2c0c48085690a9214d40c885e30eea1df43b389a10b96087c22c88c90aba23e27d8c0ff01fa00ca7d7c5c1096a0b1c7d785bd0bf13ebe2e080f901f622ac44189c901fa15fc2be88cf013e021c2de8a6c939312d416385a713923eb62fc84cd0bf53e9e07f80f9104e064449f48df81f203ec4a080b911bd238607c80fb11c121f607f80f9104e0e341c1893f0a4a24da43ac0f901f603f443a80b910f93a7648180b712c1293e05b846112c5220e07c80fb01fa220c05b8878939312f416785a70bb603fc07c80fb098e0b644598fa31f42214c7d389c903223eaa4e4c0fb11b612f416785a70bb6273c230827101f224f4242829b0bfe03bc26382d9139226843be8e9d0ad2293c7d5c5471395293e07780fd111a03fc42984c305aa0e3436484110b4627324e4c0f9127a121414d80fd111a03fc42985ff09860b54077821b044e087c4d989cd135e3ea44e5838d0b463a3c2b48585138e3a744e48405149d3ea626382d90a8d3e9e25e82cf0b4e176c07c80fb11663e8c7d084b5098e0b6428685431396143c7d2c37513813e8e07c80fb0b5e16ac7b44fa181f203ec2d488e191c2250a7cdc4b5098e0dd27c9ca21068e2a227c5c2030375291611482128b63091421e850b0bc216c2181c36305f60bf418a833f148a0c0a7aec2ad0a5a060426a85fc9e4703646464ec1849a06e275bc0f301ee03c440b802b11413ac633180c080f30c5c03c440b8816152c2cc4e8f846a15742d24e698206000a31ec36902e618f2047c0d9011d3916409843b1d7538ce2e885bc9b7314841c885449b670da472b4dab876a02026a9c3631d1e391c2854733934a1ccc4a343f585aa03e416380fd01360fd404e4d51847a06ba4e8c0f901fa27426a6c5c31dad352e05386590d65325e13885ca95ff0ed40414ad7863e0c5c507424f849e16e229bc31f0b260bbc29b84e69483118c2438f5c902710ec1d44801806200dc1ce8a408fe320bc04388128fc70d9416d4401806e00c420b839d09910ff620084af07f91f7e1158195024a053a3edc2270b311f1e24c80ea813302640dd87c19d4a0a8407683eb0f810266153809901da1f0624683b28f6f10ec1d3479b895a12e41ba4789874a1bc637882ee8e5309fc30445378da61ca20e2cec10389) (ReplayFast.packedGroup 6 0x22c7c982cf097a28840d5804111d2235406785a70b5a176c47540cf819e088407d808b1f26057451081ab00822a542df805102b6239c125c52f1f3506ae045822101fe3e4c25a84c7109e216c16b81ab04950b5e07f82cf097a169c2d685db10b9092e07c808b1f26088407f84b505b22a542df8f5d05ad033611080fb01162a247c980cf01fe092c54a85bd0b8213e43978e5306760ce4028881d109e115414780cc8497022c7c98a8906b63b5c2d3822101163e4c25a82c71f5a092a066c2630199092e4df85a90b5626f2110c4c7097a0d5a09dcea30675033612580cd0d75018e14782630b2a018c35d824a819f0ccc0458a890442022c09d8f93019e0574296815a819f022c0678a890b820d6c76b40cf8b7a033a09dc5bf019f022c07c84b5058e2a54067813b0bf60d461a885ad0b5625921a8cf49127904ee07c808b152a033c09d8351127a24642d4852d12890d4607c85ad0b5624842968964827703e40458a95019e03fc09d85ad0b5620c44b280530a56254209dc0f901162a5406780ff127a209c2d48053128a14ac49b40cf81f2022c5448a95097a0b3c2ed8333027627fc25a82d505b20b1c4b1894308aa16bc131896d0bf20d44067828b1262162c1d984371509033e07c80ff106a06441ad80ef057e19c4067804100863b5a1a8c0fd01f2221410d8227126215fc4b5433385b2131c07c84bd059e0ccc2ed808b152a151c49f895f0b5a259a199c5bf066603e41a88fa90a56254a1a8c5bf066604ec045835115122a3407c80ff098e0b642a188330bbe145c398872d09e6010c510433381160d442df84c705b2151c07f80f910660ccc0298922866703e44af85df151205c4199852d15190cce28c87310e5a0ccc27943518b8216f209dc0f901f6131c16c813b0a8e22b209dc08b151204ec110ca8d0a6a2a1a09dc0fb01fe03e440b82cf097a04ec45885db06a216fa09dc0f901f622ac44f808b0b8216b42de8a948117130c16a80ff01f203bc07d82cf097a03f44e4813b044202f405d886f102e3ea44568605071a0f44045850d0b0e22cc2df82910bb6179c45887750ee2114c13287670d8a172c20885490b4a22ba2c3c08b0276088405e80bb0b0d167679887068b0f03ec07f80f9102e0d46296852b1132014c452408b81f203ec09d8221017a02ec7d488ad01fa21bc25a82c706a217f42c38589013e22a444e808b14ce299429a8a6086a303ec09d8221017a03e405d8fa9115a27242df85e8844303fc07c84c705b20884413859d06a1102e009835b09650d46205813b10ea0d4446f841101f203ec110889f08aa03bc1e884ab044e03fc413835b081e11e600984b2881f197c05543d1886a04ea1a8c40b01f2088409d80fb0b760d441e8847908fa24ec28e88b2881703e411084c705b21814205435181f2088407d889f027621d426182d5081a101c2078939127624cc28e88b31f523e9c1a885a30b4a3a3c2c28559124a24a4470826b043e0a54392435181f203fc41380fb113e131c25e804306a224d22ddc0f901fe209c26382d90b3b0e3420543d1827603e407d8221113e115407787130d8e12ac3b68e990dfe197c1e8440b8a8e24fa1e8c13b01f203ec110889f08aa21d44e484c305aa0f442a485a487a303e407f882701f6227c1ad82cf097a325c4a185dd0ab2156c49c8925043e09a42ce85e28443088425e82cf07a2102c07d813b01723ea446e8221139216ec2f4cb0b161e14d4581440b81fe03ec09d80b910363ea446e838d01f2088445985ff01be11fc43a89c909860b5407782cf097a14342f3877b0b7e176c47084530e26104446f85a50a921dd43b3877b01de03ec22985cb0e2609ac20688c70aba2362110c13b017203ec11088bf01fe013c40d4221896a0b647ae413b8276131c16c82211f550dbe2428f60844303f409d888d044227342088227081603ec46d80ff10a603e449e82d501de0b640c8838d06de038c134826d019226bc4c186290b33004400e8ed112e10dbe07c80df1279038e0c882bf0cba036405340dd83221044113827106de038c06e8d4a86df09c4230838d0322104411386c901b61912110c40b027603f444680fb01fe214c07c893d1392130c2f482210446086c10f8971136626bc7d4857f139622cc1c684851ee203f444680fb11b603e449e80ef0a9215742ad89c71eaa116c206836e881704ec26382d90c0a3eaa110c13b120617a411080fd111a03ec46d80ff10a603e449e89c909860b5407782bf0d8219743b3840b12e2007439089c70b321692205c13b120617a411080ff10a627247d4840b071a272a481c0f9127a03ec14d8293116615fc4d945e981f604ec46d80f9127a0b3c25e826904e226bc4818f54881703f444680fb11b603e449e84c301de0afc360865d0ece3dc42cc89c708b6103420586c88b8b1974207859c8b3315242ac8f5508c2172a110c0ff10a606447d489ca8277272407f80f901de03ec4418221016e098c418813b093e12a4250840d080e10444ac895b12c208fc28e88b30afa166c2cc89a08b37130c07c8223043e242c493855d1ee115f626182d501f21df43b785e50ad216842a485590bd1147626182d50afa168a11fc0f901f60a2c148892f0afe22ca09dc0f9044202dc07f883104c6220c07780fb047e242c00e818d0446166c45985c512be)))) (q (q (ReplayFast.packedGroup 6 0x62448784ff129e13f4527852304c613a41a886cb0eda19c406840dd81f2018c06480b704c6220c07780fb059e12f406e849f0942101c206841112b6256427c851d0b3622cc4d0857d0b4e3e8c2ac85d881bb03e403180c9016e220c04584e901f6037410d8227043e24bc27c89270afe22cc15e8523149e3e8c36587650ee20afc240895b0b0a239215fc5e50ad2239215ec2cf097a156c071c5bf0bb1037607f80f900c6032405b883104c6220c26180ef01f6131c31189a10d820afc39e876f1d3219742e2894b01ba038c364845f08b6244c05585e912b1038e03180c9016e03e407f883104c6022c27484c705b2127407185390b16151415e85230b9a0d44292852712090af607f80f900c6032405b8831011603ec27e89df121d038e07c8063019202dc25a84c70a1a0db41ba895081bb03fc07c8063019202dc4188263011613a407d8387071a244c2c584ff121e01047b740c980c6022c07f80f901de03ec16c80fd127a223442980c9057a0e2c27c86030822037471985bb11660a6c07189cb095236e44e044a981f224f407f805110a509a6293854481bb09a407f885301ba260c0208a468717130c16a85a500c6240c15e8269019203fc42980fd111a03e449e808b09d203bc07d8e330b7622cc2ff85791396064407189a1094210343b789c70b9e15644e742bd84d2032407f885301fa223407c893d00c6022c27480ef01f60af410d8227043e10b427c89af0afe22cc242838b0ab6157429189c708c210342e787270eda010402187131306244c1c684ff13950e2e07e888d044e13e410d842d09863dda134c0fd111a130c2a482690436089c2168f7709f109a607f885304d2260c0c480c901fa223403180ef071612a4250841113be13e43388903057d0e2e07f885304d2260c020818901fa223403184c301f203ec263838b13721664251845f08b618a448989c70bd3004475a459981fe214c07e888d04d2260c02081890a92032407c893d00c6130c07789df0cd619b4338801d0cb225c40538f7101b613e430182be84d3152406ec2690a4603fc42980f9127a12d426380dd1396013c028899d138214a41ba40dd8c0203fc42980fd111a03e449e806309860b5407780dd0b4a13e2134c0c901fe214c04584fd0a02272c4de804308be09a433789b084d303fc429838d0322022c27484b5098e1cf429c83690a1a3e92064c06301160adc15c826d019209a41388983135e273c27e89cb0b3203fc429838d01fa22342618629081a10444e38e8f09f116664c189af01fe214c07e888d05aa0b642cc45e38b9e0e1c79d45cb83220e344ee45c981f603fc41088db00c6022c0c48191117613f42c545bb896a0b1c7d6454b89f63e82296c0630b92022c719854909d203e407d80fd0a5a22cc2a580f901f6227c14d847f09860b544708fa108a616ec2e345c9811638cc2a4806309d2130c16a80f901f602ec05e852d116616bc23e82910b2a22c413285c90b771d943b885ad8bca15a42d1459581fa03ec2a541c381f203ec031808b1c6614b445988ab051e220c2a480ef04823e8c122855b1192087c3608ec30385162e07c80fb120202dc4af458781f203ec45b80b7121515e64728553898e0b642a1c4cd0a8914b625a82c70af617e227cc06309f22732291c06301f203ec7b445199cea048228bc16b02b513e607c80fb1d3910b603180f901f626cc49480b91195018e510842d0b7e018c25a82c709f2135403144f989a217f2219c52f0fb5018e04584c705b2018c19f843302b6141c2918544886729cc0458a8706b605740b58a6f026219dc5474063885a0d6c03185bf0bd62a341b4871c80c703e4045842d1c662a4416a82c701fa2a4c03185bd0b7e17042ef81bb03ca084c0dc81bd08661d1c3a6857909e70f4c04e44338aa62a1a031c2d50986022c2168e330b4203ec549843314e62a441638a75041a07a4279851700c613e44684063896a0b1c2fe85a701f21154031847f08f614ac495406394ea0b5426185a11526018c548451781fe212c27cc593150d13ce2df842c80c727fc020803b00c605ac34f8a6e80c7010407c80ef13022434031897e88670d6c728442d886610b4539443381f22a542798a93096a0b1c2fc80ff098e10cc2688a8d06ea17841b4891e8867134407d84b5058e13cc2fc8a9314422a5407f84c7151a17841b482d10e72394c1ba833910ce010c47a442d823a12d416384f30bf22a4c0458a21152a131c2198517085a133c53e837106ca13e2219c11d144212d416a80ff098e0b640b8817302b62a340b584cf14de05347c68a8714fa0dc40988a0506ca018441c442d885a10cc54989ff09d2130c25a82d501fe03bc26380fd0a2e143426785a314fa0dc41b285190b5e266c4e2888b10a2148c20882d71385146628680ff01de03f44d48867112227c4291841105ae27ba28bc4b5098e0b641638a8d03020dd42f08369135113ce26684f289f3022c07f80fb10c627b44e088f10b56010402189eb131a14044eb44f3858e13cc16c84d5030113ce0458a21152a0d6c16a82cf05b20b1c0ad816b14de002c2668a8d1f360da41e88437150a0ecc1e983ed05b629f21e8c0ff01f22544431804f13450cce0c8853885af06441c68748844317842bc41ab83b206e2067c1b90c120ec2066cf5b00cd022e066822101f6) (q (ReplayFast.packedGroup 6 0x180c1ad80ef08f20372055c0ff01f6019403180e30172206c23f80a710ea089c2088603011613a425a80f901de0b1c12580d1116a0324255870b0e26189c32f86ef0eda02ac45c81890386235427d80db11c222f42d385a90d9222cc14b85fb0a4e22fa055c24b01f621d4113841109d20b5416c84fd11c21af44638111015600440a841c381fe03ec40d84c3098e062402280670696004400f82e10662234a06dc24b09d203ec27f84fb117a173447040c980ca018c07180b901f603fc40d80a710ea089c301808b01f20e1c1c188d511ae13fc45c80c9031222cc14d81c302c50346045806300ca02e412580ff01f6206c0538875044e104430184b501f203bc1638241070e0e0c46a88d709f6238406d85a70b52034206dc0b901f603fc40d80ef10ea092c120838711aa13ec47084ff117a00740c684e902c6173406d876b0cb202a2125c0fb08a6114447084fb11a9090600e80dc82c703fc07d881b09d203bc251838711aa13fc27d88bd11c226843b785cc81c7029c031806510ea089c208808b01fe03e407d8827113e11540b18909003a09040718387071a24d449f824389fe243c13680410cd5090607c8163121203fc41380a700ca018c04584b5058e09041c3838d10fa24d449f85fb09f616f2120c87501f203fc413801d01f6227c22a82270822180c27480ef081e1d0c255847b126e08fc064893e847f1374515416381f203fc4138063011603ec26382d902c63e9c0c48185121e246427f8935070e09a4071416380ca03e407d889f08aa03fc41380a700c621d41138603011613a407781631166070c0718387071a0e0c49a893f126e13fc27d8f87121e238448c826d0b9a0a6478f40e380c6019407c80fb1166070c23e889f08aa029c43a84110c06022c27480ef059e12f4389876d0d96038c47041c3859e12f42d385d91f41058e03280f901f6227c22a80a700c621d411384110c06022c0b180f901fe209c26382d9038624fc2a280c90a4e24dc0298918838713a425a82d501de0b64163838d05ae12ac286840f0bfa004426a814e82c7018c21a80648193131c16c85250a89029e032806309860b5407c80a7017202ec4a085a500ca018c05380b901f202ec4a08455011613a407d84c705b2152471985bb0b2a22cc470847d1f4209c42e787650ee2032415a8fa70bce14342a240c98a92029c0318065017602e407c89410b2a23841388455011613a42e787650ee203ec71985bb11663e8423e84c305aa032415985ac81931524053806300ca02ec05c80f912821654470827108aa022c27485cf0ede03ec71985bb116617fc07789a101920a5421640c989860b542c185a2814f019403184c305aa029c29685a4814f03e407d88df017a22ba032c06309860b5407f80fb0192236c41080a70322162c03284f90aa6168a032c0c9014e03ec07f882100ca063445b818511860aec07c88ab01fa21e416a82c70822058c0548085010e022446788fb024a163410941638192029c2e4852301f603fc41081891176022c03188db0322162c27f88e908ba0ae427486570ece058c2e640dd81b203844b980a880cb03ec07f80651041029e07c80fb019222ac07e887901fe208446d8063047e03640278051118623c41258243056e097c46482bd09f21044053808b01f6032411f80f9115603fc410804f11860144478824b11b6090c12f88c9057a13e40318261117613f42c588b30386038406e828f09d2195432d87710e7a090429e84dd0b0d090e07c80fb00c6032411f88ab01fe208402788c300a223c412588b30bfe070c07080d911b60a3c07e887909860b54077835106da13e412186bf0d661dc432c85e5015215a420685a10ab223e21b6c411044e1c0a1a8c0fb019203fc41080fd081621e2120c0fb05b20b1c2f285e70ada143446781250301070e07d80ff0192208407c88ab00c6036411f88db051e03f443c835b01de0b3c25e85a7048217642dd88b30bfe070c27c8411044e1acc32c833388f202a215fc0130c420d6c265424381fa03ec06488790436087c46788c90afe0af211fc0f901f6032445580ff104212d4263805111e20dd406480fb01f222ac07f882100a223c402788c300c608fc459816301ba236c04584e90a1a14a41b787790b1508fe07d80f9019222ac07f8821047e23c40278433118508fe07d80c901f222ac07f80511041058e2d384b5058e03e407d80630a46032446d85ab1f5a22ca06ec0fb0192236c07f882100c60b641c683830b1636e447840d1916614942fd40c980c6022c27480f90192220c05b80d1057e03741598243047e13e420881630a46293c365876b0cb202ac03180c9016e03e407f88311106034415f80dd051a2484145836d125d058e03180c9110602dc06882bf01ba08fc27c841101f203ec14888b3051a2484145892f01fe20c4131808b09d212d407784c706a2162c1c68163121e14044a7845f06661d04389836712a214bc1ba433381fe03e4418838d096a0b1c199850d0eb5058e1c6804102c61a5c323806706db004400e87df12150d4626382d904d10afe07f80f900c6032405b883101161814300858b12c613ec4a7804313f9034607f80f900c6032405b8831011612d407d82c7031206140c8890f1242162c27e80d10a4e1d5a068c0ff01f2018c06480b7106206442c5808b01f6) (ReplayFast.packedGroup 6 0x482308c5670ac2182611a8f748bd3040c25945e39876079c65345df9e4215922ddc101026216ea2e7c49706e9172e0818e7280bb05cc02e45c9801a2f3a2e2c173128d16ee2608f3c8b6b0da46fa45238a462102229c45305e116be34481208b5b040c0808cf88b5310e43b9459d8cca03122cdc3dd03d6292c46045998df21d4a2cacebb074d162e1ee8b048b0f079c726458583d608822bfc3651cad15f60988e3e8af30d94725455d87a61d3a2acc5c10aad154e1ed8758880f101c75280e30b7d152e1b28abc8a7b0edc582453b876e3d4229bc24106ca1bb419c44f981b213e2297c03f00b10d261a48e728a5b114473c802c8a530f6c1db8af908a1149e0188a37006d14961db8a9e857f0afc73a84808a47031433386a48a3b1a940d744ff9d420c1227dc3e103d63df227cc3e101290bb636682ec895719e408644a99c6e3d5a240c1310901127602a8e2e8903079c090447f83d21a2a23ec33f1d7911ee18c8304851710e41454479826204d45ac445f87b60c22185c3db0615117630880c888ab1e1477944539dfe1b42228c3db060d113e16f899f09860fe2225c1e304fa01f2224c2350b4910d606380c2886704b4086442f85be10b615281ba885708a40dd440f9cb60e92132c59304c9102e09a8270880f123407443e581fa03ec03d43c3821a3d3433d438b95460dc21c4c43906750e1e10081b68707065c0c0436f82021c54007800286db0f645824351833206021a5c131066707b40908f0911810cc61f283c3075d0c2e2138e7a85df09640dc40d1862e034216bc4391cb10afe0df8388857b0d0c11f42bb849a0b7a15cc5ef04ae16e215bc4370e3d0ad609883171dd10ace18c812f1dd10a4603d8eab01010a3637d87b685171bdc1d34271801214da134c1051e9d09960828a8a815302a40ad424b82023992121c0f70d1d09060828002847f003c7a041c382023a320b1c6030c8901960c3806481eb118436540638546018a077c41d1d1d038e15787c681bb0a8c3f940db862e3dec27340d1876e3c041ec8af8819f05ac08d40c980120c7c17740bb872601ba055c44b095a1122054c0ad10be3dac04d40a7840a06da045c4670bb1019e07a821f0d810196289853a80c716d424585fa807b03e407d806300ce22cc032808b086a00f2045c5a70b7500f60318065007a02ec05e80f901f6022c03388b30516227414687771131022e07c80fb00c6019c45980a700ca00f405d80fd017a21bc113841101fe205c301808b09d2130c25a80ef098e0b1c05487430192243c13081890156128c2298451089e22c445188a709f622b42e5853909b6143445085fd05e6134c19540ab8ede13a407c80ef01f612ac2e680ab1161032607d80ff01f2205c07780c909560e1c1c688a309fe22b2064c0f901f6033a054c0a700c6019401e80bb01f203f407d80bd10de089c07f88170c06022c07780c9121e02a4067c45308a222c428088a28153018c07d80f900ca00f405e80ef014e180c05d80ff102e03f443782270192243c03388b30822022c27484b505aa0b6416380a9116202ac385873d09fa22b40c882d7047e1b24286889504be17f444d811109aa0532064c26103122682054c0a700c6019401e80bb01f203f407d80bd10de089c20880ff102e180c04584e901de09942e689a10eda06440c48713115a243c1c384ff1145019e053806300ca00f405d80f901fa03ec05e886f044e104407f88170c06022c27480ef0b5e11f414880671162114c13285cd0eda1dbc38989a1070e0e340c488a3115a13fc4874067807a0a44032847d0b5e029c03180bb01f203f407d80bd10de089c07f88170c06022c27484c301de131c0338451089e228c45384fb0a0222b4487819104c2172c4d084db0efa22842f385e505e6143c2b5832b114a0c2c45440678116018c032803d017602f4055829108fa16bc2ef80a701f203f407d886f044e104407f88170c060d6c16a80ef059e0b1c36284ab0ee2197c2f285690ada15ac44e88a9019211e4054808500cd032607c80fd01f621bc07f881706b6130c25a83fb010a0cca055c0fb01fe03e440b8387071a228c27d88ac80cf083c2df80ce807b019407c8063011600f47198067017203fc41380ab008610f452640ab80ca018c03380b901f203ec045803d1c6616ec459847d01fe209c22a80a710ea089c2088603126a02ac12180f901fe209c077893f071a1672055c0f901fe102c413406780ca018c07d835b01fe206c43a82bf01f203ec031808b007a38cc2dd88b300ca227c23f80ff103615240538875044e104430184e901de019c05588dd01920ae40c488b909fe13f446a85e311c1032607d80ef10ea03fc40d80f9113e02ac46e829b01ba0e1c0b1854b11a902ae1c680dc80cf018c045803d1c660194217842b13a62bf201ec0a700c6019443a82270822180c04580ff01de03ec07180b9103602ac46e838d007a22e403380dd08a61144470850111a9019e07d806500c6038c05c80ff1036102c43a403d81f6019403180e3017221d40648451089e2364068806300ca038c05c80fb01fe206c05588dd071a06440538875044e10441ad80d90152196c3158067007a12ca068c0fb11aa03fc07d881b0986131c008801f1d6a234a064c0ff01f6019403180e30172206c05588dd071a029c43a82270822))) (q (ReplayFast.packedGroup 6 0x34f46288f5301b23252038c02901ca05841ad80df003a07cc16f8065024a1ee4101820102fa025c3e8821d01ce00a412687dd04ba040408287ad01e20a3c03886c10d6e057c124879d0b4e0a142fb87cd0ffd01c653880d914a9007606f8161012e0194072802906b6040408287d5030e1eb41498225049a054c16f87bf042e064c35886ad0d223b0c00e87d104ce070200ec217052604040818233046a08c43c887fb0f72021c30181370272007400884dd0f1a01c43fc418782c20394014835b030e06d40c5818f83a20b7a0c5c1cb0051061e01481610faa01940be80e506b604041268ea509ee3c9c56082df0fee12c424b87ff014215143f7857104761fe42c7850f1a75037e0b0806501ca0d6c0c0850d01be1eb40c387d5030a0b7c27b8f2715821fdc24b87ff0fde0a542b88223090618bc3be4185805207440c2418782c20194072818100ca00a40738f27040a125c3bc41859d8200a206fc16101ca00a41ad810102061b2406c80df187e06140fa82df049a1f7405b81750f390616014810102062a7454c8161012e0194072835b0faa0894126825902a60b7c3df821703261aac35f826704de09b43e887fd0f3a073423a85d882c3019401482530859025e04b878d03121efc0aa8064812f01940c787f9031605543df40658f9601940c381850ff2063c3c640658f960584032878d012e081a0c9c2170052041408181ef03e2023404385690fee1e4411d87fb0ada1ffc24885f882eb09f40dc40f788ea035204bc7cb02c201943c680f701ca064c0818ac10ffe025c0ba850d0a2214543fc87ef0722173a04bcac10ffe17fc3ee802906b6041434e869b0d321abc35b8223044a0a9c07380ed05be025c10284af04ba1e4435f8249044e087c3e687fb13ca1f42112c1bb0051088e014810502060b0c10b80e7010a07d43db41938052094c0c9416185320a5c3ff8ac10f5901960b087cb020601940ba418f81ca1d9a0b0c0e502c21f2a05dc02906b609642df815b0b7a06e40dd828304520aa416f40658f96039401486990e7602ec0378a370fde0dec25f8399073e1f843f287f90a26019429c818f09b613ac27787b90ff61ff43df82390b4a156c0ab81b882c305843b387f882bf02dc131824681cb00a408182c503060b3407287cb04461e340d2819d03421ee411284730f5a039c3c28ac104c2125c3ff853105322afc0af44738f96040c078829702bf057c0ba422584461e340d287f901ca1f2c0b0c50d0a22144c3ff87ef072612541ba415f8ff218143df81010d361a6434a84730f3a09b435f815f02c20874112804909d213b43e887fb0fca1ff42ad89ba88e71efc08080d508e611d43fe84f104de0582111c0e50f96013c11187ac84c30804095422381ca1f2c162819381da125c02987ee81cb0b14014817702f206640cb819503261fe43df86050f1203b43d680e50ffe17f42fd82590fba0a3c13081bb040a088a072c2c50f12064c0cb878d032a1ee40cc87f90c0a03b43d687bf02ee00a414d81590fba0984111808501ca06e20c6cd011a06178467e40e5853606343c8818301c9088e3c687b901ee00a4080810304461f440ea86c901b230fa111c1830202041410e8ebe81cb088c242829b01ee00a4080804102be1a4c34a86750d82039410c80b70faa06cc3ee422380ea1e7200ec02902020414081801d0446063409b826704c21a343e887dd0d5606cc3dbc1ef0fa91e260cb878d032a064c0bb84ad0f7e0b340148101020603543ce8041178e075408947878202040c0bb817906d233f23c2c2c501d91dee056809c8ef31fbc25781030932134424987ff0fee1de41b284cf1ad51de62b4856b0ae21fec79687d48eef00a412c823d0202040c3b780d70132134467d86c91a06391426684cf1a020f642d6476f911e05223b3c39f00dd17e612982590bf11d5e0b281168ea70a940cc82de8843159c2b08421046a168a3a3c74705f51d261a2833a8e8f0bf43c383b089831224264438182061302121c1e1023106360c68242838f003c0e34065870201923a1c16b035b046c0d681168e8305c428b47398e161c9a398c00d17991cbe0bc82de8b6f17442db4727820a12ca325c64b0de60ea2392c4af08851c8675484b701a91c2e21c80008e0f00245a847038ba2142237fc947107a0c12322c3d90c891bde36e86e10d461bc63128ecc881f0f642074645801e1e22000c0010e3e0ba47284433837a10ca207c40f074a1bcc37d8e310d4e3c440de81a90c89103e1ec840f1cdd1bbe36f86f908a20b9c01646d1801a000a33bc4390e3e19dc72846cd86c62af2365c3630dd50cce1ee83328d93040c0808c808d8f10e419e46c5892217d235ec5d11c6616e47c18607858a181a0d6c1bd025a06b235dc22b04190abe15785fc8d6700dc01981a102991a7e0f583dd044113062608e4c8c4f17443138e328d2f17442b3468f81b205cc48b459983d23932110c437044216641d44683868a2f8233dc16b1d2119de17484b28cdf110c01e466d81b203121c4c4391d660e22335c3b70e3d14ee1db86f10a75199e1a28ba68cbf3e2408d465d83d2386a2f1c1eb0bc5167606c859d0c35196e00686208cb300341a44657887a0cea32ac0d90c8f17843da46459ec60482311c1050d06188a315c00d17b9189e2db82a30bf9188e0f382691e16) (q (ReplayFast.packedGroup 6 0x29e0d1811680cf00a41ad806505be094c0bd815a80a30074213802906b6040c033807107660ec40458415099201441c78399022e02640a48159032a10ba031cd81087a328a028c08b01aa007408180631afa2fa42788347073e0142045c01d084e040c770807080c7040c21e8ca11762170c031407180e235d421e8c9c80e310dc21c8ca880cf00740818d85087a3292031c79f0fd201243e140518f763e543cc401d8052019c126801d142a018c028825900520754794808080c70144014806704b2094c00e8101020601c436480ed014e02ac045806319fa0414078809f187e03643d481370a2a0d443d041058f6a1fd43de805507061f3a045c029003a019c02880a704a603b403886c9049a08f41ad84cd01ba04140c5817905be07d4045418b8eee14c2082c1030202340461f80d90f6a04140f28213045e065a082c029036e1e8c2b8856d0f5618243d840a78052019c028807104b208f4082801c813f3dcc1f88205014e01dc04f410586ba040408186c91e5202ac22383af09720cf41b886e907de19943368c3e80e30144014806704a603b40388067003a1344031407180ce056403840e583e6022e08281b680e3134404584d700e1022e028802900ce0964129824d003a0d6c100809b04c208dc045407181ca01c402884d507fd022e16f81a101150396028802900ce096400e84b7088d01c6028802900ce096411e810105ba1354072835d06ea0e441c984d70316063c0388c4f19263a1406c87b50a221eba0c5c7ab0f92013c3c540718202063c0c5807118a1062e08083e1190e195469540e58052135416e810109ae062a028c02900ce094c126801d06b60404244848b091a121c0c680e5036e014426b84d105ba13540f982df02ee062e0c5818f03831dbc3e2418f989634ec1f08d2480a3019c00e848909161234243818d095e12c4014825904a6093411e835b0d92063c0e082df02f201420e0c067003a1224245848d031a00a436480e5036e079411e8101020607d40fb822f187e34040cbc66101b21ed42b587b0831f063c28d814881cb00a403381b30396019c00e848909161234243818d095e00a412c8253049a08f41ad82df01ca065c0bc817700a21b220cbc12b031e06940a4418f8202040c29887c519f903962468195034203920c6c02903aa00a4129824d06b606dc0ab811304560b7c0ca81a10291062e3d587ed00aa1f22028c101020633f4014817103020b4c0cc8197031630fc09b80510fea03c405382050b1e07642d240518202040c67e836b00a233e43c784d301e104de3da81370f51062e06c8e850f6a04de28787ae80cf019c09b817f02f200a41ad81b9037608a40c74187837629140dc4137830e019c09b8101020606340c58c3e831b019c09b81010206061c67e8029031a10b40c0418d8052063403381370202040c0c3817103761e1c1028a1f1a02064e37282c905a1063603381370202040c0c381710052340c0c681bb03720a941148bc7032633f40c08369143e065c0ca86e51d02016c0308af51685064e014835b02f2063a0c6c18700ce04dc0808103187e0634014835b02f205fc0dd81b90452084c16f85eb04fe093a0c6c067026e04040818187031705c467e818b0d91021e08088070fae1e4c40280870319061e014806702f605dc1ad818701bf0b7c0f980de831b15b46274187830e0744014418b81b23d4a0c3c1b9005105861ee864b0129057e080815f02c2170c62686551a7d05860808c491a723c8c323415f991a170c648413d992617846474139805207240f98124826f00a409b81d5005104567568028820b07d4119809a81e30404081818c81bf072c0da40718bc21f3c7ce87b480cf0074033802906b606ec0388f9f01be056c0dc822904f60b7c0ce816701ca03c4082852b0291041601481b90b7228ec233855f09a2133c22183af0b5a0f4c2bc40f181ca00a40dc81490f360dcc221875b0b7228ec2af8311075d037e01480711f3e06ec1ad81b90452056c13d82df033a067c06f80e58912052206fc0ab088e38ec04584b91eda14c418883708117111c3cd814880e300a40dd82a705820a240338029020204140818a15037606e415481fd03fe1b245e38c3f01b21e843d287950f6a098c0ec80710b4e16e4124815b14761ae427484fd0a021cf43d787a70a220d0438440718202040c0458d030b561eca033c029037601c4153806680e300a40dc81c9039e0d6c16f816502b5019e01481bb0a2e0b1401482a900e2037c22384b10912019a06fc1b903ae28ea038c4ad097201c473f80978a8e14c2038c4b90f36019e037814880cb04f43ab401d8052007403280f1003a00a40ea8065024a03941ad802904a60b7c00e8065039206dc0144065803a0194072802906b60a9409c82df039208ac03381150fb9019e0728065054a0d6c014801d02720b7c11787fb0c0607d406f87ad039208b43c887d1012e041412f828f00ce01c435b82468273073c09bc159037104960da802881e309340e781b480e31eb40788065054a007404b80e500520d6c16f8217039208bc11587d10ff601c43fe8125022b054c08a41258f5a1f7405b80f70f39037e15280e680e30404082826b0a9a071200ec16100ca05c4072802906b6040406f817d003a07cc100820305be09343ee807104fe16f42fb87ff0f9a) (ReplayFast.packedGroup 6 0x6cc1f244959c6207da159caf314262aec57082b3155912462118aaa891f398c0e844859c6e0712239c00f021910ae1e9817f13a215e456543d188a60ea20bfc17f08e603f407c809b01fe049c018417f82fe10ac4e880f901fa11cc04d81e5141e1214247823d007a109c26883d0891f10b442044858012120c56e44738856069c16a80f9058e03f4239809c86db070456a417f82fe10ac07c80fb01fa0db20d8c4b5097a111a0bfc42b090a274426180ff098e03f4195803308562744242817f007a0ecc1e9823d060e1b7435180f901fa06c404d44858856120e07d80fd079201f223fc36508eb1d3c723833688e7026c1f8820c88df0d8c36c442b88560bfc231846d81f203f404d858d0139118e26184b501f203f422ec3f7013910ae21580fb01fa01f41f283b5037a03e407e809b013a07941e98aa488a7000c37d442b88562bc2217c1e5013510ae26b842a885b0704352442b834e0fd220ac0ff01fa00c401983ff825a0c5434543e9868e05a21cfc6e703e505fe1cf817f15b90f461238af68757164c395439f82fe2b8418e8a0c872723041c8c75103a10e0e18280030dc10de607f80f9108a0f421bac36506090db604e83ab00f90d6e25a84bd02ae19ba00ec01d1e650d4600e8772869300741b64311803a1d8a176c01d0a790b6e00e86d085af007432d42b7803a0ada168c01d0ced0b0600e85a88577007432c42ad803a162a14fc01d0cd50a6600e8a2e852f00741a44293803a15fa147c01d0af90a2e00e82ec850f007422e4283803a0b5a136c01d0515099e00e88e280f3007403c425f803a353212ec01d0965093e00e87e2848f00746d94239803a1c7a119c01d0e65089e00e89ac844b007474d4223803a2c1210fc01d06f1087600e8f24842f00742624207803a1c720fec01d1c7907de00e861283eb007430741f3803a185a0f8c01d0c3507be00e871483a3007473641cf803a1c620e6c01d1349072600e84ca838b007438d41c1803a1882001c01d0005067600e82da832f007430a418f803a2b9a0c6c01d0b39062e00e863a82f303fc07c8178830b0074739417f95ae284c18c8af282f3246c0bc883f00aa20a20bcc0ff01f221520bac427047a00f20b4c01d1ca103260648f67160d057e11c81538336053a0a8c6f90059051e0dd82c5053e2c0413080ad02a103c60a380f1007105261a28452827b122c1d941398bae177421f846d076104de20a846d099103a615380a101d1049613f85d8822b04546fd843d1991045621c843719a9044e1cb8352820b0a74109410382ca051c08b4101854e1aea078c19d022d03be2e88e330b72122c231844281bf1d347188e3707b207a42708f00817702b4400409780f601fc23780d4810f0f6423f406382fe1cba014c02900a310e421e8dd48053331c21b8cba803b014401482ef01be018c0148051003a109c12c85bd010e02ec0ad809702ce0ec47898eec810f037c0438063030a014400e8427005209642df835b055a0b7c0bc8097037605d47d985fc81c7096475640df8052014412c8114812f040408186c9087233ea043c02900a2096421582ee80c70614014805104b20d6c031817b02ee037a033c27f1d81018e014801d084e014412c85bf152e038c05d815b033a1e02028c02901e2040400e805101ce06ec129824d084e0ec40db8729012e018c1ad84d109aa135c04585f701de0dcc082817702a60b7c7c180e5046607342a08067026e057c043410580a200a4080801d00c6135c268808b06e603c40dd825309aa17dc04b81c081e3018c268810100a2041464a80f100520074073842707663db40318203012e022c09e83690f6a1f3c3fa804f091e0dd41c9878e820b007421e80290202007402880e7084e0ecc031820103ca0f4c62880d9012a193c36e874f09ae34aa078c063005207f40f9835b02ee0b7c075c24d03a206e2073c0e7192a10dc64440e7887a3b1204bc0630052025c0fe820101cd025e0148063012e124c075817b02ee039c050802906b60e1c0dd8233057503ae0148063012e12c42688f9902020074028808b15821f1407580e704c2068c2a240eb858a151204bc0ed020a07f410080ea811734f421e8c8e80cf04046a18c9518a203643d187b10ada1ed2031c051003a040408186c9087a340a028c0510596018c04580d5005207240db822d00f5018e01481c9027204fc0ab811280a300a41ad805100ce093412982df00ca018c2ed85d903ae033a031c01d084e040c236806280cf00a403381cf0371019e0288125003a109c08185d70bb205ac236806700c70ec40384051829201440c58063005206ec03281fd133e05a40784063803a040c038818b02920144258801d084e00a41d981bb091e12440ba82c5054a145c0ad8063012e3c32031c1030f8a14c4031418b8292014401481d50052094c1ad824d05be019400e8427020606dc038817587660fac1f48212829300a41ad81d7024a093412982df02ca046a092c02903ae06e2028c02906b601440b2816905be094c0a482a503aa04920a4c02904a605ac0b2801d084e040c0dc8111029201c41d983b1037610540ff858d1eda0ffc267831100c615043e2414983fa04aa028c02900a20934078c1cf02ea0a1a028c02906b6019c028850501e206643a982df020b094c0dd40f180520d6c0ad825305be))))) (q (q (q (ReplayFast.packedGroup 6 0x12d425e85370302110a159c01b052e297425a84c706e212f4528853705660604221815906f106060c0801b052e297453280b914d22bec7a283d31daa296c17382bb14390ace00d80b914d2109c1594297803602e45348297084e2944159c43913a6297a14bc01b0302299416a82cf05b20b1c19d86e50592135c0e384cf14ae298c2e28a66838f006c0e34267803610f452841c786ca0da452e84cf14cd060600d818114a6071c533836906721b9c00d8a1d001607ca0e3c01b0302294c26184b505aa0b3c26382d9058e133426884cf14c629ac2d1821314ae053452e837102620d9457d896f0ade25d20c0c01b017219ec53440db8262036a05cc01b017228720bcc369040d058e005825c829719fc0f740b98172038400d81630296296a0b1c0b901c2006c2418a5f04da294205cc0b9003603fc07e800d000a296c501864906ca2972070c3b51f1d02e607081071f1e0ed405c801b01fe03f42118a5902c600340028a5b14061f641e4864914ae297c52e840f14d6133400d8a57096a03fc26382d9058e299c0c0837702e6210a0b1c01b01c2108c52c8f8f07ca0ed40de816314b60f240e08a5f0d4a06bc120823d0df63bec01e416381c23e3c1da83e5037a006c14b82d7030a29943a5833f0ab214ca0a5c3450309038600d8a5107ca3e3c2a482d5059e294c00581e3037a12d425e80e1021a19f4729850b14da096401e842708860cdc1e4834514b5038600d8a5301fe03f40968031140604d453040b981f603f403e83b50036018450184b501fe131c07e80b90c920f2452e837106ca006c52f84b501f612f45288443087209b401d88f08173006c1f283b500c2280c0de80ff01fa296c006834505e21b5405c81c7019704b401840b98036294c211824114b102de1a28a1c809f006c53b818d14b5006607f80f901fa20a400c880a804705ac08b40219c62071200fc2590375006e065801f04b200f401084270036058c18a84b501f212f407e809d0886290450083d313a20bec5078a0d068a11fa00fc0f901fa02741e980f901fa026c0f2801f0036058c18a80cb01fe03f40118121025a00e42118a070262284a011c01b0d121b7c37c8021140a286c4098a1113a21d3c507402182c60c547d8401f8036058c18a80cb0f063ec4504401b81961e0c00d801f14e6008455c8f8f076a09b2010c16301961e0c4e88483156e0c6455a401b8022058c065878305aa03fc16c80fd0032005c00d804f1019007e065801f00460084097842314dd008e0b189d114fa0c745434021803e032c54180f901fa027404d83d303ca048434486f90042109c01e8259086e2a52010c3a91505007e00f89d1004203e407e838a8043058c06584b501fe03e407d84bd01fa00840118809101602e405b88150f2e204200fc163019612d407f80f901f612f407e82b3003e00840118809101602e405b88151022096422280e108462aa2070c16301960c64133401f8022032c3c182d505b2007c027c4230295007e06584b501fe03e407d84bd02f2058c07c80fd003e21ec02780e08567058c09782d901961e0c16a8011020e052c25a80ff01f203ec25e82b3003e05e640c8823016e02e441b817910750ace06584b501f203ec25e80fd10e221ec05b80b9110e22240bcc259088d058e06587830566108c0bc8163146a2adc1ae8aa900c204bc013416381960acc211878301f203f404d81e502c628a4512817f825e001c00e4027804e18c40fa41638566018400280f901fa032c04d81e5013a0f4c4e8817f08461e0c20a83f5157207c41e88e63084e0cb40b143f5825e0fd220ac0fd01f2032c04e83d313a22aac1e88427087600f412c8ab087eb3a1c090417f8566032c211878301f203f45398a2102fe29bc030812f0136009c0f286350b5d0e2e04d81c103ca16ba196c25900790ace0bc82b301961e0c07f80f901fa0cb455b8a0f01360794018812d00390cb607e80f90196026c4e884b5097a110c24b803c85670acc1968a010016281a1aeca3500162aa2196c0cb0f060b5407f82d901fa053401842b38846032a133c42309062a9a0bcc0f901fa10bc065878307ea05e42118a9b000e0acc1e98266856705e4065878306ba2ae42418ab508460fd417f801108da2b141d783e5076a0f2c0de8ac301920aca0bcc0f901fa13cc1fa801106ba0bfc06584c3098e0c1c34586e1025e1894717817907160cb42418490871703fc07c8857009e25220bcc4c305fe12d423683f7060e1b843128e2f02e20fd400884c709060cb41c5817887eb11b417f846301f203f4279826707ea2804006848314190fd60658783082a28a4006848315690d7623682ff098612d407c80fd074211720bfc0051441058e065878314e62ae44098ac681c3125408f40cb82fe28b40658427096a03e425e80fd088610ac04e40cb82fe021407f80f901fa00f411e8a7507ea2acc04d8209013a079456d83d3098a274456684390eb21bcc37a874d0cc61b9c06180c5019603842658ad902fa0de41ae83370682010c2bb81631029132e1b486c6898b03f407c817f07ea2acc04e83d314ea12d42638acb06e20d94262806114161dfc550800b03390fd60bf8a75096a03e426380fd023a0fd4565837106ca13140308a0b013602740f283d30829131607f80f901f6207c41680b910c512ce21c83d0892f) (q (ReplayFast.packedGroup 6 0x3c021cdc2e90471050e1b2814305f90e3e36f8e5313f505860f58160871b035c1e980a2871712241c78088811b0a7408d8119045602321bcc453074908be11785830c15083e2b381b9041e02021bbc5931e6a07121b8c369068a0ce20d9c1b31de50d7621e8168866f1f9c08c811b0336014a195c1e91dc90c66179827481e30bcc056864901e20e64037430f80fe08a418640b1896e02c413a41e3815a00dc018839d065502de05683b1075e01fc03e83eb04fa11a40f18231016d0c36225807e85c719e423942d9863e0b6216fc3430ccd0b660f483aa85af0b3416981e285ab04d435442cf86860a2a165c36302a90b1e0988472852f0d94103428f8e1e073a140c33f02d109d6795807c84ab0d140b4421b929a0f8436e87510b09027e04c809e841f09e407b40cd93be0104066420b84aa16fc15481ba81eb095c02940f381e6118479d80f483e3068c1cd41c788120b8c76441b19316211c4bc4193852a17920c8c43702d106062428f0082eb00240068b1682db124c1fb4155890a0c120a1c33f040d03a607480ec80270f240094137815a01ec140809681ff39dc07ec0d90d6903ee1b48193067903e60a1814500a503861658231012d032e21b82268027004c1d740bf9d12047a009c0130e8d018e00980628173004c09b40b780261002053c0131efd0236009827480e7004c039408980261322029c01305bd013e0cf839a809308140dd404382da029a01fce43039d00f621c81688073004c19183ef062600e417d8e351db20e3c1e084c080770d9419c4025825a009201cc30d05f1006e242845e80330d8c28540138026097200bc4d307f5004e0278013002e00f405b801b098612d416a80ff01f203ec16380fd0906108c01c820f07f6006201cc423007a120c05b801b098612d416a80ff01f203ec16380fd09aa134c10583f90033006401c808910e600ec407403981fe03ec466803b1091006605b80ff01f203ec07e808d10ee00ec3f8401780a6004e027803f002600f417d83b5016e005c00c8a130906108c1e78a111416285c2cd8a190072134c5074039816e006c26184b505fe0f6c1fc8048803300f424180fd007a03fc324801b098612d41fc804901fa00f407f864900721dfc211804307c9005e01e80ff01fa280424186490171004e07c80fd0032004c00b887e81730b1c16a82cf05b228e405b801b098612d41fc8a3507b602e201fc03d016e0b5416782d9058e02fc01f848314720f6c1ee8a3509a6292201fc03d007e0bcc7c74043822202dc06583db1572010c56640cb816e2adc0218aca807f03fc07c80fb0196205c01f88a2819703fc07c8047007620aa05fc0cb017e0122065c04f017202fe01e801b05aa0b3c16c82c709060c3c22740b9820e02dc00d82d501fe03e416380fd105e22040098a0105ae1dfc516820b1452079c496404f807a02dc00d84c3096a0b5407f80f9059e0b6416380fd009e002c0038a3d1402120c3248fb114720fe41ae831507b6114436b86dd0e1a193c05c882f012a220410d80cb09ca139c1c68191082218a205cc04f0016014e07080b6809f00f405b801b098612d416a80ff059e0b6416380fd144e001450384830c922aac1fc835d07b6012405b80d914dd012607f80f901f620bc01d88a8807b12f42638353007901161e581d90acd010e0f381ac807b02dc0248a7701b2010c0ae803d009e0bbc0de8a31052e07d47358423021e2a9a021c049008a28c201ec0b90086055c01e404380922b2453b80b7017203fc06c80f9008620ac51880fb114600ec12086ed084e0cdc02981551239010e05b8049017229dc06c8a31068e2b940b58aa7001607dc74080bf008601641b4836515d2133c56e40bf816e07c433280be817301245188045009202dc06c8a7680930124007800d00120ddc5128a01017228b2070c0d9144102e605b877f1452079c1f281bd04d1012605c8049144101160228318817f036405f8175038d02e605c8049868a03840c2404581fe03e407d804511460104415404581fe03e407d8049008a205a05cc0b9016e013c0c681f70382109c71886a5007a09645168f15149202dc26a84cd1452161c52140b9847a02e40c081f71c620b5416782d9058e289c51481b102e2056c0ae828f147906c67a18a3c830302dc06c803d03ee38c400186d50dda12d425e8443084e28a431e8a43030205c473b84cd1491060628b8f1d147d02e611e803d00061bb4213833d06d21344521404f830206c402780b906e202dc526843d031a0dde00782d686e3288405cc04f03620d1400682d5059e0b64163837106ee2a54542843701710dde05b837706b62bf21bbc0b7087206321b8c4b5097a111c1d883b506590d6e21e818c865b00340c2404f83620604518829714ee2bbc21e804e863303fc07c80fb1222225c0218824852f002c14b42d78846289214bc423154d06c611e81b10079096e006825c838f036475881f2830312d416784bd058e096c223803c81730e7c19d40b783020cfc05b82fd038e006c05b80b914d20f1c1ad41c7803602dc05c8a6903020cfc50e834714ca1c0c5368297076a0f1c52f81c700950a5e14b80b78036060405b8a5a852f0604133c33f05f9060600d829714ba060400d8a6d04ce065a0c0c01b017229a40c08a59056707641774181856600f400d829714ba) (ReplayFast.packedGroup 6 0x3a5403b86b288330c8c4cb4411801a0024589440d848a148a202c02f04e909ce0dd8273036d100e00785c887f30fe40058005168d0fe65e5800716390efe30286010c0627e213dc3d90e9d0936126827a82df05bc0ad427b84f6056a1decc07087a2ed20bbc177049a014a1ddc31703010e961f08d52872f0c5c1c8c1c90dbe0dd218fc1cf03de39ac312831e86f30edc1ee8378826b04d44cc8b0887070edc3224069806600dc034814c8043008439a42c386ca0e0a05bc3b5016d03b605682f1006e06840a682c301d90b4e06c8f7c8413083416985268273082442f406780ce04e20c9c1d903250e2e1ec81c90df2204a1c4c3650dd503f60b980fd0b0d078e19881e284d715542a8826b0b990e1600785e886a7035c217431f88e63cfc09042eb8686072436982ea857307cc00186e70daa3c72157c1bd1dd606ca00bc4bf0962005c1fc42ab863e1f4a14dc593072215d214ac3cf00fd0a1e1b1894c850b0f74208426f800e002c58d422f887210f46d44219848a3d920d8c1e90361058606c8160841f00842c341ff86d2132c720894683e310e414c41df83d204c40d8c519162106960bd8052833f0cfc1c440cd886e033205ac07703b602d417d419b82663cf20a3c5630ace1074796408d811a06e209ac135000e0432077c0ef005502160ff81468083010404285e28227044c08d419983363b8a0c9c3cf041d063624c82ae83070024143411385fa1ca428440f383e20be206ec2ab054a026a066c48f0751028e5d581e717ed01d65bf8b7d0a6a2dea020cc3303d230ea015c5d10d2e158411a802b04f601040cf805304ae17442dc85ef0be6151425f85a28083174402084210d2e158411a85a30a06265c01840418ba21a5c015827b0ac208d402082b900a501060b3802a806312dc25f835280571a5c0ec8703014616dc23280cd071617442828397011212342b08697046a168c2a18199034a0b1423b85810b06134c2668569084e16e4139823d006206f427485490b4e01d450a8353014a0b844cb8315008200ac08980f308b60efc37e87050ee219cc06e89df122a263c02a897c822711641df88ed0b8d03ce47988b100aa2312015c08908ee169c25084a7080a00ac2e387650eda1dc4338811301e623fc0c988cc822720bc14d886a81e7277c0d840419cce0f7c1d288ef10c201044c440dd90da064c42640cd8e06028c2db803107420332051c7030ba214141cb85610d2e08d406e84650145037638185d10a0a0e5c11a8e3304e60a8c029853f01ba15ec31340dd895e112a051c48b0112167c05185f30a7e077c02940a38c0e1512018c5d10ac200c42de85b90af60372018c5d10ac2141401883d30e060e5c19f8697047a07640f083af01e6109411d84d50af613342a184d30b0616dc0cc842708ca022424683530146265c18a8113030637d46cb8cc91ac6079c347418388de34bc66c8c1b00160632089cf4518d503ce01883d3075e1a5c2e885610a0a1c0c1cb823500ea0b1415185430b6e168c066c4650e4901d634b82730ba215842828703046a014c29f80cd00ea16da066c46504e901d62bd85a3095e189a018c5d10ac21a5c11a8031080601d42db857b0b4501d601884a1093e100c34b87030ba214141cb8561046a13a42a485a708ca0224245848d090e01d44f9895713ea171c3b287710b4615a414d4075872e100c2328089090e129c25085490b4e1024206802b0b8e1dac38083bd05c20d4a015c23513aa264c449860b088601d4015801111fa033443440318d2e07840ef87030ba214141cb8561046a13a42a485a7083211dc257811305c2265c18a860b0ad217b426a85b7050a12342438489142a110c2a1822f030606640d280311d6e03cc10c83bb0dfa18b43b8876d0b8e257414d89f6843326dc4d589f313ce27d44bb8991052a14541378219070903ce25284a308fe27cc07988f688331c0c2e88505072e1584236846501121064769447f88b6116447e40dd8ba2141406e851f0d7911b634b81df0ba214142b082350b6e38cc15180530a7e15ec2fe4113895a1c0c2e881130a090c26242830885170034145441f86520bec20f803288c710e412340ff82e603fa10ec347043911860068b9a88bb0d14401445383c202020aac31d02a907c601181f1155d11461a28206889f17442e98356874b0e942698bec874b113c1b284cd17ea11445fc84d517e22f5c0b983a517e6013c19f8f450672397437284df1c623cf2027c5d105f21c0c0278502874b05cc1b28535074a278c72e44518026108c5f7444f97d62fc418b8365060a1b6c22784cd17e9113e3738a1f084e2ecc36389d317dd0bc60568032809b18e4721804d05e2031c6d5444b8bda17c42d182d30a890a160d1814c81ef0a1407b43858bfe3b1a11dc4250476168a0e3c38508ae071a14dc29b0bc90fe625884bf07f1111609884aa846705cc119428f878e0ec20afc1e11d22090c0af856483130a3c583408d811a06da066c1890199110e269832e885f02b404d4399873201b2215c33f120d108e1b280ca882b07640db441181b2025646080950ca61d52200c009001a135c58f8009001a2c8c18b84d105962c9a1fdc1e10796274c2b38081050a28521fbc3d9062105d6007817487eb10f41a843e5890e111a1e0c31702a90eae1a18296874b0dac37f439d862e))) (q (ReplayFast.packedGroup 6 0xe4042828701b6136400981d10ea2331c65c8cab19820d8c10d82b50bc230d459d81e3015a049c050822707a6109c2b989d319850a1e06d82e2810b0624163808519a60e5c15e4085858e00e40c482d5016e071471b82e30026331c64c8cb909a233041b182b5050e087c59d8c3502e208041308f9704e6021407c42e3872e1532163c03905aa036e26b82c704f100e60c482d505c600e400980db070a331206dc131065a09dc06d40398026062416a82e3099e0c7c01c8131038a38c478c84aa863f33142628cb485c7004c0c482d5026204740e2812f1c620b8c18f8cc51e2e0a3c61a84e519850b8e18f8b3a85ab0b54643856d03110b5624284cf0a1e323a0c4c5590a22322a05bc4b5016e0dbc0c4827f89a209e20c4c4b5016e0dbc2b384b50ad602dc1b7827f05aa15940c4855a856b0c7416541898392394c1b18013198a2ed43af8227056a109c0df818885ab15842a8427f8ace007c177822904b23bcc13f827909ae3ae4094805302b6059c03380130abe33041978cb8858f135c26140b7896a02dc1b784d3099a15440098513198102de2b584b505c602dc098856500fe0af60098cc4856b004c65f8555198502de2b584b505c60af426780db0042003c08e81e90082334c1678ce70aaa33bc0df82d5056a02dc59f40db996a036c0e242bd857a00e608e84d902621594391811d03d2010466280390a850af608e84d9095604c40f784b70cfe18941638f37090206fc5cb815d07de0ebc1da82bd047e0cfc5de8703178112ae25b8bb285c70bbc0de801f03ca12d409882e300260e0c25542e3837a079409882e28ad712d42888558896b1214645856b190612d426984d7099e324c6408c8f0adf07a47a5456b8ad6321c2b6c397090915ae5d782ef003e134c26b84cf1926320464783e506d21a243408e530e1e0ce41b882af067e321476e8c908acf135413c4565802632aa2b0c4d704f1157626884cf1935156e0098cc0851f0714718828f0e6915660098cbc8aaf0f6428c8bbe87cb007c0f28e4c84f3004c64c4045808a274c0d583e504f2276a1f2c04513a63d1c2ea83e48aab0f2c0154551802632e22a6c4b7176d12160098c8488f7121423d432f875e0cbc1d84547992a324c6448c310d3e323a2a1c295167d14fe1b4821e8a7b0f8412742358b423b6c11a81b68a730f64127453180162efa295c00b1775062677b81888a3f0f241d78e93065f0f4c21389848163265c1e7827d05fa0e54058832e8a3b0f641e8451b837e0ed40c443838706321228cc00b049d139e27386f28a2b0da4065403f801a00fa289c36506223b9c113419d833a3b9c27942038406007a288c4b7177506ce54081c480cf019c17781b3003d143e0e48e5306e22eba284ce3706e912362d3848d07b61d3a23ec19b16710ade1d08c87192a039c64782b702d20b2c1da847c8a070d8c0654501886e091a27ec1731445123e1e4848f075d13de1b1823289e70e7c19e44a983821472025c04b067a0ed437284a905f513c61b1801a89df0c5c16544ed868a172a01fc3b7007e3bd2161c317058512f625e801e850308e41da828105f913ae0e284e79c6e09ea1d6c3d3084e0eb2187c30f10bd13961bb84e1862a03b220bccb719aa339406f81c482db10bc42f80ed082e05b226fcb4119e2335467283d902620fcc1a58315187a03b60d080ec8927064472f82b681db10bc42f849301d913760f484c689b704c4212872282ff1a8c0e8412f83de19fc097800702fe132679f810c898f04cc391422d845a3b521c1c00b17690bc60e28e37032e109c2ae83b2810f339466a8131062e0f641c180870d1633c41478cb680db02b403682f0898b07140f78e310cfe12041638c3b037e0fbc7a38cee898712dc5d844c182ba056a06dc7111962036c65644bb89761a1225fc1e50e4512f60f28259037206f422244b7868a05a478d823e896b0e5c643428b868a0a2a1ddcc8519160eec64344af83d209a439181090bd1129e1e9885e865b01fc655427783d2008209bc345065901fe0f4872280f702b409b807b00fe09dc0ad44a5813613dc0504181863a0602221c3d908850a56003825c805f07844cb802f0529097e12f85c3067e39242ab44a3825a008a250c3cf02bd11961ed81e70d1509f605683cf05fa29e403f827d1d9503c648380f11d290fce7c28f0087db0c8c115429d8dee0a721e3c3d9063a3e14584429d881e2c3478040bf86d605cc05f41a185e2068471c422b85e238e414e81a1834208ac0a6429d90be10bc1f980ec84131dec056885f054e0822147c1e5082908b61f683e707c60f1c1478465011102360ea808c806f06dc0dc829d042608ac1168036841b0fbc26b885f0ef60a9c67a820c893f071471b831d06e912661ec8392892f0b2c0c0845b991e133464943298652116a248cecf0391123e1e983b1084e15e2246cca918660964024448b964a0d145b9448983ce121e7448120890710dc21e8cae813b03a404e447f863a3a0c7ac4477808e030a089c16b022511ce12281ae875b0f241d6446f8a6a302a236c3c91d290a3e3088467051d119619082fa886b10d4040445b864e022222ccd950bc2363a21fc43f1dc1112e1a6832705f100f60098bdd03921be45d88439007a397c1d3444384462c340c0442583ca007a039c08900e60fac1d9441d8646) (q (ReplayFast.packedGroup 6 0x10641158c17183a0afc5d1430980163022181c00b001e2ff216ac10904ba001c0058b2104ba002c084800f17fa0b546048bef003e079460b8735071e1a2216ac11d17de096400f81b90452107213fc13106ed042608482778872065a0efc4e104fd042613b84cf04ee0b5412e84cd05c610e400583030612304c003810907520e9c1e983dd076a0c2c5bd81df17010c2e0058ba1015a0c3a184c00b182610e408483a7076a0bf417d8395060b113c210430380162fb2084c6fb0d4e1bcc7188f1902123c4217ac5b908ce1772171c00b001e2fea13bc2d504ba07c413b84d30016303a13bc1f100162fd4617827718490b5612e800b05aa133c26d8c0a85ab001c005800f023a07c412c801f037208a46078b27083a3002163ce5303910abe0f281bd1c5e05c4157429388720a4a0cfc9071d2a0ed40cf42bd884a0e0215bce4f06e10abe260873e855b0014030831d0266009a155c26902121c8a143c507062a3c1213fc36b02e61d8427f81e506a509e668d800d17a509ce09982aa84d7035c3bd8b4a847f07b41f0848684370ed41d18434842f07a41b6418983ca05b20b3c00f00162ffa09ac5bb1b3103e624a8f3c810f00e4027807f010e03e4644838908b5021e07c82ff192a337467684cd19e6021c6638c9505fe33cc20b83d919ca047409a819309bd04d6098831d026a3cfc34540f9831203e409881cf1cd6059c12681c51c621c8c78c81e5028606dc0de810d00162eda0b3c131039e39ac267824d038a38c43918f1903ca050c0db81bd0a62043207cccdf099e332a03fc04f00fe085c1b180f9043610dc365823f03921b7c72986f9060a0cd423883c1062a0cfc1da82f502cd086e65484d507ee33ca07cc21700fe013c10d80f90a06339210dc50d042e0bfc1b1807f009e322c1e082b71909085e02780390442085c027803909ae01c414c421780fe00e402782170436134c110c1150531086e10d851519e5086e286811d09b203e410d40fb82e603ea10dcce5043632c40f48bbb00160e0210dc12f167a2eec0c8833f068a241c65e421780fe143401c804f191632540738c870436134c10b8c8303d213742a38221166a0f4c3bd80d70c79085e64a8c8b0bc209ac11e821684d706ec0d581e50536324203fc03900fe0d8c0e486df1ca62ee422889fb197501fe01c8c8919ae03e403f40db81b633ac2688ca6849b093426984cd199d093667584cf19a508fe64f84d519c5086e64384d31925070e65c84cf1981062664784cf190d049e66c84cf199101fe64e84d71991013e01c804f024e01fc04280a1031213342688ca707b2093c0058bb08313021465184d50aae33aa050cc9d09a23362042c55d1946135c667407f809e028401c8085024e06240e1807f05fe04c408e81c503921c8c14a80df03ca079c10d84cd070a0e3c660421b987605b459f407f8072021402780a1024e06240e1813119b2133403f8cda838732bc65984cd196a0f6428c8bb28313013c0508039010a049c09881430312333c266807f19a5062602780a10072049c26784d304ee33aa0a1ccb3099e32b2093cc89191e13342678c9309d6321a050c03919ae337c26684cf19c6332c0508443197902861b78c8a809f00e405081270286072436f804f031213bc13d838f02cd06260e484ef071e32ea027c1cf0e1e0724729850d0b4e332453f8a7b19361354669818919720da414c8339085210c419f82fd076a2edc111834706820f5c6668713009e1db4668859304d506260e48e5306e22eda0b3cc9909aa33120a1c127014200e466b8ccb193e0d8c26a8ce307b20c22093c12701f2049c0f7852b1cd1049e64580a1190e13bc64280b7871e0722050c4d7014202dc0e48e5306d2070c1038b37067e241c64c8371176102de05080b701f304c427e40b789a60214658856f19c5028626b84d3010a3204641856f1925021605b80a1010a00e407c812709aa13446758cd90aae333a093cc9d1936328c5d884cd001614e4653410f993e134466f40f9803e09640dc8229037a02dc0508085007214340e481ef0dbe19fc07c84d51d7204a40ad824d02ba014c087886502ce0e0c0c9845481f3327464d848d09b1036e26a84cd194502de0428c8109a2323c0508c870072322426a8c9307b2322c2778c85016e096400f82ef1de6157c18140b79d723224648849709320c5418e84f103ca2cd4618827301f238e2050c08509a6135c26781c9039e394c38782591946329c64f8039003e06e41578ca5176203bc1b4875f194102160508039010a02dc06d8131003e12f40f2800b02421a245dc8bb7177e1b7c266827b1785036e66b8cdf1996133467183d904b2007c0f2827b01b61b7205bc08509b6028408e850d09b200e466b8ccb06c6096400f80490b1230e418585be810b02846438c8b007232240428c8f099a324c1dd83d904b2007c0dc81e50932050c2bc8c91084e3c4a050c0a109b602da06dce631ce102de26980a10072335c05b8cbd19c604740978b3d1d2a0c8c1da82ad045630e205bc2b319c20edc11f8345177502862678c8f010b071471883e4807300e426684d309aa06240428c9b19460d8c1e08278810b00e4266818905aa07147188385002604c479e8cc08073062416a803901b6021466982bd194e13442778cea810b062416a8039050e09fc05b818905aa) (ReplayFast.packedGroup 6 0x346ca434b9b2600345fb429b8696362c14d83fb1b210a6e0f6829b099e11621a5c00d03de18941a58bf307ea2eca1fccbd7001a11b46a243e5874e09741f28b6d000a2fe21f2c3e5074e09741fc840d16d600145fb440d87fe0f240f6840d1caa0cfc1ae8b38881b001477286891caa394c19f865717650ffe004800d16350f961d3825d09ae0f921fccb67000a2fc21f2cb53000a2f5a1e4cb61000a2faa05ac3c91caa1b0c73080b500f90f761ee8b79001a2caa1eec0050012301a1d3c3a70c4608b2157c2af07ab2cec0068b14877b0ef45bb800d16510e9e1ea846d074e097426b8b5f000a2fa21d3c4d704ba0e9c5ae800517cd0e9e12e81eb074e2cdc0028bb087ab0f541ee84d71ac10f7612e800d09ae2fa21ddc00907750f5612e83d507af135c6af800d17cd0f5612e81eb074e135c64c800d17610ef6002800918090eee006840116310abe0048279800a2ed2116c25d045a09e4620800f000e315c2368b2e84f309e41578c51189e00e41228a32855f001c13782af055707a4155427984f2135c61f4397988600345cc42af88da2cca13cc00f000e002c5cf846d162509be005800f173d08b612e84cf045a0abc1378d0b1a1e34341b48173097639da137c2af04f209bc157c2af07aa083c69e422d845a2b4c12e822d04de0e5a1d6c2991a9d0e5e13c83971a0909e600783d6845b133c12e8279077a0eec69e8d43045a34dc6a08299075a09921ddc25d07762f4c002846d169d0ef612e8279077a0974003800b07c90ef612e800b000e0eec1ee4279877a09e41f6cd1d001a2f5213cc279077707ac1dd43eb86d2379a1dec00f001630140f583bc87ab079c1ea426f88da09ba1f2c46d16550f762368b2887af002c5f543d5874e021a1dec00b180e00e41de80d908190eee01c83a781b20e3e122838e8733003c1cbc00d17910e5667b800b17b10e3e21e852282df00340078bc6815f0fbc71a8441013a02bc1d7406782de019a057c2d5015e01dc0a9c11902a6046a1c1c16b01e6008c28281a31f010df61918907073219221a9c1e90e850d2e2518f16868304b47bc43399d3e393202ec36900b9087e625821f18a10cb6196817318c50a961b481730976166210fc36902e6087a0ebc43d0531074e6f183931bc105be177801f04b2075c0e98187058a0a940b7418f831e0722139c23d0e8108de006827281c308dc07040b9895a02e219ac02f094105de0bd8176805f00bc121417582ea0fe2118c00915a1066611881988663041c039404d801a0132197c2450eba142a196cc6718c614fc6344329887a091a05cc46701720ec2193c3691bb10c3e21c84f2857b01cc08e830f064e34bc15e8d0904ba0ca46238bcf0806001468983ed16950ca607e804e857b01cc187811d057a007c12c84030372344c5e78229000a10745a542bd80e60c9c15e8d2e864f133c187431f863e2d2a187c073061e344c2018073061e344c68f83651dde0d145e7431f800a2f3a187c073016e347a185c369046508fe11f8d8e861310e414042f78506397c13642bf8872013a157c1e7055508fe2668d92842b31cc2668c6e830b000c37683450e923c6c0c241fb87b20f6c633410987a60c54084419d83f60b5a085cb83099a2dfa084ce391e06217a039c073009d03fe21c8363044d03b65c48dcf08323862074c369067102fe1f0834a81030b1416b407384ba01cc0848013001e0fe2039c109010210fc07f800f001601cc1b280e901da02fc1e48e93075e109c22083d3021611d205fc365017e03640f380fd1efa0f4c7a3819d099a376415f8de4833b377415f8dea817f317c6338131033a0f4c05f81e3899a318a0cec3b3099a109c14c8c6281db0d9417f856906122e7c1e48e93075e0bdc21383d303c501ce084808101fe002c007807301d904d662d84d318cd03b6053800b001e0b8c2678b9f01fa3002039c43f023a0b54198807301da0c9c5fd40ff8e4e020207ec36901f902060848081026a03fc007800b0339078e19f8474833b123c5f540ff821205c404040e9887e02b419880ff04ea01cc56087c1096216fc52080e882e30d940ce41358102042404c801f03ca10fc157800f0016004c1b2816701fe04c45cf823f01b230144bd84cd02e63002085c329042903fe08e877b01fe03b41f5832881ff0bfc08e877b085e078c1e980ed03ca0ffa040c1090102003c005810b01fe11b45f540ff8132134c11584cf002630045cf80ff1809042e0098bfa8103042409a830b000607dc0e086ed1c6219f421f846d061e04c42dd8f4302161fac0b8815d037a056c12880d501020ed42678bf509da363a187cbf11b160dc42678dac8617042408e809905de096400f81bd0452079411584d3030e0a940ad815d099e107422281c1070219f44328dd885af053429342cd859a0b5c04b4135855e366409881f7026a1fac7188d9d1e8604840b8830b18b207b42668d9e861706f403d42af85de007c12c81f71c620aba16ace3507de02b4115844101d108ae1f7877a81ff0da407f41c782d2089c0e2823906fa0d8471b8457038e0c1c1ea8ec882130974003800b02122c8416a810904ba002c181822b06ca047460b81310616307c1878ba301da0c541c8430f81fa133460d430b83d208fc78c8ba30d0e09f43518b1118390c2606c84fa8457002c08e83090646)))) (q (q (ReplayFast.packedGroup 6 0x2e674f80e8802f133c19182fb05f211ac05c803513c20d5c1ac8017062502d605a801105fe021c03f84af0499049e01a82ff00fe049a05ac00100220bfc05a8084820301fc0424001820204f4008816904ba00345e28437000105a601a801104b62ee2080c011020204f40b4825d03de0034269814d178505a608083310022021a09ec10100220bfc0b4813c82ff0d1c0c84169997a0bfc26981c3198a07a41b482330e8632fa09ec07f038504161a281908203135c080801117620d1417f81790109040626b8011193103b600e8f0b06d902f6088815a8083086c1d440118022067c02040b9819e01dc1be4011899e01041918035002202f46d340118022010401a832309ae134c17c833f017202d409e8418817b0be419f8178817305e46b84045857a0cc469640118082135c1708011006a011405c8d2f1c3a091412580ec817302d40204045806a011405ac2c7064626540744081801a1832022cd71057a3842020c045016a020402280bd008202d426b8d450202132c3728e31017102f605a8045017a020626b80810872041205ec045016a36340808d8b03fe05cc26b8d44816b011401a805d9b1207bc16d8bee808b017439c8044810310e405a816880bb010426b80450102134c02e84cf0179053635386f0817b053437684cb0179053631280b9017b0d4c6f340b989463cf2040c4d3008a135c02080810172133c160841d03e2389a05cc4cf058207c46bd4081899e017421c8419044e07a41f5405d83e2133c6ad404589a6133c26b80410102011406781bd006a07240e882690c82394c351813d035e287c1b880bd00ba2f72022c08109ae00d40e48e53017235c40228149801a17a209ec65d1ae102e61b4837103fa3062040c4d7008200d46ab8035083a04f2022c0351835010601a8081008a010411784d70292133c05c4149801e17a4082c4cf07590106022808109ae1ce401a836f19f634cc020805189a634c2020c03508060102022c0350102014426b8045053204062678d8e808b011468e8cf70202134c68d410181f6133c68b4045820a133c0808245008a031406581ef06d20c9c02a86251e86356a082c0351baa344c6c48d57020a04f62698dd2820b0aac0204101853237a2047c3690b61020604782d1010103060e481690736070205cc2991a1502d61cd85e88167003422e409181220b5a040c4cf010102460708526810300d4040833109ae07c46ad408f806a02cc048808e816734b415e84d719f502462678331006a135c6b8836908a22f72047c03509ae355c1988d128103345c0f88d1280fb3c3c34140738266288a034c00d0309019e006814880bf0d141ae40599762062c59b4057800a0972020c2450081011e362813d0be901062168e6e806f05fc0d740358026010404684cf00ae010412e817509a6026401c822b09ae040401a83b3075e109c0828037047a19b4022c663039900de0dc81870396020201ac25d007201040ba84d300ae011404c822b09ae040406c83d307c60f9c11a80370112113405c8ee1078a11a4213807d014a02cc048864d0cc6031411e81bb030e0794162814d063601bc1df8035062a198406c808f0c9a194c33186e70182287c19e833b04c60d7c1b380470e6e30bc6008c2d184a0ee42cb8412806f134c25c8325088e00dc1d881cb00ee01a202bc04104ba05d426981a70b4e10fc26b809900720b54177801f00ce072c0f2821309d20a24162820b05520b5c0a6831b084e1104052841b020a02241d7837b064a0f4c01a805f00ae02d4039839680af198406c808f0c9a18fc33186e700ae01640608a1f06ce098c12486b90d6e1cf43ba87090bce25a209ac0d9087a18f2082c0b300ee06dc08281b8820302d4196800f043e313a057c3ff079101062698040812b345c0048b4c8083004c057825d099e010410684d7012a10441a583f903da04040068f4b17e904067a58d8e812b09740578041041a135c26782ff012a02d4080800d175615bc5d44101826a15bc63140958082097426b83fb099e083c006809517860f5c07e8c2e812b07ac3118bb117ca2f8c5ef80d902020252107c25d0c462f646ad8c9906d203640e682070c7e14ba080cee705310106020825d0202135c1cc8d0500e63512080c4d7015e0104267810104ba083c02783950662345c07e8396841f003c0068b99178e083c5e840af808208b4057825d04ca09e41e440af89ae02ba13cc26504ba135c1f28279053603f41ea800507df133c5ba43d5899e3002132c22d00820974004800d080202bc58d800d00120f941ea83bb01fa133c5934209980609945ff404189a601041048013041a135c104825d07de0ef41ee8421079207a420b827984f20f52210c3ff083b07a420cc7231e1609a21f7c25d05370eec5aa800517b10826020829b09ae04061f7822b10be0404104429b802608b60ba825c8083097414d8041045a10465ce800d08da315a116cb2f000a2e72020c0410536097426b822d08da1044633800d175510460f4841118d230d420bc245087a39bc09185230d4a0154729850a882300345d68a33048a2e5a116c46d016b11846294041853608b412e83e509ae0e9c72a80b5067e06b40f4804106ba31fa206c1e903590f962088b9f000a2cc21d3cb2d000a2e6a14dc3e5074e08b412e84d707f211b41a5829b17f2) (q (ReplayFast.packedGroup 6 0x39426a8c7281cb003c10080e5036e05dc0dd408f808e007c086800f000e00d40008039011e3824703816906b5023e01a8329030a3052023c047003e04340078001000e00d404c8039011e080407281bb02ee03fa023c10d001e001c0238035030a303a023c007003e00042b48047006a0dcc04c803901b2041204fcc6f013e381a094c0351c1a027c63a410d800e00d408680131b85043600f8007006a00e408681d71b9104360098006811f31d421e808e820b00d41b489550bc209740058c14803f00040038035003e0bbc12c81bd0252056c0ae873f00260b8a047c29918dd001e1b784d1000e043404782ff00020dcc26a8dd30272052c0828c5c82970d946e78dd31baa178465d80290156354c4f683d3031a0b7209ccdd3060614f462e8201003d023e26a810d011e04e4003800b00520d9473e8c04811f001c086800104b22a5c04781fb0a9504e6003810d027200a404780030a3a1bb40458dee8273000412c8a9703f6093a086c0b7000d04161f0849081ff052c0db400784ba135c0058c0909a2001a069c1150501001e08e81010872002c0ff40018002001c05ac4d10091001e00382f10001001e000800704ba02d4181800b001e034c2688c0081a7003c00584eb180a0c4427883d3027209ba036c0ad063201b205ac0b7000102c63a8823d033d029e1b2875e81430d1c14b40078002097405080070016134459340a1811e05d428f80ff0385023e08e804f007201fc26880db01420e24676408b86ca142a000c0a709ae341c0008d2b190e1354694808f09a2022a053c4d7014e00042688da1195a10f41ef8226814f135c00080b1020a00e405381d7016a002c0df40b58072029c0eb824506b6092c2688e0518de0f2c4e980ad14f209d40698a14814f30540f680b5014e3722082c4d703d502c600084d7016213441108df48163081426b80b1001614540df40b189a2077c10284d70a2a303c05881051b8502c626b811d020209141ad8c6f0162043470242058002135c0f68dfb023a07c408041df8002135c102811509a2077c10582471be9082e0ef84370a02000c60786fb0dda11c43a4833b076a099c6e142059bf62e14003811d0202118c0f6c4d11c1104d60f98663087604d410d83d0830f0a7c68840c3868a3702013c061004d000600084d703da341c6c38bed0186003c0c341ed8002135c0f680131b2d07b600084d703d9080e65681f11b3907b665681f1018713446ce40018002135c06181459a22051405a8bcc8187135c06180131a3d030e26b80c3028b134469240018002058c0f68144837f1344607414584063022086c1bf0a92002c05682cd0a4e04b40a2810d07860c3433e81e5076a1be477c885e840713441018c0e813b12b41e9809c80030474000420383e2013a0f6c16309aa07b20ffc299181d07b600984d1006a304c6078bfb1816003c15c8299181a109c2aa83b10a3630420f5c1df04b9022e0458d24816710e405941df8016001c58f41c38016001c59041b7870e10cc13041b387b20d24134854f0365067e1ec8744831701fc67640a180fe02820b8cdcb1b9a070c5b8413580060a32061c1f1190d012e3838d1c8093012c0618049018f04d468b4049891e0122061c1710091022e12e804b1a1634f40248c8f011609141b2850b0c3a1ba406b80d90cca1a8c62580c308e6210406381bd03ca10bc73080948097144c024c04b0092056612e8135801a2f42025c1350096062c62381b71a6201240cf801f040605620dbc3e1036e34cc6a9807e836f0d8c4a686dd0c9e007c0f284f900fd062e02581350092062c0cfc363033b039c113418b803e096454b815983ca33ec2018380826b012c684804908062f3c1a2853680970124168807e8093012469781350096312c1ed8365168a34f400f81e505a6323a025c1591a76081400f804a82b30f6413d86dd1cc61d646474135809234bc09a8c4b06ca006a09ac0491a5e345c1b28c8f17a210e473e8d3b09aa33f473d83d31a6a0ab45a6827d015a217c166819c80970d940658d3c8093012c024819f1a12007c1b181e500fe04d462380d91efa0f840ef8d30826b08040e54049831634cc6848049188e056467d813500fd05660248c471a66135403f83a51a6101261b18d3305fe0dcc0db8cfb02e607ac698804901ce02ac0ac89a283d7039c07d41b786c634cc26a8d310bc201fc07380ab1aa627b41e98ac105b9062e0c5836301ce3e420c5c18b084631420c5c18b036e0814024823d00fe039c1b186cd071a18720dbc5031a1d012e0db804b03be039c14c404b80960d8c22f86dd1cc6154c03f404b836e012c6898c4300fe132c21c86cd07a61b9471884d519ee18f472680d71d15012e0db804b033e077e02284d519f5072e69682bd19f5012e0258c470a063142025c363009634cc03f80e7179e09146a981cb0c3a0f4c135404b81ce012c26a850303be340a025c36300962d445ea81cb800a13ca0e1c31d044906de05b8d131a360d8c30f8c84833f03fc03f418b87ee140c6a14187873e0dc20b4c23d1f15050e37781c8827b0fc41d940f182660f1a05cc36b02e611fa000c29504ba002c0d3800109ae2c6205ac36908a1004605a832305f20cfc000801105fe05e40a140b58022000465580010022096c5d9401781721662000c001016a03c400080170169) (ReplayFast.packedGroup 6 0x375c0e48e53014e2ffa016c1e702421a2434386510df21a8c1ed8093005a0ea442080a5076a109c11e808301ee16f2028c4f509c617042c88562808b0bac1d1835080870bd42df402f877a070200ec1e9081e0f640a683b50eaa177a00cc00d01d9000e00980190662001c00e808d0022133c0468003038a00bc7188da71b46066c5b2402f811a0c240e28e31196611f4658401d8032000c08e808d016e365c10184cd005e02345f68b63000a0bdc6564003883a000c0468011003a010c12e8309183e00145c54043967e015c5e1403990be0a9c3bd4003816e047400c8335003a02343f3800319ea040c0298257007207bc311814d18e5000e00181ee806f07a404a4003829a000c5c1800518250076266811d0086033c01181bd03b600740a781950a2e08f401b404389a6133405b81cd0dce010c1848c091be616d43af404389a613346678ccd0616332a019c0bb022d00be67a802f011a010a00ec0b10066007417d40438fce040c031805304ae17cc01c8211080e0ac201cc0ad01ba01ec29389a702b500ce08180cf01e6112c03b82f300de00ca00ec40500450066009811d00320cd400c810700a2047401c801d1c1e071405b8e311be602340088da5170e0cac2698e1680731f9c01180b1019e05ac089834d01c2176405581d51f120e0c021888f00c6014c0a785170022107c03682a10546022426683fd0a42126a00ec019013e00e400e8019020e01442498e23172201cc7144039803a004400c810700a202dc70085151c05007600c801d020e01442498e23172230ac6748133000a009c586826c803b00640838051099a0234008801d0926380a00ec4931b6a0a747154019800e007401c804500fe032c79c86e701be006406281311be1037e093842b06b9032e003801d0072058c60d407f9c3a13f40988e14808b011401cc4930071006600c807e8073007401c40c589fa37d200ec0cb018a007400381cd0dce058c069c08b1771032e00380c502c63082062c01d08460074266827709d633ca00ec007018a064c26684cf003a365c2578df8803b190c19f8191032636846ff8e0d026207a460a800b0039031600380cb099e37c46fd813103de071433f871119920d7419f8c0900b62a3c6f9815d01890116022825c8197032c00384cd099e124c08e8dff1c1a382c09883330042062463a40cb8196124c2678b8481970a540034039861200e2063c1a102d9031614382f8816b06f42394095800a03b203ecc750c46368202dc34706b90146003809500fa027c028805b016e124c20e8df880b702dc02d409f83aa046409680e1066e094c047c4bf036901f604a8007011a004408e808d0942133c04f808f038a124c71880b500fa0cac1528b8880fb387c03e8e1a816b38441528e12811f0474250808d011e01f46d3817f17e9027e0e281ef1c620b2404f80b5018a0cac2cc8b92818b2e540cd8e2c816b0534712409f9b7636c41b485c4812b001c2698051023a0cd404a80b7092637da04ac07d016e13342498df4811f2da46d78db700e705cc0394087800a17a203ec1d109fa1c5c0968119022e06f40ae825e80b7365c21b83e917d9014605b80d31bf5013e170807c808f00d4201404583860c7a013c005004d00e6027818a803f05bc1ca4015800233ea003c007002a000467d8045000e00540238d1f000233ec00f84cf1a5d007e68f8d3301ce03ec0284015802a00040238cf9020207c42678cfc802b011c00f8015007202d4688873103e61b9c02d8d2306860afc19d405b80560ed41368c86807300e469285151a5500e6695805b1a0e133401c8d2880b734ac0d581d9047a321c0c98d11179a003409a401f803e133c00a82b300b6037c027801102ea118a02dc643132e0f3c19084d30609012e1cf80e8803f001c00a84cf003e004402d825d012a1454025405b800e0054267801f0022190c19f805b02f22d340028bd0803f06ac20a823d03ca021c0738193011e031c00f408f9c9a3a7c265401f838207cc18786890cc612740624015808e027c065808f1a4a05cc1b4801f01ca341c6438439099603f455e8f530dca31141e980d71d0238c43bd801481cb096464381bb0996079419c401f8196011c047801f1a49023e02380cb013e09740728d07190e10e42668d29179a00145a4808f02c23112072c0471a4e000412c80eb190e06ec0dc81e504522f34031800502b62d242668d291a42066414280bb1889032e04f80cb009e133c21c829901bd032e04f80b58612013a04fc047013e02d421b80cb030e349a065c09f016a032c1b484cf01bf056468b40b587da0972058c34f079a0bf204fc00701ce0a0202dc2f7010d005602d8f3d002a2d2204cc1e901be0e7435086f30dba02c4737409183921b7c18382e7044501560a88688808f011c003800100aa072a047c001015a0b340484055808e072472983650d8e013a023c007008d01261c58086808f0d940ce40078026001a01cc1e9190e0914197838f00aa048a003c03505e2344401a808e800300e40098049008e000404c8d1f099e001a04cc049000200d40a2408f8e620972024c0010169011e1d0803989a2001a00fc463190d001e000804909ae347c64381f11a49000600382f109a2011c00f810d000e00d4000808f00720da404f40398002001c0948035013200e428586e31cd6))) (q (ReplayFast.packedGroup 6 0x25c06e812d02221c8c0f280a8806307bc03e8219186d009601c811d002e006c1fd8025006a000c0a9803f0062361c5b0849f1b1500c600180170036009401a8031195a36841fa8d9a80630d94103847b03fa122a012c0250006006c01a802f16de021c5fd402f85e2006a012c01b006a0bc40f780370481006e012807b00360754022401b8006006c012802f1b1200446de807f006100be012801b002e000c0208d95002200ba020c01b004a005c00180110052072402082390df202b41da83a9013a09d2020c0170006188c62d842318d1009604f8024805f108c6c340258fce005c001801b005e36246ea8b7117fa32ec0308005048a07dc2548633037a025c08c80a5004900be001802f0006006c00b8029002e000c0f781c904ba106402682390cd21be415781bd03520102026c1ef04ba1a9c1ee8473055d00761b283691b85006e00d801d03aa01ec022c11904a604b4047401b8036005c00e80110392394c12e800d1842034c604401d803a006e046801b0006004402240198032025a01cc1db01c2046200dc04d002e006c08a80c0803701ec0e4825d001a1bbc048801b07a600e2028c5451f0212e409285328037006c5d0404d8006011612e870b055d00fe0b580231f12068c77e4037801a002458f402d886e019a00cc7210521005e0718017087e00d400187e701aa011401f80191b0e2fb41a28d99056e36740218b63046e07e41184019807e00dc00b8035087e1f9c06a8045003214342668043005a302c6088c1305b22c7a016c345001a005c01a8241005a1b546fe82310215006601a811d09b200646078bb701fa0a640268ba0803315a401a82b7003204dc0f383b51ee6085201bc03f002e10fc3f380d5008a00d40018cb917f6014426680431b8e00dc5b74051806a047426c8dc301fa0a6462d804d884e04f2022c3cb08a5010e3f38cf500f6018c12b85f30a2e010a01fc2f1002d00b6006840d042e05740de804c802f038c016801700060172016c0e3002e00b40e48011000602bc0e0402f815e0972016c02d002e006c12d8bec805b000c00b8d8706ca32ac21c8e7d053208fa00dc36504ba081c1728390802f005c00d8003005a00bc0d38011003900be6e981e9034e00445b884c71b9500b6269801a803b097400680091641005e00d84d3034e0044001801702d6046c0de8023025a103401786890d4a047c13981ae802f005c0d380110006007412e800d164a0b04157401d831e005e26981a70022000c00b816b004604b420683bd01f2133c6f3401784ba134c0d3801100060ef40f4801d163a2dcc1a3801707dd007600284c717fd006e001801b003a36f412d8c08803b006c001802d003a00fc028800d008a19ec121834118d9014639c8bb6808b00340228023025a3de463880b3186d011639c8ccc807f0b0412d8bb6803b316c0f3874317f600746e0402d805a0474022803f0cf63a440f0806d02ba0ed40288c0d068a0132028c2c105762eda01fc03f00a205ac12d8c11076e1d0c0c181e500de2c7a028c25b181900fe1608bb7058200fc668404584b6302a016c00317f6000c0168dc1197207c43a18dc303d213346e3402d800600761f484391971006e00e801b000600c4016828b1746079c3a183ab183100c662e8bfd03ce1d0c6e683471d4e081a00ec01b003a00b418b82cb006205ac0d6828b03d2306c2668c1e8063006c01683ab05163062016c01b04b6305a00ec01b0006372c00e816b035a2ff40f2806f055a2dc200ec0031b960074099807f16e1007600181c51c623c643918dd303ca13346e78311094e05c200dc01b0cf63a4412181e102ba04b4018802d003a0b7c0268ba5008a2e9a00ec1e1048604b4016801d1d22057433d8549000601546338c6100a2188c0f1405580062b8c6eb8adf18be2ffc1ed8465091201541a3813b08120dfc1b084291d9101460e785350e1a1cb4028405583ce0154090403184863a4408e806d076a059408e8419044607941e9885f006101b60f08f0702bd0136006804d03e900c6070814e8037069c001811d0062006c1fe821100da01cc0f383db0e860d5403b89b504ba0c5c174852c80e7069c039874303d2028c1458c7a80e701dc04c804518f901b60d3811d042207ec03981e70e860d5403689b503a60d1c1048c0480e7319c62f8c6503d20e4a00dc0310006006c0118743025a079c266807304ba13f40068ba880e713f4631401b806201cc00d407780ee050c12e407798ee31e41db82ed05d60c040fe407386ca097400681fd18460c5c5d38529184d006e001836500e6006c63084f703c501ce00d8c5e8063000c08e803100e605ac01187431e5e046c0f281e9037a01bc0a7802f032a1a946a8851680e700c4039807701320a2c6148045862e011403c407780e6107471082c119c501ce001806d09d60d94001815500fe2dda036cddd1bb607a40d9403180060474036816b00461d0c08d81e5037a01bc77e81a3032a2abc2828517006216cc11e8449035e163c35083d31c6e1d3a037c0ad094a02a2036c06d00de0a2c3f3807700f609741d58009164901be3f3807700f6063c5918b8f007e2e32036c06d000601bc039807f838a38c40e486df092204241ba406f899a01ba03dc7e7020633d4029407784ae17bc021407396e6028458e406f81720ab4600406d8006) (q (ReplayFast.packedGroup 6 0xd400182f105c5001601880008007000c000c0010fce00040078005023605ac0ae84d709a2002400880b700260c246fa8c091be608746f84013999e332c5db821d199900460048001000a004c007811b02d6135c04b80ad09a20724002800100ca15041b9806b1ca6070420082af003a1b1c01b8010802700140008eaf001e000400287e700520062007c009001e0014000806503b60774029817b03aa078400984d7003600540de8001000a074413486a303ca06bc095823d017900561ef82270906005200dc00502f60004032801f1476056c1548111025500561178cb680130bc4004401380020014032816b0cf6134406780151e5e0084028400f89a20012004c00509a2000400280650012003c2a04009800a00040328015001100461aa8011004601d400d806110b1002601a801306e6002400880230036081a011cc0d08de303a004c03500120da46074015800200140b5867b004a00aa008c35513b2006c606834317f5003e002800100ca19ec01180cf00a200aa004c541002600d41b98355003601a46e18dc1003a18646df4001800200160e68009007200446ab800f000a1b9c01d4009802200240198c98802302dc00240098872065c002c02f002200141b7802c800b00140808309001100460028006801300140178039002a0024008833f00722f744838b5905f235bc18a8479004d0046002802f007200545ee800b073e03a42678d70801300bc002802d0072011c0088009009635c2008c039001d002601c800c800b00bc0048039005a041c0028011031e2d62004c02f001200460468010801300e4004803d00ae0c2459b402f8072358c5ed825b005e0c2464d403980260bc401a8d5504b62f6a01bcdcb1b9e0ad45b8402f805a3552004cb5900ae2f72002c02d000e001400481571d5900260ae816b0022013c02c83bb009e0a0a002c007005e00247488005076e09b4019402f811a00ba019c25b176100be008825b163100b601a8d57099e356c0f88c98801f0d145ee4005801e00cc6b4801116b6001401780331ad200d46b98d7f06d200b2019c033016e3572019c02f1afe0da41e08d76805f00bc6b9803505e235a2017c3a1001900b61878ca4800b00145f2400f994a00bc6b4808d19fe00b46ae800f00660a4c6b94033805a35745f2808d096e33fa017c0351ae610e40168d5d04aa2f92016cbe5002635cc0468cff00160bda015c16b0cbd00a60a08118804b3cbc01040238002008409f80228043019400f80650042145c31b81a4804305f428b401f84a203d2006c00d0006003400f850d00420c240424021816e003200fc25d09a2007c0068c9d00422f740028b59011a0cd46a480431aea091403881ef06ba19a423b402189a2007c12e801500162f7200fc003001b13340068017004a00ac00f8d131ba607bc010867f03d23624181802e803f00940068017003e152426784cd0052371c68d8aeb15da0cc46f78cc50876071a014c025001a133c0168029002e34441988dc8805300340188025001a0cc401483651cf900b60158025001a007c26781ef0c4a00cc098828f1e3200b2019c01700923442016ccab0716361a015c025001a005c26784cd1bba36fc68a83311bbe32f41c58dca804b00e4006c025099e13440068d55003e143404284d1099e13342a484390582359c0158d6d0066174407783b5047a09642ca8d4701ae03647338037037a051c2b1823b013500ae26784d100be2f6a006c025005a007c286800d07b2036a006c03f099a1344020800d05162f9c1c48be8801b13445d8800d068a0b3c3b483b500563282020c50d021d00fe2688c98805b1334268802505a2357c1ec84e70eb10096268802c803f1344012801f005b355c31584d1099e358c1618d6e803f0094016803f099a13446af83d91ab206045aa8041003e12cc64c404189a2010c0668d60807f1334268803f00821344266803f008a013426684d11af20c5c29285090d9d01361ec83451ebd0116006804197be03445f3403f899a13446c18d77062e0e7436b8e4301022f92016c4d1004a133c6aa802d1ada13442678d69076e13346b58d65007e33e4007840b16ae326c1bc8c55018e0c5429d403f89a2133c6b484cd1ad635940218b5704e23c2c064402d89a200942678d551ad20edc0168bda804b133c26684d1002e00e401f80411a2236fc6e38dc502620ccc0d88c5b1b0e00941bb8315018d01060228039002e346419880411bd9011601c84cd09a2133c01f8045002e34541988ddf099a37741c58cbc808b005c0038039099a1344267803f066201142118dee808b04c419884d1099a133c01c803f002e02fc07883f3062a010463480c716f1010601c84cd09a2133c211803f802e36f46898dcb1ba6374405f8c5d007e0c5418e80c716e100fe00b8d1304fe372a01cc017070a001a01bc1a718aa00441d3825c806735a40158d6c8063005c003402f826213240104025825e2dba00dc3470185005e04f8031004a006c01a8003005e361c3f380170006006c01a8dc903de188c3538c5b015a32e405a8096806300c400d8035002e00cc6d08bed00be32b2019c01700620724729814917f2022c5d94031802e006c01a802f004a00cc01b80cf037a188c0184037804a00bc0198017003600d4311807d174230dc02d8c6c80671f9c03d80ad0066) (ReplayFast.packedGroup 1 0x9001a000400b800700060014098816704b900160008017000e000c002825d001613f4600400586de0012004c25d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24730 : (runProg 6 (evenMask 217) (s24730,get4 s24730 0) p24730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h7 h9 h37 h50 h51 h53 h57 h69 h74 h85 h115 h116 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s24730 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4713,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1400,(R Z5954 u70 70),Z1400,Z1400⟩,⟨Z2241,(R Z6997 u70 70),Z2241,Z2241⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7787,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4931,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1559 96),(R Z6316 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2407 48),(R Z7398 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5183,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,(R Z6664 u116 116),Z1770,Z1770⟩,⟨Z2780,Z7499,Z2780,Z2780⟩,Z3710⟩,⟨⟨(R Z1199 u71 71),Z5451,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u48 Z2038 48),Z6853,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u115 Z3033 115),Z7629,(R u115 Z3033 115),(R u115 Z3033 115)⟩,Z3981⟩⟩,⟨⟨⟨Z160,Z4763,Z160,Z160⟩,⟨(R u32 Z1426 32),(R (R Z6042 u70 70) u77 77),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2285 112),(R Z7021 u70 70),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3326,(R Z7835 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5063,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1601 96),Z6358,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2461 48),(R Z7418 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3555⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5230,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1845,(R Z6724 u70 70),Z1845,Z1845⟩,⟨(R u115 Z2819 115),(R Z7533 u116 116),(R u115 Z2819 115),(R u115 Z2819 115)⟩,Z3773⟩,⟨⟨(R u96 Z1244 96),Z5551,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,(R Z6923 u70 70),Z2083,Z2083⟩,⟨Z3101,Z7704,Z3101,Z3101⟩,Z4197⟩⟩,⟨⟨⟨Z261,Z4817,Z261,Z261⟩,⟨Z1476,(R Z6084 u70 70),Z1476,Z1476⟩,⟨Z2333,Z7309,Z2333,Z2333⟩,Z3388⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5107,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1643 96),Z6436,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2482 112),(R Z7449 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3615⟩,⟨⟨Z1018,Z5265,Z1018,Z1018⟩,⟨(R u37 Z1928 37),(R Z6792 u77 77),(R u37 Z1928 37),(R u37 Z1928 37)⟩,⟨(R Z2888 u116 116),Z7565,(R Z2888 u116 116),(R Z2888 u116 116)⟩,Z3831⟩,⟨⟨(R Z1328 u10 10),Z5727,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2164,(R (R Z6943 u70 70) u77 77),Z2164,Z2164⟩,⟨Z3158,Z7736,Z3158,Z3158⟩,Z4353⟩⟩,⟨⟨⟨(R u7 Z354 7),Z4876,(R u7 Z354 7),(R u7 Z354 7)⟩,⟨(R u32 Z1521 32),(R Z6270 u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2364 48),Z7357,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3443⟩,⟨⟨(R u7 Z739 7),Z5146,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1712,(R Z6546 u116 116),Z1712,Z1712⟩,⟨Z2648,(R (R Z7476 u77 77) u116 116),Z2648,Z2648⟩,Z3651⟩,⟨⟨(R Z1117 u21 21),Z5304,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u37 Z1988 37),Z6829,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R (R Z2993 u114 114) u121 121),Z7596,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3869⟩,⟨⟨(R u74 Z1353 74),Z5813,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2209,(R Z6966 u70 70),Z2209,Z2209⟩,⟨Z3222,Z7760,Z3222,Z3222⟩,Z4569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1406,Z5978,Z1406,Z1406⟩,⟨(R u48 Z2253 48),(R Z7002 u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7793,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z519,Z4947,Z519,Z519⟩,⟨Z1572,(R Z6330 u77 77),Z1572,Z1572⟩,⟨(R u112 Z2429 112),(R Z7404 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3505⟩,⟨⟨Z897,Z5197,Z897,Z897⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6680,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2785 u114 114) u117 117),Z7515,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3756⟩,⟨⟨(R u32 Z1215 32),Z5481,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),Z6865,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u115 Z3043 115),Z7690,(R u115 Z3043 115),(R u115 Z3043 115)⟩,Z4017⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4774,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1440 96),(R Z6050 u70 70),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u37 Z2300 37),(R Z7029 u70 70),(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3333,Z7845,Z3333,Z3333⟩⟩,⟨⟨Z590,Z5067,Z590,Z590⟩,⟨(R u96 Z1605 96),Z6366,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2466 48),(R Z7422 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3564⟩,⟨⟨(R u115 Z980 115),Z5247,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1859,(R Z6729 u70 70),Z1859,Z1859⟩,⟨Z2823,Z7537,Z2823,Z2823⟩,Z3799⟩,⟨⟨Z1255,Z5565,Z1255,Z1255⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6928 u70 70),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3108,Z7717,Z3108,Z3108⟩,Z4221⟩⟩,⟨⟨⟨Z267,Z4843,Z267,Z267⟩,⟨(R Z1488 u21 21),(R Z6094 u70 70),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R (R Z2346 u77 77) u101 101),Z7315,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3399⟩,⟨⟨Z679,Z5122,Z679,Z679⟩,⟨(R u96 Z1647 96),Z6494,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2487 112),(R Z7454 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3619⟩,⟨⟨Z1029,Z5271,Z1029,Z1029⟩,⟨Z1943,Z6797,Z1943,Z1943⟩,⟨Z2946,Z7581,Z2946,Z2946⟩,Z3847⟩,⟨⟨Z1335,Z5738,Z1335,Z1335⟩,⟨(R u74 Z2171 74),(R Z6948 u70 70),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3180,Z7740,Z3180,Z3180⟩,Z4397⟩⟩,⟨⟨⟨Z398,Z4892,Z398,Z398⟩,⟨(R u32 Z1531 32),Z6282,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2378 112),Z7361,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3449⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5160,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨Z1730,Z6554,Z1730,Z1730⟩,⟨Z2734,(R Z7482 u77 77),Z2734,Z2734⟩,Z3666⟩,⟨⟨(R u85 Z1126 85),Z5309,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 (R u7 Z1993 7) 37),Z6836,(R u37 (R u7 Z1993 7) 37),(R u37 (R u7 Z1993 7) 37)⟩,⟨Z2999,Z7602,Z2999,Z2999⟩,Z3875⟩,⟨⟨Z1375,Z5828,Z1375,Z1375⟩,⟨Z2227,(R Z6970 u70 70),Z2227,Z2227⟩,⟨Z3236,Z7765,Z3236,Z3236⟩,Z4613⟩⟩⟩,⟨⟨⟨⟨Z141,Z4740,Z141,Z141⟩,⟨Z1410,Z6002,Z1410,Z1410⟩,⟨(R u48 Z2261 48),(R Z7006 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3318,(R Z7819 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5035,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),(R Z6338 u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2433 112),(R Z7408 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3512⟩,⟨⟨Z920,Z5213,Z920,Z920⟩,⟨(R u115 Z1808 115),Z6700,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2796,Z7522,Z2796,Z2796⟩,Z3761⟩,⟨⟨(R u32 Z1221 32),Z5488,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),Z6877,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3052,Z7694,Z3052,Z3052⟩,Z4101⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4779,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1450 96),(R Z6062 u70 70),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u37 Z2306 37),(R Z7293 u77 77),(R u37 Z2306 37),(R u37 Z2306 37)⟩,Z3351⟩,⟨⟨(R u74 Z595 74),Z5071,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1624,Z6398,Z1624,Z1624⟩,⟨(R u112 Z2474 112),(R (R Z7438 u77 77) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3577⟩,⟨⟨Z993,Z5256,Z993,Z993⟩,⟨(R Z1870 u116 116),Z6769,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2837 u117 117),Z7550,(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z3818⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5624,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6933 u70 70) u77 77),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7722 u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4241⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4851,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u85 Z1501 85),(R Z6234 u77 77),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2350 48),Z7319,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3428⟩,⟨⟨(R Z697 u10 10),Z5135,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1651 96),(R Z6512 u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u115 (R u113 Z2614 113) 115),(R Z7458 u77 77),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3635⟩,⟨⟨(R Z1041 u116 116),Z5287,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1971 u101 101),Z6805,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7585,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3855⟩,⟨⟨(R u74 Z1339 74),Z5746,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2183,(R Z6955 u70 70),Z2183,Z2183⟩,⟨Z3189,Z7751,Z3189,Z3189⟩,Z4449⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4905,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u32 Z1535 32),(R Z6295 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2388 112),Z7367,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3456⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5167,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6574,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2754,(R Z7487 u77 77),Z2754,Z2754⟩,Z3697⟩,⟨⟨Z1148,Z5368,Z1148,Z1148⟩,⟨(R (R Z2025 u71 71) u101 101),Z6841,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z3018,Z7614,Z3018,Z3018⟩,Z3880⟩,⟨⟨Z1382,Z5836,Z1382,Z1382⟩,⟨Z2231,(R (R Z6986 u70 70) u116 116),Z2231,Z2231⟩,⟨Z3251,(R Z7776 u116 116),Z3251,Z3251⟩,Z4633⟩⟩⟩,⟨⟨⟨⟨Z156,Z4752,Z156,Z156⟩,⟨(R u32 Z1418 32),Z6022,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2274 112),(R Z7017 u70 70),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3322,Z7827,Z3322,Z3322⟩⟩,⟨⟨Z557,Z5059,Z557,Z557⟩,⟨(R u32 Z1581 32),Z6349,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2437 112),(R Z7413 u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3536⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5224,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1822,(R Z6718 u70 70),Z1822,Z1822⟩,⟨(R (R Z2809 u51 51) u53 53),Z7528,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3765⟩,⟨⟨(R u96 Z1236 96),Z5513,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),(R Z6918 u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3075,(R Z7699 u116 116),Z3075,Z3075⟩,Z4153⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4791,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1457 96),(R Z6074 u70 70),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u37 Z2313 37),(R (R Z7301 u77 77) u116 116),(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3372⟩,⟨⟨Z622,Z5091,Z622,Z622⟩,⟨(R u32 Z1633 32),Z6422,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2478 112),(R Z7444 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3594⟩,⟨⟨Z1011,Z5261,Z1011,Z1011⟩,⟨(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R Z6782 u77 77),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53)⟩,⟨Z2864,Z7559,Z2864,Z2864⟩,Z3824⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5712,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2150,(R (R Z6939 u70 70) u77 77),Z2150,Z2150⟩,⟨(R (R Z3153 u117 117) u121 121),Z7728,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z4293⟩⟩,⟨⟨⟨(R u7 (R (R Z322 u3 3) u5 5) 7),Z4868,(R u7 (R (R Z322 u3 3) u5 5) 7),(R u7 (R (R Z322 u3 3) u5 5) 7)⟩,⟨(R u85 Z1510 85),Z6250,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2360 48),Z7344,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3434⟩,⟨⟨(R u7 Z735 7),Z5141,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u96 Z1655 96),Z6518,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R u115 Z2626 115) u116 116),(R Z7470 u77 77),(R (R u115 Z2626 115) u116 116),(R (R u115 Z2626 115) u116 116)⟩,Z3644⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z5293,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨(R (R Z1975 u70 70) u101 101),Z6811,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2984,(R Z7591 u116 116),Z2984,Z2984⟩,Z3861⟩,⟨⟨(R u74 Z1343 74),Z5792,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2203,(R Z6961 u70 70),Z2203,Z2203⟩,⟨Z3207,(R Z7755 u116 116),Z3207,Z3207⟩,Z4517⟩⟩,⟨⟨⟨(R u74 Z504 74),Z4916,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1549 96),(R Z6312 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2402 48),(R Z7385 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3489⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5173,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6588,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7492,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3704⟩,⟨⟨(R u85 Z1178 85),Z5425,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z2029 u71 71) u101 101),Z6847,(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7621 u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3884⟩,⟨⟨Z1394,Z5869,Z1394,Z1394⟩,⟨Z2237,(R Z6991 u70 70),Z2237,Z2237⟩,⟨Z3260,Z7780,Z3260,Z3260⟩,Z4693⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z4717,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨Z1401,Z5966,Z1401,Z1401⟩,⟨Z2242,(R Z6998 u70 70),Z2242,Z2242⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7790,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4932,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1560 96),(R Z6322 u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2409 48),(R Z7400 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5184,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6670 u116 116),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R Z2781 u114 114) u117 117),Z7500,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3713⟩,⟨⟨Z1201,Z5459,Z1201,Z1201⟩,⟨(R u48 Z2039 48),Z6854,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u115 Z3034 115),Z7630,(R u115 Z3034 115),(R u115 Z3034 115)⟩,Z3989⟩⟩,⟨⟨⟨Z161,Z4768,Z161,Z161⟩,⟨(R u32 Z1430 32),(R (R Z6044 u70 70) u77 77),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2286 112),(R (R Z7022 u70 70) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3327,(R Z7836 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5064,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1602 96),Z6359,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2462 48),(R Z7419 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3559⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5231,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1848,(R (R Z6725 u70 70) u116 116),Z1848,Z1848⟩,⟨(R u115 Z2820 115),Z7534,(R u115 Z2820 115),(R u115 Z2820 115)⟩,Z3774⟩,⟨⟨(R u96 Z1245 96),Z5561,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,(R Z6925 u70 70),Z2084,Z2084⟩,⟨(R Z3103 u116 116),(R Z7712 u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩,Z4205⟩⟩,⟨⟨⟨Z262,Z4818,Z262,Z262⟩,⟨Z1482,(R Z6086 u70 70),Z1482,Z1482⟩,⟨(R (R Z2343 u77 77) u101 101),Z7310,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3394⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5110,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1644 96),Z6438,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2483 112),(R Z7450 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3616⟩,⟨⟨Z1021,Z5266,Z1021,Z1021⟩,⟨(R u37 Z1930 37),Z6793,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2890,Z7566,Z2890,Z2890⟩,Z3832⟩,⟨⟨(R Z1330 u10 10),Z5728,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2166 74),(R (R Z6944 u70 70) u77 77),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3163,Z7737,Z3163,Z3163⟩,Z4361⟩⟩,⟨⟨⟨(R u7 Z357 7),Z4878,(R u7 Z357 7),(R u7 Z357 7)⟩,⟨(R u32 Z1522 32),(R Z6272 u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2375 112),Z7358,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3445⟩,⟨⟨Z740,Z5147,Z740,Z740⟩,⟨Z1723,(R Z6547 u116 116),Z1723,Z1723⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7477 u77 77) u116 116),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3661⟩,⟨⟨(R Z1119 u21 21),Z5305,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u37 Z1989 37),Z6830,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R (R Z2994 u114 114) u121 121),Z7598,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z3871⟩,⟨⟨Z1355,Z5815,Z1355,Z1355⟩,⟨Z2217,(R Z6967 u70 70),Z2217,Z2217⟩,⟨Z3233,Z7761,Z3233,Z3233⟩,Z4589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4734,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1407,Z5986,Z1407,Z1407⟩,⟨(R u48 Z2254 48),(R (R Z7003 u70 70) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7795,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z522,Z5004,Z522,Z522⟩,⟨(R u32 Z1573 32),(R Z6332 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2430 112),(R (R Z7405 u77 77) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3506⟩,⟨⟨(R Z906 u50 50),Z5203,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1796,Z6686,Z1796,Z1796⟩,⟨(R Z2786 u114 114),Z7518,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3758⟩,⟨⟨(R u32 Z1216 32),Z5482,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2048 48),Z6867,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3044,(R Z7691 u116 116),Z3044,Z3044⟩,Z4025⟩⟩,⟨⟨⟨Z185,Z4775,Z185,Z185⟩,⟨(R u96 Z1444 96),(R Z6052 u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2302,(R Z7030 u70 70),Z2302,Z2302⟩,⟨Z3335,Z7848,Z3335,Z3335⟩⟩,⟨⟨(R Z591 u10 10),Z5068,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1606 96),Z6374,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2471 48),(R Z7434 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3572⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5250,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R Z1865 u116 116),(R Z6730 u70 70),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u115 Z2830 115),Z7538,(R u115 Z2830 115),(R u115 Z2830 115)⟩,Z3800⟩,⟨⟨(R Z1275 u9 9),Z5566,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2110,(R Z6930 u70 70),Z2110,Z2110⟩,⟨Z3109,(R Z7718 u116 116),Z3109,Z3109⟩,Z4229⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4846,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1490 u21 21),(R Z6096 u70 70),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R (R Z2347 u77 77) u101 101),Z7316,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3424⟩,⟨⟨Z680,Z5127,Z680,Z680⟩,⟨(R u96 Z1648 96),Z6498,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z7455 u77 77) u116 116),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3620⟩,⟨⟨Z1036,Z5272,Z1036,Z1036⟩,⟨Z1950,Z6799,Z1950,Z1950⟩,⟨Z2958,(R Z7582 u116 116),Z2958,Z2958⟩,Z3848⟩,⟨⟨(R u74 Z1336 74),Z5743,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u74 Z2172 74),(R Z6949 u70 70),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3181,(R Z7748 u116 116),Z3181,Z3181⟩,Z4401⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z4893,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨(R u32 Z1532 32),Z6286,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2385 112),Z7363,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3452⟩,⟨⟨(R Z773 u77 77),Z5163,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6561,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2748,(R Z7484 u77 77),Z2748,Z2748⟩,Z3668⟩,⟨⟨(R u85 Z1128 85),Z5310,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u7 Z1996 7),Z6837,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3005,Z7603,Z3005,Z3005⟩,Z3876⟩,⟨⟨Z1376,Z5830,Z1376,Z1376⟩,⟨Z2228,(R Z6982 u70 70),Z2228,Z2228⟩,⟨Z3248,Z7766,Z3248,Z3248⟩,Z4617⟩⟩⟩,⟨⟨⟨⟨Z152,Z4745,Z152,Z152⟩,⟨Z1411,(R Z6006 u116 116),Z1411,Z1411⟩,⟨Z2266,(R Z7007 u70 70),Z2266,Z2266⟩,⟨Z3319,(R Z7821 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5045,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),(R Z6342 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2434 112),(R Z7409 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3527⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5217,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6715 u70 70),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2797,Z7524,Z2797,Z2797⟩,Z3762⟩,⟨⟨(R u96 Z1229 96),Z5497,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),Z6880,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3054,Z7695,Z3054,Z3054⟩,Z4113⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4780,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1451 96),(R Z6064 u70 70),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u37 Z2309 37),(R Z7294 u77 77),(R u37 Z2309 37),(R u37 Z2309 37)⟩,Z3352⟩,⟨⟨(R u74 Z605 74),Z5072,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1628 32),Z6406,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2475 112),(R Z7440 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3579⟩,⟨⟨Z999,Z5258,Z999,Z999⟩,⟨(R u37 Z1873 37),Z6777,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2840,Z7551,Z2840,Z2840⟩,Z3820⟩,⟨⟨Z1281,Z5658,Z1281,Z1281⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6935 u70 70) u77 77),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3135,Z7723,Z3135,Z3135⟩,Z4245⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4854,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u85 Z1503 85),Z6238,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2351 48),Z7322,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3430⟩,⟨⟨(R u74 Z716 74),Z5138,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1652 96),Z6514,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u115 (R u113 Z2615 113) 115),(R Z7459 u77 77),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,Z3639⟩,⟨⟨(R u85 Z1070 85),Z5288,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1972 u70 70) u101 101),Z6807,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7586,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3856⟩,⟨⟨Z1340,Z5760,Z1340,Z1340⟩,⟨Z2189,(R Z6957 u70 70),Z2189,Z2189⟩,⟨Z3190,Z7752,Z3190,Z3190⟩,Z4481⟩⟩,⟨⟨⟨(R Z405 u70 70),Z4909,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1546 96),(R Z6298 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2389 112),Z7368,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3458⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5170,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1749,(R Z6578 u116 116),Z1749,Z1749⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7488 u77 77),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3699⟩,⟨⟨(R u7 Z1167 7),Z5389,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R (R Z2026 u71 71) u101 101),Z6843,(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7615,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3881⟩,⟨⟨Z1388,Z5841,Z1388,Z1388⟩,⟨Z2233,(R Z6987 u70 70),Z2233,Z2233⟩,⟨Z3252,Z7777,Z3252,Z3252⟩,Z4637⟩⟩⟩,⟨⟨⟨⟨Z157,Z4757,Z157,Z157⟩,⟨(R u32 Z1419 32),Z6026,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2275 112),(R Z7018 u70 70),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3323,Z7828,Z3323,Z3323⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5060,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1582 32),Z6350,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2453,(R Z7414 u77 77),Z2453,Z2453⟩,Z3538⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5225,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1826,(R Z6720 u70 70),Z1826,Z1826⟩,⟨(R (R Z2810 u51 51) u53 53),Z7529,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3767⟩,⟨⟨(R u96 Z1238 96),Z5534,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),(R Z6919 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3077,Z7700,Z3077,Z3077⟩,Z4157⟩⟩,⟨⟨⟨Z258,Z4794,Z258,Z258⟩,⟨(R u96 Z1458 96),(R Z6076 u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2314,(R Z7305 u77 77),Z2314,Z2314⟩,Z3375⟩,⟨⟨Z628,Z5097,Z628,Z628⟩,⟨(R u32 Z1636 32),(R Z6426 u116 116),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2479 112),(R Z7446 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3595⟩,⟨⟨Z1015,Z5262,Z1015,Z1015⟩,⟨(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R Z6783 u77 77),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53)⟩,⟨Z2865,Z7562,Z2865,Z2865⟩,Z3826⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5717,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R Z2160 u10 10),(R (R (R Z6940 u70 70) u77 77) u116 116),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R Z3154 u121 121),Z7729,(R Z3154 u121 121),(R Z3154 u121 121)⟩,Z4333⟩⟩,⟨⟨⟨(R u7 (R (R Z323 u3 3) u5 5) 7),Z4871,(R u7 (R (R Z323 u3 3) u5 5) 7),(R u7 (R (R Z323 u3 3) u5 5) 7)⟩,⟨(R Z1515 u77 77),Z6254,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2361 48),Z7353,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3436⟩,⟨⟨Z736,Z5143,Z736,Z736⟩,⟨(R u96 Z1656 96),Z6526,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2645,(R Z7472 u77 77),Z2645,Z2645⟩,Z3645⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5298,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1976 u70 70),Z6815,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2985,Z7593,Z2985,Z2985⟩,Z3864⟩,⟨⟨(R u74 Z1347 74),Z5794,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2204,(R Z6962 u70 70),Z2204,Z2204⟩,⟨Z3208,(R Z7756 u116 116),Z3208,Z3208⟩,Z4521⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4921,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1556 96),(R Z6313 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2403 48),(R Z7386 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3493⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5178,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6600,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2774,Z7494,Z2774,Z2774⟩,Z3706⟩,⟨⟨(R u85 Z1185 85),Z5427,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2030,(R Z6850 u116 116),Z2030,Z2030⟩,⟨(R u115 Z3030 115),Z7623,(R u115 Z3030 115),(R u115 Z3030 115)⟩,Z3885⟩,⟨⟨Z1396,Z5871,Z1396,Z1396⟩,⟨Z2238,(R Z6992 u70 70),Z2238,Z2238⟩,⟨Z3261,Z7781,Z3261,Z3261⟩,Z4697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4721,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1402,(R Z5970 u77 77),Z1402,Z1402⟩,⟨(R u48 Z2243 48),(R Z6999 u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7791,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z512,Z4935,Z512,Z512⟩,⟨(R u96 Z1561 96),(R Z6324 u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2411 48),(R Z7401 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3501⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5185,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6672 u116 116),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2782 u114 114) u117 117),Z7512,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3715⟩,⟨⟨(R u32 Z1209 32),Z5473,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2041 48),Z6855,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3035,Z7631,Z3035,Z3035⟩,Z3993⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4769,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u32 Z1431 32),(R Z6046 u70 70),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2287 112),(R (R Z7023 u70 70) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3328,(R Z7842 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z565,Z5065,Z565,Z565⟩,⟨(R u96 Z1603 96),Z6360,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2463 48),(R Z7420 u77 77),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3560⟩,⟨⟨Z967,Z5236,Z967,Z967⟩,⟨Z1851,(R Z6726 u70 70),Z1851,Z1851⟩,⟨Z2821,Z7535,Z2821,Z2821⟩,Z3793⟩,⟨⟨(R u96 Z1247 96),Z5563,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6926 u70 70) u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3104 u116 116),Z7713,(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z4209⟩⟩,⟨⟨⟨Z263,Z4821,Z263,Z263⟩,⟨Z1485,(R Z6088 u70 70),Z1485,Z1485⟩,⟨(R Z2344 u77 77),Z7311,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3395⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5113,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1645 96),Z6442,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2484 112),(R Z7451 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3617⟩,⟨⟨Z1023,Z5267,Z1023,Z1023⟩,⟨(R u37 Z1931 37),Z6795,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R Z2891 u116 116),Z7578,(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z3842⟩,⟨⟨(R Z1331 u10 10),Z5729,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u74 Z2169 74),(R (R Z6945 u70 70) u77 77),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3175,Z7738,Z3175,Z3175⟩,Z4385⟩⟩,⟨⟨⟨(R u7 Z359 7),Z4879,(R u7 Z359 7),(R u7 Z359 7)⟩,⟨(R u32 Z1523 32),Z6274,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2376 112),Z7359,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3446⟩,⟨⟨Z747,Z5152,Z747,Z747⟩,⟨Z1725,Z6550,Z1725,Z1725⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7478 u77 77) u116 116),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3663⟩,⟨⟨(R u85 Z1122 85),Z5306,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 (R u7 Z1990 7) 37),Z6832,(R u37 (R u7 Z1990 7) 37),(R u37 (R u7 Z1990 7) 37)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7599 u116 116),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z3873⟩,⟨⟨Z1360,Z5816,Z1360,Z1360⟩,⟨Z2219,(R Z6968 u70 70),Z2219,Z2219⟩,⟨Z3234,Z7763,Z3234,Z3234⟩,Z4601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1408,Z5990,Z1408,Z1408⟩,⟨(R u48 Z2255 48),(R Z7004 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7796,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z531,Z5007,Z531,Z531⟩,⟨(R u32 Z1574 32),(R Z6334 u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2431 112),(R Z7406 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3508⟩,⟨⟨(R Z907 u50 50),Z5210,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u115 Z1797 115),Z6688,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨Z2787,Z7520,Z2787,Z2787⟩,Z3759⟩,⟨⟨(R u32 Z1218 32),Z5483,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),(R Z6869 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u115 Z3045 115),Z7692,(R u115 Z3045 115),(R u115 Z3045 115)⟩,Z4029⟩⟩,⟨⟨⟨Z186,Z4776,Z186,Z186⟩,⟨(R u96 Z1445 96),(R Z6058 u70 70),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u37 Z2303 37),(R Z7031 u70 70),(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3337,Z7851,Z3337,Z3337⟩⟩,⟨⟨(R u74 Z593 74),Z5069,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1607 96),(R Z6378 u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2472 112),(R Z7435 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3574⟩,⟨⟨Z989,Z5252,Z989,Z989⟩,⟨Z1866,Z6766,Z1866,Z1866⟩,⟨(R u115 Z2831 115),(R Z7546 u116 116),(R u115 Z2831 115),(R u115 Z2831 115)⟩,Z3810⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5582,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6931 u70 70),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3115,(R Z7719 u116 116),Z3115,Z3115⟩,Z4233⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4847,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u85 Z1497 85),(R Z6098 u70 70),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2348,Z7317,Z2348,Z2348⟩,Z3425⟩,⟨⟨(R Z694 u10 10),Z5132,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1649 96),Z6506,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u115 (R u113 Z2612 113) 115),(R Z7456 u77 77),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3632⟩,⟨⟨(R Z1037 u116 116),Z5277,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1962,Z6802,Z1962,Z1962⟩,⟨Z2959,Z7583,Z2959,Z2959⟩,Z3852⟩,⟨⟨Z1337,Z5744,Z1337,Z1337⟩,⟨(R u74 Z2180 74),(R Z6950 u70 70),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3182,Z7749,Z3182,Z3182⟩,Z4405⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z4903,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u32 Z1533 32),Z6290,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2386 112),Z7365,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3454⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5164,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6563,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2749,(R Z7485 u77 77),Z2749,Z2749⟩,Z3670⟩,⟨⟨Z1134,Z5312,Z1134,Z1134⟩,⟨(R u7 Z1997 7),Z6838,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3006,Z7604,Z3006,Z3006⟩,Z3878⟩,⟨⟨Z1380,Z5831,Z1380,Z1380⟩,⟨Z2229,(R Z6983 u70 70),Z2229,Z2229⟩,⟨Z3249,Z7767,Z3249,Z3249⟩,Z4625⟩⟩⟩,⟨⟨⟨⟨Z153,Z4746,Z153,Z153⟩,⟨Z1412,Z6016,Z1412,Z1412⟩,⟨(R u112 Z2269 112),(R Z7008 u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3320,(R Z7822 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5057,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),(R Z6346 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2435 112),(R Z7410 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3528⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5220,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1818,(R (R Z6716 u70 70) u77 77),Z1818,Z1818⟩,⟨Z2807,(R Z7525 u116 116),Z2807,Z2807⟩,Z3763⟩,⟨⟨(R u96 Z1232 96),Z5505,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),Z6883,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3055,Z7696,Z3055,Z3055⟩,Z4121⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4782,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1452 96),(R Z6066 u70 70),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u37 Z2310 37),(R Z7297 u77 77),(R u37 Z2310 37),(R u37 Z2310 37)⟩,Z3357⟩,⟨⟨Z616,Z5077,Z616,Z616⟩,⟨(R u32 Z1629 32),Z6410,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2476 112),(R Z7442 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3589⟩,⟨⟨Z1005,Z5259,Z1005,Z1005⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),(R Z6779 u77 77),(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨Z2841,(R Z7553 u116 116),Z2841,Z2841⟩,Z3821⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5674,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2136,(R (R Z6936 u70 70) u77 77),Z2136,Z2136⟩,⟨Z3147,Z7726,Z3147,Z3147⟩,Z4249⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4860,(R u7 Z320 7),(R u7 Z320 7)⟩,⟨Z1505,Z6239,Z1505,Z1505⟩,⟨(R u48 Z2352 48),Z7323,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3432⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5139,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u96 Z1653 96),Z6516,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R Z7460 u77 77),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3641⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5291,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨(R (R Z1973 u70 70) u101 101),Z6808,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7588,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3857⟩,⟨⟨(R u74 Z1341 74),Z5777,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2191,(R Z6958 u70 70),Z2191,Z2191⟩,⟨Z3201,Z7753,Z3201,Z3201⟩,Z4493⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4910,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1547 96),(R Z6306 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2390 112),Z7369,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3460⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5171,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6584,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7490,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3701⟩,⟨⟨(R Z1170 u21 21),Z5394,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2027 u71 71) u101 101),Z6844,(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7617,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3882⟩,⟨⟨Z1389,Z5842,Z1389,Z1389⟩,⟨Z2235,(R Z6988 u70 70),Z2235,Z2235⟩,⟨Z3258,Z7778,Z3258,Z3258⟩,Z4645⟩⟩⟩,⟨⟨⟨⟨Z158,Z4759,Z158,Z158⟩,⟨(R u32 Z1424 32),(R Z6038 u70 70),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2280 112),(R Z7019 u70 70),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3324,Z7829,Z3324,Z3324⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5061,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1599 96),Z6351,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2456 48),(R Z7416 u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3539⟩,⟨⟨Z936,Z5226,Z936,Z936⟩,⟨Z1828,(R Z6721 u70 70),Z1828,Z1828⟩,⟨(R (R Z2813 u51 51) u53 53),Z7530,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3769⟩,⟨⟨(R u96 Z1241 96),Z5537,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),(R Z6921 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3078,Z7701,Z3078,Z3078⟩,Z4169⟩⟩,⟨⟨⟨Z259,Z4808,Z259,Z259⟩,⟨Z1466,(R (R Z6078 u70 70) u116 116),Z1466,Z1466⟩,⟨(R u37 Z2315 37),(R Z7306 u77 77),(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3384⟩,⟨⟨Z634,Z5100,Z634,Z634⟩,⟨(R u32 Z1638 32),Z6432,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2480 112),(R (R Z7447 u77 77) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3613⟩,⟨⟨Z1016,Z5263,Z1016,Z1016⟩,⟨(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R Z6787 u77 77) u116 116),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53)⟩,⟨Z2866,Z7563,Z2866,Z2866⟩,Z3829⟩,⟨⟨Z1307,Z5720,Z1307,Z1307⟩,⟨(R Z2161 u10 10),(R (R Z6941 u70 70) u77 77),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7734,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z4337⟩⟩,⟨⟨⟨(R u7 (R (R Z326 u3 3) u5 5) 7),Z4874,(R u7 (R (R Z326 u3 3) u5 5) 7),(R u7 (R (R Z326 u3 3) u5 5) 7)⟩,⟨Z1519,Z6258,Z1519,Z1519⟩,⟨(R u48 Z2362 48),Z7355,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3437⟩,⟨⟨Z737,Z5144,Z737,Z737⟩,⟨(R u96 Z1657 96),Z6534,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2646,(R Z7473 u77 77),Z2646,Z2646⟩,Z3647⟩,⟨⟨Z1095,Z5301,Z1095,Z1095⟩,⟨Z1977,Z6816,Z1977,Z1977⟩,⟨Z2988,Z7594,Z2988,Z2988⟩,Z3866⟩,⟨⟨(R u74 Z1350 74),Z5801,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2205,(R Z6964 u70 70),Z2205,Z2205⟩,⟨Z3210,(R Z7757 u116 116),Z3210,Z3210⟩,Z4533⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4926,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1557 96),(R Z6314 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2404 48),Z7390,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3495⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5181,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6650,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2775,Z7497,Z2775,Z2775⟩,Z3707⟩,⟨⟨(R u85 Z1187 85),Z5429,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u48 Z2032 48),Z6851,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3031,Z7626,Z3031,Z3031⟩,Z3886⟩,⟨⟨Z1397,(R Z5879 u70 70),Z1397,Z1397⟩,⟨Z2239,(R Z6994 u70 70),Z2239,Z2239⟩,⟨Z3262,(R Z7785 u116 116),Z3262,Z3262⟩,Z4701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4729,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1403,Z5974,Z1403,Z1403⟩,⟨(R u48 Z2249 48),(R Z7000 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7792,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z518,Z4941,Z518,Z518⟩,⟨Z1570,(R (R Z6326 u77 77) u116 116),Z1570,Z1570⟩,⟨(R u112 Z2428 112),(R Z7402 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3503⟩,⟨⟨Z883,Z5186,Z883,Z883⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6676,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2783 u114 114) u117 117),Z7513,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3732⟩,⟨⟨(R u32 Z1210 32),Z5480,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),Z6864,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u115 Z3042 115),Z7688,(R u115 Z3042 115),(R u115 Z3042 115)⟩,Z4013⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4773,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1432 32),(R Z6048 u70 70),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2295,(R Z7028 u70 70),Z2295,Z2295⟩,⟨Z3331,Z7844,Z3331,Z3331⟩⟩,⟨⟨(R Z588 u10 10),Z5066,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1604 96),Z6362,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2465 48),(R Z7421 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3561⟩,⟨⟨(R u115 Z971 115),Z5242,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1857,(R Z6727 u70 70),Z1857,Z1857⟩,⟨Z2822,Z7536,Z2822,Z2822⟩,Z3794⟩,⟨⟨Z1254,Z5564,Z1254,Z1254⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6927 u70 70),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3105,Z7714,Z3105,Z3105⟩,Z4217⟩⟩,⟨⟨⟨Z265,Z4830,Z265,Z265⟩,⟨(R Z1487 u21 21),(R Z6090 u70 70),(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R (R Z2345 u77 77) u101 101),Z7313,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3397⟩,⟨⟨Z671,Z5116,Z671,Z671⟩,⟨(R u96 Z1646 96),Z6446,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2485 112),(R Z7452 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3618⟩,⟨⟨Z1027,Z5269,Z1027,Z1027⟩,⟨(R u37 Z1934 37),Z6796,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R Z2892 u116 116),Z7579,(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3843⟩,⟨⟨(R Z1333 u10 10),Z5733,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2170,(R Z6946 u70 70),Z2170,Z2170⟩,⟨Z3179,Z7739,Z3179,Z3179⟩,Z4389⟩⟩,⟨⟨⟨Z379,Z4882,Z379,Z379⟩,⟨(R u32 Z1530 32),Z6278,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2377 112),Z7360,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3447⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5157,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨Z1727,Z6552,Z1727,Z1727⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7481 u77 77),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3665⟩,⟨⟨(R u85 Z1125 85),Z5308,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 (R u7 Z1992 7) 37),(R Z6833 u116 116),(R u37 (R u7 Z1992 7) 37),(R u37 (R u7 Z1992 7) 37)⟩,⟨(R (R Z2997 u114 114) u121 121),Z7600,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z3874⟩,⟨⟨Z1374,Z5817,Z1374,Z1374⟩,⟨Z2226,(R Z6969 u70 70),Z2226,Z2226⟩,⟨Z3235,Z7764,Z3235,Z3235⟩,Z4605⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1409,Z5994,Z1409,Z1409⟩,⟨(R u48 Z2260 48),(R Z7005 u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3317,(R Z7818 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5028,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),(R Z6336 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2432 112),(R Z7407 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3510⟩,⟨⟨(R Z908 u50 50),Z5211,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u115 Z1799 115),Z6698,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨Z2795,Z7521,Z2795,Z2795⟩,Z3760⟩,⟨⟨(R u32 Z1219 32),Z5486,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),(R Z6871 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3048 u121 121),Z7693,(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z4045⟩⟩,⟨⟨⟨Z187,Z4778,Z187,Z187⟩,⟨(R u96 Z1446 96),(R Z6060 u70 70),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2305,(R Z7032 u70 70),Z2305,Z2305⟩,Z3339⟩,⟨⟨(R u74 Z594 74),Z5070,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1608 96),Z6384,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2473 112),(R Z7437 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3575⟩,⟨⟨Z992,Z5253,Z992,Z992⟩,⟨(R Z1869 u116 116),Z6768,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2833,Z7548,Z2833,Z2833⟩,Z3816⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5603,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z6932 u70 70) u77 77),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3121,(R Z7720 u116 116),Z3121,Z3121⟩,Z4237⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4850,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1499,(R Z6100 u70 70),Z1499,Z1499⟩,⟨(R u48 Z2349 48),Z7318,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3427⟩,⟨⟨Z695,Z5133,Z695,Z695⟩,⟨(R u96 Z1650 96),(R Z6510 u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u115 (R u113 Z2613 113) 115),(R Z7457 u77 77),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,Z3633⟩,⟨⟨(R Z1040 u116 116),Z5280,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1967,Z6804,Z1967,Z1967⟩,⟨Z2962,Z7584,Z2962,Z2962⟩,Z3854⟩,⟨⟨Z1338,Z5745,Z1338,Z1338⟩,⟨(R u74 Z2182 74),(R Z6952 u70 70),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3184,Z7750,Z3184,Z3184⟩,Z4417⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z4904,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u32 Z1534 32),(R Z6294 u77 77),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2387 112),Z7366,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3455⟩,⟨⟨Z777,Z5165,Z777,Z777⟩,⟨(R (R Z1736 u33 33) u50 50),Z6566,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2750,(R Z7486 u77 77),Z2750,Z2750⟩,Z3675⟩,⟨⟨(R Z1147 u70 70),Z5355,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2020,Z6839,Z2020,Z2020⟩,⟨Z3009,(R Z7612 u116 116),Z3009,Z3009⟩,Z3879⟩,⟨⟨Z1381,Z5834,Z1381,Z1381⟩,⟨Z2230,(R Z6985 u70 70),Z2230,Z2230⟩,⟨Z3250,Z7768,Z3250,Z3250⟩,Z4629⟩⟩⟩,⟨⟨⟨⟨Z154,Z4751,Z154,Z154⟩,⟨Z1413,Z6018,Z1413,Z1413⟩,⟨(R u112 Z2273 112),(R (R Z7016 u70 70) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3321,Z7825,Z3321,Z3321⟩⟩,⟨⟨Z544,Z5058,Z544,Z544⟩,⟨(R u32 Z1580 32),(R Z6348 u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2436 112),(R Z7412 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3533⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5223,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1821,(R Z6717 u70 70),Z1821,Z1821⟩,⟨(R (R Z2808 u51 51) u53 53),Z7527,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3764⟩,⟨⟨(R u96 Z1235 96),Z5508,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),(R (R Z6917 u70 70) u77 77),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3060,Z7698,Z3060,Z3060⟩,Z4129⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4788,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1456 96),(R Z6068 u70 70),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u37 Z2312 37),(R Z7298 u77 77),(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3359⟩,⟨⟨Z621,Z5083,Z621,Z621⟩,⟨(R u32 Z1632 32),Z6414,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2477 112),(R Z7443 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3591⟩,⟨⟨Z1010,Z5260,Z1010,Z1010⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),(R Z6780 u77 77),(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨Z2852,(R Z7556 u116 116),Z2852,Z2852⟩,Z3823⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5687,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2144,(R (R Z6937 u70 70) u77 77),Z2144,Z2144⟩,⟨(R (R Z3152 u117 117) u121 121),Z7727,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z4281⟩⟩,⟨⟨⟨(R u7 (R (R Z321 u3 3) u5 5) 7),Z4862,(R u7 (R (R Z321 u3 3) u5 5) 7),(R u7 (R (R Z321 u3 3) u5 5) 7)⟩,⟨(R u85 Z1507 85),Z6242,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2359 48),Z7343,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3433⟩,⟨⟨Z724,Z5140,Z724,Z724⟩,⟨(R u96 Z1654 96),Z6517,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u115 (R u113 Z2617 113) 115),(R (R Z7468 u77 77) u116 116),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,Z3642⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5292,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R (R Z1974 u70 70) u101 101),Z6809,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7590,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3860⟩,⟨⟨Z1342,Z5791,Z1342,Z1342⟩,⟨Z2192,(R Z6960 u70 70),Z2192,Z2192⟩,⟨Z3206,(R Z7754 u116 116),Z3206,Z3206⟩,Z4505⟩⟩,⟨⟨⟨(R u74 Z501 74),Z4915,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1548 96),(R Z6310 u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2401,(R Z7383 u116 116),Z2401,Z2401⟩,Z3488⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5172,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6586,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7491,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3703⟩,⟨⟨(R u85 Z1175 85),Z5397,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2028 u71 71),Z6846,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7620 u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3883⟩,⟨⟨Z1390,Z5862,Z1390,Z1390⟩,⟨Z2236,(R Z6990 u70 70),Z2236,Z2236⟩,⟨Z3259,Z7779,Z3259,Z3259⟩,Z4673⟩⟩⟩,⟨⟨⟨⟨Z159,Z4760,Z159,Z159⟩,⟨(R u32 Z1425 32),(R Z6040 u70 70),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2281 112),(R Z7020 u70 70),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3325,Z7830,Z3325,Z3325⟩⟩,⟨⟨(R Z561 u73 73),Z5062,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1600 96),Z6357,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2457 48),(R (R Z7417 u77 77) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3553⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5227,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1834,(R Z6722 u70 70),Z1834,Z1834⟩,⟨(R u115 Z2818 115),Z7532,(R u115 Z2818 115),(R u115 Z2818 115)⟩,Z3771⟩,⟨⟨(R u96 Z1242 96),Z5543,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),(R Z6922 u70 70),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3081,Z7703,Z3081,Z3081⟩,Z4181⟩⟩,⟨⟨⟨Z260,Z4816,Z260,Z260⟩,⟨Z1472,(R Z6082 u70 70),Z1472,Z1472⟩,⟨Z2327,Z7307,Z2327,Z2327⟩,Z3385⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5104,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1642 32),Z6433,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2481 112),(R Z7448 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3614⟩,⟨⟨Z1017,Z5264,Z1017,Z1017⟩,⟨Z1924,(R Z6791 u77 77),Z1924,Z1924⟩,⟨Z2870,Z7564,Z2870,Z2870⟩,Z3830⟩,⟨⟨Z1316,Z5724,Z1316,Z1316⟩,⟨(R Z2162 u10 10),(R (R Z6942 u70 70) u77 77),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7735 u116 116),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z4349⟩⟩,⟨⟨⟨Z353,Z4875,Z353,Z353⟩,⟨(R u32 Z1520 32),Z6266,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2363 48),(R Z7356 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3439⟩,⟨⟨(R u7 Z738 7),Z5145,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u96 Z1658 96),(R Z6545 u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2647,(R (R Z7475 u77 77) u116 116),Z2647,Z2647⟩,Z3649⟩,⟨⟨(R Z1116 u21 21),Z5303,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u37 (R u7 Z1981 7) 37),Z6817,(R u37 (R u7 Z1981 7) 37),(R u37 (R u7 Z1981 7) 37)⟩,⟨Z2991,Z7595,Z2991,Z2991⟩,Z3868⟩,⟨⟨(R u74 Z1352 74),Z5810,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2206,(R (R Z6965 u70 70) u116 116),Z2206,Z2206⟩,⟨Z3211,(R Z7758 u116 116),Z3211,Z3211⟩,Z4557⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4927,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1558 96),(R Z6315 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2405 48),Z7397,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3496⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5182,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,(R Z6656 u116 116),Z1765,Z1765⟩,⟨Z2776,Z7498,Z2776,Z2776⟩,Z3708⟩,⟨⟨(R u85 Z1189 85),Z5443,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u48 Z2035 48),Z6852,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3032,Z7627,Z3032,Z3032⟩,Z3977⟩,⟨⟨Z1398,(R Z5895 u77 77),Z1398,Z1398⟩,⟨Z2240,(R (R Z6995 u70 70) u116 116),Z2240,Z2240⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7786 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4705⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24730 ok24730)
