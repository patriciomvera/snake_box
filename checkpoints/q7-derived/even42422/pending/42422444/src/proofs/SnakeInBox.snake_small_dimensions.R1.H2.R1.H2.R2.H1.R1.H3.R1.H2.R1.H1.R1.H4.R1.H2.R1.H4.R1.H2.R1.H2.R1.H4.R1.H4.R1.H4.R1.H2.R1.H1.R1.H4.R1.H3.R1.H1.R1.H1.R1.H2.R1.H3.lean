import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s30640 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3522845) (lf 2113540) (lf 2113540)) (node (lf 1319069) (lf 9298122862643030704144) (lf 1319069) (lf 1319069)) (node (lf 1613893) (lf 7600959377255090946100) (lf 1613893) (lf 1613893)) (node (lf 1056857) (lf 108861181181966) (lf 1056857) (lf 1056857))) (node (node (lf 42333143965709) (lf 3490133) (lf 42333143965709) (lf 42333143965709)) (node (lf 102266259734666) (lf 7895918118056491204636) (lf 102266259734666) (lf 102266259734666)) (node (lf 120410416455883) (lf 882782501436162060) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 7231871364596804927524) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 900827138058944536) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 8043591150937750011934) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092016033906830) (lf 13153894433) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980582613) (lf 8781695123058330501190) (lf 16980582613) (lf 16980582613))) (node (node (lf 50031738740763) (lf 6420151563962208682000) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107771) (lf 7896161319033439420456) (lf 8389107771) (lf 8389107771)) (node (lf 6241869851) (lf 7305658325498614562824) (lf 6241869851) (lf 6241869851)) (lf 17114816703))) (node (node (node (lf 4630683653) (lf 3457321) (lf 4630683653) (lf 4630683653)) (node (lf 1324087980348211239) (lf 8855148807692109463576) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 47834058006599) (lf 9371900852629469298742) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105553) (lf 84672327663636) (lf 2105553) (lf 2105553))) (node (node (lf 918828892453707914) (lf 3178861) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 15906250925) (lf 6862999529118679597084) (lf 15906250925) (lf 15906250925)) (node (lf 100344827939109294114897932) (lf 17248190484) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135039063399415980) (lf 8781541981979301953572) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 954862087250813074) (lf 927848736225869854) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1499191) (lf 7896107270340352737310) (lf 1499191) (lf 1499191)) (node (lf 16174948497) (lf 17248927854) (lf 16174948497) (lf 16174948497)) (lf 17114652855)) (node (node (lf 8043618171440365453450) (lf 7379409277394614468624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 7822239236948668891180) (lf 16980091037) (lf 16980091037)) (node (lf 1126021967331803290) (lf 7231763265011608305676) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3219847))) (node (node (node (lf 40133852209157) (lf 3440961) (lf 40133852209157) (lf 40133852209157)) (node (lf 22542605918217) (lf 7527055291976643887128) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 9371909869724328706120) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 8560199058696801173524) (lf 15503777959) (lf 15503777959))) (node (node (lf 113811198713999) (lf 3252619) (lf 113811198713999) (lf 113811198713999)) (node (lf 61026184060967) (lf 7822320292945868685340) (lf 61026184060967) (lf 61026184060967)) (node (lf 8117504253868195217548) (lf 738678859909857306) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192058031) (lf 8781559997477323096102) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782210711) (lf 981891932693938220) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655849) (lf 6715389554328785485864) (lf 3825655849) (lf 3825655849)) (node (lf 14832803989) (lf 137452242346054) (lf 14832803989) (lf 14832803989)) (lf 16712016057)) (node (node (lf 8117288054694580748428) (lf 6715389541134645952528) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819292319) (lf 9371864818334892130348) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 91268860657676) (lf 14832804045) (lf 14832804045)) (lf 3326217))) (node (node (node (lf 900812294652559497) (lf 3162443) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 97318121808009) (lf 8043699234030272217112) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 909815644542287880) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 16778444822) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82209907429036952849072140) (lf 3359103) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 105015105872015) (lf 6715371534432717832222) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 11006910500) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946281) (lf 129757942218856) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119307280507029) (lf 1144024269602144328) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711622809) (lf 7527091329569755938856) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 6051198663690790535176) (lf 5973385289) (lf 5973385289)) (lf 14020102025498287898684)) (node (node (lf 122606218076303) (lf 7527091316375616405520) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564849) (lf 7822239238048180518958) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 8781541968785162420236) (lf 8523603999) (lf 8523603999)) (lf 3326229)))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 6715317487938654404632) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412128261) (lf 7822338320538517733428) (lf 46734412128261) (lf 46734412128261)) (node (lf 1827037) (lf 130851414065166) (lf 1827037) (lf 1827037))) (node (node (lf 9887797112474236461060) (lf 3375457) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 128655344124042) (lf 9297870667660967264284) (lf 128655344124042) (lf 128655344124042)) (node (lf 8634004080183119200394) (lf 137449759145996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1639371844329504812) (lf 107763145932836) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 46732801155093) (lf 981891931351760920) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686353) (lf 8043600158137004769310) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 13288874054) (lf 7583965257) (lf 7583965257)) (node (lf 16913465556) (lf 8781695125257353756746) (lf 16913465556) (lf 16913465556))) (node (node (lf 87421711769739) (lf 7526956208386795044880) (lf 87421711769739) (lf 87421711769739)) (node (lf 4094009373) (lf 6715398563727063498796) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139083) (lf 111059801817096) (lf 138003542139083) (lf 138003542139083)) (lf 17114587327))) (node (node (node (lf 11208302727) (lf 3522861) (lf 11208302727) (lf 11208302727)) (node (lf 100617059377319) (lf 7379454317788934766616) (lf 100617059377319) (lf 100617059377319)) (node (lf 179226167328839) (lf 8043699252721969889338) (lf 179226167328839) (lf 179226167328839)) (node (lf 1892547) (lf 7305649324896429572116) (lf 1892547) (lf 1892547))) (node (node (lf 43432789811215) (lf 3342701) (lf 43432789811215) (lf 43432789811215)) (node (lf 12684992653) (lf 7896026204447548293148) (lf 12684992653) (lf 12684992653)) (node (lf 130305886871749) (lf 1062938032678469652) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1126029660221440036) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 878300894658461736) (lf 30238650343447) (lf 30238650343447)) (node (lf 1396149973103861782) (lf 7896134291938117009438) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 745559) (lf 891820487016497220) (lf 745559) (lf 745559)) (lf 139654621610166)) (node (node (lf 33537051025429) (lf 8043492064049366286352) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341883) (lf 7822257251347178405932) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 81373255860236) (lf 8389369947) (lf 8389369947)) (lf 3293443))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 7527091320773662916632) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 88520753422358) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 1126030758659342356) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113811198828687) (lf 3449251) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122137102) (lf 7822347314543632957468) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898083468) (lf 882794047985975322) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773485231) (lf 129755526299716) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7896026205551489900690) (lf 981891932828155950) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825541145) (lf 7895981175048344272936) (lf 3825541145) (lf 3825541145)) (node (lf 5973401671) (lf 141304023040074) (lf 5973401671) (lf 5973401671)) (lf 139105067032763)) (node (node (lf 1302559) (lf 9371720687753653223440) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 7896161321232462676012) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 108861046964236) (lf 14832738461) (lf 14832738461)) (lf 3326221))) (node (node (node (lf 13624254603) (lf 3293515) (lf 13624254603) (lf 13624254603)) (node (lf 128104447385737) (lf 8855401009271242670104) (lf 128104447385737) (lf 128104447385737)) (node (lf 7969930299079227113608) (lf 137449759113224) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117020816129196200) (lf 91269800181786) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 97316511015053) (lf 3473791) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959783715618958) (lf 8043537107742221467678) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717255) (lf 1157532867380150308) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107241) (lf 16779149420) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119307280490633) (lf 981897981551394894) (lf 119307280490633) (lf 119307280490633)) (node (lf 1414164371881811994) (lf 8043618178033072422952) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 8120901657) (lf 1125981279830048776) (lf 8120901657) (lf 8120901657)) (lf 16980598973)) (node (node (lf 122608365592719) (lf 9371765723749927010320) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548465) (lf 9371846805035894243374) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 81373390077966) (lf 14967070879) (lf 14967070879)) (lf 3408153)))) (node (node (node (node (lf 872488965) (lf 3309861) (lf 872488965) (lf 872488965)) (node (lf 1315079681447600132) (lf 7895909108658213191704) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1459212463588810756) (lf 8043744285419708792884) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1826977) (lf 7453376396575170412558) (lf 1826977) (lf 1826977))) (node (node (lf 112710479093899) (lf 3490145) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926403915789) (lf 8043537106642709839900) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 882783600947789838) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873069) (lf 129753378816036) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10182981059645284720644) (lf 954870333855924252) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101716973625493) (lf 7600896314765679738910) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448521) (lf 13557047370) (lf 14027448521) (lf 14027448521)) (node (lf 16913170612) (lf 1126030762283221066) (lf 16913170612) (lf 16913170612))) (node (node (lf 120409073885339) (lf 5829873768000938803216) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 7895990184446622285868) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 16778330120) (lf 122610245001371) (lf 122610245001371)) (lf 1056889))) (node (node (node (lf 13355835527) (lf 3359031) (lf 13355835527) (lf 13355835527)) (node (lf 819750800968704134) (lf 7895963151853741735960) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 127008023060679) (lf 9150566947541339553850) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908967) (lf 7231871355800711905300) (lf 1908967) (lf 1908967))) (node (node (lf 1216014783430656015) (lf 3285391) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 130304007577765) (lf 7527109337371195686940) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 747686058896179222) (lf 130306155323589) (lf 130306155323589)) (node (lf 1648386740367253550) (lf 111061815083046) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1252047977422454807) (lf 954870334661230632) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639127) (lf 8043735266125826129950) (lf 12416639127) (lf 12416639127)) (node (lf 6241820741) (lf 1071964470836232225) (lf 6241820741) (lf 6241820741)) (lf 139653413519542)) (node (node (lf 33537050976269) (lf 6641584550441164013584) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228243487) (lf 7822320301741961707564) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 1125981280098484236) (lf 6241820701) (lf 6241820701)) (lf 3416479))) (node (node (node (lf 92919001325703) (lf 3293509) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168335525) (lf 8855256894083166552088) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 725160912994074632) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361843598065704) (lf 8781388851895389683734) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7600842271574581174410) (lf 3219847) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403519221927) (lf 8043744272225569259548) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232104534031) (lf 1062938033081122842) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203773255855) (lf 127556637229126) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1253401) (lf 981891933230809140) (lf 1253401) (lf 1253401)) (node (lf 12416639145) (lf 7822203205952626606120) (lf 12416639145) (lf 12416639145)) (node (lf 14564384919) (lf 137454926700654) (lf 14564384919) (lf 14564384919)) (lf 1144052860663316666)) (node (node (lf 34636696870927) (lf 7822203192758487072784) (lf 34636696870927) (lf 34636696870927)) (node (lf 516145) (lf 9371909854331165917228) (lf 516145) (lf 516145)) (node (lf 6376087631) (lf 130851279847436) (lf 6376087631) (lf 6376087631)) (lf 3375377))) (node (node (node (lf 1269899) (lf 3490125) (lf 1269899) (lf 1269899)) (node (lf 8560118009301034123428) (lf 6420178592157042720796) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443753096) (lf 725164211797442572) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 127553684439066) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697043081) (lf 878288798419763216) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288702993) (lf 8043555122140730982430) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491847) (lf 882796790993436705) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507191877809) (lf 8707755023276515573828) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7969714099905612644488) (lf 981901280086278228) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819325083) (lf 8855337967672552390696) (lf 12819325083) (lf 12819325083)) (node (lf 14564384921) (lf 7231862342004387381256) (lf 14564384921) (lf 14564384921)) (lf 9445872513899808129212)) (node (node (lf 8191210140627843104910) (lf 7822320286348798918672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515681) (lf 7379517383576880857140) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 90169483231246) (lf 17114587343) (lf 17114587343)) (lf 3522841)))) (node (node (node (node (lf 1409392645) (lf 3227943) (lf 1409392645) (lf 1409392645)) (node (lf 12080971941) (lf 7379409281792660979736) (lf 12080971941) (lf 12080971941)) (node (lf 112163609419970) (lf 9371846809433940754486) (lf 112163609419970) (lf 112163609419970)) (node (lf 1810593) (lf 8781695092272004923406) (lf 1810593) (lf 1810593))) (node (node (lf 112711552966797) (lf 3211625) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532865974057410572) (lf 9297933718055750565916) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59928820162573) (lf 137449759162382) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091565) (lf 8560172045895129923620) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 99516339658901) (lf 878297595452440606) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058213) (lf 8855274911780210950174) (lf 12685058213) (lf 12685058213)) (node (lf 16174948557) (lf 17248878696) (lf 16174948557) (lf 16174948557)) (lf 16711999703)) (node (node (lf 6862900449933387776138) (lf 8043483056850111528976) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685058205) (lf 7822230229749414133804) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253801626) (lf 8560199052099731406856) (lf 999920078253801626) (lf 999920078253801626)) (lf 2105593))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981531652230) (lf 7379472332187444281368) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486466154191170060422) (lf 9371864833728054919240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 127553281785876) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365063) (lf 3457393) (lf 87420906365063) (lf 87420906365063)) (node (lf 130303739076749) (lf 8855274910680699322396) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 1157552657650221078) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735787) (lf 16778575910) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 87421443301511) (lf 900827139401121836) (lf 87421443301511) (lf 87421443301511)) (node (lf 12282290327) (lf 9150566932148176764958) (lf 12282290327) (lf 12282290327)) (node (lf 119311307415701) (lf 909835987185123398) (lf 119311307415701) (lf 119311307415701)) (lf 13872528070709319761976)) (node (node (lf 103914386186381) (lf 7822176171160722800656) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325103) (lf 7822338316140471222316) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 6125057699778824273932) (lf 14832853205) (lf 14832853205)) (lf 3547567))) (node (node (node (lf 756688309946753158) (lf 3227975) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 128104984289447) (lf 7527172385566955733016) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035269) (lf 10805641224) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 111060741341206) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9346855575561) (lf 3441021) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040452263) (lf 9150566931048665137180) (lf 16040452263) (lf 16040452263)) (node (lf 61029271330831) (lf 747687708901818404) (lf 61029271330831) (lf 61029271330831)) (node (lf 9372026984762365821102) (lf 127556905664586) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 84628054252200188107210760) (lf 918844288233209928) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416622745) (lf 7527082322370501181480) (lf 12416622745) (lf 12416622745)) (node (lf 999917878962077846) (lf 76974940848136) (lf 999917878962077846) (lf 999917878962077846)) (lf 2072701)) (node (node (lf 86441664369572614550765582) (lf 7527082309176361648144) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1056825) (lf 7822230230848925761582) (lf 1056825) (lf 1056825)) (node (lf 8523604055) (lf 8560172032700990390284) (lf 8523604055) (lf 8523604055)) (lf 3490065))) (node (node (node (lf 15944059559941) (lf 3342675) (lf 15944059559941) (lf 15944059559941)) (node (lf 8560118009301034107016) (lf 7379409283991684235292) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1486237360290627659) (lf 10805673996) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1958123) (lf 8560172040397571784730) (lf 1958123) (lf 1958123))) (node (node (lf 10134659219) (lf 954870333050617872) (lf 10134659219) (lf 10134659219)) (node (lf 11879702697) (lf 8855220868584682405918) (lf 11879702697) (lf 11879702697)) (node (lf 8191291231262545068174) (lf 1044926383820439590) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464107210014896) (lf 8560199086184591867974) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1269787) (lf 1135026965952036954) (lf 1269787) (lf 1269787)) (node (lf 1126004373065261210) (lf 7896125290236420390952) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885001) (lf 8781388844198808289288) (lf 16711885001) (lf 16711885001)) (lf 1720445434923302974)) (node (node (lf 270365) (lf 8043699229632225706000) (lf 270365) (lf 270365)) (node (lf 9445588753034933305504) (lf 9371765743541136310324) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 7305658328797149446158) (lf 778321) (lf 778321)) (lf 3375389))))) (node (node (node (node (node (lf 1138823) (lf 3359007) (lf 1138823) (lf 1138823)) (node (lf 1319065) (lf 9371909838938003128336) (lf 1319065) (lf 1319065)) (node (lf 46734412161093) (lf 7822320306140008218676) (lf 46734412161093) (lf 46734412161093)) (node (lf 729121) (lf 111060204470286) (lf 729121) (lf 729121))) (node (node (lf 42334217707533) (lf 3539285) (lf 42334217707533) (lf 42334217707533)) (node (lf 128655344124076) (lf 8043492070646436053020) (lf 128655344124076) (lf 128655344124076)) (node (lf 129207314800843) (lf 891789700690919436) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930637) (lf 7305658340891777351716) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 15944596496389) (lf 918841536568459288) (lf 15944596496389) (lf 15944596496389)) (node (lf 16174686381) (lf 6863008537417445982238) (lf 16174686381) (lf 16174686381)) (node (lf 5436465169) (lf 13154656324) (lf 5436465169) (lf 5436465169)) (node (lf 16980582581) (lf 8781713137456840015942) (lf 16980582581) (lf 16980582581))) (node (node (lf 1270064574955225115) (lf 6641512492847125954576) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4094074925) (lf 8043735271623384268840) (lf 4094074925) (lf 4094074925)) (node (lf 51133398212635) (lf 8560036922513145774088) (lf 51133398212635) (lf 51133398212635)) (lf 140204578824383))) (node (node (node (lf 4630814725) (lf 3391789) (lf 4630814725) (lf 4630814725)) (node (lf 161631296618535) (lf 6346436649659320827928) (lf 161631296618535) (lf 161631296618535)) (node (lf 1468220762757857351) (lf 8043744286519220420662) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1712289) (lf 6125057704176870785044) (lf 1712289) (lf 1712289))) (node (node (lf 918828892453732493) (lf 3195245) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12684992677) (lf 7527082315773431414812) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082885) (lf 891801246838079508) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080994218401956012) (lf 1126008769500200996) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 954862087519248530) (lf 981891931754414110) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 31339772698647) (lf 8043681222930297585694) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107619413) (lf 2048161) (lf 6107619413) (lf 6107619413)) (lf 17114521783)) (node (node (lf 8043618172539877081226) (lf 7526983229984559317008) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341815) (lf 7896026213243641315372) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 7305550241306580729868) (lf 1810525) (lf 1810525)) (lf 3227907))) (node (node (node (lf 22541666230281) (lf 3473729) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241189) (lf 6715425574329711493144) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 88520082333708) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 1126010967449747476) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 3375481) (lf 96217938911367) (lf 96217938911367)) (node (lf 61027123585063) (lf 8043681221830785957916) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707800064226900869260) (lf 747686059164614682) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735759) (lf 108864805060676) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 118209782145159) (lf 1135014320024813612) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655833) (lf 7379472340983537303592) (lf 3825655833) (lf 3825655833)) (node (lf 14295802005) (lf 141304023007302) (lf 14295802005) (lf 14295802005)) (lf 16711884985)) (node (node (lf 8117414157133615939732) (lf 7379472327789397770256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114325175) (lf 7822347323339725979692) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 7231871351402665394188) (lf 16980353237) (lf 16980353237)) (lf 3178765))) (node (node (node (lf 9597722763) (lf 3195211) (lf 9597722763) (lf 9597722763)) (node (lf 128104984289445) (lf 7896134288639582126104) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035209) (lf 1044923633363648520) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621465800) (lf 8560181045397803286550) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 82209907429036952849072136) (lf 3383707) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 131404458746023) (lf 6862945487022662680606) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967751) (lf 17248321572) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991998988336) (lf 130857453863016) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 101715094462601) (lf 954875284275494988) (lf 101715094462601) (lf 101715094462601)) (node (lf 9150418326558640242840) (lf 7822239234749645635624) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973385241) (lf 81372987424776) (lf 5973385241) (lf 5973385241)) (lf 14020102025498287898684)) (node (node (lf 122608365592731) (lf 7822239221555506102288) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564833) (lf 8043618181331607306286) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 8781559983183671934988) (lf 14967070935) (lf 14967070935)) (lf 3277079)))) (node (node (node (node (lf 1597579) (lf 3195173) (lf 1597579) (lf 1597579)) (node (lf 29139809902597) (lf 6862891440528599253016) (lf 29139809902597) (lf 29139809902597)) (node (lf 1459212463857270853) (lf 8043699249423435006004) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827033) (lf 16778379278) (lf 1827033) (lf 1827033))) (node (node (lf 9887797121270329483268) (lf 3408225) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1417261) (lf 9371657643955939688476) (lf 1417261) (lf 1417261)) (node (lf 8634058123378647646346) (lf 725164211931660302) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1639378441399271468) (lf 108862657576996) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 46732801187861) (lf 878288799225069596) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 8855256897381701435422) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 17248600134) (lf 5436416017) (lf 5436416017)) (node (lf 16913465524) (lf 1126027463748288586) (lf 16913465524) (lf 16913465524))) (node (node (lf 102815008792731) (lf 7822104113566684741648) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107757) (lf 7379481350381815316524) (lf 8389107757) (lf 8389107757)) (node (lf 121510733373595) (lf 127552476479496) (lf 121510733373595) (lf 121510733373595)) (lf 9445881521099197104318))) (node (node (node (lf 13355786375) (lf 3359023) (lf 13355786375) (lf 13355786375)) (node (lf 96218610196615) (lf 7527028270378879615000) (lf 96218610196615) (lf 96218610196615)) (node (lf 118211393167559) (lf 8043708259921224646714) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925315) (lf 8781388850795878055956) (lf 1925315) (lf 1925315))) (node (node (lf 43433863553039) (lf 3162479) (lf 43433863553039) (lf 43433863553039)) (node (lf 15906349229) (lf 8043600157037493141532) (lf 15906349229) (lf 15906349229)) (node (lf 112713566560397) (lf 137449759211540) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856700463) (lf 1126030759733084196) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47830836387863) (lf 878301994170105896) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437260579666835849238) (lf 8043708244528061857822) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 185823505596500) (lf 909834887673495620) (lf 185823505596500) (lf 185823505596500)) (lf 139654621479094)) (node (node (lf 51129237069845) (lf 8855148803294062952464) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228309039) (lf 8043618180232095678508) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 7231790286609372577804) (lf 6241869853) (lf 6241869853)) (lf 3318163))) (node (node (node (lf 9740205152083120300036) (lf 3178821) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 89462576903014139050622984) (lf 7600878297068635340824) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 119310502125765) (lf 88521021857818) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361844068098120) (lf 84672461881366) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 6420178585566483398790) (lf 3506553) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702695) (lf 8043708243428550230044) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 891801247240732698) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 130855037943876) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7896026202252887867526) (lf 900827139937992756) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120639529) (lf 9371720700947792756776) (lf 8120639529) (lf 8120639529)) (node (lf 5839052823) (lf 1062977066213671016) (lf 5839052823) (lf 5839052823)) (lf 140204578660539)) (node (node (lf 17044242358287) (lf 6641611572038928285712) (lf 17044242358287) (lf 17044242358287)) (node (lf 9371806279240076607646) (lf 8043735273822407524396) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353181) (lf 111060070252556) (lf 16980353181) (lf 16980353181)) (lf 3211535))) (node (node (node (lf 10403045515) (lf 3342667) (lf 10403045515) (lf 10403045515)) (node (lf 128104984289417) (lf 9298122867041077215256) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560226109437932765320) (lf 725157614727577612) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621220008) (lf 107762474844186) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 114908697059469) (lf 3506559) (lf 114908697059469) (lf 114908697059469)) (node (lf 1450033) (lf 6862963501421172195358) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 1044925284308811812) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107185) (lf 16779165806) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 119309428007061) (lf 1117005970372755534) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685107355) (lf 7527172394363048755240) (lf 12685107355) (lf 12685107355)) (node (lf 14564384981) (lf 82472499068936) (lf 14564384981) (lf 14564384981)) (lf 139105067180221)) (node (node (lf 7010483411371519295630) (lf 7527109330774125920272) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548449) (lf 7822338317239982850094) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 8781316789903305113614) (lf 14967038159) (lf 14967038159)) (lf 3424537)))) (node (node (node (node (lf 1409359877) (lf 3326245) (lf 1409359877) (lf 1409359877)) (node (lf 99517413531813) (lf 8043483061248158040088) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463857246212) (lf 8043618185729653817398) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1810649) (lf 8560181040999756775438) (lf 1810649) (lf 1810649))) (node (node (lf 95118293082253) (lf 3514795) (lf 95118293082253) (lf 95118293082253)) (node (lf 59927477723149) (lf 6420241642551826022428) (lf 59927477723149) (lf 59927477723149)) (node (lf 42336231399437) (lf 891801246435426318) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639757) (lf 130852890460196) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10182981059645553156100) (lf 963877533110681628) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12416622757) (lf 7822257243650597011486) (lf 12416622757) (lf 12416622757)) (node (lf 16174948559) (lf 15570108449) (lf 16174948559) (lf 16174948559)) (node (lf 17114800359) (lf 1126030764296487016) (lf 17114800359) (lf 17114800359))) (node (node (lf 102815008776339) (lf 6862891436130552741904) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107357) (lf 9297942734051098345516) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356763) (lf 8560172030501967134728) (lf 138003676356763) (lf 138003676356763)) (lf 1056881))) (node (node (node (lf 11208417415) (lf 3424567) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981531660455) (lf 8855193843688383250456) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 118210990497927) (lf 9298140900131284402234) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 107762072190996) (lf 15638257863) (lf 15638257863))) (node (node (lf 1216014783430770703) (lf 3309935) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 130304007577741) (lf 7822257242551085383708) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 10805755926) (lf 114912724033677) (lf 114912724033677)) (node (lf 1648379043718479918) (lf 127554489745446) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1252047979033116695) (lf 981891932425502760) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 105015642742935) (lf 8043744273325080887326) (lf 105015642742935) (lf 105015642742935)) (node (lf 5704818709) (lf 1071964474259128388) (lf 5704818709) (lf 5704818709)) (lf 2039929)) (node (node (lf 85837127663781805736280084) (lf 7379454313390888255504) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341871) (lf 7896107278036934131756) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 82472767504396) (lf 8389369933) (lf 8389369933)) (lf 3449251))) (node (node (node (lf 110511187370119) (lf 3342661) (lf 110511187370119) (lf 110511187370119)) (node (lf 92919941079177) (lf 9371765728147973521432) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 725164211529007112) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803303) (lf 91269531746326) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7600842271574581174406) (lf 3375485) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131403519221903) (lf 9298122869240100470812) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028197556239) (lf 1071945232335880218) (lf 61028197556239) (lf 61028197556239)) (node (lf 9372026984762366017742) (lf 129755660517446) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13745439023113) (lf 1144021519816441908) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 9371729708147047514152) (lf 12416639129) (lf 12416639129)) (node (lf 14967038151) (lf 141304023335022) (lf 14967038151) (lf 14967038151)) (lf 9372081034554964132026)) (node (node (lf 52228882915343) (lf 9371729694952907980816) (lf 52228882915343) (lf 52228882915343)) (node (lf 499769) (lf 9372080991117006307372) (lf 499769) (lf 499769)) (node (lf 8523604059) (lf 16778362892) (lf 8523604059) (lf 8523604059)) (lf 3408145))) (node (node (node (lf 13624369291) (lf 3457359) (lf 13624369291) (lf 13624369291)) (node (lf 8560081976655523119240) (lf 6641539521041959993372) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663051) (lf 738678858970333196) (lf 1663051) (lf 1663051)) (node (lf 1941739) (lf 129752707727386) (lf 1941739) (lf 1941739))) (node (node (lf 7674638256168252850316) (lf 878294295977984016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3288670225) (lf 9297933719155262193694) (lf 3288670225) (lf 3288670225)) (node (lf 122609439662223) (lf 882796795087323174) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507057856721) (lf 8781541999571487998020) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822190145161576596) (lf 1135024766928781398) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16845889723) (lf 9371846801737359360040) (lf 16845889723) (lf 16845889723)) (node (lf 14564368585) (lf 7305649318299359805448) (lf 14564368585) (lf 14564368585)) (lf 2089087)) (node (node (lf 8191210140627843072142) (lf 7896107262643771342864) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105529) (lf 7527091336166825705524) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 7453223274187839537166) (lf 14966972575) (lf 14966972575)) (lf 3162395)))) (node (node (node (node (lf 2483134469) (lf 3309863) (lf 2483134469) (lf 2483134469)) (node (lf 12081004709) (lf 7600770210677578252312) (lf 12081004709) (lf 12081004709)) (node (lf 116561655931074) (lf 7822338321638029361206) (lf 116561655931074) (lf 116561655931074)) (node (lf 1777873) (lf 1126029658745045006) (lf 1777873) (lf 1777873))) (node (node (lf 774704907479523466) (lf 3228009) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 90673421238059478307602444) (lf 6862972507520915324956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 141304022548494) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 8781532974780047196196) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136316053) (lf 878300893987373086) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058197) (lf 9150422816960100646942) (lf 12685058197) (lf 12685058197)) (node (lf 14027432081) (lf 15839010924) (lf 14027432081) (lf 14027432081)) (lf 16711999671)) (node (node (lf 8043492070650799079562) (lf 6198817656675055681552) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16980091061) (lf 9371756731943835041836) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967399051418) (lf 1126027459319103496) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 2105585))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 8043555118842196099096) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 7896161336625625464904) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 129752305074196) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387271) (lf 3482023) (lf 96216999387271) (lf 96216999387271)) (node (lf 130304812884109) (lf 9150422815860589019164) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 1062938032812687382) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192090799) (lf 1126007670122774566) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615582834823) (lf 918841537910636588) (lf 100615582834823) (lf 100615582834823)) (node (lf 855785096552431766) (lf 9298140884738121613342) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564368533) (lf 1044943976006484038) (lf 14564368533) (lf 14564368533)) (lf 2040041)) (node (node (lf 121506572230797) (lf 7895963147455695224848) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325087) (lf 7896125292435443646508) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 90169349013516) (lf 14832853197) (lf 14832853197)) (lf 3178761))) (node (node (node (lf 900803498022609030) (lf 3260743) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 101716168335497) (lf 7822320290746845429784) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455598217) (lf 17248092168) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803273) (lf 127553416003606) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 26939175854089) (lf 3473789) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819226767) (lf 9298140883638609985564) (lf 12819226767) (lf 12819226767)) (node (lf 100948774286038799349235726) (lf 747687706754334756) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9372026984762097385646) (lf 129755928952906) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84628054252200188107194376) (lf 954873085252239432) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16711622837) (lf 7822230227550390878248) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 7231754255613330292744) (lf 5973401685) (lf 5973401685)) (lf 1711438235534458972)) (node (node (lf 87421577519247) (lf 7822230214356251344912) (lf 87421577519247) (lf 87421577519247)) (node (lf 96718788214909369626001440) (lf 9371756733043346669614) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 8781532961585907662860) (lf 6376054815) (lf 6376054815)) (lf 3522833))) (node (node (node (lf 24740152582149) (lf 3375445) (lf 24740152582149) (lf 24740152582149)) (node (lf 12550791341) (lf 7526983236581629083676) (lf 12550791341) (lf 12550791341)) (node (lf 181424653697099) (lf 9396297740) (lf 181424653697099) (lf 181424653697099)) (node (lf 16846250187) (lf 8707745992987516633114) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403094675) (lf 963877532305375248) (lf 10403094675) (lf 10403094675)) (node (lf 11879702673) (lf 9297942726354516951070) (lf 11879702673) (lf 11879702673)) (node (lf 8781587041621250719886) (lf 1062940782329954342) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445818464107209818288) (lf 8707773038774536716358) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 32437673631771) (lf 5829855753602429288464) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124085) (lf 8043699242826365239336) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 1125990075923202056) (lf 14564270233) (lf 14564270233)) (lf 14093889002892771967038)) (node (node (lf 270361) (lf 7822347307946563190800) (lf 270361) (lf 270361)) (node (lf 1614019) (lf 7527109350565335220276) (lf 1614019) (lf 1614019)) (node (lf 761945) (lf 7453232281387094294542) (lf 761945) (lf 761945)) (lf 3391773))))) (node (node (node (node (node (lf 1204359) (lf 3490079) (lf 1204359) (lf 1204359)) (node (lf 1319057) (lf 9372080975723843518480) (lf 1319057) (lf 1319057)) (node (lf 42336097181701) (lf 7896107282434980642868) (lf 42336097181701) (lf 42336097181701)) (node (lf 1056849) (lf 127552879132686) (lf 1056849) (lf 1056849))) (node (node (lf 42333143932933) (lf 3359063) (lf 42333143932933) (lf 42333143932933)) (node (lf 128654538801290) (lf 8855148809891132719132) (lf 128654538801290) (lf 128654538801290)) (node (lf 8634058124478226456770) (lf 1062938032141598732) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1639378441600868428) (lf 8560036937906308562980) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 29139004497941) (lf 927848735823216664) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879653521) (lf 7379517371482252951582) (lf 11879653521) (lf 11879653521)) (node (lf 5436448841) (lf 13154394180) (lf 5436448841) (lf 5436448841)) (node (lf 16711852213) (lf 1126029662503141446) (lf 16711852213) (lf 16711852213))) (node (node (lf 1270064576834273307) (lf 6715299469142098378768) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094074909) (lf 9371900844932887904296) (lf 4094074909) (lf 4094074909)) (node (lf 6376087579) (lf 107761266884616) (lf 6376087579) (lf 6376087579)) (lf 17114718431))) (node (node (node (lf 9597689991) (lf 3457325) (lf 9597689991) (lf 9597689991)) (node (lf 161631833489447) (lf 6641584554839210524696) (lf 161631833489447) (lf 161631833489447)) (node (lf 179225630408775) (lf 8855401025763917086774) (lf 179225630408775) (lf 179225630408775)) (node (lf 9445732885817342951584) (lf 90169885884436) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1171471) (lf 3244397) (lf 1171471) (lf 1171471)) (node (lf 11611185293) (lf 8043591149838238384156) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082829) (lf 909815645347594260) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413930401964) (lf 8560199067492894195748) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 954862087519273109) (lf 1080971123556745246) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 34638307581975) (lf 7600977379558972555294) (lf 34638307581975) (lf 34638307581975)) (node (lf 712789) (lf 2105594) (lf 712789) (lf 712789)) (lf 15503909047)) (node (node (lf 1286173) (lf 7600770206279531741200) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 9297978762848117375020) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 7453124193896525578252) (lf 6241869909) (lf 6241869909)) (lf 3260675))) (node (node (node (lf 40133852274697) (lf 3506497) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999399) (lf 7379508360984463310872) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259986953) (lf 88520216551438) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 1126027460124409876) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113810124955783) (lf 3408249) (lf 113810124955783) (lf 113810124955783)) (node (lf 61026049777679) (lf 7600977378459460927516) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 10805788698) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735727) (lf 111063828348996) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6715326495144419672198) (lf 1144021519279570988) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639465) (lf 7527046293573482151976) (lf 3825639465) (lf 3825639465)) (node (lf 990910679573102740) (lf 1044946175029739594) (lf 990910679573102740) (lf 990910679573102740)) (lf 16712016089)) (node (node (lf 8117414157133615939724) (lf 7527046280379342618640) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819226783) (lf 7896134299634698403884) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 8707610877302113878028) (lf 14832803997) (lf 14832803997)) (lf 3244301))) (node (node (node (lf 10403029131) (lf 3244363) (lf 10403029131) (lf 10403029131)) (node (lf 101716168319113) (lf 8043708241229526974488) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906121) (lf 1062938031873163272) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117024664621465768) (lf 8560199059796312801302) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 82209907429036952849055752) (lf 3408255) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 131403384938639) (lf 7379454321087469649950) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 882795691481792545) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991730552880) (lf 16779116648) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 119307280507017) (lf 981896882039767116) (lf 119307280507017) (lf 119307280507017)) (node (lf 1531963) (lf 7896026211044618059816) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 7231790284410349322248) (lf 8120901705) (lf 8120901705)) (lf 16980599021)) (node (node (lf 105014031999119) (lf 7896026197850478526480) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105535) (lf 7527172397661583638574) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 8781713105571002810380) (lf 14967070927) (lf 14967070927)) (lf 3326231)))) (node (node (node (node (lf 1597587) (lf 3227941) (lf 1597587) (lf 1597587)) (node (lf 1315075283132653572) (lf 7379400274593406222360) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 11953868503918762827780) (lf 9371864822732938641460) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1827025) (lf 7305793436785970806798) (lf 1827025) (lf 1827025))) (node (node (lf 9887797121271134789636) (lf 3440993) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 59926672416781) (lf 6862945485923151052828) (lf 59926672416781) (lf 59926672416781)) (node (lf 8634058124478159274122) (lf 738678859104550926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091627) (lf 111061680865316) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46732801122309) (lf 878294296783290396) (lf 46732801122309) (lf 46732801122309)) (node (lf 33538661720085) (lf 7379535385880762466334) (lf 33538661720085) (lf 33538661720085)) (node (lf 7583965201) (lf 13556596769) (lf 7583965201) (lf 7583965201)) (node (lf 138555109834932) (lf 8781713139655863271498) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 102814874558611) (lf 7895891089861657165840) (lf 102814874558611) (lf 102814874558611)) (node (lf 8389107741) (lf 7527055302971760164908) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139035) (lf 129751499767816) (lf 138003542139035) (lf 138003542139035)) (lf 1056895))) (node (node (node (lf 10134610055) (lf 3506479) (lf 10134610055) (lf 10134610055)) (node (lf 127005338443943) (lf 7600815246673852039192) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007486189767) (lf 8043735281518988918842) (lf 127007486189767) (lf 127007486189767)) (node (lf 15705358530) (lf 1125990076728508436) (lf 15705358530) (lf 15705358530))) (node (node (lf 43433863667727) (lf 3211631) (lf 43433863667727) (lf 43433863667727)) (node (lf 15906218125) (lf 9297978754052024352796) (lf 15906218125) (lf 15906218125)) (node (lf 121509793849485) (lf 725164212468531222) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438094895) (lf 107763280150566) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447000599) (lf 900827139132686376) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 8855364983772758523934) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 1044942874347372612) (lf 1744981) (lf 1744981)) (lf 136354878636214)) (node (node (lf 33537051025421) (lf 9297870661063897497616) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228309023) (lf 7527172396562072010796) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 7305577262904345001996) (lf 6241820749) (lf 6241820749)) (lf 3326211))) (node (node (node (lf 9740205152083657170948) (lf 3195205) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 89464347826477860678565896) (lf 7896026202248525037592) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595147973) (lf 16778535041) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361844068098088) (lf 90170020102166) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 7600770206283894702214) (lf 3539321) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879702671) (lf 9298086840443081441308) (lf 11879702671) (lf 11879702671)) (node (lf 61028197556295) (lf 909815645750247450) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773452463) (lf 16778821700) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7896026205551489900678) (lf 918841538447507508) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8120639513) (lf 6715398561528040243240) (lf 8120639513) (lf 8120639513)) (node (lf 12617996333166656798742) (lf 137454524047464) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 1144052860663447770)) (node (node (lf 34636696870935) (lf 7379481334988652527632) (lf 34636696870935) (lf 34636696870935)) (node (lf 516157) (lf 9371900847131911159852) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 127552744914956) (lf 1826911) (lf 1826911)) (lf 3244303))) (node (node (node (lf 1171595) (lf 3391821) (lf 1171595) (lf 1171595)) (node (lf 128105521160329) (lf 6198817663272125448220) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262138234951729288) (lf 725160913262510092) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 108861986488346) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015049) (lf 3539327) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288719377) (lf 7379472335485979164702) (lf 3288719377) (lf 3288719377)) (node (lf 122609439694991) (lf 11141390374) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192074449) (lf 7453376426261984362564) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119309428007049) (lf 1135020368882270286) (lf 119309428007049) (lf 119309428007049)) (node (lf 16845873339) (lf 7822320299542938452008) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 84671522357256) (lf 14564384969) (lf 14564384969)) (lf 16980484317)) (node (node (lf 8191075032088930599054) (lf 8043618164838932889616) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105533) (lf 9371864819434403758126) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 82472901722126) (lf 17114587351) (lf 17114587351)) (lf 3473689)))) (node (node (node (node (lf 2483101701) (lf 3162407) (lf 2483101701) (lf 2483101701)) (node (lf 98967590600869) (lf 6198817661073102192664) (lf 98967590600869) (lf 98967590600869)) (node (lf 117111747322053) (lf 7822320307239519846454) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 8707754993589701623822) (lf 1810641) (lf 1810641))) (node (node (lf 112710479126669) (lf 3539297) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068316686594672459788) (lf 6862963500321660567580) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 59928551710733) (lf 909815644944941070) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639725) (lf 16778559524) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516071190675) (lf 981891931620196380) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622741) (lf 7896044219945569435678) (lf 12416622741) (lf 12416622741)) (node (lf 14027448465) (lf 15570575464) (lf 14027448465) (lf 14027448465)) (node (lf 17114800343) (lf 1126030764564922476) (lf 17114800343) (lf 17114800343))) (node (node (lf 120409073901723) (lf 7526974222785304559632) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091067) (lf 9371729710346070769708) (lf 16980091067) (lf 16980091067)) (node (lf 138003407790235) (lf 8781532959386884407304) (lf 138003407790235) (lf 138003407790235)) (lf 2105599))) (node (node (node (lf 13355901063) (lf 3506487) (lf 13355901063) (lf 13355901063)) (node (lf 1035923583082487942) (lf 9371702677753190219800) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466157489772093634) (lf 9371927876426256826426) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257831) (lf 108861583835156) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365067) (lf 3342703) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915460010125) (lf 7896044218846057807900) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 17248206870) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584177088541343790) (lf 129753513033766) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 87421443301523) (lf 1135014319756378152) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819292327) (lf 8855401012569777553438) (lf 12819292327) (lf 12819292327)) (node (lf 12544200349672429617172) (lf 1071964472111644740) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 1693423836756377656)) (node (node (lf 85837127663781805736230924) (lf 7527028265980833103888) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341855) (lf 9371846803936382615596) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 84671790792716) (lf 6241755165) (lf 6241755165)) (lf 3482023))) (node (node (node (lf 110511187435657) (lf 3162439) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447402149) (lf 7527109335172172431384) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125705) (lf 738678858701897736) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789404873) (lf 107762206408726) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7600842271574514024582) (lf 3391869) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819226791) (lf 9371909845535072895004) (lf 12819226791) (lf 12819226791)) (node (lf 61029271330887) (lf 137449759260698) (lf 61029271330887) (lf 61029271330887)) (node (lf 9372026984762366017710) (lf 130855172161606) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84626873552489231146975240) (lf 981891933365026870) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16711622839) (lf 6715425583125804515368) (lf 16711622839) (lf 16711622839)) (node (lf 14967038103) (lf 5460866824533992112136) (lf 14967038103) (lf 14967038103)) (lf 1135045110511911098)) (node (node (lf 52231030431771) (lf 6715425569931664982032) (lf 52231030431771) (lf 52231030431771)) (node (lf 499761) (lf 7379508373079091216430) (lf 499761) (lf 499761)) (node (lf 6376087583) (lf 7305793435686459179020) (lf 6376087583) (lf 6376087583)) (lf 3440913))) (node (node (node (lf 1663115) (lf 3195219) (lf 1663115) (lf 1663115)) (node (lf 8560118005452542083208) (lf 6715326497336932417564) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 50033081294923) (lf 747686058225090572) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846282987) (lf 130852219371546) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674638256168252850312) (lf 900827137522073616) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7583703057) (lf 6862972508620426952734) (lf 7583703057) (lf 7583703057)) (node (lf 131405532684431) (lf 891803996489564198) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057856689) (lf 8560199085085080240196) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7969822190145161576584) (lf 1080983770423492698) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001528610971) (lf 7600977385056530694184) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885013) (lf 7453223270889304653832) (lf 16711885013) (lf 16711885013)) (lf 1720445434923434078)) (node (node (lf 1318945) (lf 9371846788543219826704) (lf 1318945) (lf 1318945)) (node (lf 1450145) (lf 7822239241346715402292) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 8781388847497343172622) (lf 17114587295) (lf 17114587295)) (lf 3244315)))) (node (node (node (node (lf 4630618117) (lf 3326247) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 7895918115857467949080) (lf 1368103) (lf 1368103)) (node (lf 116561924366530) (lf 9371864823832450269238) (lf 116561924366530) (lf 116561924366530)) (node (lf 2105561) (lf 82473304375316) (lf 2105561) (lf 2105561))) (node (node (lf 918820095555379338) (lf 3309929) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11879686309) (lf 8043564128240474112028) (lf 11879686309) (lf 11879686309)) (node (lf 59929625468941) (lf 725164212334313492) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104127393965) (lf 1126007669988556836) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 810733705035423890) (lf 878304192522305566) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12148056213) (lf 9297996769550045495326) (lf 12148056213) (lf 12148056213)) (node (lf 16174948553) (lf 17248911468) (lf 16174948553) (lf 16174948553)) (lf 16711868599)) (node (node (lf 8043618172539944263826) (lf 6715326490739862650896) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12684992669) (lf 7379517379178834346028) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029609626) (lf 1126030757854035976) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162371))) (node (node (node (lf 13745036271621) (lf 3375425) (lf 13745036271621) (lf 13745036271621)) (node (lf 26940786663461) (lf 6715398552731947221016) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 9371900862525073948744) (lf 1646665) (lf 1646665)) (node (lf 1892551) (lf 130851816718356) (lf 1892551) (lf 1892551))) (node (node (lf 113809185431687) (lf 3506545) (lf 113809185431687) (lf 113809185431687)) (node (lf 8707709976289488437388) (lf 9297996768450533867548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629901) (lf 1071945232067444758) (lf 130306960629901) (lf 130306960629901)) (node (lf 140203907735783) (lf 7453376409769309945894) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 100615985488019) (lf 954870334929666092) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 9371927861033094037534) (lf 1515577) (lf 1515577)) (node (lf 14832804037) (lf 1062958374515998790) (lf 14832804037) (lf 14832804037)) (lf 2040025)) (node (node (lf 121508719730843) (lf 9371702673355143708688) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325179) (lf 8043699245025388494892) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 8781388846397831544844) (lf 16980353243) (lf 16980353243)) (lf 3211529))) (node (node (node (lf 900812294115631238) (lf 3293511) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 128105521160359) (lf 7896107267041817853976) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 882780302412906504) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803241) (lf 129752439291926) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 26939175837705) (lf 3506557) (lf 26939175837705) (lf 26939175837705)) (node (lf 16040583343) (lf 9371927859933582409756) (lf 16040583343) (lf 16040583343)) (node (lf 114912858300615) (lf 11006148641) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372022478413690945710) (lf 130855440597066) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84122774184073) (lf 963880284506996808) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416524441) (lf 7896017203845363302440) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 78074452492296) (lf 5973401673) (lf 5973401673)) (lf 1711438235534458940)) (node (node (lf 105014032031895) (lf 9371756716550672252944) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564861) (lf 7379517380278345973806) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 7453376395475658784780) (lf 8523604047) (lf 8523604047)) (lf 3178773))) (node (node (node (lf 42332338626565) (lf 3391829) (lf 42332338626565) (lf 42332338626565)) (node (lf 15772016813) (lf 7600770212876601507868) (lf 15772016813) (lf 15772016813)) (node (lf 181425459003467) (lf 17248124940) (lf 181425459003467) (lf 181425459003467)) (node (lf 2056427) (lf 8781713113267584204826) (lf 2056427) (lf 2056427))) (node (node (lf 10403111059) (lf 1135014318145765392) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 6862999530218191224862) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297806) (lf 1071947981584711718) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464106941382832) (lf 8781560015069509140550) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50029859676187) (lf 6198790635077291409424) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124077) (lf 9371864816135868874792) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 91268592222216) (lf 16711884953) (lf 16711884953)) (lf 17114816751)) (node (node (lf 270353) (lf 8043708236831480463376) (lf 270353) (lf 270353)) (node (lf 1630403) (lf 8043618184630142189620) (lf 1630403) (lf 1630403)) (node (lf 761937) (lf 8781397854696597929998) (lf 761937) (lf 761937)) (lf 3473693))))) (node (node (node (node (node (lf 1597575) (lf 3522847) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 5829873772398985314328) (lf 1351717) (lf 1351717)) (node (lf 46734143692805) (lf 9371846808334429126708) (lf 46734143692805) (lf 46734143692805)) (node (lf 106390194915959185433296928) (lf 129751902421006) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 9887652997286160605188) (lf 3318163) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 128655344107658) (lf 9150296715071022415900) (lf 128655344107658) (lf 128655344107658)) (node (lf 8043708269824413548682) (lf 1071945231396356108) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1639378441600868396) (lf 8781397866791225835556) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 46731190542357) (lf 954870333587488792) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686377) (lf 7600878300367170224158) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 17248583748) (lf 5436448785) (lf 5436448785)) (node (lf 16980287669) (lf 8707908148962381332554) (lf 16980287669) (lf 16980287669))) (node (node (lf 1270064576834289691) (lf 7379382255796850196496) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8389107765) (lf 9371909852132142661672) (lf 8389107765) (lf 8389107765)) (node (lf 6107521051) (lf 108860778528776) (lf 6107521051) (lf 6107521051)) (lf 17114718399))) (node (node (node (lf 10134560903) (lf 3506477) (lf 10134560903) (lf 10134560903)) (node (lf 161631833538599) (lf 6715371531134182948888) (lf 161631833538599) (lf 161631833538599)) (node (lf 179226167279687) (lf 8043681238323460374586) (lf 179226167279687) (lf 179226167279687)) (node (lf 1925351) (lf 7231862348601457147924) (lf 1925351) (lf 1925351))) (node (node (lf 25840603766799) (lf 3309933) (lf 25840603766799) (lf 25840603766799)) (node (lf 15906218149) (lf 6863008536317934354460) (lf 15906218149) (lf 15906218149)) (node (lf 121509793849541) (lf 1044923634168954900) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135039063399170220) (lf 1126010968523489316) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1237015) (lf 878296496611885096) (lf 1237015) (lf 1237015)) (node (lf 1396149973103861798) (lf 8043699237328807100446) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 745557) (lf 891820483057057825) (lf 745557) (lf 745557)) (lf 139654621610198)) (node (node (lf 15944730714125) (lf 7895918111459421437968) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341791) (lf 9371765739143089799212) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 8707502790911056789516) (lf 6241869901) (lf 6241869901)) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 3522881) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241161) (lf 7379517368183718068248) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 88520619204628) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 1126029659147698196) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113811198697607) (lf 3424633) (lf 113811198697607) (lf 113811198697607)) (node (lf 11142112670088899641358) (lf 8043699236229295472668) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8707854107422429315212) (lf 17248239642) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507191861423) (lf 127556503011396) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7895918115861830975622) (lf 900827139535339566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 7822194198753371848744) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 1071967772794011722) (lf 1761367) (lf 1761367)) (lf 140204713140459)) (node (node (lf 8117414157133615890572) (lf 7822194185559232315408) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325167) (lf 9298086849239174463532) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 107761535320076) (lf 16980353229) (lf 16980353229)) (lf 3293453))) (node (node (node (lf 1155211) (lf 3260747) (lf 1155211) (lf 1155211)) (node (lf 128105521160357) (lf 8043744270026546003992) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769540) (lf 1071945231127920648) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110232232) (lf 90170288537626) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 79724190736521) (lf 3441023) (lf 79724190736521) (lf 79724190736521)) (node (lf 131404458745999) (lf 7895963155152276619294) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439695047) (lf 882795695575695396) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225898279994892218925104) (lf 130857722298476) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 101715094446217) (lf 1080976073842098252) (lf 101715094446217) (lf 101715094446217)) (node (lf 1414164371881811994) (lf 9371765736944066543656) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 5973286937) (lf 8781316786604770230280) (lf 5973286937) (lf 5973286937)) (lf 16980599005)) (node (node (lf 122606218043535) (lf 9297978747454954586128) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548473) (lf 7822320302841473335342) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 1126030758122471436) (lf 17114587355) (lf 17114587355)) (lf 3375385)))) (node (node (node (node (lf 106662426919046) (lf 3260709) (lf 106662426919046) (lf 106662426919046)) (node (lf 1315079681179164676) (lf 7526974227183351070744) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1459208065542299652) (lf 9371900851529957670964) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 2105567) (lf 8707745986390446866446) (lf 2105567) (lf 2105567))) (node (node (lf 95117487743115) (lf 3473761) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538124849165) (lf 7379454319987958022172) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 10805690382) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 127554355527716) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10182981046451145187332) (lf 878304192388087836) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11363464596172608667668) (lf 7527109338470707314718) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027448525) (lf 13557309514) (lf 14027448525) (lf 14027448525)) (node (lf 16644735156) (lf 1126029662771576906) (lf 16644735156) (lf 16644735156))) (node (node (lf 120407060603027) (lf 8043465042451602014224) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107381) (lf 7822203208151649861676) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356811) (lf 130851011411976) (lf 138003676356811) (lf 138003676356811)) (lf 1056893))) (node (node (node (lf 11208351879) (lf 3424565) (lf 11208351879) (lf 11208351879)) (node (lf 100616656707719) (lf 7822176175558769311768) (lf 100616656707719) (lf 100616656707719)) (node (lf 113812943986823) (lf 8855419042361449857082) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040927463) (lf 91269397528596) (lf 16040927463) (lf 16040927463))) (node (node (lf 1216014782356914191) (lf 3244399) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 97318390243469) (lf 7379535384781250838556) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 738678859641421846) (lf 130305886871693) (lf 130305886871693)) (node (lf 1648386740367253582) (lf 108862791794726) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 47832447049751) (lf 918841537642201128) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639143) (lf 9298086841542593069086) (lf 12416639143) (lf 12416639143)) (node (lf 5973385285) (lf 1062957275004371012) (lf 5973385285) (lf 5973385285)) (lf 1144050660230742198)) (node (node (lf 51129237069837) (lf 6420223621556246741008) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341879) (lf 7600959372857044434988) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 8781316788803793485836) (lf 8389369941) (lf 8389369941)) (lf 3350935))) (node (node (node (lf 84122371432583) (lf 3227973) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318121824421) (lf 8043600154838469885976) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 725157614459142152) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621357445551554600) (lf 7305649325995941199894) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16040468655) (lf 8043735265026314502172) (lf 16040468655) (lf 16040468655)) (node (lf 43435743043599) (lf 1044923634571608090) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407143362735) (lf 111063962566726) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7896026205551422750854) (lf 954870335466537012) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 7527055300772736909352) (lf 12416639157) (lf 12416639157)) (node (lf 14564384967) (lf 137454792482924) (lf 14564384967) (lf 14564384967)) (lf 1144052860663447738)) (node (node (lf 52228882915351) (lf 7527055287578597376016) (lf 52228882915351) (lf 52228882915351)) (node (lf 516153) (lf 9298122878036193493036) (lf 516153) (lf 516153)) (node (lf 6376087639) (lf 129751768203276) (lf 6376087639) (lf 6376087639)) (lf 3293455))) (node (node (node (lf 13624270987) (lf 3457357) (lf 13624270987) (lf 13624270987)) (node (lf 6789194545579406164104) (lf 6346391615862070296604) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769480) (lf 725162012774154252) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 111061009776666) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316510998665) (lf 878285499884830736) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288703017) (lf 7822194193255813709854) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717199) (lf 17248337958) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192074417) (lf 8560181070686570725444) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6789122479188201341064) (lf 963886881576763476) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001394393243) (lf 7896107275837910876200) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 90169080578056) (lf 16711885015) (lf 16711885015)) (lf 16980484285)) (node (node (lf 8191210140627843104918) (lf 7527172381168909221904) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515697) (lf 9371900848231422787630) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 84671925010446) (lf 14967038111) (lf 14967038111)) (lf 3490073)))) (node (node (node (node (lf 4630585349) (lf 3211559) (lf 4630585349) (lf 4630585349)) (node (lf 11544101029) (lf 6862900447727854010392) (lf 11544101029) (lf 11544101029)) (node (lf 954875284611965122) (lf 7896107283534492270646) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 2105565) (lf 8707773007988211138574) (lf 2105565) (lf 2105565))) (node (node (lf 112711552868493) (lf 3178857) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068532865974057410596) (lf 8043555121041219354652) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 44535388872717) (lf 1071945231530573838) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091597) (lf 7453367401470543560740) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117110136283283) (lf 878294296917508126) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 8043618172535514284062) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432137) (lf 15570313320) (lf 14027432137) (lf 14027432137)) (lf 17114800311)) (node (node (lf 120409073868947) (lf 7600761199080276983824) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685058221) (lf 6715425585324827770924) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967399051466) (lf 1126007668109508616) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 2105597))) (node (node (node (lf 13356032135) (lf 3359035) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981128999046) (lf 6715389545532692463640) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8486430125394151096454) (lf 7822338331533634011208) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958119) (lf 111060607123476) (lf 1958119) (lf 1958119))) (node (node (lf 113809185431691) (lf 3408241) (lf 113809185431691) (lf 113809185431691)) (node (lf 130304812884133) (lf 8043618171436002656284) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 1044923634303172630) (lf 130306960629957) (lf 130306960629957)) (node (lf 1648386740299874350) (lf 130853024677926) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 118207768879251) (lf 1144021519011135528) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819292311) (lf 8855419026968287068190) (lf 12819292311) (lf 12819292311)) (node (lf 14564368581) (lf 137452108128324) (lf 14564368581) (lf 14564368581)) (lf 13872528070709319761976)) (node (node (lf 86322065875085) (lf 7600815242275805528080) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325111) (lf 7600977387255553949740) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 7453178237092054122508) (lf 8389369885) (lf 8389369885)) (lf 3514795))) (node (node (node (lf 110512261243017) (lf 3211591) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 8043618169236979400728) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147913) (lf 747686057956655112) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 108861718052886) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 11745419407) (lf 8855419025868775440412) (lf 11745419407) (lf 11745419407)) (node (lf 61028197523471) (lf 747687700647411745) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855513644349823500462) (lf 16778838086) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84628054252200188107210772) (lf 981891933633462330) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416622761) (lf 7379508369780556333096) (lf 12416622761) (lf 12416622761)) (node (lf 14430036119) (lf 6124949611188743929864) (lf 14430036119) (lf 14430036119)) (lf 1144052309766652090)) (node (node (lf 86441664369572614550798350) (lf 7379508356586416799760) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 466993) (lf 7527082325669036064814) (lf 466993) (lf 466993)) (node (lf 6376054863) (lf 7453367388276404027404) (lf 6376054863) (lf 6376054863)) (lf 3457297))) (node (node (node (lf 1155085) (lf 3277139) (lf 1155085) (lf 1155085)) (node (lf 8560118009301034123400) (lf 6862900449926877265948) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1486237360290627659) (lf 9395511308) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040943819) (lf 16778477594) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674638256168252833928) (lf 918841536031588368) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 8043564129339985739806) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297862) (lf 909818394999078950) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445818464107210014928) (lf 8707773037675025088580) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7969822190145161560200) (lf 1117012567442522202) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16845856923) (lf 7822338313941447966760) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 8560027915313891016712) (lf 14564368537) (lf 14564368537)) (lf 1720445434923434046)) (node (node (lf 270367) (lf 7600977371862391160848) (lf 270367) (lf 270367)) (node (lf 2105521) (lf 7896026217641687826484) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 91268994875406) (lf 778333) (lf 778333)) (lf 3277083)))) (node (node (node (node (lf 2483200005) (lf 3424553) (lf 2483200005) (lf 2483200005)) (node (lf 30239724216359) (lf 8043492068447412797464) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 7896134305132256542774) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 7231799298206673846292) (lf 1777825) (lf 1777825))) (node (node (lf 918828891648401546) (lf 3342697) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879686285) (lf 9297942725255005323292) (lf 11879686285) (lf 11879686285)) (node (lf 100344827939109294114947084) (lf 10805739540) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135039063399416012) (lf 8560181053094384680996) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 954848893111279762) (lf 918841536971112478) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 846777897163456660) (lf 9371783745845017919518) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14027399313) (lf 15973228654) (lf 14027399313) (lf 14027399313)) (lf 17114652887)) (node (node (lf 8043618172539944263818) (lf 6862900443329807499280) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16980091053) (lf 7527091331768779194412) (lf 16980091053) (lf 16980091053)) (node (lf 1126020867820175514) (lf 78074720927756) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3195139))) (node (node (node (lf 40133315338245) (lf 3408193) (lf 40133315338245) (lf 40133315338245)) (node (lf 31338833174565) (lf 7379481339386699038744) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453701) (lf 9298122893429356281928) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892519) (lf 16778428436) (lf 1892519) (lf 1892519))) (node (node (lf 96217938927759) (lf 3539313) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433647) (lf 9371783744745506291740) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 137449759227926) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192058063) (lf 8781541983078813581350) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 118208171532435) (lf 963877534184423468) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 9298239963929923944478) (lf 3825655861) (lf 3825655861)) (node (lf 121510330671253) (lf 1071965573770756166) (lf 121510330671253) (lf 121510330671253)) (lf 2039993)) (node (node (lf 103914386137229) (lf 6420241635954756255760) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 8855355984270085161004) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 1125990076191637516) (lf 14832853149) (lf 14832853149)) (lf 3293449))) (node (node (node (lf 900812294652502150) (lf 3342663) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128104447402121) (lf 9371846792941266337816) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 891801246032773128) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789159081) (lf 130851950936086) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82208726765350394861289480) (lf 3539325) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16040452239) (lf 9372080982320913285148) (lf 16040452239) (lf 16040452239)) (node (lf 131405666967755) (lf 11007172644) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 16778870858) (lf 1974385) (lf 1974385))) (node (node (lf 101715094462613) (lf 1135017070347386952) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622825) (lf 7379517376979811090472) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 8559928836122088685576) (lf 5973401625) (lf 5973401625)) (lf 1711438235534327868)) (node (node (lf 105014032031887) (lf 7379517363785671557136) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564857) (lf 7527091332868290822190) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 8707754992490189996044) (lf 6375989279) (lf 6375989279)) (lf 3277077))) (node (node (node (lf 24740957921293) (lf 3424597) (lf 24740957921293) (lf 24740957921293)) (node (lf 15772115117) (lf 7822131141761518780444) (lf 15772115117) (lf 15772115117)) (node (lf 181425459019851) (lf 882794047046451212) (lf 181425459019851) (lf 181425459019851)) (node (lf 1925323) (lf 91270471270436) (lf 1925323) (lf 1925323))) (node (node (lf 84672462880915) (lf 878294296514854936) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686313) (lf 7527082316872943042590) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125265038) (lf 137450094862374) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818463007429755056) (lf 8707908146763358076998) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 50031738724379) (lf 6346364587667236257808) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 7822347321140702724136) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 7231871349203642138632) (lf 1794139) (lf 1794139)) (lf 17114816735)) (node (node (lf 1319071) (lf 8855364976076177129488) (lf 1319071) (lf 1319071)) (node (lf 1663171) (lf 7527172400960118521908) (lf 1663171) (lf 1663171)) (node (lf 729169) (lf 107761669537806) (lf 729169) (lf 729169)) (lf 3490077))))))
set_option maxRecDepth 524288 in
private def p30640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1948094c3587fa113c20c4b3d8b6e0e343b181b3163f23743ffc8930ffd045e08b800e95bb09fc3164abf963e2b7455f818115152c7e59e8b1f02fa30d2403c41509911ee63dc880690cf219c3735025889e017259ec17f02f62cf2811c3fd1f41235633f862c8f630e342db875f0f622352810c6310c59407e012901aa03b01d4007501b80da003a410c8bb104140661528216a02f03f480ac065001d1fae46487eaa02703ec007484190820f6a808c6391ef9403e319862ca01b07ec0ad80e511031fac46487d48f6f1edc440483191c620c2805c34d0e6a056c804c8cb0fdf224c3f75007805e003a43fc38d03691f5e30387eb119222323dac7b50fad200e47188028fe31fc443f441d87f61072802c2530431400e0ae80f90295023e047800e8e73181c39c8b671119400623084189fdf3fbc1074fff85ae08d23edc7b90fb5231e033809e8f670f6c42087b3118e1cd278ec6791e393ff62078fef041922e63da88b89ff7109c7fcc4111fef212c42a4ff585ea14343734ff3871a16dc39c8763118a3fc646b88d49fdf2044428c88710a11fc646488d88db71ee43f846d98db6189c36c43ed87da0f941fb83789fdb350c2668d529fd701ac0d14877800221dc45887a49fd318dc3694ca1800201343ce87bb919e1eea40ec81d1942109a7f3c06b001d3f963ca85f10c493f8e17f821304dd2a667f1838106fa2a627f1ca9507162af221dc3fd08753f4e28b8fd29fc31444007842f07f611a27efc067001d3efe3038fbf0a693f763c685a51fb3181c7ec87789fb7181c3bd8fd991c222227ebc62f1ef93f561008393076e0fe27e9c41508d1067e002819a833b067c004819c9f8f0fec28885e51f9a3f1c31284810ae610727e8c4150b8213027e7c6590c591bfe3cd86fe9f9b16e42dd841c907f20fc1ed4fcb8dc21aca7e3c5111f8e18927e4c3fb08353ed63bc8fb507b53f1e22584f8885f0ff4217800e9f8b019404d4fc38f7222525b3c7b3118d2d365b383b31699208e46b88229f8308042e4809903893efe445887d91ae21f2448c7b71122181a7dec60b09f13eee033828490e3224c4384fb9867e3ede1ed877b1f6b20f4470c8e311c13ece24085988f631ec446287349f630edc1dc8f93806e3e4a3fac8c10fe93ebe033809c9f5b19bc3524fab8a86047a7d4c66f1f4f18fc3164fa58a860492417c8c9105d3e8e31a862c9f4319043164f9f872e0bfc1fc416f840605ba0f5c1ff03d53e76337862c942b07fc1018a149f3700dc0074f9986223e5e12882189f2304747c881229f2b19d47bf4f938c8208e27c8c5771f153e3e247847a9f1b080c2bd81749f17080c0ba4f8983fe0eec0f547cb8f9623444314f8781663e167bb88589f0719d47bc4f819e42218a7bfc6390c593df633c862c9ef719e47bcc6370c593dde46087cc9eeb0ffc33f848c9ee710943d0c8570f42218c23d4f718efa18dc398483791c620da7b6c6750c5910d61fe84348ef71e343bd4f598f1e16dc1ed81b5107e1fee46b87fa90cf0f6c45c88bb10851e9e0c387f70f4e219c23f4f2f87f6113421a4f1980ce0a9404d488591c62212450c8cf11413c5e18e821a8fc722c43f14d21916a109242ec88710b934767ac847e8f471e8c0004d19804a0332685c223041e341e404881499d30064671cf6b00023d5c3fa47ab8392061a3d4c0010c2f1eac3d443f787ee19d43cb87950e9a1e6c3cc86170c1e18dc36986d50e4e1ca42cc84cb057e151c19084e9044e32d46854cc788fe3cfc21247af8f5e207265ac81d085232863d7885e98fb23443e54c5b844622d642e888710352196460886487ef1e5c3ca867d07ee1d32409c02304211fce3d7881287ef19f430b860f0b320ffc1fb862c8fbb0ffc255841c87ef185c30785990cfa1e5c1f280751a420ffc2bf821d0f320fdc384870b06161f742a1831d022e341c671800f00461fcc17482850516205e0008f2f04211fce6718d07043a188430e860f07ee0fcc0168031004a32d42ac8d0b18b611a4137854b088609045b747dd8f2e1e64385830b0e1214b43ca874f07da01d466383650c3a185c1f98ca10a8a0c7c40b82bf050a0a9463e81a70032061408987f3119e1f7240bc20708021e5c3cc87090a5a1c2c7b8852b1eda0c8431e86311e32342c68c87af113e22d411388170f421e7c78b8ce9042e347411d86e10c9e10843594f7190ee1e9c3d288750f42205c3cb87990e163c5c1118f6f8476085a7b6c7990f2a14ac2a3872a9ed7069c0c24f69804e003a7b3c8b110ed33a63cd87970d3e1a8425482a719d13d961ff8f638cfa18b27b0c2c5044d3d7e22084249ebb069c00c81129013233c40447c3919e1f0a7adc47d1eb300044328f5791821e8a7aac0e7004a018c0674f539e42088a7a8c02304193d3e0318f469e9b1244011847d1e973cec2074869910e21a27a4c49108f93d1e018800e9e8b13347a1c47f1e8310a479fcf2310c53cf623e84131e772184425c8cf10953ce601084129e6f105425f4f35805a003a799c20f1e630004797c809119e1e72796c1a701193cae0318f29804a003a793c063001d3c9624884129e47234442b4f2191a2205a78fc4cd08513c763cd879505b21b5278dc4cd08fd3c6629687990f2a207429585470e561c9c190863f044e33ba78bc31d054a328463e80190001) (ReplayFast.packedGroup 6 0x104a801c43d2005433621e84189c63007c71850cb889a1062864c80920e103a6074809aa18f0c5438750c5a13a103a861c5130df5430642e8426a17f19d481f50bd8dc2193a85dc63505a2096411a50b988c23f2285bc03721511f263e48852a16b10ec21c84cb087a42ce7a5847aa163112421b50af8c66113421b5071848241c2854c6332151108e2668422a15b00543d450ab900a0f6a41cc805107142a62268438a14f123c296841ca14b3f2420c856b0b821892851c15d00bd428679d847aa13f008c00a8d7ea13b212c000509b80321ea284cc445084d3d062678f4108f5425e3ac868aa12b004c3d6508f86de423a849c6750eae1d543c1876907f13e5e1898f96a123146c07a508f86ea0fe2846c57d02410c5e18b821a8743172c1d081c6a1173fc43af508989721072843c3c103e542162488017081d420e06c808aa103110c213507f8a2641fa801d003086d41fe18386fe9e7312442998f38a0fb339441e507b8476083283cc24920e30054106505d8ece1d5282cc0d900221e8c3e2808aa097213c44a868aa0930194821c3fb001d40fe1fd862ca07b0c2c145821aa06b19d41fe8f7ea05b057408f502b912223aa805c7590dbe1a12801c4cb08f53fce23d8fdd887a123c20c4fb98f3e3c8c2134f9f80ca03ec0db81a091af0ff446b4f59889e00ac02d4b3d892a11ea46bc035202d234637188cf9172222a464c543083923061d78fb891770ea47ee47b18f1e1ec23b1c1f90ec522c63c78ff2914b1e44805489983f23d6244bc1f91679224e2b1904a80a30d7402848878b5a40d2424c78f207920ee1ab8f9e8e6f1e4439b41b383f206ca0dac1f903691de63c687788eeb1e343ba47778f1a1dda06fc1fd01bd1cd63c887348ebb1e3c3ae40e583fa0392070c1fd01c11b9e3c986e682b707ec0ad415783f6055a0aac1fb02a905660fd81588ebf1e3c3af475b8f1e1d6a3b0c78f0ec11b8e3c986e290532124414480190922002402c89310091eb641d87ac8fcb20ec3f247e190761f823e4c83b0f911f0641d87c08f8f221c3e347bf910e1efa439c8bb10e521be45d886e904b22ec4124833919220ca436c8d710d91fde45887f68fbf22c43ef4895918222923e2c8c10f89223e46888988f7b23443de488d919e225a303c8950c0d222e44786069113223430348459116181a421c8890c0d0f6e42283da8f3b210c1ed40018f3a00023d6c7ad00011e7e3cf8000a0030fec79341d783ee075a071c1fd01c507660fb81d88f2f1e5c8214ff5840a41227f6c205207d3f8e1ff902c90ff07f443f4fd38f263fd27e6c3fb1f993f462b98fd28f370d5c7f147958a2e3f4207bc20501ed03d610280f4838708040e1441987f61062079c20501e5070610081c0838b08040e2448987fe12220f9c1ff03e507be0ff81ee8dfb1e6c37e46fb8f361bea37cc79b0df11bde3cd86f6882f0fec20b443987fa10e221bc3fd086d12161ff8484891b0ffc2464177840605da0b8c20302e105ce1018172890f0ffc243448b87fe122a0f6c1ff03d907c60ff81f08f171e543c547718f2e1dc246ac06711a911b6102846c9f870fec8004fc1873a3f027bac0751ee9211e0139002903f232440f483d87b6181c7e1884686cf0f6c1b3883710793c761ed8849108d354e0ed80cc9a9318e427a80310875350e03180e7013d33be07e81db1fd51406035905c89f7140430684fa91c714b41f6482b91c620aa64dc4ab05791e661ff90208c3b01b416b802f01a9183e036902a8287050c83687990f2a187430787290e4e156419c8cee91ab19cc15682868f4b3fdc21347539e7e11fa397c7a50001188622083f39ff210921f6c0230821050e836814307cb0ffc46a4143843a41b41f283f30f321e54310860f09ee0fb433e87290e4e35246a18d530642151c0a181411fda416415f82c507ee326a1f6c3ed1a4a1e5c3ca874e87db0fb41bb8d2487ef01b406a43f387e641b478e8cee87e70fdc83686210f2a1e6c33c86d30c1e1b5416f84f90ea641e21f2d06d0f321e5430e860f07e60f9419d85590e5d1d4e3cb879506ee41c43a943f7a0da3c7467783f720f3350c83687950f3619e436a86d3057e132c83687990f2a1ca439390778642151c82c47cf910e1f3a83ac247044941ce0118412a0e316541fb506f815602b44d3506d8c7e189c3cb87951a4a1d3c1bb83f719dd41ae4578858a0d334841135063a0c62162457c8c1115d419e790884c8c2f000430b881aa0cb006c1065063918222bc35b50618a96417e21488578002215c468879ea0bb00b40ed80d4a0b7218c35b88ad91a222b282cccb5044d415e2a38428a0ab18a420c50538882103a828c019011527de4e789f7015a268a827c63f05d1413605480ab15ed3d5e0e580b30f9b00047ab87cca09707e4083834902b5412618080f2a08f1acc23d904590d222ca0bac16702410146028817488db148418480f488d711ac30d846ca0870e843b850418a2e16ec31246e58f261b9281fc51f01e5071e10081c6a07b0e343b0503b8c12183426250398ada17ac2888624a06f19b436e5035880614142505033805a032a818c1fd010216d40da502f83f20e2403f81b4a05b01a4243481d903a0892815c2d7051109361a5824ca05312ac034809c8fb3224c3ec487f85ea143407047638b6e21fc58f8762a04f)) (q (ReplayFast.packedGroup 6 0x132292cc67f078e0ef48b952578cfe0efc1db9172a46f01d433f922d0436085c143838f246d49568de8771072a0a1a929c0750cfe493692684c68da71b4c36e925185fa1bfa927c5e30c4a15b42b5841aa07340e42f5841b0ad61892926c41d091610642b985e50b721444312524b9ca603f473452498cfe131c7ba8437087641062f19040a48f1b8434452458926103a921c5ef222d48ce1529019244a48cc10d5241857e0a1291fc003246b0a1c1428217043648b41c79234a4670e3c919523d8cf20a1291dc4932142104a91cc377034148de33f9175050a48d61dc923385f20fe2918c5c9038d48be2e281c6a45b086c1ab8216a457099410b522984ca0862913c447081d4896152901906ae086a8eac03723a9488e06c804aa443147437e521984a6486290fc02f0c760b9411c521d875e20f290dced108863b1a90cc217072e086290bc255042d485601b843a898f01d424444c3898e1854261521385463c641cc821aa42317c43c547c18f82214a64dc4a91935483e221840ea41b0d740a2520b82a60132904d1d70ca1481e3308278a3e301b416b802f0cf218ec8f8860ea40b0a241c88284a4070b2c1838303046a000c142520184be44aa8ffc6790c761b72820c56d208147f6269847ea27f19f416c913ea3f7130435151ef8c8200dc8f751f9855647de1b68286a3df08d48f78288a3eb0ab446351f380ea19fc320803722e647c611a91ef850a0edc8f6c35123cd47ae14491e7050905061e081410bde07ca3e5c47f0f9602ca8f4c5f30bea1b728bac67f22e9479e17f839107f1479611a82310c4e0edc14451df805e477a8f1c205040600a41298058a3c308140ff91df85ae032a0a6c63d02994326120822321922052531c1ff0402331469183770331287610281ff0406298c4c680a9143947761028203005201628edd1d90a261bf427b84fb061217cc06551d98a261b1c17e86fca3af217444e51d58c8210da8e9c6270d4a1a848e8c5190df9473e28e86f68fcb04cc21487e510bd47360139016a39718dc3be8726a0ff1b5436e907f04694726248847aa38f0eec2f4819503dd471603180e71a8602748e1c39d03854426037867b0915440e33a91028c0717ec3008603075244228e0c823053146fe33f8289050a0e4418082bca24712a489151bd873e1a743b851bb8afa0d840bb51b98ada15ec0a551b78afa05ca35dc6910d761bea32ac6ff0df61dc432a8f6c9a4b06fc08e414d806a34920a4c149000a05328dac6290cc905a60b4845f00b546ce16c8fbaa36312ec20c51af80ce0a141dc8286a35b18bc37486d6a357028404e830101e946a6091811f06b23e2a12ec25d21fb0cbc11b4143828643f2173c14305cd424e0a19092a14b050c852508f8286423a820c143208140e60a190389f8f050c7e3483b828620ea7eac1431fa918960a1862487f3050c1fc51a78dfa1bdc17e91a585420a128d1c48f099612228d0d191167541b60be8abc9fdf3fbc2084f6f8c9e3dbc3444d258aae10ea614c5e1076a3f62578c8af1135284654081291421282653a812b14112bae5638b2702f630a20a1c1431a4929be5378af102fe2baa0a1d06d0285467e073805aa33b19f41bb82868ffb1ed43fe519b847619425b2c4cd1ee52b865708b650256289a8ccc5431f91465e83880151e6146564288410a32719f489f5191986605ec56d518f914221828c6c17300b5462e0368284a313008c207518796ce22228c2c89111961cd28c1c023087a10428c0c037046d45fe03281b7014145f60db80fb024545ee44a8688a2f31f3c05951778052003a8bac075050d45ce03a8288a2e301a42558488a2df0114806516d899e3dca8b5d09d082145a62a38426a2cf00dc21c5165806a155c21c5163876a1de28b0d08b1089457e1d78778a2b700a48ad515d91c21de28adc25300bd41b6836915987fa3d8a812c02b2049455e1218222a2ab094c10b4ffd80463ff28a9c2ad098145463d7889ea29f0ddc46a514d8cda18b28a5c1cb016545261628222a28f00ac21c51458ce618b27ddc673055a3eea09ec13d03dd450e015800ea2833fc4422513f80e20ddc1444b0b8902165a528ca5102562c2a89ec617044944ee00887aca2731f0442f513780221ea289ac339047144ce129912aa26319bc81f512f804611047fe512d8ce201a42578488a25700a411a51298882103c893cff708491f4e43687d2a24b19b436951238ce21222890c8dd0ec107060e081c50732048288fc0c9222d44760f781f1005a03e488dc06f001d446617e86faa22f0f140f8511580ae0d740bb511388963f22888c8570849443e21e8666a21b133423d510b899a417a65cccb9196e0fe2884c75f1fe220fa883c1a7011a44163e287a2a18709a422b90d9042e10dc18190c2a20718bc31651018a261bfa7b7c28b1edd43fe26586dca1fb0e5c17b83f8a1f718e421b42e79bfe340c17383f8a1f3146437f50f7892a12446e350f5892a12446e150f38002212c79250f186061bea874c63521d143be6ff84431ab943b636f864ea1d7144c21b50e984aa08d2842c4472109439e432847ca1cb0d5c13b50e38612033a870c021213a3ce286fc26721bb0c4c10c50db8a363fd286cc26908ae199a86bc7330e1143563d190c510ca400a7f9c4cf1fe61092869c0211c49434629690cfa13a) (ReplayFast.packedGroup 6 0x142c417c15b0cb3069c072440d83fe1e4c3c88b3726362ce20dac1ff061e05ec10289a912464c741f586230c320fd40228b23036a1e4c3c78b370caa2cea0dac30f03fe05ec98e8205135200f43d68853008a2c8c01d810512460dfc30f81f50402188c30c8f1d07b6220c3ff903115d606d4598840d082a34dc23884bf0cb21dde33d862c836b188c30c85b1036a01dc26484010a690c3e98e83f1040a07fc0fa820107ea080c5418999074e1ddc56d8ad90e061c045528125159e0dec1a381090ac6311c9628a9126362b5c17a88410fd620bc0ad830f00760114103920715854b1602182f3258a056a56cc61907d608043bb8adb0ee207fc54183a7122a4c7431183f515b24cf437f8ad7267e1d1c9a0837d06f62a5c552862d26862a443238d14a6870fc41f583f504260af41388067045a0a229a0c201040a266417a8569069a1e440fa8f1d119a4a5299fc2010eee2b6c30c83eb26721dc299ec2010c320fac3b8891526624ce633e8756a6631d1c810477783fe080454183a7263a0e049988ad9069a15a43bb53258ad24a523bbc78f040208144cc81ff03ea188c99286430e6e230c46688e11e3a0bc417682f5152e2a7456b90f10d8a1aa43bb8abea64b1e3c1008205133207d431183f50dfe4c9456b533187021e3c3ac81ff04022a0c1d3820513324c740fa862307ea4cc43a88abf1a9e4ce437f8d4d15ae1b8417a877711ca23b47f88f1d0ebe0d1c2d78aa526771c145675339840208144cc81ff15064cdc634804500862b0c3308a90a66f081410193372672198402c5339840a080c02d5337804a009c64c81cb197d4cd6030804318d14cce33a8754a6631d640ff820115064c7410187170e2a2aac0a48129197e4cbe33e8754a65b20c4194532b83ea4612994c20503fe267c17a8b18957707fc1008b1b02fa2aea836c1ff040241b2505c1ff0402080c505817d142d4c8e1c6834d0ad20bd499187db0db63c740e881cd264f21fc0d38156a64b0bd43d95323919a1cd2990cad902f62ce298fc17b0b6e2cea98ec1ff0402080c50f817b14251ce61a685690e714c6e31183f50cba1bfa98cc0e3262f1ed43ce50ab82520d0c85581d8a0db41b458e53158c22188c036807509f94c4e102820107d60fd47d782bca6233334638849519a14c3e255917109164a2c7e384188f43217c2124423899a3f2420e843d091e1e84211530da51e1892985c0210216104a827c3c70d9a413a984c2f705794c1e2dd905ca38716fc8e153058bc61562981c0010f86021a36bc6790dad4c0600d802309414bfe2df81c4a5fb17bc0f744c78cfe131a97dc09924614be618080f6a5ef14dc29e8624a5eb12a424552f38cf20b7c14452f189a60b143e552ef8872144421d52ed8916143c24652eb8cde1d943aa46bf8d7e144c37e5147889e451a907c017241d4ba62698d1ca5cf14b409152e585b60b341fc44878956121a971c28b06ca0a1a91fc673247d47b61db821b23da0862970c6770919203e3ef880ea5bf448c2f2848aa5bb18c481f52db85b6039c1fc816700b1496633f837324b21d5a41cc0310199075e1d383691072075a96cc633089a199a832c29120c94b5e3308466a5ab0814100809c9fd307fc1018035184b155c0a34b358efa3fa2534c1ff0406309459a812914d1286e0ff8203143604b459452d3805a0332968c43d047619a268cc20503fe3462967c20504060162966c20503fe00c427580cca58f00ac30f82050c46080c23392c700c14b2e1118cc29a0f341c10652c98e761c2a963c3f107ea09e40148270995b07fc100800f033632b40138c52a58b1fac42052c3871a1d7a3eac73716ce1f52960c84b10121044084820e9fdf041c0828feea57f18c439d8668a57b08141018b5f148e010c4ef52bb8f7a1e7a62fc4470882317a95cc353046d497628a925ca56f0d5c1a7823681a70ae410d40d181a2000c06952b580d6076c67780fd03324ace2df81c6a563115c0158436a55f269c094898ca55b133c82f52ab80be01642b6851f0c493d7e26b8f5ea5530be417e91b4a54f0ff41ff86c30a2613da952c7090e1e0e6c1ab83f891030d342b481591102038a951c3fb07fa184c30a8466a543029c1d881d8a53f0c64385839f04354a761fe83ff0a2213e2444c5070b5a222294dc3fb07fa18343058466a5330fec1ff85c70eca12fa94bc35105f208a413b5295869a1cd2949c5f503e54a46013814ea0ab12ac82a528f8ae615ac21c42b78c12185427e42b5856e0ac41fc42af855e0ad41fc528d90a22272945c06f09d6122220dc3fd085640e420c85c108354a2691090eb0df94a1e17e91d924424752942c7650e9d4a0e24a847ca50319dc2778488866700cc1998238a4ff1f84429527d8a5a047a93dc51f01e949e611b83bf069e050a8bcd1791165456e6e686e11b9d3fb60148fed06b208627f6c0591fda456a937d26f24ef49dc26984d71d9d49de76e84cf1da916f62de8770a0ff18ec83f52758ee21c42936c29d24d949ce143828905460a74938c2d507f149be7048e01099a380a936c2a30c6a095413d8233076e08641a783f8a4c30a94930526b8a264764142829d054e1bfa934c2a70d45499e1aa83f8a4cb18c47b15263915a228a930c285050e46bc919525f8c6e18c48d352558b8e495292ec2fb018203ca92dc2a5054e))) (q (q (ReplayFast.packedGroup 6 0x2acc55081250212161c65242c98c320fac0e6877104421d5c33d8627040a08040da817d13260b2455c850d03fe2afc3c685d51416188c1a685690d7a160c3228aaf061e08040da817d0592177c55c458383ea351439b8583230d1af639982050402264c55c850d03ea188c30c86430cc61cdc4658891061f169c2d28ab11e6e2aca0e6c1cd040a08040da817d13260b2455c850d03fe088455f878d0baa282c0fa906d0ea216a46a78d510dc23534187873915750c3e102820113264cdc634804500862abc3308a8c839b081410081b502fa264c1648ab90a1a07fc1108abf0f1a07342ea8a0b03ea0fac30c86a90ef623ac1d8877120da16a44488569061e2aea1d8c6750ead0c3e4728ff111d607d410085a90ebe22441c3856315421c1455942c983fe08041108abf039a08140da817d1326243c2ea8a0b0c460fd410186fb0dfe1aa43218b390ef61d444738b6705922aec98d865b266a2a32164c34d0ad21cda110c205040206d40be8993121e07fc31183f504422ae437d86ff0bba1b0c54d80d1014e440c64c4221839a08040da817d141607fc101830f04420b2455d87170e2a2a9c0a481290efa32fa164c6a9040a08040be89931536029c28682f50f26175450581f50ad2160444888430c0e20b445e88030fb60b2437292a101c6191c0948225007a185a110c1b502fa08041878a9b040a264c2ea8a0b0c220f8c3c583b1157615a42ef85a9157a1d1c11092950e3e1c844618ab5154e200c09792a0861f07340da85d502fa282c308820107ea0f8c187878b07622aec2b485df0b522af43a38221252a1c7c827872111862ad40528aa7100604bc0ec45df836a282c2b4834d040a08040be89930a1a1e4c2ea932a87630f8c100817d14160fc40ff83eb07ea080c38b8715154e05240948cbb197a1b8439d8cb8861f05f436486cd04430804487862c839b081410081b502fa264c4878a0b03fe0f441da81d1039a0ec41d68abf15362a9c2ee871715722aec2868881008600f43d48a8d103640ac11482210d761df467f41b583fe08040da8b1715b630bc18783b507622afc2ee8be2861f08040da8ab703fe2c5c4ab862307ea2b6c61786fb0dfe2ce48c8838d0b6e1aa41018a57061e30c42b4834d0d7a08144f681f50bbe2afc2f0877b11d623b44488f1d0a060bb461586c717c5177e31183f50df608144f681ff162e07d42ee86c317c630ac17685df0a0620f259cc3eb0c32440c3b84adb840606d452b830f186215a41a686bd12ae080455b820513da07fc58b83f103ea0fac30c83f505ea143499191910ee22b6c0ea8385071206a40d68bfd1756403401d804316d2084c3cd82790c6a3d8a56dc9570406295c10289ed03fe2c5c10083b503a207341d883ad157e22045f18c13266200ec021929716d107560ea850d05ea20f41ed81ab035e1f643f7887f0396055a0eac2f503aa074c0e783db0fb21fbc993430f8d7a06d41018a57040208144f681ff162e2ce4187834906860d1c5b48c1317fa4c6c38b8c2f157e14342f0820314ae080455b81ff162e07d43828703185a46442d8856322c11af60da895703fe2c5c100862307ea1e4c3c6878f189a30bc55f91910c031d1c37d86bd0c590c3e0da8c4516720c3c1018a5704022adc10289ed03fe2c5c0fa83db107e1fbc7f88adb16d2010c449860118592b6e0da8c4516720c3c10289ed26362b6c2868c2e988b07fc58b8201076a0eb455f871718252ce610081b5156e07fc58b8385071a2ff4381919095b7080c52b8201156e07fc58b81f507b620fc3f78ff10c0230b42d88563020e20f40e7815690431fbc3ec856715b1180638091910b6e1d7a187c20513da0bcc17a8b69263630ba0dac20503fe07d498e830f02f60dfc4d481b50c0217ec2b185670ad22cc45918b39049a10343ea8f1d05e60bd45748adb166d1f560ff83470e0a2c02206c1ff11be1c04623424d83fe08041d183a916121c5c55f41b583fe0c3c0bd820513520dfc98e81f5040206d4574804305e60d242068abf188a2cdc3c9850d0cb20e8c58487171672191c12687d501c909361a482f3008607fc10083eb07ea01dc03f81a714de056c15e87ed040e2084126465986920bcc02183db258a1f6432c4c45840a07fc4d481f50c460fd437d86c30bba2cac0688af70a0641341d28c452631103698e8349040a07fc0bd89a905e6010c1bf81f50c460fd43c683a9258a3c741ed81a711da1f6407285f90a1a1dec59b86a90df506d60ff830f02f608144d4931d03ea080420681b5079e0d0c1a6834716122ce4580931b166e143438b8abf0e3a2ccc2ec877911d62244381931e836b0c3c0bd81ff124608040da83a307522c2455f902b167607fc38b87b116711aee30883e30d7540ae1f586190ee21d1c390862c8d774cbc3c545dd8c460fd436286fa836b0c3c0bd840d040a07fc4d481f504020fac311861907ea06d417882ed05ea29bc57b8b370d761bec56d86a90d8e1b145918b2b157e1d5c28585dd0ee21dec98f902a836b0c3c0bd81ff036a2c0498e8205135207d4206837f10821fac1ed87d915b21ffc78e888311be481c3838b310b6240c20dac1f5061e05ec206837f10821fac98e8105036a056a818c10702b640c429a803d2189481e187837f02f607fc98f8c478ebe2cea56dc62307ea197c37f4ad9808a) (ReplayFast.packedGroup 6 0x17e44ca89eb06d227e2300c36703fe08040ce81b5018e17740e6820314aa29845078369874e16ac1bf81b306d220dc3fc45f984760814101804318a601640018005000e00940158cad1916332c0958f40890b0d24962422183fe08040ce81b5090a08822e8c73b0cc5161639d8664890b081c1b381ff040206740da8cd1018e33342ee820507d6186410187590ee21a2c33e8757114e22a442887f3090a33240118f25081e3d44108852d087a08ec1858061024a314c64e804726162652242c67d07ea4c4c81f8283050e01b4827436783fe08040ce81b519a2031c2ee82050c46186426284bf00ce0fec04d828b19aa19f43ab8f63265e0a243b986cd0eb24cc415f8cd30d16333c45186e1115a1ac2063c1ff040206740da8f7506ce19fc8b983ff0c22188c0638cc305ae3e8427f43878dc23f2c9318688818f334c1fa867f22e60afc265807507fe334410283e30406087417492cd018e332c3168485087a016c6298445070d12162128859115e3f2c1c3c631199d0d9e33f91731eea0ffc367862c839b06d40ff8201033a07341b383870b0a12141ff877d19a2334c3709331199d12162c2838706ce07340ff8201033a06d466886230bba121466986e1199e174499845dd840a0804247931101463c649894485890a0d9a2e8d299123d16169978366890b1df41c3d33906cf06d4187c1ff0402067466a42c9857e08140ff84cb059107360da81ff0402067466a9339090a07fc0e68675061e0d9c492838716590d9e0ff862307ea1bfc361892116722cba0e6d339090a07340da81ff040206741b38cd119a607fc102862307ea1bec4d5877304021abc45588a10d0a1a1c24780810516028c6384485839a06d40ff8201033a0d9c99c84cb040a07fc31183f5090a1bec37f85dd01a2322c2c289ad01562bea2c2c20503fe161405588f11671161648c9102890b132c10281ff13562cfc3a3848515f20b2606882c8890b07fc10289ab124a2cdc3b98cd1057e121466985838d9a18b2242c4cb040a080435888ab11421a14343848f010211d41458485014636da1b3c759265d0c3e3ac9332839b06d40ff8201033a081431183f5121626440e68a850df61bfc59c8cd50ea21774361830e839b07fc100819d036a0734110d32f19a907360ff8201033a06d466881cd19a61b8466782051322143417a890b0406281c5418a77189607d41f586190ee24cc454583a90ba6088453987030e0e2a1c53f8569117508861bd834706cd0736100820503fe26440da819d07d618640e68a890ee20ec411086cd0d960c3e53880d114fa0b260558c8a844318641f587710cea08040ff890b0c5907360ff8201033a06d43ac933319a906d60ff820107d618640da81cd030205fc2c282c90d52088455f83b107521dc43bd8a8911ca16a41c0908a844306d40e6818102fe0c3c1648585040208140ff899104422a14286879303ea0fac30c877d0ee22a242d4838122c10b260ff8201036a07340c0817f04422a144858203140e0b2431385830e3e40843908149150229d40968cbd19761b8465b45838592189c2c28201036a07340c0820503fe05fc4c88221150a143417a87930406281c0fa83eb0c322afc3ab83a90ee2353c6a88a890dc216a41c0875f1a9a237446f86350c66224478e8cff1a82157c2b3834906862072187c20103fe080c503855f0ad22a0438a8a868593161410081b5039a060410281ff02fe26441108a850a1a0bd43c98203140e07d41648a890b520e043af88dd1122158c2af856914fe2a0454387050e2a29cc55f83470c050b2630c83eb0ee206d40e6818102fe4ce410081ff0c320fac3b8890b0e8e18b2110c1b5039a05fc0c081ff0402188c1fa86fb0442174c2e88abf0d8629f2110c1b5039a06040bf82c9044207fc100890b0c460fd437d86ff16722a241c085a90f1e07d48b042c983fe080c1008a070ace15a453c82c9150d08860e681ff036a06040bf82011216188c1fa86fb0dfe2ce454483810f1e1aa410289910406281c0fa85f90a06142c53e8a79061e1b1c1648abf14e22a1c1d482ed069a3eda0e6c1b5040a07fc0fa820107d6188c30c83f51416073448e8a77133e160c1108abb069a18042fc850d0a06142c58c8b11161a1bec18786c70caa1aa455f8af520da0ecc176838d1f6d196e44888cb252918060da8a0b04422aec2b4834d0b0607fc10081cd14ee16ac0fa85852309177e36d87db105d16162c281b4870f1b2c316430f8c460fd436186fa8443160c0ff81cd036a080418783870442173c2e98b150e2a2afa2c1c1ff039a2474100862307ea1e4c3c6878f189a2c6455f860116390e1e0ff81cd040229dc0da8a0b0ac6157c2b38b13162a2c3438a8abf05924ca42c187050e3a1c0457e8b0320da0e1c0828347075e22622c1c1ff040a267c1008a770c46186403b8081100e2c3a164c62307ea0b22187c1ff040a267c31183f50a1a142c58c8b0d0593196c37f4221836a07fc10081cd14ee16ac102899f141607d431183f51122211430388dd0ff621f43ed86db04422c6437f931b0cb62b8c58682f306922b62110c1b503fe08040e68a770b5608144cf8a0b05ea07fc102899f040229dc9618b1d0e021c0c5898afd068e0e1456c9030839b06d4505820107d61864101817d044207343b887570cf60b2455d87010e06)) (q (ReplayFast.packedGroup 6 0x200a051c30f018e1a0410281ff03524c740bd89a9035a028c0d583cf074a0934343856903aa1b0c98f884911b2236c46f87eb0f6a0dfc0ad85df02b2069c08185031eae037a1bfc30f035205ec0ff820513524c740d680a303560f3c063868103aa4c7c361884911ba208459188db11720e9457b83a3161200ec0218ae9252e190c32f8fd30d99075618781a9263a05ec0d680a303560934343856903fe08041d48abf074a2bdc1d18b09040a26a41bf80c70d0218440fa862303aa1b3428683d914de1a7459380810b6a128445e87d910e22244070849f09a202942398b2b0da213f2250c20503fe26a428689230c220f8c2ee840d8d521e2c3908f6287b3143403f8299104e208c3ec88b701ca1b9c01d80430c864a5c57441d583fe248c308862307ea0f8c36286fd24ca1e2a051c20503fe0c3c0d4817b1352031c10087930f1e1b3459d86970d322c9c0518081188506b610281ff061e06a40bd89a9018e184410083e305e20bb417a8a6f15ee1b343488699035a06be36287550f1506b610281ff061e06a40bd89a905ea1b34063820105e229bc34d8b2701021a643a888d5191106ae0ff830f035205ec1bf931d03ea06ac2fd85630ad22cc434387d51e3a10320d5c1ff061e06a40bd931d018e1a0410081ab06860d341a38b090d0e2c0438b8abf0e061b0c98f884911a623843bc85d90e3a2cca0d5c20503fe0c3c0d4817b13520dfc98e80c70d02187c0fa82010c461e7478e883f07b6209443788b911be1fec3f78821164606b432c81af03aa20f498f85b5035616c4575815b16621a5c01d84150d9a11c432187c683ab0c3c0d4817b03fe2c8c1bf80c70d0217dc1ec86e30d9a075410281ff061e06a40bd89a906fe4c74063868104021a6434b8a6f164e01fc14d902f09424c047f743d9814a07fc18781a902f6248c06386110402188c1f186a909b22cac27f842b085a2ccc2ec8abf070b3e743c541af83ea06a41bf883f035a3c7446f879d0f6a08140ff830f02f626a40638681040206bc07085f700fe02045378aeb0d3a07563b086c2835b08140ff830f035205ec4d4837f018e1a0410085070a1a2bac366869b14de01fc8e041a9861e031c10281ff03ea080431183f50406255c58b8a5713da06a40d683850d0e1e442b492eb0eba2afc1da81d5185e0f6432186fd0cda1cdc61588038d7e18b239bc1f5061e07fc58b820513da080c52b83850d0e1e442b481ad03520804063895725d61d7455f83b503aa30bc2f086810a0602a40d782f117561a6436185b7112244820d7c79d107a1ed40d780e087b31e4434088b10e6e30cc46686991e3a0bc45d54385861e31140d681a9040a27b41018a5703fe2c5c4ab80c70d0207d410092eb0eba2afc3c68385185e0bd40ea8f1d0bf6158c46f8c2d0ec21c046194385818e255c36541ad835208144f6820314ae07fc58b830f018e1a040fa820107b20d0c1a683470caa1a1c5fe8717157e178438187050d8630b42db8563020e1d843b188dd00fe02044488bab15d6143434d8c2e83530c3c06383d307aa0e240d6838503520e345d58bfd18661a646178803040a27b4286820314ae40342b18569185a1c1434348039756031c34a8bfd040a27b41018a5712ae0fc41fa803b008601145b48c270ffb084c7e782788ff31d8428391408f8f0bd428688668ebf08041028999156e0c3c06382f105ea2a5c34c86cc8ebb18441f183b10f151b9628688cf1fa51b6e0ff8201061e031c97586db0d9205f450582030e021c0c0928b13020e32aa364c30f0db6282c06392eb0d0207fc1008203121e1b2455f86e50e021c0c0928ab30d9e2a82372c1ff040229dc1da85d520da16a4372875a8db7031c975830f0d0207fc100817f0302242c3648abf0ba60ea436d8a8907021ce63ae86e5a2ba234a36dc1ff0406080450387010e06049453f8a730d9f042465546cd83fe080456b817b166d1b2e31183f50e760ec437e46c98c220f8c3c5871322991a1e187868718611b0e18781ff0402468235ec3f507c60a1c141806d05d11abe15382828d0f07fc10093208cab0c3c0ff820118262c0c0be8aa68c3b01a424546038c5e40fa187c0c725d60c3a300c66d0dd218bc36a45f989de4b822eec2f50dc50ec63368f7886d30bd428688d086cf19c403484af09150b26311861907fe0fec25f42218efa0ec20ebc7fd01c90736102820100d2026a0dac269042d031e11081cd06ce07fc100819d036a031c2ee82050516028c63882c900fe2b1c2ea8ab119a20a4c66a81d70cfa1d5c054828705062b143689314859307fc100819d036a33441b382050516028c6388293018e17740e686110c4627ac4fc85d519aa075c16480a509f240d427e42c9839a07fc100819d036a031c2ee8367040a27e42ea88f713d6334414580a318e20a4c1fa8cd503ae19f43ab80a50caa27da110c36703fe08040ce81b519a2031c66685dd039a08141108cc11e3231c42fc8cd5265e1d6434588a3114e3c843e3886908fa11ec164899513d641441b442c9899607fc05482c91916187496545f9836a07fc100819d018e33341028f1918e20d9c2ee81cd07ea080c30086030bf229545308903141e17541bf8cd503ae19f43ab80a5014e290432ad04f0c59180e00c910520a118060da81ff040206740638ccd040a0d9c2ee81cd0c02) (ReplayFast.packedGroup 6 0x281c1a6820513221e4406381f502aa169c53d86970d3a2a1453782f506fa3ed20aac0c7061e028c06e817f0302040c1d485d301b607fc1018201140e15a43c881f51fb1040e100820503fe2644283850d14f61a5c54240dd81b61e44051830f018e1a0410281ff03ea08045058569069a4bac06e817d0b56267c48e875d157e174c08180450a1606a40aa889107aa0bc446e876114de1a648364103814607fc100830f018e4bac06e817d123a1d7455f85d3040a267c2d580db141615a43c881f50206141c32d410381460c3c06e817d03fe2c3410080c725d624743ae8abf0ba616ac06d8a0b069a15a43c886810c3e188c1fa8b0f0206056c20081550d1e1a5c83688b10c86119c7bf86fc82ab07fc102899f03ea2c64994850d02a9056e0ff830f018e4bac05180dd02fa16ac06d8a0b069a15a4083817b1625041e083815b0a6a21f43f4410383fe2c3c5868205133e15a43c8861f0c4600ec021803d15c64314081932508e2231420a887d1626041c29a40dd818e4bac18780a314160814100899301ba011401e8aaf039e169c2d28ab1218a05ec55941cf81460c3c0ff820114ee08144c98a0b018e4bac487875d157e0ed42ea80db069a15a43c881f5039e4c9446588cd11223c74283850d15622ae434d86971531073e100820513260c3c0518a0b01ba01145578043151a07fc53b80c705ea0bc41768ab9152a2a6c32f869103a903760ff8201061e031c975890f0eba2afc0518a770baa08144c980db14160d342b487910d0207d4116824d157203741ea82f1152a1a6c34c8ab10ff241b206ec20103ea282c102899303fe29dc2ea824d15720ed40e780dc849b0bd428680dc845b0c3c2c080a283ab0804051830f02fa243c1f883f5007609dc116862c81bb037430387db01c5073e102820113261a040fa85fd0a0e2ac434d8697153241b478e88df0ec106ae3238fd2820707fc102899f03ea190c32f81028353011428581558bbe181a081c6e51631036e08180a3061e036c0be81ff02fe2c6c48e85ab018e1a04100862307ea4bac3ae86db157e41b42e9838d0ec2234c470815507a24ca43bd865d0d521bf20aac0db061e028c0bf817d03fe2c6c36d906d071a16ac06386810ec2234c470820125d624743ae8abf0ba605541e7877882ab036c18780a302fe05f40ff8b1b0db641b41c685ab018e1a043b088df04024bac48e875d157e1e340fa8f1d02aa0ebc32a415583fe247438d91448207028c18780db02fa07fc0bf8b1b123a080c50b8205133e16ac063868107e207d410083e315c60d24179804325d61d7436d8abf20da1e341c6876118d2236446f87eb1e3a224c1d78b130caa1c1457e810502aa049c8ee833a81b7028c18786c901b5037e00e90ce81b707fc1008abb03022a1a051c30f018e081410080a3122a2adc4cc80df05ea1b3406d86cb0d0d036e06380a301be0c3c1008ab7040a266417a86cd01b60bc454b869107ae07fc5418203142624542b4810302b204a40958aab15a21c9431641038146037c3af86c3040208144cc82f1152e031c1878ab705ea1b3434d8ac70b660f5434087e91fe21d8206ec1cb03a61f5c0ac40db840208144cc82f315220bb454e82f1152e080c50983f10c460fd401d804501ba036c561865f04f209dc37e82b905ca31aa06fc1ff0402028c5418203142608144cc8ab7122a0c3c06383f107ea040c06f81cb03520f4c1be837b152e2a9434a87030d0e15a40d581590076010c0228a910ffa2b0a0d5c0c70402028c48a80df014a07fc54182051332029c54e80a9159606ac55b830f157e074c1d3915d0fcd06ae30883f507c61b44827838481bf040c10080a3156e080c50982051332031c06f803b008600f454887a9102206a41be837b152e083455286950f36084c3078c8c8353080c10080a31426040c0d48687069a1e4455b81ff15060e9c0fa884116ce080c10080a3142606a499286868353080c10080a31426031c97587030e022a9456781250d9d037e10082050146266406f80e30fa223843ec8ab703fe2a0c1d3820314260c3c0d48687110204a409581cf15562b443bc8723157d06a6081820101462adc0ff8a83074e07d40d581d507b60dec0d441d58402028c48a830f018e07fc3c68c4d157e06b633787130c5906ae10182010146284c1a381a98e062a920bdc4151a6d040e10080a303fe2a0c187817b157e040c2fb8ab70d860e041d380c70d021ce20bdc20103fe028c5418205133205ec56581a9014e2a7436886ba8353028c100817b15961b0c08185af159e07fc18785b315d617dc55b83810f1e037c54183a70406284c102899903ea42ac55587170d0e0d343ce83db0f6a201407181d9007601140958ac315a210ac7e8417b8402028c36181030b5e2b3c0ff830f0b662bac2fb8ab707021e3c06f8a83074e080c5098205133207d405490ab15561c5c343834d0f3a1ed443980e301c200ec022807715861e547e88473083e136a081c6c30402028c55b83810f1e037c0ff8a83074e080c509830f018e1a040fa876111ba237c78e8343069a0d1c5558687154a1c5c55f85e11122158c99d40df8402028c55b81ff15060e9c1018a13040a266448a830f018e1a040fa83f50c0a17f4283850d0a062bac3668acb0d361a3c34b86c315321d8446f8f1d06920d3454886870cba)))) (q (q (q (ReplayFast.packedGroup 6 0x110c212491d888a444248cc5871a39243e248884b241d242e2228fb8849b467c126805c82df05bc02c48cb800a002446547a18f5a110c3d04903a2f6213a473c441224e06ba0bfc6b302fe455a472c1531465237e2df809c9197039c46585e90199236600a801f1ac9232e00280091195234637088cf8d121ea445344298a9610a2455c43d082d0bce45582f2919b427417248cb81ce3d5406683c503dd230e1568d429183161c79c8491117f439c42748778b0e21da45ec53310ef21dc29542f385e6431242bc857114922ee11d90bc9173008445bc4111fee2292458c48f091222ae2659110914b152c21348998a66152c22080211ff5225e16c82388af7070c04c85bf0c3905be0b781730af60172449c56b0a89222630486130ab1220604d809f0b92070a43ec29f050d21ce30f8558897b12f43124871848609046af4867836e047a424c069094a189426e8488906f124486a482f8c2a17048d5482d89ce1292414c09b21220282413c00508ae017a412c201040a026a3f7c399072e1fbc1f48399072e03d404d482184221a2c406c8951019201e2209110837f06fc154809a900b110c862480389221b6a3fec33505c608e23fdc4bf23551fe61e387288fdf028428d809a8d870edc1fc44a5894a1b0a3f4c033065a483411b47db877208e23ebc3f9065e1e723eac77d0e991f1e01482368f3b096c11b41ed8bd207b23cdc09d073a027a3cbc3c503e51e4e101820102391de617d80f48d97019c3654763878e1e2a15dc2d924090ace15d82b307f11d8628a84fe8ebf1df4394475d8b0e11f23a8c5b90b82122a39cc49108ed1cde220842689bf01a426f84a509111c960a8804c8e470afc11147218516490238fc4131fee10a2373c73323951b960338f710d96499c8e546e38056115c21c46db8b0e3d6a367d06708211b361908f708d970aa40e746c9857e1b72361c4ad0c491af62cd80a28d77410424646af853e0b3c142469583f642aa348c78d1181041e2b18106890b07f4242468f83ee30a2343c3ff2239196e31990c282ab0d040aa465980d24c3a32ac2531fd9191e0fe88888c8b008c960460587f6493a2fec3b9246517de1fd90388be301d48df45dfa3de3e4a2eec0a3212517561c687628ba707ec45241f58c5e07d20d5c50f0355174625492de8b9f03e47b445b38c4e497a2d5c011210516a616a91e48b4347cc7c9459f8f1e225a2c2c6730d5d160e31885d08b0318c42c2455f8b6e4b0a26dc02f1ffd09d633892f484e709d41f7827289b319d459a44d1854e48fa243c069090d128633691ac885747c490f425d8c620972206c67d23f10f6603691e087af01b48ef43d585b247fa1e9c63321b101461018050845b19fc116417b806605ea06dc3bd01b50f461ce92fa879f01b497943cd80de4b321dac5f1254d0ea631992b0874f0f2494943a58c82459a1d1c07123390e161b091b68703171c8de437f8cfe45ca1b4c57b22290c3e2e5879685e7123c24442e5802e111c2084299846e08e4128824f24e109361ae8172845b01d42454229873e170c3b841f58dd219920eac3190429073e33e91f6835f11048c441ab8a2210620d4c3e107de0cea0c0c5a10c12167a0bfc8af103105ee31f913482b70ae410b41558766157c096821f0207056419588310fcd037631384a30832144424440db8e96179c3c540c78c7a4852051c1ff04020c3c0aa8abf014603740c0817f018e036c2e78a810e3e242c7ce875c81b707fc100830f02aa2afc06d80a301ba05fc1018181140e15a410289910f22031c340861103ea0f8c0ad83cd07460e9453a8a710356040c544876111ba2244283850d14f62a1434781ae8207031c06d8791061e028c06e817f030207fc1018201140e15a40ad83cd02aa2afc1d18a75074a29c40d581a910520f44102899112161a0430881f507c6040c44588b902f629ec0e78a6f0d322a142068368839f020c14c417b82061a040ff82010d2e1a4c34e817b150906ae0ff8201121616a42d38a8914f61a4c2c1861107c61e2c3908f9c82f7080410281ff132206ac3718a6d0d5208a435e415b83fe08041878155157e036c05180dd02fe080c0c08a07069a15a4102899112161e4406386810c3e18440fa862307c6056c45f817b14de0df417881a90bfa16a42d385a5151229ec53f8697150a1f1c37186430c8a1aa453c878b082a3e7431e84668353237c34081ff03ea0804303876102062a220bdc201040a07fc4c881f502f6181c283850d14f61a6c542417b83fe08040d4415b81b60c3c05180dd02fe07fc10182010302281c1a6820513221e4406381f502f629bc0ad81a98b52169c544869d14f5056e187820103fe028c06e818103ea036c3c8817f040a26441018a07069a05ec53785691216031c34083f107ea056c5448103111622e434a8699150a0bd437281ab107a190c536837b14e6084c316863f04e105ee1be82f11e39056e06d830f014603740bf81ff040608040c08a07069a15a410289910f22031c34081f507021d8478e88dd05ea0bc44488a8514de141c34d8a7a82ab036c18780a301ba05fc0ff820304020604503834d0ad208144c88791018e1a040fa85d30752055454485a907021d8446e88df11223c74283850d05e229ec542869b14dd055606e83a90146174c06d830f02fe07fc10182010302) (ReplayFast.packedGroup 6 0x309a442c63d16391536442854c9a9318f46a44fef80120a9c91a4fed801a3e727ecc5c50a891af61f1861907d60de435e43698c7a001407c80fd06d1196e31e865a9fa715d42a2465b87ca196a406c80d04193cde14582bf1579312e62586848cb718f432d8f3694fb090c53e4fcf8bda1e2a65bc85310d632da7b6c00d1ed920b639d8c8b0e16170c2a2465b8922196c011882c9e93072c7a4872e8d7710dc35d843a965f072c597872e90430c2c410465b8c7a196a7dbcdcb1a1e49827d0cd1f24c237427c3c01d0f513dbe71e80fb1ce93d263f181329e7717148d54e1d8cf6123218bc2a3062d2b2e0108aca9b6f38bc07d8e689a0f3d8c75c48eda3c6341a3dcc6e11edd1dee16c86790bbd07663bd81d90f7223b267fce6101fa39da565cacb207a1f2232dc3e50cb5322e39d870e8d770f3427586bb25152ce60dd91aa8cb72ce432d8c8b14d932ae265814c991700845868491195600146454cab801a3d8c730465b967236dc79d800d0c5a2c3c2488cff0cb619d4652ce3f01f2398232dc9f709221a040028cab01f2358c32d85571c721b846524cab8d02001470e8d6b1956196c5034f3b804214cc6268f3696732ce479d8f489eff0a9478b4f49801a3d8c7a0ce3f01f639da79dd0e11e6f00346bbcf631dbd2ce66db8b39001a18b46a486791dd5333e00e8ab496731aa434080051a922ce476f84911aee32ac6674e4b854a086a711ce6701f638926dbc00d1ec63a526a0c67d051104561348457022a3504413411584d2086408a88269aef124467f4d518e76086c6a7c70f045308a438547678e1e1c2c3b385449a9b0fe49728371050135260068f629a830e143344d07a43244cc1299155046e086417b83bf256e0fe267fc005002e435266ac73b0e4d32de2488cb699a743a412a821924f2085a668d2b70285333e6c8865b1dc92c763968727163a10ea666c67924c1332e2e384c899934984152882499870a8c660c3190435312e3ac90d6964f0b5c2ef413f827e2c9a1b4c36902f6312c0a685f3222d32fe006862c996f400c20748cf8936233a656c43d217932ae370831d1e2e0864145823b0d12228c453888f10d2400c85e4ca58922001421c843b087a132c23d886310c2223c4508f6e993b103c426884f111e22547b74c8b8aae42d2638c63d1ec531ae265848f098d31a62998c4d8b0e124479e4c4b829a0da4064817a988f14cc172909510a51e761218c30827f001409f432d865a1e721b4c3390aae0da48b2413f89ea0b7c6a4813f07ed0da611b8369029131164598fca965b005c22390c4964f2cb459344bd896a12f2621c28b248d30ce8e48f3b1e4930b62488c2c89e7154c279843a9863185c8a44c2fa1424622616c85110d2400c8c44c2b8b2a0d9a614c8d51b75309e2a984f10875304e2ca848a8faf0b2c3eb4bfd8486455c3908f508d6b1dcc35a4a0ba51a282a5f1c2910f911f5e16a87d68f93008424d81a70f92104a5d5c2f707ba0ba25b4c90308252cde1628b3696cf1d9c2cc4b3f89a6411a59acb351cd92cee073809c9673049c0bc80fe966f45e47e54b3581f638d2598c37707464cbc1459096965f1fdc0c34b2d800a0f3c16f84f503260fda416c00521a9153e246882d091511562a7845508712cae27583cd24912c9e002800909ea0f3c6a482df01aa0eec97e4b23a38e0fda58ec3c324212c6e2a7843896330f440ce4b179caa03e47194b15848e088a584c5871e9129b65848a6c9627125436d4b1188fa3cfc4524b0f9cb203e471b4b0d9cb203f47374b0981f603e47254b0381ce00140048f5501960a242f983bb03dd2c063be90fe95fb054402d4afb899e246257cce5b01fa39c23a9c75308512bd62678f4282ff1b840bf4aeb9cde03ec71b4ae986064402571c37305112b6e16f87ab800a002414483f706ca1eaa56cc44111492b5e3d684cf10d611ea567c86b22192b2e24d8f5d24fe104a364c77d0d912a2e00e8a8a958f217445247c98f920232562c5f303dd2b0e2659056957f126c148808c957b090c6839156957711048b54ab99ce603f472e4ab7891e433a55ac49b219d2ace2208856917314cc45c4ab1873a0a1a557c49b21892aae18186fe950f10f45434aa78936414a552c2d902f502be63e80ae95433e1c21248cb8012232c2464a9d803e38ca54dc4d7058a3d5a54cc02321a52a5e01180211c452a560df92e4952322b44054a8d8b2a12324f5c44313d520863ac882095171104862457b891e15ea543c0d700b90bce00482f2950b110442f8853150710948d181ae94df10a40e58a6e94ff152c26b905e94fb0834390915694f3039c02c4a77801229d686791a320bd29ce073809a94e3389407c8e4c94df3e140574a6d9c3a03f47104a61865e08e252bc02114ab14cc86749ab9356399a50bc5512395283e73a80fd1cbd282e12190bc940f396c07c8e3893f3394c07c8e2e93ef397c07c8e3c93db38ec07c8e5c93d7449c90749ad888235da4d5c0fd1c99267e16b817a933308d411c835104f1265674782471cfd264e21291d72179255e02c843d04763ff2406c80d0d1115ee26588e6831f00240c7809f013a0e742bd418f801218740c7809c91bf039c004861d11be4712492c0150886248e299916a9157152c43b852d0db63ee424788aa9243110c29988b6849b039c002824c923f)) (q (ReplayFast.packedGroup 6 0x101e185831f04220fbc14591d2880b11d401084070d7e2bac32d8b350a96008c711801d057600347c18f6f1e3e215442c888d10ca4434202867d0a62233a35fc4750042196c2038b35001a0aec33d9021207a2b6442a888d08823e0c7b780231c460074298c0090a62327c9308da88b5348648f1825322aa0a742d44475880e0aec3d586bf0a9611d433a8a7711322482546cff71e3d248620387ab0d7e152c15d84750cea29dc299892094ef2bac8858f6e92430aec23a866f0f56101c53b89211db243cc77049218d7e22e421e892102020aec23a866f0cea189c2a587ab024e1004546905f21c213347734a8d9b121cec2c190d90cd20c1c37d8357215529de57590f3209911d635f8ab3080e233c2998474919f0034810903c88eb1afc3d5800d204211d476c46bf8f56101c15d865b166a3b3c29986bf0cde43cc76946bf8cb6101c0068fa71d5e40847688b350a661eac76786bf222a433a35fc65b166a14cc15d86bf08263ce424784931da622ee6e488778eca0ab435247ab880e0aec004867b0f5621dc220889915b23fe442a852d10962234829848f0c0e22ec7118a771c4122ee2038899001a3e9c6db8009158d21de15d867b080e049c0069021207a040429980ff0f560aec004843f2242181a3d5c2bb080e196c59a8533001239b455b86068d7f21440048a7c8c0f19ec609443f8cf62a32203c2bb0cfa101a204c8a51e7e1d72203c8cf02f221dc21f84070812229442c88650eba101c4528855111a008c00e8127057600347c190210c0e3a3476e8ed90a6203fa303c407114a2154450888d081214b409382bb01fe00348108f83004600743168d450c0e14bc2988dbb0d7e3a42297c6e11896192a21fc43f10ee233c006902110ae110420186db1db10d8e1368362887f10fc467852f10ad181e00491268a633c5c18e8f7f054e086445d8dce8a5f233c43b800d05763e0c8108fa7024e05e407f85270a9611042218e8f1a2a3b8c8738d8b063a1cbc82f8a9b24521fdc2658e05062e4b943d5443f919e215c093817901fe003415d8fa720423e0c43b85270a5e14c4467854b087a1104221843f08063b8c8738d8b1536381468a8d171a2605e409380050c0e2a546e6460782f2049c00280091f0e1cbc000905f10361fdc3e184cb09aa12343d586070b1e0afc16d81ef044e088c0668325064608f406b8f1d051e022a53bc31d0e1e0864399919a90ef003415d8f8310ee007453b88cf02f2002488e9091224f3e84749511d801a408400e854b024e00246a2844115b2215442d884b1ece102c295848f0afe122c7db8e8c90ef003481088cf1ff229dc0bc812710ee35166a280fe9ff311047fc8ad89a8b37347bf8e8e90ef233c2a5887714ee002455a905f219e215c265848f088212246a24a77801a3e9c4678a770a96008c43b8eb1119e0024563911ca243123c26584131fee10a2563c023158d44760069021119e152c01188771db2233c53bc54b004629da467c00d1f4e233c32d8eaea22f1e043a751158012342485a8e8b0936309c76950c38c7e3d8a467c65b119e007401180092169233e09382bb0cb600348108ed11f0605e400480ff1daa3c1c68480091d1642d478b8c2705163b4c37088ce8d7f44b425787650d3e1a9418186be952b2a540b3919ea16b342486142bb857633fc88a862705763d0429980211cee03ec32d8ed7024e22644908ee51b2222e421e873b0b0619a4183826d215642d476f84758a961eb482f90cf10f211d4295511585763d0432d8ed7001a2264887d0211dc9441673680fd1cad44062b5872ca1ff086410d8251055d43a619a82e10471439e00690211d6516a62d483f8a1b31cec645882d0ae6186c7fec58318d319a43d7c3070df50aee86c8179001a1ebc15d8eeb0c7e3e9c1f28d7718d2424465247afa1b205e40048eb90f5e3294010853318d243fc74a90e91ffa439a634c021001a189c339867f1aee31a477450ff801a00248108ee517fb11048ca8a7c8f5f00347bd8eeb0012424476f867f20423b9422088a510aa217c40487af16062ff4874cd231d2a49846e950e795963ba286cc65b1dad2c0e00e87ac952b00240738a951605334e31a8cd2a1af1cec38450c39b92498474542bb8cf2001400482bb05b218ec14490c30471434e2968c4ca1870edc1bc4ffd8ce6002461382a71ff942d633886770df542ae002861b0a42463284bc6771ef1424e2668918a123161c2668752958f11045638a7c9e0f1ea453ec811103629f26a2cd451e0e309c752508b8f5e29f232dc63d0cb5420e1858f5d101e083a836c7650d3d196e32d800d1ec618b43398ee8a00719cc80142ab8ce60aac1b5828682270824089506789a624627a9cf530f3d4136826866f1e81415e2c3847ea0a308d492e805ca09f0c1407a504d9ce603ec71d503d9c7203ec7385039993e03e465950318c4e0a1416691d2a0571ba43334fd38eca3f4a806c23b221d0d9e15688d506ce12bc3a486a49fa71c4438587511fa5400e15684af0d453ffe36f86b28c2f185c7b04f998eca1c426e2c0fd001a309c15383e307d645d47b18378904f0c5c7cc83f8826f124c6e24115822a1b8c1348137104d3fc620080090ce6309c1538ff09ffb0f8c1f58379050d3fc630c8623104a47ea7f7c1cb030d309e3398fee8ba715a42e94b1d8c7a) (ReplayFast.packedGroup 6 0x442e37e83b10dfd43ce2b585c30c4943c60138144a1d701a40074189831207c2874c7170e9d024e1ce809321d218540e250e981263fd2873c5e70b2d43662c38182a1830cec31f8234a16b0bec1424d178a42345a855c62b10f9427603382a50501423614e908384c2085a835c64111d941462279198a09b01a42e7501d8732071a806c023100d1b0e1a786c29fff1d9433792eb0e9e179c2dc85989ff30b8c1994ff78a5a04827e9c339006608da7dbc11d024217140e2413f80da04fc0074fad8b72179c3124d0b802a0904685411b823605ca460c2dd11813e8633c863b24061b527c3c00305113d3e98684fe9e3b00cc0a24f1b8a261b1c88c4dc580ea19fc14246d78c6e1b5a558c071156206626dbc30101260af2689c24f1a252b160658ac5019d353601782309a8b148437e41198232070a68bc30901e5344e14e8216999b0efc17e83f8817b027428a80bd235533260a9801302211f5633a87d4993b16e42b585e30c49312e846870e9867124c23e4c13869e0d54385445188a243ac3314b69833217a40d04b2b895610622c5c2f70b152c9e12090710e42088a586c5f309fd2be618e821895974bb42e484c88faf01ac6a646958c7e1f5a1d6c3ad0d291a462ec86908a9f01942a745a9805216a2553c01d154d041e2d881068d1f1e3434742bb8c820aea53bc06714ed23b601488ec822b18cc08a4ac78026482a3c7c067199919561f786548bab1e3c2ea440580da1012196c027065913ce01884f288ab18f422a48978c76225a0dfc067037d21f6033887c8d5f019c35745d18ce2174255dc025233d181e0398606887f01cc21f42ab80e20aaa26fc67709bd1b8e31986e2885718f48b243d9885600bc1ec4ab981ce009402e458b83460f14174454f8b1616442a74ab7836e066255ac1c9034521262bf81a28b17153c2c58848941f0ffc80e4921805e01b4007862b0809237e1fe8f4e919f0b6431d8234918b49ac36a48c1859e0fe2427c66f20451f8601b83d900da2c9a3e3c2bf1a811ec63b2874c8eef111c1249222880b18fc01782d707b229842024761854e3c5a39ac51d21e11b061ff86350eed1aee31a825f0f8d1a1603392608cb70ff48a142bb806e0aea32bcf8b0c260712310c269043114c60368286880f001c669440589b60b5c87491ea871701bc27580310d750aee1d4845704be414214ac0311655044e089840514da14cc010865b220a0a5458682bb001a0e2c57c84410822213479184071f06283a203c4cd08490e2e089840514da14cc32d9105052a2c3415d8a6d004200347c19021141e19bc2668c3315710d2e7ff86be85e71d947d64295880a044c32d910514da008415d867b001a40843608af8831f1ba43314113857619f40c78113080a0aec17985330c420a5432b42f3880e0bcc010818f022631340068fa71d622ad40048fb7119e3a32179c113080e10145878c4d0c420a5600e8ab2831f044c20384050cb62a0c4608ece822714c429980210576101c32d892102262b2c33d800d00123e0c8108fa114ee1a040048dcd22b6110464e91a307e5044e15d800d0cf63e9c298865b0576101c2998921004219ec00680091f06063c0898e9317fa3ada089c5310042196c15d84070a662484220841110a61f844278895109a223c791867b00121b8485e864b06962ad41f98427099615242448735091e23145b4868510460bbc3d8838b02260a520c7c00d0cf64084010810102f22ad46e6800d0cf640847c1800905e6433c221848f1b161224245818f11be163c3b049218cf60024490800d0cf6408486180210cf600247458eaf152b3c1c7684531857619ec202865b001a2a0c8108a07088214c43108ab293f33f2c83584248c43196c2028a83001a0aec8108a0708823e9c4fc800914ee18845388bfd14fa14948604921840e2b2c85a48bb801a3e9a32bc00d161e161c3d68f8310d63c6c4fb46218046008453845b386162482203c65b05761014310867d0b6600246648407001a2a5432b80210a66427481084130822124c2208dcc8caf343c6138eda8c43101c15d867d001a3e9c32b82bb0cfa101400688bb004214cc7c19021156e3a4c7478e8d099a188243bc67d10ed2ade2998021057619f44678abb21cd233e00682bb0cfa40847c18533004200245fe8ed921263b8a45dc67d001a002453889f9004640843d48a7d140d195e15d867d080a196c7678a831da6161c01085331e7a123c24988ba880f101c15d867b0cb610142d98179001a2a54080802101fe195c8108ee10d83110417946578cf600241538c27119e3714142821707ea1b043b2865723a52a564f69039184d16ce7698d09184d101e54a82bb0cf600347d382bb080a2b1c29980210cf6003400484071d6a3a448108bfd1dc1101e299802102020aec33d800d06ce40842038e8f156e36ea203c2bb0cf60034316800908023e0c810840710a641cc24784890eca1a7c28985b2880f10343f98765080e2482563c67b001a27b41b390211566281c55bc4410a612ace6d480f91b652a5615d800d2186196c2028a830a66008415d867b001a00242009021020219ec7458ed31d5e3b441b389210486420c6e44a839cae03e471a4a778cfa3322490c67b1fa5233e15387ab8eca1a8235fcf231e42109480682228a6300741794475888229f442e88511505))) (q (q (ReplayFast.packedGroup 6 0xfc413b82bf040a080430c8f190bb61efc262898d022e10f420c88bd1a96111c69748bd887a106468a84471a5631fc45e8d32931b33f467c8c7519ee33ec45ec6e1092a411a3dfc2a7042d045e15f83fd1a2a08141008f190c460fd437e82470446206c40c87bf10d222bc56381171f96351c59e8c86822f08141008f190c3e188c30c811708e213045478b6b117a31fc6428ff1001d22f600880810095045e10282011e32188c30c8219042e0a9c65484c5022e10722edc08707e20fac1fa83e3196232e4637824700223d4a1d6cc59040a07fc1eb867d010e0fc410083eb0c460fd41f18d09117a26944c68cb1160a09dc65c8f83088a091c65e86fd13662a3c5b886e119760eb46578f19054e31bc03f8b42875b316468483f507c60fc404383eb131a2c1465c8445040a19f445e81ff07ae09dc65882471366188c4d28f830dfa2dc417a8203145200f45728cbd1892029453e885d0676109c212919d0bb61aac1d68d0b07062af2582c9a524c926364d29265131926961ff80070591263662c8d09134a08140ff83d707e20fd413b898d040a080c439854b13760114518498d810e187c30880470092156410281ff040625ec04383f107c62634097833b1309269633e88bd134a2c14439c0870c2221ca4d2c20503fe0f5c04383f107c60cea45ec61f0c4611bc96e84688593184410281ff0c4603348a180ca84274aec025417d8cf2180a0a4c78d1079021e0438d09059231640be867f0426340c59082c918b222f464f80130f3e3c841098d0302fa19fc0ff8203182e151c0a48321067233b483a89a4982f0b2462c80871a1222f464f80131f712c8622289a5a5ba3452109c0870c460b2430f840108d2342462c8443117a327c1f8820504020fac30c82030a8a14cc56089f114b604140218c0316da0c7c1098f19176201fc63c48bd81f2080410188bd1f56340a45ec0f9059231640438d090402080c00b84430f5a214c93e8410810f080c0ff8035184a053426582c918b205f41e68c8f00ea19fc0938205040203f481c8113198a004c681879f000240a463e87c318f203640d380b10e42021a164c0270592340c0898a0f02f90b260be80750cfe0b2414282bf07fe173c64f8027040a0804101902918f2283c02c801901fa08ec35e8f53183e33b2164c17d07fe01d42e78c9f004e081410082030592337c78c82a718f2463402c8d1b003210f411d82691a2a1eb47bd889f217a347a164c17d07fe01d4013867f07e208141f583f50406081c164848925aa0af445e8d031f8601648b28270917b05f403a8207059208b41ff85cf193e007c10181ff004e044c0a385470afe05f41ff80750b9e22f464f42c9a2a6326c681417d840a0804687817d18f23c640338cdf134a323c5908d09099e209404e82ad091e0b2423d886b182e31642e78c9f003e1eb260bc17d18f2019c10282011642342404e848f1a1e269464784cf104a11ec43088091e32337c145907122aa33b2590c1ff040600d46128205040205f463c8f1919be343c09380fd207245ec662801f13fb123c36d49a582fa31e40338611040a07fc30c903322b63fa407e88250b32305a0becd0f024e184430c817d01fa40e466285990032161c051836519c505f60be8cc500e245ca0bec17d0c2218640bc859882fb07fc101817d1e3a33b24cbc4d320ad05f68cd8cc51a1e18440ff862304063fa4684915b191e13e4267817d01b2316401390f1028e0c842a38b2082fb08140ff8201132e26940be89fca2b7184410281ff0c4601b48ad903322870b7c27b4ceb99d6450c67c4ceb8482091c6754b25814e02ac59251a180421eb28cfc023041d467630f83f10c460fd423782772579463610282032319466e0ff820100e2066a8cac01f20bd46462548418a2d73d8c35e4c1fa2d6430a60bc27b01452ca62268fc88d7b184435e4b21840a080c02c805b047610f440e46b98c6e1ca435c8662960b07fc1018b05148e28640978a5c960b2c8460b812b16092c86096812916412876308862309f207fc69c8a1d183e04a4594514d8c76453269cd1911a7245e469f5191899e135c6a3518d804e016a8c3c3fd107318e48a644f5840a07fc27a8838960f165c0514a1b83fe286c583517b840a0804004809ca2f313342698c929e633cc483c51738c2207fc1008619033606641bb8596a2d707fc101800d1e3945568aa820303fe3c7619c8f1ca2ab00548a9848f01fa340c6628c9b0db6343a64dc3eb07ea326a8a9c11322a619fc1ff862d22d6455420086230c32496c1f883f50c624b1c13892cea2d745548b09152a2cf31e464f8f2d1989459610281ff07ae18443119145204618ec27f516187fe01d48bb515b840a07fc9695155a2a61004311861924b60a2c247915518b201d41ff800f006e005c66f8f3120e233b28aacc59002e43142218d08a2a71004311861922a612fa8a1c249048e33624c5c0491315446e1ff911a98db008400e8c6c8f270c743c94c5f98be318c2218d3a8a7f032c068803109ed05860b0853b023d14e629c853f0c4945061af913585fe09da88dc025223515de2bb8170a26710f433451279f0e08e41e283f8a24311047fd511d89263cf288ac239005209e27c3c23705f208e208dc577023537f620e846681ef0c1407b4233846608c43138f869bf737ec6fe84cd1bf1) (ReplayFast.packedGroup 6 0x1904240c3fb1ef910b63198f2e815310b420c40418152010433f863d131910d6319844d086a120420c4041810a010400291728bb70fc41fa82770f4e08644124041839a01041e6c63d0f8d01062a386110c462c1c1e68041018d0f3604281cd07f62a3c04383f103fe0f8c101833b001e065c50f812f149d02a610281ff0062033426583cd007a1eb443580a88147021405181298bb6348a051c0a30cfa07344d28d08815311fc68740a3810a021c30f8611040a07fc10086190406165c05181290ab2268c509898f015200c403580cb04f63f1451d807f191102a64d186110c32165c64c82050406263c0ff8a1f0c22188c0548a650083010427e49a38406073410280870c22187c09485591eb2021454780710a7e327c0a98c588253184430c8597010a2a3c04383f103fe08041f583e30406299c5998ad10252308c19d80710a7e327c0a98105182231648f1831e9323133c23d47c78cfa40fa3d3c7a70f8d263681f81cc90e7318c3708c648f4f1e9c547482599d6318c62a824318ad1f1e54781ff04062b823d3c7a7025e04b450a47a7951e07fc1018a3102522b9a3c9ca8f03fe080c3c98a5114d11e4e54781ff040629a4097812d14411af6319903e8b3b00c427e44338006016a218d0cd0849021621986bd0cf60734100820520520f8c21883fb0c220fac31183f507ca3dec03a81170c7a13fc24482e92246123c14282bd0516021401e87a30f8a459a219c08707e20f8c218833b039a0fec30f86110d7a045c7b18f7b0c7a15642198c8e886307341fd863f22d500f60e683fb007a10c431f859d00ca45aa2cec03d039a08041029029086218fc1fd882521862b7458344339a72184431184fd151e080c50d8a1d025e04ac5254431886610c466f801f193d10ce01e8067104a10cc0e68201040a40a43088619040614fc2cc80a304f61e4c3d38a810b391e4e01d87928f4f184430c81cd0402081401e90290b32028c1b28a8f03fe318462981cb0b0e2bdc4d480ab0f4d1e4e2188cdf002a31622cec431039a0fc410283f5040601644c6827088670104219453f81f645ca219c03d039a080410290290866018c41281170a7e09ec583453f8c2208140ff86230a7d10ce218803d039a080410290290f8e123c5478203191a325464b8015189e3d64649917908523cfc88644318402081478c803c810b07341008203182d01f62a190b8807b2b9401e8c790032327c0e683fb151e021c30f861107e208140ff820107c6080c218916b0c7e18f419d855900fa02140958a0900f22612218c0fb0f2502161028201155201e44f2407d951e08140ff8201040604bc5088079255d01060e6803f87f63dea01ec07d007a006463c403d807a31e462c8203039a08147ac8a8f010e187c30885590b3a21cc8cc81cc807b07fc1018041007a00fc50c407d95ca10c463c81cd0032004403e841508662a3c04288738a96328a042c20104060212219c1cd040a08041018f5918a2021618e812480fb08140ff8201010a264403e8a7a810b08140ff808500f2268a218cc790b3a004400c81cd07f6081410188731eb210cc2188c5122d601c48094ae599be006c63c4a81800a3eaa531c0fb1fcd167610281ff0402269c03c8a80839b2b940e6807302f2316c53141cd95ca16740e68d0322a60fac1f1917505920de2338c67118bf0ffc31641cd95ca167468191530c46186462f81cd0991317e6848ae518be31b6338879898bf2b942ce84af1a06454c62f8023003a31b478b8c7298bf1674681848f0f5a214c82990c51a06188c30f84670b3a123c100820318be433c2968c750a66047c6534c75840a080c002805a95cb167468186190c462b94260459d9a06167400e8c790f8f08141008fae8b3b167463a822d098e045c2bf84cb191e2a3c03a87c7022601d453147c7965e3d5c1b287c698eb167463a8cc503fe080403883770226066263ac59d1a1e045c54781790c2218642cc80a306ca161c5978c8e95cb019c5724c6f80de4a022cecc5b0b3a01c40bc8a62960f184430c8b068b3b34dc1f183eb06f2184430c80a30b3a0dfc15f84c7099601d4547820503fe080c6628c6f003a3d5c64783d7079a33b468491111ea610f4221823b00c23162637c2050402027463c4c5b8226340a624c4931eb530960d39302983f0b6491e4c17863a3e925b8c63307c92b9657292d496430ff480847cd8f9a02c2572d1531049045e0368116957b10f47e449a1820a296a4bdc67d201d010610281ff04062684020897a951f021c65949a58c7a40fa164c3fd18e1045e1028203022e009468c89a5059210b402d42c9840a07fc08b802501960b7c31183f5151e1bf415f8d1909960f5c33e80870c3e0fc410192cf059208ec138805b087a119c55e8ae519f634f465d8b0598b610a2572c2a709521a8a55ecabd0446206c40a885d111a109469f90bd1a752af667a8cfd13f233e24d2d159134a3d8a547c4f516092636102820308c2016a2edc3770b2a028a27ac67d075b0ff480741178cfa0eb41fe900f040a07fc1d6803101960afc06684cb09ea0f3462c83d7022e176c67e8cd919f200541fe87a911663f2c67d88bd8c7a45122edc20503fe0f5c62c83ad00620f3427a80cb019a132c08b82bf0bb6337c00a8d1519be2af414588248bb733ac63c8011057e3d4a08bc62307ea)) (q (ReplayFast.packedGroup 6 0x3dfc67a4cf789ae27e20e1d213110103a603180e881eb20a407a8615038533d601080171ac533b66768021003a005c6aa4ced99da35940088daa99db00640098d5a99d7416c8fe4ce38c363ef2243c85d10d23fca21dc43b2162121a057c0d9015e1e7a66fc6ff22061bea177c2ef07060f6a118cd4d046200cc0f94cd98ce64692361c38f0d8533562f2850f0405334e14e8201077a0f1c14445db85f20fbc1f0867d0bb51b8e2f583f48ad71b8c85c8c35075215ac2e085eb142a080a668c73b1916170c3854ccd880e3e8a664c5752201331e3188cd4882b19ec31284150b1e122a617c493185d31e631b8c78998b0ffc8264ac79f76400c8ec912c957b086c10b830b0476332455e8ac6883742a4857844d0bd6106a65ec1a303360e4c91840c181821de2274c63909d210c265dc4d3092611ea65cc21900be046c7e44caf8c5632ba659c071196319cc15387bf195f0a1c142821b245a0be459946f18efa19d426c86d30de243e2654c8c12325329e1ae8276994748b4460923c993f0e8c79b9192883710647e4850f0a710e968ea83a50a1e106a64ec67b2045326e89c804c9933009c8514c97804e057464ac05f00b2147c2334c278336309c0d04c9386ee0f3a647c49122d93236248912890a3217442884252346103a644c0730b2a48e20e0c1c1023d1e9622087a5154d02f60db80bc990f089c73f4c8585f649ea0f7c3c903dd31fe18383510401075e817807f03ad1976183865d221531e63be86750da9293e33d8a4e98eb07cc8e681f0977f062c7c4432b8682087c19546958a160bb2284c50b0a1227141848bbe83b300a434a40ad8bc202b435681d898e70d74137456781f23cd20acc0450686159c0ac4c6786f20ee41424c658ada080a2d0c3b70b4104161ff90e6810302040828d54828f001c00685f30bd6051a631c0070016354a630c6290cce198c17c8c5b86be080262cd3092325315e1c88c5586e60802629c37907723eea32fc3070cbe4882628c56108063efa22ec45d1f912f160f891cd074d1d163a2820297232f148378b9085db029c17680e2989f0d842be8f8a984f0eec0f941ef8bea07ba029c0531f19021e28d8086957b14b455e43478212142c1a3916e9847082460bc83f1823208c14d4bfd84e609dc17f8f1696670e3c1dc82009137006c14884950dc2203244ac6e1217a1a2444a889a963f00dc32082352302086410b83bf00792c1e038877a95ef1ba48924ae7800a083c208830b1fed2b96891827507d64642570c02317f92b7633f859506ee1d52243c7dd1082121a568c3e907ba0a1c140867905d1079603681e503b60324144920506f12ac6317902a951f154c21d4a8183b605124cac995048209247594a7b9b0a11046c34a69848635fc2208d80935b35cc4d68d7094cf486c532c445088e3b0a528cb810b5a2de2271c4e3040506ce58f81b2949f16242454a4b80463c9251dc35f0e1528861c881a0943f3b242498eda943b190406392ef0bca080a250c02d03b6051a0c7c18f253a128250dc36b156128661fe8f9a8f271e4c507425784ae096c1004a158a1e116622c8418811f00ac1fe81b504d204540478a1388ae00ac02e4a0987ce0d5c7db49e58a82080a45bc017088622da4d4c009000a033a4d1ccb504452676288851d09b125664ac862c807b00f466848c1807a230229cc03d0a71263e01e90f2931b00f46664873807a3eb2420c03d19391b0e01e86c2907700f47a74827807a449a2a7c03d0a9d101e01e8406904b00f487f47d7807a209a25ec03d09791e9e01e8cd28ef700f43bd4793807a309a3c7c03d0fad1b9601e878e8d0b00f43424695807a1a52252c03d0949196601e86e4856700f41594625807a4bda14cc03d0531188e01e8658855f00f4157461f807a4a9230cc03d24e50ad601e82b489a300f42684611807a4aaa302c03d25c917f601e92da8bf300f482045f7807a47b220dc03d0835177e01e926c8bb700f48f545a1807a479a2cec03d0c0914fe01e85fc89fb00f42fb4481807a48da21ac03d24a510c601e9248885f00f42d0442d807a177a1fcc03d2499050e01e814287eb00f485243f1807a423a1f5c03d1f8d0f8e01e8fe4840b00f441d4203807a1892100c03d07f107fe2208cc6839b11242518418833f12a40018005224610bc20c412b89521072094c303244103ce03785f881471e341d78840810f025c97c408580de1742020c0f31fea42d201ec08500e20104547854b014604a401e87ad10d6123c04281ff0402343c23e92ad0afe021c64741298252021208bc3fb1f4d0106020808503fe08040cf4087810e066a051c0a3022e348a051cc8f010a07fc10080a3025601040cfc57f033a0ddc691412b807a1eb442f81cd099e10c2051c0851a46181c6874087810a01ac10281ff000a0334265803d20c22a3a020c0a31a1202140388203039a08147ac8547010a2a3c043861107e207fc31183e3008204ac09684fd033e10d429f833b133a0fac854859d08590fae04383f107c60cec1f5862307ea09dc37e85db0f4e1e4c18f80430f7e21cc63344358c7212040e6419f839a08041028a8f025a04ac1018f590a8e02140ff8619215210d40cf4619810e0fc410281ff07ea0f8c13b833b133a1e9c0218c5889fb19041f280c7040a18440ff86230c320f5c27e4619839a) (q (ReplayFast.packedGroup 6 0x2aa086c10d169904b63c68cf31a5234b469a8b4b16a626f416284450106324462e8d43190104361d783ab16a503860fb81fd1a62266c4d789bd0d5a17cc4db40ab8b5a14142e68c5102020e140bb802700b9029e2e68b6b16ee26d45ac8b4f16fa2d845bc8b450ac207f4285833f07060eac3c6883d0d222dec35685e516e9028e2e6821507d20bac096810d0682028c053878d075e02ac5d689c5177614245c6856103fa087c07085a5177a17a42f280d1164a2edc2108df881c3224441a832681570ebc3c685cd0b5a02ac4e18bb3171607f4283855b1fb622443568835175e0cac2f9812f15d902ae2d683410ac2141420180ab18a222440aa883d020206c441a8077070a071c093832b152502ae0fe8cf1043e26fa053c34117a22e545da8bc113922e6c2ad83ab043e141420185ad03fa05646798fbf061a20f2051c5cd014602ac61c8bed014e3032055c34101c2100c0a4820917b627741d5821f19e602aa0a4c4030a0a05646738ce5043e055404189d281c316b41a089f5180e31045f481fd0a0e0e0c104855b0756087c66d883c81470d042e6878d075e028c07085ad029227344eb89f3043e0e0c104855b1d02335c41e883f092e30420a4c5ad0682158428284030292272c10f815919e20554147883c82930e0c104907c81c327bc4ec89cf014f082410f815881470ebc3c683410b9a07f405580a30a16011c0708bd7043e05640a48389051e0df455180e517f61f444158831058e0cac05280a7024e2efc57f41498a1615840fe85cd07b620f43ec85a50d2a302c2f48afe81c307f41d7878d06820e0c104814881470d045ff8be50706082410f80a31d0a3a0440f8b2d049502ae0fe85ad0a0e020c0aa80ab0ab630141c18c228157020c28381fd111622443da886f05de038424f8bd5014a02ac23984fb180105562d6856102a9043608689d517f22e5c5f98bf717e207f43c685ad0a0a020c2ad8155911621bc443410d868a05545d18b9f173a2e9c4e08b890ab616b428280470f1a07f41d9864711163f6c628883d103e1ed4086830d0496185c0714155868a0e0c104829702aa2f7c5ee84031d390a5e4f48c19183a142c0238083110e1f4c07241558f1a0ecc0aa89df13c215842d68505080641f20aac3b30f1a07f40a4c83f10460a5a096c12d18422e8460d8be113c62fd43c683830412020c1d981fd068a305a096c5cd042a05240968b991812303c4ed850501060ebc02380e522ba1f42096c149068217340aa8bc9179a2ee45c789c70aba1e341d78505043e07f4023812d05360dec1938ba9106a1f64448805d05da169c0138aef238e2f2a14dc3af0f1a173441e86910b4e1ab45e585e5178505561c1820902b2087c5f7815513a105667408e8508823a0a0aac3af0f1a0d040fe8047014620fc40f882304960a6c10f808317d505261a08bb1187a30dc4f88c0307061e341d7808303fa308a081c06102b2040c4c58155025a052452d4155974230545fa8209135905260968c3d187605545f3412d935a29a46c1821f171e08245ec410382920ca43f58043020626b45348d831b26087c2018b8d04122f5a081c0430ac6040c5ea8b8b17d204241c1878d075e1212081c3490756087c0818d7f1b063604096864b23ae1cda3f5c34903f61fac4e189cd13ae27d44f98383075604b4051883306551fae02489ad14d2360c6c9821f0806273a194c329138227544ef8209009226b2194c56300860ca45f88b9d17ba3064084838307661e342424329935a29a46c9840317e608245cf4149865228f45218a49130a28dc5268a4714a60ecc1a285ad0a0a07f41c1855b02910ca6194897f130626044c389890412087c2018e8086530d040fe8329148a28fc52e8a5f147229641d5855b0f1a0e0c2d687e78a0e20f2194c047135a29a46c18d93043e100c52041598fd605645118a35144e28945188a2b145225f41c1878d075e0cfc2ad85ad0a0a07f441e41598ac60ca40ac8b4116c22d545af834381060d1a194c56303f626c44da89bd136604242d6850508061e347df41598686158c0fd83290a1605640968b87169229445ae878d075e0e0c41e43298686158c0fd8b4316ae2dac5b983830b5a141c3c6921c82b3142c02281590fce1fb441887b501ca0ca45a5808316f90ca61a183af06511fae5a38b8116c62e145178b6d13722d6c09681fb068605641c187eb01452e0e31b87650ded262e5c1898b13e12e0e023804314b51a36316868d1ef61bda5bdcb7b0b4e16b45c14b7b96f616945bb46938b8e1a4c3b845218a420c2437f862f0df5352e306861b0ab1351e25182029a7f163c29c44158cf645c459587dd0a221052137c73b0c4e160c334830704dd1ec633787b095ef18bc57b4085810a01bc31284e1224534f618e8f1715f245043874d3b8e5a1ca41de8fce9a733e1c11c92b7166534de0db811c83af0bc40eb4d33813a470c04f44b5857212d41794a8f8c7a2a3a697c449040534ae7e485830a321892691d0210c5a18f42374d1f89c2122250ac439086e28543714d1b8be603243cb4d1982ba43c268ac43d2331343e0fc81f721b102f605e84889a17006439744f1805a4002271c4f109c534262e082028a2b113c21540c18a2a030267cc02319f2340e00b8d6e99fb0edc1e0819899f70b8c83f83c3047133e600b801d1ab2) (ReplayFast.packedGroup 6 0x18a43bf873080ab1d9486b805480ff01fc2ea405585e606b43d885bb0232335433787650d42146410185e91ec61c247cc835b22160bf418480d105d60f842c785930b9a1c6438d863d1f061d3c1c78681032e469c18f800300123eec080811f029e4bfc2608151189e10048cc803b087a038402a812f0322038c2d8853510f6220c4708801064e40bc5d28bd315e62f1c0568b92832316bc29a87f10eb5038e5668adf15122a7c55680ad875e02b202ac2030b9a17ec2ff855b00aa1d6c46988db11ba23843da87ff0322038c56a915f155106464d391631405038e8178b9101c5038693780e1159227ec03f8bc2825f0c8c0c885b10b5e2a240978aac864714d443d88830f6e238440088dd0eb60c8c1928327205e2b7c8af8aac864f28148af89e6864b2e940978af286472f3c500902f15a506b63b281ad0e11047e7cc838f0eca1c2433786a10ca60bcc1ad82010dd60bf408f87130f61047e28c866f0b76047c8d38fbb00120702186c5bb0bca3eca0cbc2f30eca1c2433786a10a32197410b41198eca1cf43844055987e2f3c5358d230232015401d8ad303ae28020c8c5b10b5e2b4a08fc1970322047a0abd00902ad0bc686b900b0b050bbe21a84a3094e167427e8f74852b0cd41978200825712a489185d1025509d63a3903e839b00143718438833f18f41f2412b883a1064288853882370a5403a819f039a09d42e89123025613a42dc883a80c301841ac811a85db15fc97442e38886133488842c791aa14fc7dd429b952e38c4740429781ba0a3e312841c84970b7c0368285010e033a107c02500c6039c56241fd888242f20fdc6730f7e197c93440f7810e03dc28f8418836300dc320823482ef0c0c2c041598e7618c4663872d0f020cea0aac1b71f89043626b9149058a206445786b2809b005c3dd8809109601340a88ae68217005412384450a96229440e8855064a0c8c3dd8809111a012c83c820f0c9e0bc443f8383262d041e7bd8dd081c3041c6e4863d001603843164109889a2852083c109020e367c00584cf021637446e9810d20423e9c6e68dc1058a05546e78129091e45b423d904710c61924790914882531d9420c82f302521a7a0aac2c5099e1b8467b8fdd208d04366e9800b0c4e3d8a085c00b1f06374a083cd9f1b8e041c6e684410216109442c810910ca01c482b8db48217002c26b84cf1ba2425c6e5410980ea372a083c00b02074084070c67d1ba502ae0ae8432811b1f0c425808d0826069497340a7852212542d540a38c16184c5854083a22a09c2040c36f0e9d012600386290ff901160038629076e1f6a021c73d052e0e5405183ff07f60564381828f0436001c00683fd001618ac23380ab0e020a6c30480a70ee2055402e809f021205dc09083a10102010c04180070c5208dc024892911e624ac47f890d067e011408340838536182414b8395014e1cfc051870307f61c040aa83fd08ce0034315800b000e0a3c3b880ab00ba05dc09083ff02b2027c1d08081008615840848681043618a438b871d131a0edc11a810d05d61bac8ed8049125224bc49380e111e6020c081404987f60ff4085804914d2364a024c047009223ba0bbc36102ed0426003805d0c120e543b88701001a002c315873f021205de62781770aaa048c633818b029e3f544c68cd88213002c04f800700ba086c00683fb07fa04841d08081008607ec1258403135a011c47b4043801a0484003805d0436252c49c892d11ea0424021890082ab0c246a2829b0c120a5c1ca80a70ee2028c314873f0f0a04341db83b90e6217ac81b40a78536173405183fb0e0202ac1fe8467052e0ffc0ac8703051e086c003862b0c521dfc3a4876524a21bfc37b86d3046a47a417583090d5217ac02e82c7014e06c44ad40a7800e017431482350c560bb40aa893912b224b44a388f512c225741c1834503fa141c2ad80a682ab15840aa82e30a0a142c47b42ed8b5a16944b2415587f60ff449b815512890b8e3c687750d1e23ac47881fd11210b1e4a5894f129a254c48d85610a0a16b4347429b8406028c005828f0eda494491e86f6852f028c005862b051e0a1a0e3c5930ead05662e3815881570a3c38180a3000e18a41af83070156043437e82e3038e08e2147c3030d321bfa125c1fb049608244a784031299092e49e8403127507ee4988403125d041608281fa842b00340058b6883f7178c39841c786aa1c0c18386ff021a1a6419a80aa83630fec1fe893d02aa24c2040c00700be24444ad890712c6253c49888f9009202020acc697097d0556104810a82931cf4101412d860e09c2086c6ff0ede0802051c0a30d19042e08589ad088e110c74f410b9ae23a641238e80821308246b0810b15820424506410b82162682041c0830b5a14141a38887146a21b43c685d91089040e5a48a3116ba0d0c4dd40e183f628b45178a2b1462100c2108d2681570d7c10d8270814f1e341d985d91079028e39986df0e261c6431b863f0c7a1c6c37e86f705d60fbc18182fd06120c1c340869717061c0c10a873d0e021db46fe841d0406173408180a3014e04340558b4316ae2db45b98b5f16de26cc19f83830b5a1e342ad81fd0fcd02ae08680a70b9a14140558b4717022d8c5c28b5113722d6c2ae878d03fa0cfc1c1883d0d222dec35685e516fd02ae20180e1025a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x317a378c2d10fd208020fac2470c9d063e0c788c10e8209b40fa418f8c021e143c3929d031e08041af8ab08dc7002410087ef10491b4e127825104011abe1278251104a0c6410040858952021420e46ad9916208486b468b89221a2a347c7690e15166e17f8c5a8a630e7404c8c591f8113163068609098a1dc42c7867b0ead14060378c6f01e613bc2dd85010d1e079c2cd418989223d2c39c4143859a0b6c0a18b330a6103b61008605004a01b40768ac482470c2c09140b582ba009c055805f060a02d413883df06ae062408e46a78a4a1cda34eca4b0922412a34cc007112d07e60e5854b026507de03985950345060e0fb81f903051a5e26787a08d2b072468c469180021e7c4048f21164d15c6408881b164d02b62b880ac8d1f00b406a468d87fa1562343c2a900ce2b4204bc09721b5197e1cf869d2611197602783531f15196670d8f05099e3c3a329c6d701b5192624788d08bff19fc194c32909c217fa2b6c56d0ab1191e03a80f318de13bc1e782df238e48f430dc08701a115de12b912a89d7019455b44e787fe43aa241c37f1eea0d942bf8fee887704042bb88e48153001400484ab0fba2cac21d8fe3186a02a4947844909d6139c79d8202887700143118627090610ea2ffc0090fba2cac8b885fd8ea215cc2fdc4ed040517b63188e8e8bc319ec81f45d9802a006c6ac45d588962c6a2e8c571157517361ae92b88b6f161c76f45b190c6415a2d7c4d3132e16b68228fca8b57007c3ce45a7892a006436d45a581aa07bc36e45a3857e05fa2d0c7f321150df61be80e7037d0a6614a8298824b048409280fb1f81167e12391488b3b0fbc1f382bd0afb319c143457989223c9420785698a5a10f41784563858a2cfa2b0c57310e504f61e0813c8abf130c26286ff0b8242e22adc0631a821b2c30245558e7618c42c086690a3a11a22a6c0370c82451c227843783561b8c21b41ab835642c229fc493165914e618a81748a6b0f245e2418f8c52063a291cfff008d147e29d8c4a86fb0b341be424b8cf2092a20ac0690829142e31b86f08a1318ec67d4507802e2012057c011015d140e1518cd289fb134c67544f386be2ff2274ca6514f504fe018813e89830e2432c41ed81f207b225ec3691431128601b8a1c893f0ffc84b4497803a48ea0b0c0f902c10ed607d8d368147028c1da44858bc2458a236c0fd09411156268879288670c742fb43e385963e82193c63b064d0f6e1a885a0876b16ec66a43b38c6a48021d5c63b1ff10e8631e84f2871b00ac22a43898cf21aba1c2c67915b50df601285fc86f701b4818435b9a261f5a1aac73b0e120e6c645434d8e5a17b4394434589760ae41a280d286930b2c66c4347a50e06c21a2c217083a106438386a70d4a19b432f4343888a091c64d909883f707ec20c4341800a04263198108865f10643188d2b0b061cec3068c6883db03ec004867f1eea17a40f691c70d0e0b6c144432b8e621ca44448d4b0bde15bc10143298cfe45c2193c0050012225c16c8c1f0cf208d453085a105110c96148907086470bec8d782e8861b17ac2f686dc8613144c36e42eb866e352a08cc76502310a861df87f883af0c5410041578ad20d340ab932483671da404041ad87e216620cbc4cf2221064670b8e0f0926369a0a4c73b04e104be1c6855f0b6e06ca096c5730e1d047e2a6884282330f1c1dc874e81c717a41dd819503e103862878cd507c61ec2023cf990eca1c241ad80470cde03841cb82010f020dcc3a740e18542011a04ac6130c36130203fc3970cde0a8410083730e9e35041e3814280ab1d1437e40478eca1c2433782f30d42146402a83ff012a04642fa8047260e0522023c09505e601541ff8119079217d433787650d420ed407087090a320ff40718007001a0fec0058f9906b61a041c7874b04021bd418382fd0612047c067805d0e7a1c5c0f88203029605e40c585a32376040403f8047122a148c48840478b3e257c4b68943126a23f4281804703ad01fe49f897311f601fc48941198cde1d943a787b10b7617a40ca859881c30254337876501c21d3c8e387b081c3025402a8007001619bc3b286a10e123e641ad83b503de0e9c07083f105fa438a070c0950eca1c24179866f0d42146498385f5029102563b2870905e619bc350851900aa038c003800d00163e641ad80e1012a43a41c783b7131a31fc86040e18a3219bc3b2814f0e2e1d3c36186f501c1038e2b780e3015b16ec2f18202812b3e643b2870906b60bcc33786a100aa025408c80ac812b0ff41ff85190cde1d9409680950e9e04bc2f2830d09ee1bac1f8412f800e002c06a80cd05f62cca04ac51907fe0fec2dd84c1000e003400583b50bce1d2c0668599012a0662096c00700161ec497583b5071e0ef406a80cd05f6080208cc3fd0ade4c14071c7150f6102b63b280ad21ae0154003862905e619bc3b286a10a321c247cc835b01c60c1c09686fd1a7208e4362874e81c71d9438482f30cde1a8428c805507fa0fec08f8007042e0464071412d801619bc3b286a1195e04b208fc57908cd046602e805f1a2e15f425e40e380aa0fec00583ff05e619bc3b286a10a321c247cc835b08da038c2dd84c10b321fbc0aa831e81c7015400582f30cde1d9435085190e123e641ad87b125d60e3c1de820101c31bac8d340ad80aa) (ReplayFast.packedGroup 6 0x221c72d45b38b6621bc6e380750cf6006c448c7a914fa3b1a445c24320c9221e11d8883804e2a1a2d9c6530cf616cc43d887f10de362a43fc0750046110c42885708b67194c437867b004621ec39787df0f5a381433d807500460ffc42f887b0b66173c285c3ff1cb610a454d84cb1dc6131c1d8850a8b6719ec03a887b0802373471c853317c63d742d98ee090f701d40118474811b023440b48738a66333a3f7c6370fdd21be1ff867b20410236185808c90db017468b866a909f0c8c14248459e0e1ea42b88d5e871718f41c548438c7a3d9241fc6331ec9194e7b2863d0ca50d9e33d83668dff0ffc7ce465387fe19ec31686530dfe006c6e446ff8dfe18c431b80750cf620f67838f008dff1bfc03786310cf62a522fec5fd0c391bfe3188ed10f3a380230ed055095645c41f5861c8ca719ec41e8023107e3b0c2fec06920aa1f748b880dd0bf9137e26f838909de03cc1e782df0dfe194c36c483d8cf618c441e8ed0907f3b0c82a84ab0edd03b6076860506e6350241ec0691e0d20ee01584e6906b00541208c30903f009c27347db80da0b7c91e47c7808a1f1c31b8e748f8f39bc40f88351cce133420f86a91ce21f6c73583690f8e3882228c4cd08a120d602288338c7a39b2418c76506f520ae25d8128904b019c8bb47db9cea1f6c736482391c6011a410c4471416421240fc631008920660338f688f8f133400f84519a3a14a482f4045808a39da13cc5cd04f109d601b84db05ae01b413a899907c20fa417f8379050101163e3804487c70b5412b42598e7609621b4c5432332107421e848f1ee5053e0bd833900660da40a6814f0be6447a0d7c6e90d4101167358e771cce206420f81af0cfa101402284510efa0b641ea83e318f2144c27c85eb0bca3dc43a68221072a0a52228ce6f08a239cc6f787451ce1114673780230e7611441718d6d1ce637bc12f9133191d11462288e7c808b06bc02280071f3901168a285230eca002c022836d06920a5410082371a7228ea38ac4910e29206673b8e67035e20647368e6f006e008c41b8e72903306bc4278e6c900f1ba43d5480586da15da333c25f0766115c1d48f1b0ccd200626688e6846b118c11a47ff9e46247a3fec00b255233620d7c1af1cd11fe645085788fe30fec7bc47ef9e423c8c3be8675044a088c19082bf1ee22b0c36e47ed9ce61b8473a47098c4a1c22126cfc90a6e0932086c6e102191fae3708a328fd313344c946cd804a40020d7c1af0f8e39da363c0f920851a4e1fd90211192150c1aa869321ad15ae2a584cd232909be2b5844d04dd06be0d78e768c03019c32d44398f5a2b3a167c3fd117906be7358e671cde0b3c21c91591ce2090c73984911cda239c0d784cd1ce917262928fb888730b3c7338439008e14b40118e6f1cda39c43ed9121048639d42a386cd0b910b3e7338e6f059e19f4316800b0e76008c3638e72859f008c3f48e6e831f002c20680070cde0eb43be86e915ee180416f82dd059e338c630818f1fc11fa633783ad1cda1cec02386f50a5a10f41f98ffb099a151c8e58e748fcf09b402c440b8882102a228c49108a106be22081af11ce2134265888f21da13623edc4cd20191c9600e91288d8f0d2c1458285057e4aa43638f210446089c11d83210b0219a4394851d0efa1bea363c84d114615e235cc3210fb50d2e011849121a21ab205ac8ad069502ae0558d19108e17bc05a468b87f64512097c12f0d15154e15f828b231512de2498a8a88a31eb438a443987fa3e7220bc49301bd0fd60a2924302950e961d2841885fb052c11d872484b318fc394872d069a1d8c0bd81b19a9615b41fa40558e7618fc01b90b700aa114412e855304b210e4312835480ab00dc85790b70bd6113432081b125b219a417e8f1b0d8e144c02a8625096e105a21cc63f052a08043fc8f9280af0c7478b919900ae0492090c31d0a86322c69e409187f605742e780f90a86107481681210732024221bc63d04eb113c01582748687152c1a143d38c7a001413ac437087109be31883fb0e764084137866907be0d441ab834d0e521ae496482750f1504962a18125083902de26b82c51345023e13483a9011e0f4c50980b71a2d02ae0558c99060a0d4413843438026054c1a147db9e463c8421392d104491bb623186ed0cd51f6618892288ea3111c3a847d79e3e13348314235846a44642c047d386721aea37ac6311eca1d9439d85830a464b2433486f50d860e3c1ab87290f020802271c2c519ed114e015820309c6114c87d47458882323a2c4c58f0b123f2422f87448e6f008440347338a8e1ccc904873688171f4c21385250a5222fc20547d390aa2164425886508161ede293847c8d9f122c9768cca8b93089422086ce838b143c68440918b9202440e2479386a21ca23c6c5e318c91e1665a82248ef312ec4644775888a348458a45fb8a6e1f720a7c557029d138627085fa8edf131c1f5822c8edb146c3bc47518dc21d421c0c3810ee20e6c10d45178a2e119a054c0a909cd1da681d841c8eb712cc20c4751962a45440fa47498c6611347fe4747883a17e47e4474588b6080a38ec4a71a8d1c6e0378d1e8e2f12c438b4719854e086a38bc45b08311c56435885308fa149c7924713a21a3cfc78f4707874e0caa381c54b15e91c0624d840f9206103a37bc6390cee)) (q (ReplayFast.packedGroup 6 0x38d2285c66f25b914160e98ef90f3a3e0c77e41d38cde408208fc04b023e074c2828dd71baa36842c387a91036347426584d31bb619f431c84f51bb21b248ab45058f5a21ac282850b16263b22285c3fd0f52204477b9065048625ec77a45059dda3bc42c3928283a7047c0c18ec2834b32ec7c0914882471ddc3e09226823f047c0918183009606946d288031b4d06961fe87ad10d6372c58489971f2a3792091c185024502360468000830b124c36d4123830a047c02580010f86048c0c18eda82470a446678abf102e14b40d28122830b012c3d6886b023e06140e98c490a0a47f46cf450587fa3e0c6e841d39b9600043e187a91022074c76d829109364194796824309ea39020e9c1790a460d946748e36830f19bc1d641858096161c6e580011096149c8398ccf143e060e1fe863d1f39047e02585050e5e1fdc0c187ad10d63d9c000884b02f2142c6ee8c831b462c246ef8523008e0d942968b2f030e061483983ed0a56074c2da811e8a171eb44358c331d9d141602585871d9d047e282855d023d037e249853301bd137e7c18e2a89ab22740fa44a998d6444204cc5950c0e10fc04c8292882b27ac6b7404b89aa012c303843f0b2a105404cc37723260e8c06480990339105610e8595087e19ec1bb919324b221f43ab86d105d10d9e3038c8901320e8a025c04b1cce135420a836687d70fac5954367809614bc26f804b0ba637bc1b38e6b0cf60ffc28591031ce90d9e26a804b09ae0b1425483671cf605fc4378e78895319ec1ff84a88ba719ec1ff88330c591356149804b09aa399a125c647005a092a2c4c7f3150914be33d886f1cd6142e43d8e7089bf012c33d838b1cd91356149804b1b6a0a4c00d804b0cf60ffc03a8f07091912a643d848da04239c2244c0fb0cb50ebe011801b1b8d0a4e1498606867b16543678adc8527464c1d1865f15b90a3622281f4849713bc1258c6e839f1034100860519b104ce26b82c520d22a841908694809712a409984df009612340e785fb1d11073e03784a90cf60ffc0898f2b091235ba025c4a909be04cc037867b1b761624744808509523a446dd804b1ade446c0e78e9309de0b7c2f889a8839f12a433d806f0b123a240258d6f223632fc28580dd039e00647128a7105262174146848f0ba50a4e21488a5099610f47ba8d3f1f910a3644e88a72332150c21e852e839f12a433d806f0b123a240258d6f223632fc10e850b0dc2337467087a91036229c45985d3091e1a241458293051a0a140e782bf0c0a321c7e586b1067a13541d78fb48ba701bc38d9108809712a433d806f0b123a2410e8011226e000440d87bb25ba3a3c4ca8445123a2c54025885709960afc06b8e4d005a033a2c4c799003a1624747459f9b7a00647154589888222c454544d988862142099c4a91be221bc2f08589095219ec099859f1d1104ce2548e8f00d219ec0898441091235bc40f8e4d0a96072c44c8ad910aa216c44687e3026604c42e9864b0ca21b7c10f8aa10996135c26c8e928913005c24445e1895237c42c484a90cf63a2c41f85e10c463a222f0c6f71d260874089883b1ade005c4ca8c308b3f18742f04589895237c42c48e891b7621bc74784df07fe01d42cf801900222b947128d6f1d22173c72681cb0bda135c59b459f89523a3c1ff87a91036167c2f6cf831d25167e3cf8c7d09ae0b1454d8c310b3e44440588e4d0476220c6b7458990de137c25483ff1d1e37c46dd8441003a2abc8888e9109ae0ec4749450b8bda32fa26fc4a910863a2a244c7a1099612242478506891b01a433d84df091212342c784a489bf01a427684e1094a293a254c4a90ca6162426f850a8b4721742b844df8cf605e443788cb002a22fc33d887f06ce1b2c26f806907fe159c4438ec91d96361407688a307be132c2d1820e919719ec43f806907fe159c46588bf10fe01a41ff8567014a01dc4438d051a0229f4085885d1b0a10a426588a2919719ec45f8e5490ff100443d88868dcf1b9c328450b8b1212a4329867b0a1621fc00a886f117e0ffc6ff8ec71196090c2a580b711233e0c765487f80d219ec3cc88bf1121142e25486530cf6008c43d886f10fe381409387ad10be142a2d9c28b20f62ae22c4c4a90cf622fc2c480231539162625480690cf6162443788908b13194c25485890a9601a433d887b10de16cc71c458980d219ec2c4886f112221fe33d811310f621fc72d881f1b151626011801f0b11232e72a8cc51b0922fe2fe903e91470ffc4658f2a8b6714cc53a458991b22c5c40f8e1e895312a42d98653114601bc052867b07fe31dc63d88bf10de37342b38db3021635642a19199083a162422f84a709c23dd245fc06f07fe371c089887f1e523562451c5b300de12a433d83ff1b52007c78390211b9912a600d85b300de194c33d8f07114612a4437806f07fe159c72d8d1510ad12a600d87a30f8a19ec0378f0710de006c0378e3909523b841488f2d091e1784116871b8b1e0a5a254c06f0cf60ffc2548f830e36469c83648a38cf601bc00d8f0710de221e03783ff1d8e044c43f8f291b1516ce32985b3110e21bc03a867b07fe37346cf82431e0e007c2ec8da90b9e36cc33d854b016e1fc46e8488790de19ec00d80751e0e381444387f11dc5221e00d87a31eee135c1628835153630c488880b11b16) (ReplayFast.packedGroup 6 0x235c3e78d87099e02ca311c5fb1b1507467cf81d109d501f61fd801b0bb201c48c9865b0b9e0afc6e48db3099e01f46e682431609185e6e58d890bf70ddc8c98f9f09d6164c1e28c748abb38dc6d48d630cfa01c48c9914f0cb60afc71d8e35099e4b7471c817f047a38f2176c015003e006c0118dff1d8a36146e38e3300ca196c76184cf06ee464c7cf84eb057e15fc0e487ca83a3164c3cb41198096022c3e381d10aba012c04587c7193e074408c8ee100963b6404587c7043a19f41bb919307460a2c17b82ed0c6e1df485f874f1d8e1d641cf90e10d3a0af46548e390a5a0c548be42ed9dc60bb42c5455d993e381223cc4cb029a49ba08cc66f0096022c3e3821d06ee04643be928483a3012c04587c703a211e42fd867523260e8c15f828b0aba185c70392dd069637fa30bc4cf0c2d15761d1855d051619d496e83ad06963b0a2aec55d1da5185e3be83088bf70744025808b0f8e087433e858b0afe0eb431144798096022c3e384790b631ba43be866f0eca331c3d885830bf21a7a2c5c07106ee464c2c583a28acb0fec7b44479843a04668c983a305ee0ba4337811883a30744025808b0f8e19f41bb919307460afc1458479219236243be82210e9e16341cf8ca90e76331c13686ed0f1a4afa23cd19307460bdc15f841f043a0ba493783c7061318c42d841d1809613d47674091801a3e0c771408b8c2e022c02580910612003423c8023003e07442c385650a963d147c18e088acb2c5c30e84cd06d237a20e8c01f0b0e0744381861c88f311e43d6886b001a191c1618f831c3111e60cb843d20ce133c3d6886b001a044c2c38479091e106444843098612022c6a48e0086130c24025808b0c2e02440e88d490707003419fcf831da90c260458617061217ec161c0090ca10b0612185870f521e8c7998d1d1022206c44e87f5041a455c1128d0f07060b0c16086ab067e193432787910aca1eca2fdc00d18e2384a184c08b0c2e012c04890670012194476886531dc5024604883090bf6380a34ad111150e02c2184ce0300120c243ce8ed88123024401180150cbf3b3c76284371b11194e31c8f6c8ca319f478340919c06002404883099dba3b6433a8f0681231aa43ce83090122044c77a844f07a5191e26690568c4749bc68e461d801a3e0c4fb45fb803e00347c18edd161e135c2fd46178c02022a301cd871d8601f471a4601801a49922e9c4d308f50c2641a879d1b3108fe33a877d0c6e0c2463c40919dfa1e7477c408b847e022c00a8d5d047e022c00f80230096174c0bc8dff1bd2380c2c380912332150c21e841d1bda123c58845d3847e022c00d80230ba60fec700802b001e019c6cf45d39c1a18046d045b18e76331c83b8728847f022c00a801b009608fc2d885d30b0e074433e87030fe2397c6c783fb004e3f7c6e845d38096022c11f85b1002a006c11e83fb0c06174c6c44603883e3b7493b8e590bf70b148a58f850851174e0138fdf1b9516c60118ec5099e161c0e88ecb0ba617842d845d38efa3b1457a8547198d15e64608ae3040108fe11f808b206a19d401187f11d8515761fe8675201d08fe04580150036008c33e855d03a208fc4d28ed48abb012c76780150aba019c32d8d888abb006c6e5423f9bb636543008ef2847b19d43f841d18b0e005400d8997058a134c97888630396074463e8f21115a02c48a48f610d66143411f823d01ca4cb43e842278642089c15f8c790dba144c02184f90bca1f52055c0ab0b9d022e045804b0aba380c2bc879f08a238142e98e088af3380c2fd87ad1152214c4359057099a381c70485790cea180c6ff45fb8c623e740c784511c1116d614f82008abb022c2da8afb0ab9178676585d31d8d15763cf804b0aba3b6476e85d384861fba2aec79f18fa135c1628a9b106a1e7430b905f016636642ae8e648b6b012c0458afb0f3e18c439d85b51dba1df48e587290a8e1ae22dac6310f5222cc3cf84d7058a185c82f86bf0642151c36f86b50e611576190854703924a4208fc4d7058a02d2045c08b023e157470080670cb619f4422455d823e13d47004505892231347a682f190c214b421e88a105e1047e045804b0e5e1fdc08f85050aba0ff433e80671e0e196c76c8587001e00d46c58e5b232e4b8c7f7455d8f5a21ac3d4855d132e19f40338f07107a3bfc58487f11ddd157677c867d00ce29f2282c04b09ea1414285c3fb24c914163d6886b1d9e061e7618b091da5047e025808b023e060c33780671529047e0c3850b0f5a21ac08f8997055a19bc4038ed4823f000442581791dda208c21e86f48117141408f804b0aba16d42e98e031c0e367c14884950eba21843e188090116083406b823b204a21c22dace111b462c4c70a455d8a0a047c02587ad10d616d42e985e10aba265c2fd8dd08abb15742fd8de28bc31ea440885e10bf62c4c3d6886b132e3b9a2f0c55d0bc217ee31c90be8bc33c344458f088ba719f435e45b58a0a047c02585b51b921ea440885d316263b4a2e9cefb11163be22dac3fb2206174c2da8de08ba71eb443589971d9d16d677e8b131e05141608f804b0a0a16d42978da28b6b1eb4435852f07f637744cb8f831bc1141608f852f1c02047c025852f0a0915763ce8835086e3662297c63d2261141639787f707f614142c38179008e148c2a183651ed6))) (q (q (ReplayFast.packedGroup 6 0x63e6c38187802a05f20acc07d00da1a7c0ac417d8a0a01f20acc07d00da19f403f804b043a3b0c7688ecf0046090c1f68dc902b209cc6c3846b09d224b42d08c9f10d61f1c0be83b1030d05f67688ed510423b4c7b182ad106105666e48e57005a3b0c33e803b1fbe05f41bb919302b2156c43e82db1c6a1af439f85330c3e24c20bececf0f8e161c1d4817d1da6434c0c743ed80463b3c24983a91da60a4444d880d1daa1b7c16f8c7887533b3c2d187650afe161c997820586ee1f1a0acc06b1cae361c6e4815d03b606dc3278abb08da17e40cd407f8c0201fa088c85d10d20326266910d1fba109205ac0151b1101fe064807f07460a2c8c982bf00fa0ddc1e7867d009605641028111075a0ea486490211b0a363c31484cd016a202c7a8881304760c2c1f6420580d6410c2a188c90186011c298819882b30e8c8c98377079e056416d873b039e09b4102868f0c09073e95f87350b0105661bb867d0eca011c97581cf0e9e118c2b040c98a160322088d0c91b11032603f807d06ee0f3c02580c9022205641d1828b23260afc8648d8482b30e8c1459193057e43246c48d631b1e14cc26684971ab20d2c8a78d8c8223012c03e807f019204441d1828b23260afc1bb83cf02b238cc765801f099a1ab435e8e550a961b22356c4cd0c62322c05a830b101608420acc04b00fa01fc064811107460a2c1bb83cf02b21afc35e86ad1c7a397c45c843d0696073c77346ad80460e8c1459193057e13341f9843d039e1ab235ed19306ee19f467786bd0b1a224a356c023099a0fcc21e84970d5a152c4d1871f0476124455c8dce839f464c16d806b039e09b495f46bf87460a2c1bb83cf232619f402386bf06963b9a35fc2bf099a1afc2a386c98fae1dcc18446bf8d7a1ab42a5896f20411ab61a58e5c82b301fc1d1828b0a5a011c299834b1c75044676283771c6e0e8c145867d02221b248c9867d043a1af472c88b9087a4afc13681588223007c0238edb19161ab4185849b0221032603f83a30516464c15f807d00d6032434f83a9a192361a064c07f07460a2c03e8377232619f402580c91d9e3b0c1d486bf0d93224c2c6905c8d7f19f4810862907460a2c8c9821d0d7a05641a5873b1da61cb43b28c128d7b076c2368a1b02c618121d4c04706963b4a064c06b0752237c0648a1b03324acc7f546b9899a0da235ac1db09d51ac67ce8ee68d3f0ff47a3464f80d606dc59d462f8b821512301c4930f5a433c43585cb8a4e30ca2e4cdc711be3b0a088c533004a372c80a80e7022210f445c83f31cb2132c631411195762ae40a8823b0222203c8cf45c591be3b3a2b3c0630acd16ce01280e712ae2aea2aac4910871141633e806d0d21100e1fd8f2887db147c2aa408d811a16ca0bec8df1c6a14cc79e848f02f909ae2c383ed0db6100c2e4417d80c6039c79591c51a6602742e2897082ef09ac0bb407f80961f1c03e807f0046006c00f80150116106c2c385050b960fec0e0901f0c0635ac2a58f4502fa363a2e5cdc70b963612282c06d005a410c6e3808d1b09106e7628dcb0d9a3622045ce331b521b346b1407f80961f1c03e807f0116106c33e864f00da19f42c3850507da1eb438a87a90a5a15c403680471b1a0d5429c80ec8a0b1004282441b89ea106c76745cb804a1b2c03680e701da059c3f3441b80da19f472c87a910ae20442b8843d1b121bd495f8edb0476176c13690650586372a0e0c031083501fe02587c700fa00b4045807f00da410c0e084f51d861eb443586470c5d0706036867d0b0e1a7c3d683ed0f521c542968571008e36340ae808d205a435c2e581c08d3f00b403690430a0b19f42c383ad0b463b4c28281868b47011c2968f3d091e124c43b8dc8811b01b4016815d01ce01642ed826d058501fe016806d20863b1433e87ad0f52214c2b88d8902ba01fc6e5818f157614b48c1407f80ee01fc76d82910936023203fc67d081a011c3b286f51f6e1e54352831500fd10862d19080831f01b4016815d01ce14e402c85db0585022e03e804b0f8e022c0c784210cfa193e1d6864f0f5a21ac32392dd0c5f19f4765905705be18bc58046538f5a21ac323858719d22c4c1b283cf0a463b9a327d2dd1d8510862c38533189a0fb433e85331e7a124c24783ad1b9221dc76943ed8f5a347443c88530a5610841f6418f809601f43e3808b0cfa063c96e8ec48b671b2c036802d01ce220414f82c302c61f9a161c6cb18aa156a0c7c53300da19f43d690cf0f52214c24788110ae20fb46c4843d031e372c2d98d42831f2f8c37a8eda811738dc33e808b25ba38ca045d26507fa38d43d6886b0e2a191c71d818f1c7901f6025808b0f8e01f407d82c30d3e37a43278e048587012c04587c700fa1a7c161801f004603ec81e86531c6e464c12182bf0446206c2438d491c690b0e34f804b01161f1c161807c8d3f180403e42c38f5a217c07e800d0586396c6a48f7b1da249bc214469d8a964ab2329ce331d8e193e00f8c9e8c9b1d94964462386be1ca20e8c37703a2464a30bc315076915760af820085db0724424411987460a2c8cb407d8096022c3e381190036007c00a82ed07f601f46cf8de90bf6357203ec04b01161f1c08c82ed07f6005400f801b0aba185c03e850b0c460ddc8c98f9f09d60afc2c981c9078a455c63a81f31036) (ReplayFast.packedGroup 6 0x36140098e3287db33e46bf80111b850f4e1e980231a050f4e74480151b090ea66df80111af50e7610c9135043507ee33982a703f61efc350830723a10c46188821885a308041688576870708ec3df4115892242ca047c11507fa00ac047800e870318ec378437b8a32157a0e8c0fb03a1048e00e8122864b1dbc20c42e7803a1c02171c35d141109be339840480ab01541374125824a3c5a090c05702410b4e07d88668583128c20e42738b8e0e02135c5f50a69093631a8666841b16e4449405780ae2be20c7c0fb09d5061e31e85d4827704ec32e417d81f234620b8c66f0f5505961ce8db682b318fc7e94077840e01da094c66f0251054e00b82e2827f4ba4765412f8c1a1fea088c7ad10a61494208409180ee0244085c04b1d19040627290b08123352404840e1802635ba048c00d00ee02440808e2314e23a2c2c3854b1e8a17b2048c0e1001201dc0898119021626ac5388e89003202447498647099a044443188a711663c8c212843d0832123c33e8dbb23623a447e58721248d042e070811902260014004864300ee012c2a5812f0f8e388c00980191d1235bc6dd813f0d5213343898423091e106421e845b0c4a042c74884e313f237c415f80e703c2032a09fc077001a17b2097c54b01c2003403b85871e8a04fc097800d1f06152c7a2859f0e0637d40898e9b0a96049c126843d114a216442d88651ece11f4853852a827f01dc00984de825f003403b8f831af1046603b8e8a81c3038402580771d19038602580e1020203ec3e3811300ee29c474488ab1a923a2a070c0e100ee04bc0898e89135604fc08c8e8a827f26ac3d6886b001a191c2f6412f822601dc74480e100ee04bc21b8e8a825f003403b9061099a17b208cc9fd1869038607080770226389c7118a711156352471440e180ee35bc03b80e102263a22070c07701c226ac3d487ad1036217c43590750642352474590990c8e151c7b88e9281c3091c321821d04e600340028077024e054c7c18e9306863a2c31e85d507a614bc0b891cf0fd63a42029c31500a502d639f870e814b01b46a04091801a3e0a045c1650a2d01fe1fe813e80fb0ff4018901a80ef0244052807700fe01f402580b50a9603843e3837723260f3c15f81190486022c4d1801f099a3dba08cc3cf207a15ac77140e1816a024405280770a96161c7a28179024e044c0068f831d9603fc2a19199083a10f42478408816b01dc05a808b003e03846a48b3481c301dc6a4817900ee024405a808b0036049c089800900fa3b0c07f818f1b92150c36580ed0e7e431a05ac07700fe35247684091814a01dc0898005001201fc03e8091048602d4045801b003e00545598b1714da05e430e86a9099a044408583691036227407f89ed1ac6455c85e80e7057e10f402d8135019502d603b80b51a92441205ac0771a9201dc089804b00fa01fc0528119016a007c080800d1ec605e40488243000a00241c186a901fe063c0708ed311361b846e486cb01ce2204145820d101a202c247888f195a1062070c67d0e2e011c29187650252189429b853d06f6079c070827b07ed04666a48ec2816b352454140918cfa044c0048a071d8e007c0488691016a352473140918226281c763801f0f5a217c43580c9012102d676885151b15029603b8005001201f402580a50232006c00f8015016a2c3c575812702f204bc6e58e370d96039c07683df02ce2b1455d82bf087a455c45a88a4825f044c32f411981160292085c66f1055029603f804b1db1022e03e806d0ca101de03f807d0096056433e806d025e100420180770036007c00a85d9014a022c46f818f0d721fc46c7407780fa01b409784030cfa01dc783807d00fe04bc1fd806d0cfa061c8568570814b10040528d0d1a22042c76c407787f601f4036867d00fe012c03b83a90f521e8c783881110ca362c08c83250f8e3b8429783b11da2191c771412f80fa056403f804b025e008c00d801f002a17247628e331b8e36141358ecb02fa0b7c8c987c684d7152c3899091091e193c3e3412f80fa01b433e8f0700fa01b433e815900fe012c76c8ec7025e37341648ed10a9609ac21087c71b160ddc1d1914f079e156c1458ee11dc6124454685b31e72059c71c412f89261ea400090cf114e1f0c2968533008e3b841488b13025e2afa0c3cdcd1e56362a085cdcb0836042c2e2417d9d96039c031854b014a161c2f0886310ea415c3ae852b0996123c2968f550f3614e416982e682df05540b7415980fa01b4160840302b2061c6b5415988d60fb403e806d0582100c0ac804b005a13c436385d9193e05f43e38d590ca6358a235c07d00da0b04201804b1cb213c41d443ed80fa01b4160840302b201fc0258ed91cb6362c01684f10d8e090400a8dcd1c723d4c15f91930ca61f1a160c07d07da0b041bb8c9f0046006c00f8e551b8e1ad471942c18096056403e806d07da11ac03f821d0f8e161c13582c11caa006c00f8015005a003c6e38e331b0a05740738abb00b24a6c95185db04e20d7c2cc890902ae25da235c67d1d8a008c57085a110be1a9a1f6c07d00da056403f804b1db2396c763826b0f8e0ddc8c983a303b6066415f82db059a0a2c1ce82012192362c0b1833121e10b0616085e10f3d09ae011826a82b301f403681590806063c018904287531764025817d1b11)) (q (ReplayFast.packedGroup 6 0x2ae2df8596813315d4393404180da401a01dce930076044c020408d80ce1b2c0ec8d4106e615da020c0410076107c74a808d09f616346f880991d1a14e438190610f8e15fc00e8a9906ee3e7c6dd40999d1a054c6b78401083e393401384510a0a008400e8a990c52002c6dd815d0d9624140ab896b0e7a1cec39f8c950bb609c414a81d90105023620083ff00ea012c6f88e7f09ae02348889061088611047268d6f0fa63a3a046d17707a5022633f82ad095e3eec19191f4808300ec0208e8d099a3a5433e80891c9a152c214856310b21f1c43288af06ee464c15f86b70ee61d5c3a7857f0eca1ce474840899d1a133420080891cce161c48c801d07a607fc6dd808d1d1d0226016867d03b6464c50d8605066202240a28e9102c6124420a408980da103401683772326076c8a78605028a057c95a4079853e0a12020c231090900ee74980ab1d12010474684cd0076152c74a842910b2216c4328f670c8e1f1c1bb9193057e1f5c3b993390afe14ac8538476807713340068a711356393429a86470076218c4358f231e4201e46f88afb00323a54058867d1f4e39fa03cc009133e39fc3d68425003210f46dd8abb1572039c09a823b0e4640ca020c005001212e433f80890a9602646f8832509ae129c25584a3085236ec020885910b629fc7bb87f50fc600640088e231c4a35bc0e58a6f229605a43f2813100f20afc74a820302a2371424185310bd617cc50840898cfe00140048a71135602646f8832509ae123c25584a31b76010400c81a71a1644443d187df087a1f147e480890a5a03640878afd1add026674a804b013239fa055c0ab1d1108c633f840481573a5433e83fb04623a342018df10156393429c87030f8e15fc7d3858a81573a541188e8d080637c433e83fb073e39fc96e8e8f08a635bc2b2802701563f7c0388e251b761f1c00c8afa88073a541188e8d00da100c297806d005a410a15ec67d080908c6025839f1cfd04f633f8116813317fc04c867f000a002416b860f1b8a17c490280cb019e0dcc15e84ed0bb604f4118459f803238b225dc4bb23620ab47dd8c85118d1666309860b0b2d09e631f833902f605640198f8704f20fd22c7c73d0e11163626684d71be50a4e1b382928ae3131c7ba85910e39158e2c38f448ac32ad40594215842a421a088c44302223ee22afc4691ff9156e1ff806f1e690bf619c82fd02b114e62c387028a6b133432388631e4610a45388d6f00262462297c4cd1c9a41841b480e081931eb442f886b0191149600880d90f99148e29b853d0c4a13842c78e1c84b30ce412c44fd8e7634ea25cc009010a2b92099c4851d1902ae1fd80ab087a04ca244c4d72221121673f804b1d29115e22084e283eb00440fa445389ae0b143ba41f5848e11143d691111ea6227c35581f4885b019425c8b38873f19f408b42ed81f6410a091c493024502be05782ed1a390e361b58280811f10dc04781131a923b32047c3fd0056003c038808f059239da137c113030904fe21b813f04de044c291426f87fa04fc015800f011e41ac0388e68827f04fc0898ead02260ff48618ecc827f023c3e3838d07fa00ac0358489202a18f409f8ead08ae3ae42bf91450cfa0ddc1d18755073e316209fc63d00fe0ff409f84db04de3d8c11d8eeb1ba63b94774889b1d290e36015808f0f8e0e342168b07163a114c75c837709f910b62168df7090a19f4705442d80e2122401583fd202a10b47568dc11c5e3adc29984d3092d10b60388489085a121433e8ecd1dd214568708e3e8a1b181405244858fc21212216c071055619cc0ec842c89fb16341104485805601c421684bd03b2286c3cb8d1b151d023e04783838c7a0ff46bb408f886e023a17ac0771ba506160c28e88811f0bd404781130705115e6e08e2f0a6613921c1c3fd203d0bd61fe8c711d990aee2d69056830b01dc766413f88ae097c55c82ba81cb0074922408f827e023c072918707fa41ac01d863d1f3a382c7758eb90a2a007405840e5827e023c83583fd1bfe3ab407288391d9503964cb88631e420e0c8a4408f827e023c590803b07fa18f483580e51ec6382a072c3fd1a0e06140588f631dd502c62c3899709a60b1497884fd10c6121463e88ad11d202c435987b50a1a0bd4072408f827e0ff46ff8ec9011e2244766408f811e3b1c2d782c50a4741ac7564185803a0612126c6e10ac504fe09f824d1d2a008c28ac3fd1c161eb44358b09132e3bac1d88ee8849b3b3409fc02b07fa18f409f824d0a2a18f41fe807700463e7441b8eb4849b04fc31e802b07fa093428ac1131f3a3a44248850521a9093631e824d027e0ff47c18587004600ac28a811300560ff47048e051f3a381c2488c2d0dc2229c3448fdf0522367a28ac3fd0f5a4ba465b86b0827f3a241fe85871bfe3e0c01583fd027e006c6e38d491fbd142e1b9850a849b0ff47ce824c8a170b644024505804600747ef8dba89e3008c00e8db8826f43d409b44eb803a006471944df803a137a0e1c06d054a039c0e144e5803a4472080c0310201137e2498f4b186511b61238c3088d701d432d404d8492111c026445b802e35d2211c4490eb51086210801300323562210cd63002236a2070c0e11ac6005471240e1803e038220dcdf1004637fa0a0c1f302820f7441344119d02006c6e1440999ea) (q (ReplayFast.packedGroup 6 0x283c33f88ba807b00f40fc83d301c217641fd9027082e014a01ec03d0002012402690ef1aba1e7c42b8f230f7a064c6f64049807a0204024803d1c1211440004049807a380c0fc80011aba0e7c0244081868e382a024d0ef1bfe09e4705403d8002012401e80810d2e3642040c0e3227e07e201ec0e3009200f408b81f91d9a000431d84cf0efa3fb4040863b20c2395401983ab067205ec1c087290e7e209a071c001022e01241ed84cf0f420c947654049807a045c00081f9022a096417e81571dbe0ec402481130cda1d94023877d0faa14b40d9874f116e038c72c838102f50bf60ab8ec484f310fc30384cb091e46243ff884c84b336241ff83b0822b00f408b81f90002045413c844304b218fc3388ede84f33b1413a8ecc84b3107c023830d0a5a0fca0c9c03322d20bf208ac46b1b1100f608b8001007a064c2678259022a1e847644115899e04548308aa51ca909666c28d8d0e8a12446c5899110c2212c3fc419387b6064c2288ee6832711cc2288258807b00f40fc8193227e3b7a0c9c117007a07e489f8ecd1b2207e403986770002307c145819307fe443a01ec117000200f46c88ecd0f42135c775403d822e07e421d8001083e0c3413c8ec51db6044c22183f313d614cc24d8e371b9600f40e8443b84f2362208bc3fb1ef600041cf81170cfa114477543db88a2363a1cfc39f022e19fc76f430d899610fc93b429388ba1c7213cc67b11760a4a0fcc00103f20f4c07085d9002a35746b68543233210743ee843d091e36245b285391b1e35ac1a380f90d2609e212ccecb1dba04562678443022907e60fc8001046219fc03a81171cd60ffc3d68a85091907e600081f904b2380c8498e090cf2045c55290ef10ae37b212cc0010cfe357408b8dff00ea19fc3d6843a83f3000405e82590f5a1cbc42f87e315f607e2021c2d90c7619f43be8c7907aa144c27c85e5061a1f5466380430e4d07e676283db1dba19e45528e5915b207e476c83210d32408212ccafb083e362412c803f24ed09661fd841f123a3b648618f7b04b2418472c43db9b120f6c762443b8886217c429891f23464622217c3fb07610f6e26b891e8493189c2fe41578c760f92054d02104f1000605480011d2902a600080a91dad05460ae817b06720fd2029c543233245f402982d2824719e416c88cf112e307c1ed8288817b0ffc33f8fa680d301a405e411b864e283a087c07515c902a60008e0b006e0ff400080a916e201547668113021e3f7c6e9410f811e364400a8edf092611da054c001006e19041fe8ee501523b7c0478d91002a09240878dd300ce1dec0a88eeb20ce1f1c8138e3f02ae3cc43d185270516219446685d3228a3b342478ee92092231c20e86e119fe03f40d5904f0875043e0918ecd0c8212e43458ee881533b9401b864107fa1bdc21784311dd60afc265810f01522b1c7668ee90226111c4128d90821f00dc7728dd3021e3b340898a0e821f190401b843109ba132c21782bf0dee3bac03a811b021e3ba46c882911f962a4483c4447888e092424544b9802a0a447984477806e190486a446b8c7e19c220bc033202d05d631d802902ea142416842578092020412b90fd05a10206337808086df0dbc16840d981b2084a0d0c67b0b2a181c0398acb034100062418000809b044c6ff400188ee0e7c7618e0100023b3c745802308d6419c3d68ed510d62c247698047236614b420b8dc880033a2c70083ff00ea1b0476891771d86008c6c384e90492328410980010c8a036471a8dc9009a139a235ce6d00e2464c1bb82bf05b211ac76a448b9f962bc485e43eb801245c425583eb0915120e00690c288ef19f4811446b8f463ddc97484d30afe158218dc0b31c550b2e18d8d24807b00cc7ef86290d96464c1d181b705aa0b2c01e855d023910368a2800b081a0d24100442988d6023a207c6e10882103a212c4cd1dd5105626684968807124c89743d981663a820edc1db03310af60598e92805f0af401743d796062a121b9d247231e44321a3c63b217d0c961e98450864708ec0ac40818ed6020213ac63f0dfd064e2c49078826319ec08b402f9242096c098864112420024017854d06820b5c26d827513320c1417f83d703260a02172c0b31d5508c631f804482633b5c118813107b23bac76f84cd0c8e218c791899f08523982098c13104620f644908eeb1dbe3d042b58cfe82630f64098425b82263b3211ac01b003e36c20ffc62b080907360f0859682eb173495b825b00be05d42b98c94839316ec04e41a78a661f220b4c25f046a4afa059c6a90165055e00992e8828b00a4273413180763a8a059c1310166023c74a804b1cfe327404740b39d2a04c40a28e251ade03846f880b31d12044c0ab8e8d20ce134c8708e671d220ddc03880af1851055e29991a110a60b9441f8e8e816705146f88d6f01c204c474a81571d1a419c3d492e909a6399c459857f0f3e0ddc8c9807118fa0afc0598525039236ec0d184bb06823a447e58e8e82af19f40258e7f0c8240fa0a8c0370c820d1c1839288828b04c474a867d1c4a35bc07081451d120eb46238e8e828b3a5433e87e11cfe012c7468e2500da00c427a8e8f012240046dd87a910362c5415f8d4123260d943e381358b0e33a2098c03b1d15043e32083fd089e07348bb40b19f92444c84483a11a5d) (ReplayFast.packedGroup 6 0x172c20943078062107c18e864d02890bae28f805085c73e0c73a41a1855e085a028ca0f00a23edc1bb81a084c7315c286407381f20ffc03a849f0ab6173c03982e304ed03b61ff80ed203d089618b908d0fb208020fbc4410c6e1df40fb83211ee21ccc39441f7844a207440a8547111a1b9a0eccc79047e2aaa0e0c01709b1051657c826304d20c740ec863119161cec0a2853b23961a3c3be82010e520cdc21993050bb905163188c8b0e7614ec34782010f02331c39482eb0abd020607d81f680e719ec07d85950c0e01cc21f92ed09fe17cc304819b036e1322018c08100ee0c1c0a28e8b023600c40e083fb00da003c0488e8e828b020403b8145060f087409040a598ae0292076c0fb062e1f6407642fd83ba063a02bc54300ae34f2160c30704ed097646083650b0904de46086dc810308740408761026d04ae0f1825c8103020433f80750256150c8cc88c907ca0b0421e92550d2618f431b823108de0bf4186ceeb1dd2382c76b84e31dc90bf62a1919911921f7433f807502564954253911b004a117c07d84e10b3a07b41fb81430e2106ce30584ed0ae1020676f803f03660202168c143050906ce464848f233210f477581b316ca3b5a0d9c6931dca090c464848f20a20b3c6c88ee9002a226c36d8dd3036639da155ce5f0a963b520c3c371076a059c1004101874200c431e81870202080a12fc4b108b1020610e848504be0fec75487790556020475142ab9192123c753811b07f600c48288a630f8e0ea436d425f843a1a0474a813780ae04dc12f42959db21ee476e427984d211840128cb884cf406415282630f1d097e78b8af9024a0bfc653425d80ea16441b881a284b3230433c807119460a2412bc29d04730dc410041378a86466457c88c9063a1984139870c80df01bc29140d9880204da008c01101b1076e07e81da846f185421642318c16163a113c4f10821088e01d83d884430ca41f54215804a29e209fc473027d049618e8124840b195400041d984ce0c42017c02f0001064607d85fa81db01b4076417580ce213a0b4c5870ea5046e08d8df0825f1824097411b800239fc08d8e8b02ea0af474a804b02ea19f41d6808f079a3a4c0b487c7032235d40ec846d1d490646025808f07a6419a0b4c191059e05a20ecce97011e116a0bac6f71d1a3a5431c90bf0dee05d404783d282eb3a541fe863922061bdc000808f0f52206c33c80e30efa347426586dd057e05d411141b387fa235c02990268323235c0e84175932a35ba0b4c0010746464c5d58c5882a3132c218411b8002046c73f4145847a00ea08dc03b02363a5423980e30efa18dc33a84cf08e6107c23f8af510c6151c79091cb1ee2331c113411b8216046a098c73f06621ca208dc11b0075048e1b586868237127c75340e38afe161c1028220815300fc01d408d8cfa15e2040c3b10075012663590c4808702cc728403d81de0552000c03d1d2a00f40408e8d00863a240898df1000200ec20f8115153233e400e80291b760124118853902a23932040c03d00863a24089808d01023a52046ccf9003a05146dd4081808600f474480010102044c0a28dbb07fe1eb442986c100763a3c8a68aa71d210206000803d00863a246b7803b0cee0ffc08987ad0a0e217c2478607015240847268ad91d1d010e01e80431d2901362cf8dbe8087000401e8347007500f6000803d0086006c00f804d0836367c6f4841f01c6382c7018369068e49ba026c043004602341d7803d009a3b32024c0810091023601e8043003e006c000808d099e046c1b4804d1c7d046e1b48da8811b00f4021801f00360234071804d1dbd038e0a284ab07d619ec4648e3e811b372c0988dd281031df431d8fed0052095c80a404980520124813404d8c7e0232024c1b700921aec12e87d3024608540c740498efa19d40d981748087010c70580430092013408d8169007a00a400080810cea038c35d90bb0efa06cc14a40e38086046c01e800102d2012402680810c7619d4702844110ae37b41d5832d05a21df40d94081883e38240718e0324de064470287d3010106462208801185e12446cf914f1c0d038e21f86070b2a143c58680e2824718ec1ba836e81c7038c03981451979046e0b48043009200f400081911c1619d431d80290236233c16c81230a16380c11d825f0506019c702828b0806367a0c8ce0b1bde0134704841f22c2380c93790611bda18fc3e9817b065a381415f82d503b2200415d840d0d9606420c9c29105cd05a602180491bfd010e0b48043046e00f20b4c169008600f403882ab032505a60008049007a05a4118841f24de00a43cf8c7d0472096412f83b3057e1a5212cd11108823b642288ee284733b148498eca83270d2431f8192846f19b431d80290c5a002c09141f98eca1f520c9c295005208dc1f1823881c70ffc071416988d6010a0abc4cf167904562678d1d0a524ab2021c049000200f408a800102ae107c3d681691db63ba422880431dcd05a6014841f10be1c5476f863f008605a476e8f5f1db1055e20f8ec51d9a010c08bc4511d95045603a83ff022a044c8bb41158052046c33f8ec91d9618fc26b8cbf028a1ea46e39061102241941918e5481c701cc07d9176809301241fd90c31c1502068308dec8093012400087ad10d6217c1fd8ff321863b7a024c03d0052))))) (q (q (q (ReplayFast.packedGroup 6 0x436337876502b60ae425a86a104c21bf2080c6750eca034c0ad82b90d420c4c375827680c300fc53b806081a33d4c89e82bf064213f484e40619dae00fc02882c7054a392c3729019063208ec03081b501a249bc08681b51c160404243881b22923baa086c021021a00847a98737058a3b8a086ce05191a381a080cec91d96043476340d1a11a4894152878f0385018601f86e5058e0344080802100c1040601f80d10d0a189c3728051020236440098e0b0f5a1e7c42f886b023e3fcc7654101a03208ec72583190d0a189c372922500ce0a9416382671102035c07587af1b22004c109843d0cc61c147e48ecc81a300fc80c8e4b054a08748728305118e123c0688d911c1645b42228ee481a300fc0338e4b043a406487281f70d0a18ac1828f1900a20c641528881031a231c0c582f907c2189c372810101a206a4908850f09ee17ac3984061822e49bc0308443123e065c42a890f1c0d045e80c823b1c960c64372922500ce0a94163805104ce220406b80610886084a030cd8d0aaa363a01fc0611d9e0934028803f00c2045c76141578ce618c40ab862c849b018476b4117822e43847694245856a330412b41ed9fae002c86f82450e764a7c04641d587ce09dc0ea406180c200fc02881ed022e3b6c76288731b95091e3d690cf218a22a42b441ed80c23b7a0abc00b196102661468d5880c30264028803f00c2045c52b84931ba5045e15381ed008d0266028803f044a018408b805101323b3209ac3130e7e353a030c03f00c2014411290f70db604d487087ad087239ac766886b1d960ddc0ab83cf1bfd04d68708dc680c33b2406f8dce807f04d40308cb10f7e01b411d8dcb1c06006401f8c311db9018609a80611db504d609a8247054e1c646588cb3245a0c640368051064637247368e010b0e419c674825d1da9091e09a80611da504d612387bf047632cc1fd824d003203247a982bf0b0a0d9409a8f7b1ce9093633983fb20420ec40fd87651ba5091e03083fb1b9e00640648f7b1dcd040e0368103048b0a742ed8216841b426c162820c820f4234052810380da19f408182a304c5040e168821a814b099486e4087899a0e8c8c9828b057e0dcc7ee89f880c3021c052908d0206437c0da82690c4242e42308ed700c20a8c62b8705004e14344364103810e3724767805106460fec7688ed7067e12542d387ad1cda22a462183a2814b3724767849500a20c8c6c38ed705ba19f42d387a910d639b440d847d00e20e8c1bb91930afe1d5c15f8503162a437c7684087810e029408183fb24ca3b7a081c01907f603247bd92651dd5021e0528103007e3b6476e86e11a22343400c87ad113e22a476f8087091e126424e8419087a44447dc90bd0c96175c2a482452309021e76e8ed9052a491c21e828b1f92086c1d1852d0616021a081c01907f6125406487ad10d622a423e857f0b4e3dec73a8b311dd502963408103211a029413486211f8642e4230870506f619aa052c3fb1b9a3dec6e88dd31b9619f4052843d0832123c08340a5899a423427187e913f2367c11d82bf21ba029410b41078dc21334126904706e6154c6cf410387f6040c6ac8dcb07f6373422282470fd2041a196c32d1b5d0d1e3728e3c867b19fc3424339a11a37148ba922b1666086a196cd6720b237aa175ce371c6a36a471e82eb1c710ca633f807506790c9600c9106810f021c7374323884200640478dc88623044c7624101805a3c9a031c06314e502c6058853d02010bae24a837284f3086c10c839d06be353a030c27900c10b7684a913b1b590abe0ef80ca855748bc918841c810f021c68541fd913a07f212bc201056a420a07ac0f5110108a610082af210508962758da90042371a106c4d71889073e20e8fc908be1c7204bc269039e06d2030c269036a18842308fc32172025c03041ed812a0bca04cc0470eca18dc3ea877d0b72083404c8544812b025431740878fbe3d72028c08700a200c4766408783da044c028821d08521d8404341f7853a085c17c828083db014410e8ed70ec20c747bf8f1715f23ba40438d511ba60c5c9148225051608ec24d8ee501da110444a8eea80e701cc7db41a580e20a8c1b58ad081570f2c0d181990f1202aa0a2c06d0c0a04de1448257050903b633c88c10c6e1e1c09b8ae90da9021e18e8af91e2e354469e84f3045101ce32b8f9080a306941ff80511e2e0a7457c845514ee00c410e8843028a3e0c4488ed51dc601cc7738dd105561e92028caf904763c5c14e831d034a115418b8a7700620874421814500e6014417581131d8639546ff854b016d014618e8af91e2e115403a80ed1a7a14ec2a0805109c200140f684c7010e03320d2c03103ee3c5c57c83170ec2051416481a51daa18dc3be81d905ba23042cd8792834b1aa4018876114ee130c1888f1715f20bfc11d828b03ee05141648ed10df23b0c6e48ed30226124c0d286e1112a38044b3901f09d105163b0867d075a0512188c1f705923b3a0fbca7703ed0c1e248840a83ef00c418383170ec23c5c57c828b053a08ec191832506520c4425b81f71ba10c461888ee286530ca46e68dcf08821fa2194c01d08a10c9676c8edb1b960c44220849b112a3b72191cec71d8a3b2487b83731d96224431b877d001602341a88622862307dc3f78ed91b9a2134431801d0926) (ReplayFast.packedGroup 6 0x13bc0798501004a2c8a067c075049631bc27780f305be1f6c7b280250e961b64067869b0a4102063038595087e0ddc8c983a31a36020458c405380a6019417640d7840e00bc00d80d585923ae205ac6311a0d006e75b8eaf00363ac404484cd016a007c1b48e2e816b3adc75884511d5d022675b8eaf00363ac42668ead011235f4221891f13d630bc42c848f092237044578eb5055a3eec33982bf0d661b7c35140899d5a3adc00d8eb11d5e035475a80891d663adc75680d51d6a133405a8dc1092e14b40238eb8816b19cc810873b0ffa23541568fbb235e0ba40318393040209b495f821506fa119405a40898046022206ac023099a124475c88011d660d2c14583a31cd2161c3238c4d05e20622044c8010882123c24981971b82230c6fb401b81123adc00d8eb5010b0214087401b8cfe0ffc1f2902104923acc6e0801b0522192403a84c7045a179414b40898cfe01d41ff8eaf1d5a03540448dc11d72074c1eb8eb281ab19fc1ff90211d6e3ad475680230cfe01d475782071d661b8422081931b82044c06a8d7d038226540fe40d587fe3cac2448df6818319cc46a82ad02ea06fc0aa8c5281133eec257912d23ea022407380c081a700d474e803105c9034600e8602816b0d64416409781523a2a026c39300c500fe11a804c806b00d419e803e80f7044c764403f807e115401a406f8f620ef49754051814a091201fc03f033e00d201fc06f007e00d4028849f00f6025c19c828b080238ec6d48e351c72089471e849b081d01ee01f8035093e01bc1ff80750cfe40840288401006a38ec71a8d631c7238f453381c1016901be037803f00a238cc01a8051007e01ec71f406f807e014401a849f07fe19fc8108075043a034403783f90902123c145832d00a238d46b18e3908a637a2068c051007e38ca05ac6e109a901ee24082a3053a10d4251867f00ea02942818c570e9e1314033406f89020a8c14e8435094e128c33f92dd00de01ec13980a504620804068871c807f00d40cf803507fe19fc810803e8133128c3128292807f014405a8225007e37247698ec30936295201fc099006a02d406a8051007e0ca411280d701be034c4398ee081a700d408b80d30671037e06f8ec6813302d408180d5020e02d401f8099021a045e01a8117151631ac39b41179d9607d46c2409980a2089401a867f00ea0ffc6e68dcf1ba2371c37084410226214480f889d0131035605a80d50207372476988731d85035605a803f01aa035c081810d9dc221cc763410381be110418640d38516040c06f844101a6126c77384891c0d037e7648ecb041a37fa06bcdcd1b9e37446e384571b3d035601f8051016a089401a8dd301be00d403a83ff00a2035419c80a5211a407c14582a30c0a080407f837f077640cc06b8c250203044c73540d5806a087406a828b0202040e7708e71034e3b1a080c03509d212a406940df8cfe01d406f8dc522ea0b6c166836b04020c4c39f870b0b7a1b3a06fc2a3026a051206ac67f00ea37142be82cd03a9034e1928e6b1ce61fb417340b5807e00d421a8481091e0a2c05a8dc91da63b4476a92472136229a05ac03509020a2c028843507a2128c247803f01a601bc05a80d51b9a373c6e88d9f09ae0b141c340d5806a0ffc19282e31ce239cc1068dee816b0ddc21f8595161a0672037c435094601bc08183130169034e01a848105460a741458051086a0f44251848f043a09cc118871d00f6029410080d31ba60c9473b40d38b22078c1b8819c81a301d401284e103d2181406a407b886a128c139823109020a8c14e82ef0cfe01d413c846f06263f2428182010e0a495c39540678c4a073a01fc49f006b014401a8e37007e0b1c03382cf007d019e01f803500a236a471a82a700ce38cc112849300f644a47b98e39088606d46b1407b899e13346f487db1c79019e1fd8157076207ec3b28e3e807f014401a8e37006a014471d803f1c661244033807b011e102486787a310ca1eda03dc051006a38cc2488e35060e38e41528347036a13344f58d6280cf014401a803f1c66089403d8e3500a2019a03dc0511b5238ec248807b048e38e203dc491151500fe01f8051006a29dc71f403f806a014401f8067859238fa01fc03500a20fec7bd8e3d1c7636a424a8e3516ca133421e84191f920cbc81d8537038a38e417586250dc2114428d851900f627fa01ac035070600fa01ac03502ae00fc047806714ee00d472586e501a601442049019047618cc06840d388462ca4382874880cf00fc01a863307fa3d8c03380df1ba5019e22690cb207634aa01ac035059e00fa01ac03f011e00d4069821d00a2235c15280671c96406418c90e5060a2202069c03f011e00d408080d3021a29dc772410d8e5e1f7c3cf87bd188e0a9453b8e61157a3b32080c01301a729dc6c84035807e023c0698035029a10ac2ab84cb0a220ff410e8f7b059222146e98d910e7a11c413c8705227610744358f8e81a7014401f841f0646023c1fe863d0c5a19f47bd8dd31b2244ec3cf872f11521ef43ef80d301bf037c76640d381a60a2c55e8e6081a73ba47758ee5092a491a030c34501a6043201fc03f14ee018476f40d38cea1d9402380d302b60ae408086a50b820c6418982610a8a08a430587830f6206b43a7410d8cde1d94069815b0572043435083130581)) (q (ReplayFast.packedGroup 6 0x394c0268df702360ffc31483df00be016c02280d7039613042a3816f0efa1ca41908351069e3d2448b820b1235016e02683df00be0fbc003800d07f6002c8a783a306ee07440cc81650376016402d814d06be187a02fc62b03d60e9c0f98377038d0136026805f0195018e1fd816d02ce1d9a02fc04d02c6017a026c00b0c56013403c82c280bf009c0c98007001a0fec1fe800b042a2aec2ed82c3066246e402f808900bb00ec741402787fa018c013805d00ee3a2c01d83cf0712029c0d081630106285c02f405d81160b7c073862901160134198816302de01743b187288117039c005862b1eaa0794819405f842a2aec1fd83fd0c521df44ce92d70e510176003800b03ce051c066402780c6064c1fd83fd0c52009c1ee83df07c20cdc02e831f108e05f42a883c90e521cec1388c9680bb0fec02f808b0326009c1ef83e104e20f740c4806307fa18ac1ff8629235e03b46a7873d192e026c3888fd90a8a01742dc809281370f740c483ff0c5216f4187805d012701141fe83ff09f611e42db89688117009c31582ad235d017e0318027066e0f740c486290e764b246458cd1023e1cb41a6898f0de61dc202ec00d001607741b88198804f018c005862b004e0174045805f01264814100405f811601740c4806307f6002c31583ff00be08041cb83990736027c050809b01e204741aa405f804e018c003800d001618ac19881630296151c142800706ae017c21e828b062a0c2c0c4811b07f604b41088813153904b61fe880b1e46109c76b40938662058c049411d8b82224c2a284bf198e182c0d7878a813f057400682ca812705bc1b1408b804e002c315828500ba018c003800d07f60ff431482a904020cc40b1816f0e5a0d34878855103e2047464a405d8312018c00383fb07d20fbc077808b056605dc17f805900ba0574951831f029a49d2045c027001618ac1424027804e064c04582f9029204b2045c1891c160ffc76f83fd1dae133c08d83fb1d9a008c0138063032618a4045873d0e76024c100812315f60112049c00707f60ff400580ef05ee017428b809e8117064c00383fb07fa002c049812d01de0bdc02c805d0116027a096c2010d0e0e541c7870a81270afc314866506124aa4049402780c6064c003800d07f60ff431483ef0662058c0b782e90e521cb401386c50aa204748da8c94823b0fbc1fd83570c3e0ed438585c31125024e36282e880c7018c0b783ef07be001c1fe862901261cb41a688890d1a05b466481568127018c0b78007069e0d4c1a8805f025a0fec003806306a60d4402f805901e20ff423380cb069e06241f3800d001618ac0b983b5023a024c2be417387f620b20b7c00707f60ff41af83610e861d0464a41578c3e1842065c3fd0c52020c0d3872d069a15642b685d081070d7c1b0821480c7064c00383fd001618a40ab808302de046c0738f550196077c19d832b2326064c19d80e7001a002c0d6806282df020c0ab8193000e00341fe800b0c5201dc0b780e71eaa032c0ef833b035a0cac031c06324220e24100416f80ee020c0c9800d00160ffc314818103520cec67e83c3076e0f040dd81b70346165c30585e302e61c9c0a483fb000e0ff40b7418180ee020c0ab83fd001618ac31487070302065c03c8200835b002c08281bb039104161ff86290209065e006800b07fe18a40dc819903360e4405085bb020b04142cb418187fa18a438380770106055c006800b07fe0dc4055416f8e763252041c15702de0624041416f800e0ff4005862901ce083c065819703de0caa041c15707fe06043148045001618ac2db8949036a0a24902828512aa0de414f821f077a24cc394873b0105055e0c98007001618ac0268189035a048c46081bf050e05d40ab816e837f00341fe800b0c520bdc13d8201077e0f141e381be809b002c31586050552013414341ad87fe0604314804507f60ff40d682f7055a0aa410088c1077e0f1c27d87311a96222437d8771097e07044bc896912ea2594341865883830ffc2db41ad801618ac143857d07d20e3c1ca811b07fe060431480450b6e06b49648270837f0a8439881a30ade4c12031c1b91442018a0dac00b0c560a249028285076e16d20d6c951126608244a041a18342069e1a98351042906861db8fd504020e440314197800e002c1df83c10195064e31488ed005d063637b808e80df1284420874680a301bc028418b84aa1efa0c4c03500ee046a0abc3b905f20ba20a6c5730a8905161ac835d043100462228010826b3e5c35781a0823f1cec64592c90b060d343968463131d045e0798c1f05b20a242ef863b118a0f52087c2530b520864102834f05ae353201fce95007e04367838ee48207035c74340f3880a0002025c0350095034e30c80a786da3152013c02706620fd202acc79047e07643778cde802b382c053819f0802034c02a803101e6040c20080d300aa00c400f80151c8a392422782c509a646c40bf8e468207015420080d302063c4c41a84371b35040e20080d30f3a3baa079cf0b1c8616ac78840a79c16067c0478031006a00fc3d187c50f52206c0cf80550802034c07991491e2236746f380a7059e3c52079c2430482366a02ac03500a9037e03f811a802b01dc01180151b2e00c46b440cf890210d4145848f064901260249110804b0b7c1e780cf0496) (ReplayFast.packedGroup 6 0x3ec41b586d2807b023c58f80ff007a01bc1288641064e001404e8609046e0adc0638141033a06f4155409d80de0e94224844b040602740ce809f05460a94155409f8012086c140901d05aa04d204ec5f30bde031a037c3a50892112c7e6806e807b0944689800500120b5c04d86d30f1e00f415280f681370a8c1c64043805e394c018809b0086037c727409b805e394c03b8e60812b01dc76b408b81160034730867b1f4e394a049c2a30531022e02f8031009603fc0bc8cfe8113094c80c405f82263952029c00512321b6c265848f151e0a3a027cdf71d02133c02384731a3a3aec07180d6808f089c000829a801f003c023804f004210043e38051854e017a023c0470a5a37040278eb10b0e1392027c41f08aa0132010c0510cde022c028866f0f32022475880470a5a02240288093011200846e0804f1d5a10540294021809e02240328ead00a6014461580011d6238bc01081151bee01646be8153012716c475b40538112014c0c18eae811733340174089831201dc01a80510cde324c01d83ad1d15018629f8dba80a3060c02980511d5e00d408c40518112022c029804f1d5a3acc028843f0c0e30ac265848f0e4a3702028c053009e3ab475984411d6201846e0801d09be15fc294890b00a235f2030c05300020182045c08900a6013c73f8ead1d66008c220808b1d62024c6e08001124638ba049c441185e137c266857f03f23ada045c04f1d5a39fc21f857b0c0d022601a80770312324c01d406582263ab2029c275009e00bc029806500bd01ae67687ac80a70ae40ad82f3245a093c1f8815b049e0ae490b866f00a501a62498ad680cb00bc337876505623e5c15a83f1222d017e02382f31e2e0252029c765026a05c43a7878323a1013e337804f008e1d9431285930efe1d32027c25f096208f4094403d80d60b841574039806a38ba016c02f1c5d003e31b8f9c800300b42a180fb005a412416980010272014a000c2d322fa0d64016803901f6412400081b700ca063c0cd837706d60dc42cc820101260a7c1c484b3015a055400780db0eda04ec14286270e6100e601683fb0ace014a016c02d00720ed401e81d123261b2c18a8604807b000401c82d3007a01a41b8836b076a06dc02780e903ad013e000803905a600f4034837106d60ed414f81d6807b00f401c82d3005a00040db806501f620bc02782ad025e026a027c039076a01940db803d05a620bc000831d005e0c548bf809f0116030425f403d80720ed400080fb004e016480a88250246013c1b8831504020a7c01e4039800203ec01c805f004e016480a800f02ce064409180a1009d017e0168001036e019407d80a3055a017c0e8812f184e165c2cc882f235101a67cf818f0b72073202fc0fb11be00b401c80a3053e313c044805f23260ddc1618f9f031e05ac06193051fbe18a4396405f81f6237c0168039189e022400081b700be16648d493050b72165c2f3872a80bf03ec46f8069005a00e4051829f18e60ab41548c4f011206dc0328f9f03360dc413d81e104020d640b5917d00be02e404e80eb13c902e62ac81c521f21b5c3c5872a80bf237c05c809d00be3f4410185190cd502e646f80eb017211a47ef86290cd1028e0168039011200040db806501f605548bf83a3013e017c25f8fbb0eda02ec05f8fdf020a066a034c02d000206dc07d82a5058e45fc04f800f097e017e30985c1235100e60db806501f600bc4908d13054a003c414402d807200b4034835b005d00b601c83b5005a0a7c15481d6805b0ed4169805f000203ec0aa917f013e170425f8fbb0ce61db40a1802d069e2a02034c039000206dc03280fb02be01a41bb836b0402024c14f838902aa027c07480c102ea12fc31585bb204e04e40cd406982be00e40db806501f6063c0ed8687027208048558fde80730dc417e4001836e019407d867f014600047cf819b045a3dd497683bb095a17cc101816103e5000605180fb09ce19fc0328591000206548ba828910fa0aa43cb83c50402032c30b40018b2219fc07d84e707fe06dc000881900d205842524001831e0dc407d867f1436028c27380cd1b8a0a9414f80010402031401c854f02d614ec16940c5831e0dc407d867f143603346e2829f018903360c7837101f619fc50d80a304f605548bf82fb0eda03161008315030d028e07d83670cfe139c1ff81b700ca446c2b38069018a028c066818f01ce02ec13d8fc481cf186c6e240cd8186471c1bf40c5833603147ba40cb82be04e40c7839101430a7c11c409f82aa146c8bf409b8b2e309a049c1b700ca0274180917e809f06dc03280fb1f3e063c2f485970c2616e42dd82d3013a04e402791a8801f03ec0328155009e003a045c67900e248f4143836b118102260db80fb00ca33f419d8353069e0ed2041c1451f1501e6013881880c73dec06b405f804e473202dc121047a013202cc0271e55003e00780278c561a140134045808a3af42698ebe808b135c2678ec0804f009c0c980451d71013606b805c808b009c0c983fb07fa002c026811b008a0224365838901190116022804d0236009c06b8629066205bc3af4045809a046c365802703260fec1fe800b008a02241c4808d06c20d640314045804e064c026811b0d960fec1fe800b008a0164046808880b3001c00580ef0bb60162022c0270326))) (q (q (ReplayFast.packedGroup 6 0x2c0098d13080e062c12a92bf0b023f5c28e86fa800b004c7bf800b003a002c009800f003201c40318f9715f20d6c02f82d506e2009c313862b0666404c11787070009006600983170026006400580330085006600580131f2e0064009800b062e4014039401d83fe010200cc31d002700bc005c0190016021c0078eb10026133c2668df700a2014a009c019010e107c0268013047a3ae2009c0190016011c00e8071010e003c75887ad1a3a21ac75c857f08f6324c1bb802126720124027801301b10076043800f1d6200746fb84cf0032046c0058d7d007219e43f88ead08862494040802c80730064033401d8032002c73f80691d71006601c80191d5a0154043800f1d62007402240558032002c043800f1d621b9402a8df7034a133c12c80a507da015c02d8087001e3ac4267800b00e235fc03c83771d75016e0078eb1010e006437280551bee133c00581a504b20294032805787da370c3d08d5680ab002c028cc931d7100e675c8a771b81006600c8a771d71006604383fb0242003c75880391b823dec00c804588a23ada005ce6900aa3ae453b8087001e3ac40058afb1bee011411e81ed05be1f6c02881d8808b002c043800f1d62424c75b400b80aa3ae453b800b024200e400c8dc08017002c0078eb10b0e015475c8a770cfa021c20f83ed211a029408380a71bee011429c8e531e86151c02b8283054608043c0833726721d3c1e585e916cd015e17483c5066e015a005c0551d7229dc33e8637047a3d8c1f6800b211a0294053808d05460a1a02aceb9010e107c0078eb100b61f1c11e80551bee046c57d8539213e089c0068e5280ab3ae4043841f00b618dc00787c70cfa3ac403683cf05be1f6c1b6805501121df463c83030262023202ac7db05be18dc003914500a902262d284cb02d2394a016cdc1000200b2034c087083e324c034408781aa3aba040c49321420392002c005015501ce002807280fb001403e407b800a10a2020c005008101e600280ae80c7001450c405d800a237a02cc00500b1015e0029290809300140d1400f817a003c02e83ff00c5003e33f8685000a035475780491d6e015c7568dc1003a19fc1ff8eb92042003c7598eb50882126c28384891afa407c6fb404980ae3ab46e0801d01aa3abc1ff80491fae3aca024c4410091015e002807509020a74151867f0d0a0fe46e0805721be026409082011c5e04ac0678e6880af001433f86851b8212041518057055638bc0678e6919123ae202ec11b004a035402e4069840e016a033c0d70235019600e806880b700bc0264053805e040a013c027026d01160228dfa802b062400a403d8c3203ca013c0710135006e33c81168027009c135400d800a01e2004c01702210016089805300ce00140c28064800b0024029800d000a0424040801b0102002403b803d0026016a01ec08100ee001400481091dad004e040807700f60024009800d0a96364401e824106421e147eb842481030014004810900ce025a03dc00908c200347eb8631228a0cba00dcfd70035002600480531d66019c74780771dc9019e0048053006a3acc00680b48013014c045808900ce190c00981271d72002403d81331d62015c04080fe8013019c044801301163abc0048eb51d72190c093800d00f63dec73f8eb700ae021c07f40098116019c0448009196239fc217801a8117014c0338d491d710226033805300c9019e01a809100ce020e01a8e9480cf00d404881131d9a090c00980830a9600d40488127001a002401880ff1ef63bac71f80b7003e0d0c7058d9101120f940d980dd00cd022677580c91dbd020e01a80911dae00d4089808302363a2403f80310579020e01a809102263b341218083006a024400688bd1dbe2c847758ee9002a226c0588dd28107067c01a80911dad01ee0068f7b0035016e31883e51dbd014e0178005007f344c01f821b0632010e689863f053100fe31f8092807b18c41a08013024e1cec1a681b10e59004e03d803f0086004c75888431d71004e03d8043007a00fc02d80f91c5e03f47348005027e35f4009863d0356014a03dc03f033e00d401f803d01fa023c03787c7006a03e40708cab123101be01a8e8d00ee3b7a02dc05b006a09ba02dc04300c900fe006803f00c600fc0378043007a03e40328e2f1cfe016c7588481086a01ec145848f064a370202dc03f008600f407c8e2f00de3ae40048cb11d6a29dc2d38dc0807f016c0068035007e3dec01d407b8cfe088201fc03d00f6020c03b803501f2002476f83e50cfe18c4124803e810701dc12d407b80de01dc02d807b003e329203dc58712322bec84987a30996382c77587f5070901be037803d00f6012c67f407b806a03f43e3406f8086492a02dc05b007a03e4006806f012a3dec111406f80863aba02dc043006a3aba021c03d01fa053c02184831dad010e02d813d090600f40378edf064e3bac01780431a2603e40bd8159133e0b5412886e30842424a037c48319fd017e689867d01a5016e01e811301fa040401780050f4e00340048ec71d9a224431f817b097a3d947d482bf1d860c4403d84cd0575010e0048089021d00f602f800d007a107c02180ff1cc200c4861805a808705e40068cff1ec6430c7298631006a024472d403d9cae010c01a8e530116023c1d2844b0106049458f80ff007a) (ReplayFast.packedGroup 4 0x3a5433e83ad00ba01847474013801200441fe8003002601dc76f82cf0dee19fc1c59021003a3baa009c003006a042c04180028023000c01a8e8b012a000a007c0351ade01dc6c84007800600d402582e5000e0b3c0038c6d000a0214001804b001e3b5a003c0070022000c009867f00962dc400c801b003b382c7728ee9058a26943a88ecc8037000c01a811b0096382c7728ee91b220b1431e817f0056054200cc00300963baa009c0070cfe0e2c008c00300963b5a007c01f0017000c03a867f00963b3423a8ee4800f001400180350076007c03a867f00960f94318810c800b000c01a831b00ee38fa001c00b004200a4001801d000a004c6898f970022006c1008371000e0a9407a40078016004c6898f970022003c00c80068037330c00940198042000c009800b0cf2307c281801a801f1b0c2fb40078022004c010800300163e5c02f84d1005200cc01b801d000a344c0078007063208041de8e0b003201ac435802d1dbd006631f8d3b0e621c143b481b0800f002c01080130022001c10d827f1f4d004600580210052004c7cb800300be00dc00e8d13007a009c15182a504fa080419a8019046608ec7058ed71dca36440088dd2805b3bac7668cbb1ba5009e01080030026002c10b822b05010086009803f0015007600e800a8033)) (q (ReplayFast.packedGroup 3 0x2c008807f1d25002e00180350151002600180351d12000600080030012004c03b8d910012004c01184010016000c004801300ee3b7c001800900f60044009802300ee003c0064013800600d401d8d6f00f60042005c3ff0cfe408403d800b0021002600180350012046c6b7802500b23a340688dba8013000c03b8009004a3644007cedf00b203446e940098012000c03b849f1dbd002600480110046000c03b800d8006003c70580d10d3a374c0068e608013000c03b818d1b210006009801901a2006c001807708e600240088017006a0b3c77484910db61f1c00085148037000c17a80198012004400180350236) (q (ReplayFast.packedGroup 1 0x1c004800300620fec7bd8005003e002c008807701923baa003c00300620fec7bd800700dd002e001807d16420052004c003006a046c00480310166) (ReplayFast.packedGroup 0 0x2000c00480771d9a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30640 : (runProg 6 (evenMask 217) (s30640,get4 s30640 0) p30640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h41 h50 h57 h66 h85 h89 h105 h114 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u57 (R u49 (R u41 Z2901 41) 49) 57)
  have u59 := (R u57 (R u49 (R u41 Z2907 41) 49) 57)
  have u61 := (R u57 (R u49 (R u41 Z2910 41) 49) 57)
  have u25 := (R u57 (R u49 (R u41 Z2913 41) 49) 57)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s30640 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3458,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4892,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1712,Z5609,Z1712,Z1712⟩,⟨(R u48 Z2466 48),(R (R Z7119 u25 25) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z262,Z3713,Z262,Z262⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5067,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1899,Z6063,Z1899,Z1899⟩,⟨Z2734,Z7491,Z2734,Z2734⟩⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,⟨(R u96 Z1241 96),Z5242,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2029,(R (R Z6493 u25 25) u89 89),Z2029,Z2029⟩,⟨(R u122 Z2984 122),Z7783,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z634,Z4737,Z634,Z634⟩,⟨(R u32 Z1523 32),Z5397,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u41 Z2302 41),Z6809,(R u41 Z2302 41),(R u41 Z2302 41)⟩,(R u123 Z3250 123)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z957 u3 3) u17 17),Z4933,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1770,Z5692,Z1770,Z1770⟩,⟨(R u112 Z2484 112),(R (R Z7191 u25 25) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3810,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u85 Z1125 85),Z5116,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1950,(R (R Z6192 u25 25) u89 89),Z1950,Z1950⟩,⟨(R Z2782 u114 114),Z7535,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R Z509 u66 66),Z4224,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1360,Z5271,Z1360,Z1360⟩,⟨(R u112 Z2076 112),(R (R Z6520 u25 25) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u123 Z3043 123)⟩,⟨⟨Z669,Z4774,Z669,Z669⟩,⟨(R u96 Z1561 96),Z5447,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2347 u105 105),Z6891,(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3320⟩⟩,⟨⟨⟨Z156,Z3616,Z156,Z156⟩,⟨Z992,Z4970,Z992,Z992⟩,⟨Z1821,Z5778,Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z7266,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z336,Z3854,Z336,Z336⟩,⟨Z1155,Z5150,Z1155,Z1155⟩,⟨Z1972,Z6294,Z1972,Z1972⟩,⟨Z2820,Z7608,Z2820,Z2820⟩⟩,⟨⟨Z557,Z4352,Z557,Z557⟩,⟨(R u32 Z1418 32),Z5315,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u122 Z2181 122),(R Z6598 u61 61),(R u122 Z2181 122),(R u122 Z2181 122)⟩,(R u123 Z3087 123)⟩,⟨⟨Z719,Z4801,Z719,Z719⟩,⟨(R u96 Z1604 96),Z5480,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),(R (R Z6960 u25 25) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3359⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3661,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1027,Z5024,Z1027,Z1027⟩,⟨Z1860,Z5998,Z1860,Z1860⟩,⟨Z2674,(R (R (R Z7352 u25 25) u61 61) u89 89),Z2674,Z2674⟩⟩,⟨⟨Z377,Z3880,Z377,Z377⟩,⟨Z1191,Z5196,Z1191,Z1191⟩,⟨Z2007,(R (R Z6359 u25 25) u89 89),Z2007,Z2007⟩,⟨Z2841,(R (R Z7718 u25 25) u89 89),Z2841,Z2841⟩⟩,⟨⟨Z595,Z4588,Z595,Z595⟩,⟨(R u96 Z1458 96),Z5354,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),Z6750,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3182 u61 61)⟩,⟨⟨Z765,Z4840,Z765,Z765⟩,⟨(R u96 Z1645 96),Z5525,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),Z7005,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z894,Z4909,Z894,Z894⟩,⟨Z1730,Z5618,Z1730,Z1730⟩,⟨(R u112 Z2472 112),(R (R Z7124 u25 25) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z269 u5 5),Z3758,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5071,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z1920,(R Z6098 u61 61),Z1920,Z1920⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7512 u25 25) u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z475,Z4104,Z475,Z475⟩,⟨(R u96 Z1247 96),Z5253,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),(R (R Z6498 u25 25) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),Z7804,(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z646,Z4742,Z646,Z646⟩,⟨(R u32 Z1533 32),Z5419,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2329,(R (R Z6831 u25 25) u89 89),Z2329,Z2329⟩,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3534,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z967,Z4942,Z967,Z967⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5720,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2513 113),Z7206,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z309,Z3817,Z309,Z309⟩,⟨(R u85 Z1129 85),Z5132,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1956,Z6214,Z1956,Z1956⟩,⟨Z2787,(R Z7560 u61 61),Z2787,Z2787⟩⟩,⟨⟨Z518,Z4264,Z518,Z518⟩,⟨(R (R Z1383 u25 25) u59 59),Z5286,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R u57 (R u41 Z2095 41) 57),Z6535,(R u57 (R u41 Z2095 41) 57),(R u57 (R u41 Z2095 41) 57)⟩,(R u123 (R Z3047 u121 121) 123)⟩,⟨⟨Z677,Z4779,Z677,Z677⟩,⟨(R u32 Z1576 32),Z5457,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),(R (R Z6906 u25 25) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3325⟩⟩,⟨⟨⟨Z161,Z3620,Z161,Z161⟩,⟨Z1005,Z4993,Z1005,Z1005⟩,⟨Z1845,Z5891,Z1845,Z1845⟩,⟨Z2647,(R Z7289 u61 61),Z2647,Z2647⟩⟩,⟨⟨Z346,Z3861,Z346,Z346⟩,⟨Z1173,Z5165,Z1173,Z1173⟩,⟨Z1976,Z6310,Z1976,Z1976⟩,⟨Z2828,(R (R Z7692 u25 25) u89 89),Z2828,Z2828⟩⟩,⟨⟨Z561,Z4404,Z561,Z561⟩,⟨(R u32 Z1430 32),Z5321,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u41 Z2191 41),(R Z6628 u61 61),(R u41 Z2191 41),(R u41 Z2191 41)⟩,Z3141⟩,⟨⟨Z724,Z4812,Z724,Z724⟩,⟨(R u96 Z1608 96),Z5488,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2389 112),(R (R Z6983 u25 25) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3668,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1031,Z5043,Z1031,Z1031⟩,⟨Z1866,(R Z6026 u61 61),Z1866,Z1866⟩,⟨(R Z2678 u114 114),(R (R Z7412 u25 25) u89 89),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z382,Z3884,Z382,Z382⟩,⟨Z1199,Z5203,Z1199,Z1199⟩,⟨Z2015,Z6364,Z2015,Z2015⟩,⟨Z2867,(R (R (R Z7726 u25 25) u61 61) u89 89),Z2867,Z2867⟩⟩,⟨⟨Z606,Z4632,Z606,Z606⟩,⟨(R (R Z1490 u21 21) u61 61),Z5368,(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩,⟨(R u48 Z2261 48),(R Z6763 u61 61),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u122 Z3191 122)⟩,⟨⟨Z770,Z4848,Z770,Z770⟩,⟨(R u96 Z1649 96),Z5550,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),(R (R Z7042 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3495,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z908 u17 17) u50 50),Z4915,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5638,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2476 112),Z7137,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z282,Z3762,Z282,Z282⟩,⟨Z1114,Z5083,Z1114,Z1114⟩,⟨Z1930,Z6131,Z1930,Z1930⟩,⟨Z2764,(R (R Z7517 u25 25) u89 89),Z2764,Z2764⟩⟩,⟨⟨(R Z483 u9 9),Z4164,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1347,Z5260,Z1347,Z1347⟩,⟨(R u112 Z2061 112),(R (R Z6503 u25 25) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R Z7814 u61 61),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z654,Z4751,Z654,Z654⟩,⟨(R u96 Z1547 96),Z5425,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2336,(R (R (R Z6838 u25 25) u61 61) u89 89),Z2336,Z2336⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z983 u81 81),Z4946,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1799,Z5744,Z1799,Z1799⟩,⟨(R u123 (R u113 Z2603 113) 123),Z7217,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3823,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1134,Z5139,Z1134,Z1134⟩,⟨Z1962,Z6242,Z1962,Z1962⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z7580 u25 25) u89 89),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4288,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u123 Z1396 123),Z5293,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u41 Z2141 41),Z6553,(R u41 Z2141 41),(R u41 Z2141 41)⟩,(R u123 (R Z3051 u121 121) 123)⟩,⟨⟨Z688,Z4786,Z688,Z688⟩,⟨(R u32 Z1580 32),Z5466,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),(R Z6916 u61 61),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3331⟩⟩,⟨⟨⟨Z175,Z3639,Z175,Z175⟩,⟨Z1017,Z4998,Z1017,Z1017⟩,⟨Z1850,Z5962,Z1850,Z1850⟩,⟨(R (R Z2652 u50 50) u51 51),Z7316,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z350,Z3868,Z350,Z350⟩,⟨Z1181,Z5178,Z1181,Z1181⟩,⟨Z1992,Z6330,Z1992,Z1992⟩,⟨Z2833,(R (R Z7699 u25 25) u89 89),Z2833,Z2833⟩⟩,⟨⟨Z565,Z4452,Z565,Z565⟩,⟨(R u96 Z1444 96),Z5333,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u123 Z2225 123),(R Z6698 u61 61),(R u123 Z2225 123),(R u123 Z2225 123)⟩,(R Z3154 u121 121)⟩,⟨⟨Z738,Z4819,Z738,Z738⟩,⟨(R u32 Z1629 32),Z5498,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2403 48),(R (R Z6988 u25 25) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3392⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3677,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1037,Z5059,Z1037,Z1037⟩,⟨Z1870,Z6042,Z1870,Z1870⟩,⟨(R u113 Z2713 113),(R (R Z7438 u25 25) u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z392,Z3984,Z392,Z392⟩,⟨(R u32 Z1215 32),Z5217,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2020,Z6409,Z2020,Z2020⟩,⟨Z2876,Z7736,Z2876,Z2876⟩⟩,⟨⟨Z613,Z4656,Z613,Z613⟩,⟨(R u85 Z1506 85),Z5378,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2275 112),Z6796,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3208⟩,⟨⟨Z774,Z4861,Z774,Z774⟩,⟨(R u96 Z1653 96),Z5588,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),(R (R Z7084 u25 25) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3501,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4927,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5671,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2480 112),Z7159,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z293,Z3794,Z293,Z293⟩,⟨(R Z1119 u21 21),Z5100,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1940,(R Z6166 u61 61),Z1940,Z1940⟩,⟨Z2775,Z7525,Z2775,Z2775⟩⟩,⟨⟨Z497,Z4200,Z497,Z497⟩,⟨(R u122 Z1351 122),Z5264,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2070 112),(R (R Z6512 u25 25) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u123 Z3033 123)⟩,⟨⟨Z665,Z4763,Z665,Z665⟩,⟨(R u96 Z1557 96),Z5436,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2343 u105 105),Z6857,(R Z2343 u105 105),(R Z2343 u105 105)⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨Z139,Z3595,Z139,Z139⟩,⟨(R Z988 u81 81),Z4956,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1815,Z5760,Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R (R Z7242 u25 25) u89 89),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z331,Z3829,Z331,Z331⟩,⟨Z1140,Z5144,Z1140,Z1140⟩,⟨Z1968,Z6272,Z1968,Z1968⟩,⟨Z2815,(R (R (R Z7587 u25 25) u61 61) u89 89),Z2815,Z2815⟩⟩,⟨⟨Z543,Z4332,Z543,Z543⟩,⟨(R u123 Z1406 123),Z5304,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2177,Z6570,Z2177,Z2177⟩,(R Z3078 u58 58)⟩,⟨⟨Z705,Z4792,Z705,Z705⟩,⟨(R u96 Z1600 96),Z5474,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),Z6946,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3339⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3645,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1022,Z5012,Z1022,Z1022⟩,⟨Z1856,(R (R Z5986 u25 25) u89 89),Z1856,Z1856⟩,⟨Z2664,(R (R Z7345 u25 25) u89 89),Z2664,Z2664⟩⟩,⟨⟨Z354,Z3876,Z354,Z354⟩,⟨(R u85 Z1187 85),Z5184,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1997,Z6350,Z1997,Z1997⟩,⟨Z2837,(R (R Z7706 u25 25) u89 89),Z2837,Z2837⟩⟩,⟨⟨Z590,Z4556,Z590,Z590⟩,⟨(R u96 Z1451 96),Z5343,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2237 u105 105),(R (R Z6720 u25 25) u89 89),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3158⟩,⟨⟨Z749,Z4829,Z749,Z749⟩,⟨(R u32 Z1638 32),Z5514,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2407 48),Z6995,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3397⟩⟩,⟨⟨⟨Z258,Z3706,Z258,Z258⟩,⟨Z1041,Z5063,Z1041,Z1041⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6058 u25 25) u89 89),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 (R u85 Z2720 85) 113),Z7447,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4024,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1232 96),Z5231,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2025,Z6426,Z2025,Z2025⟩,⟨Z2888,Z7770,Z2888,Z2888⟩⟩,⟨⟨Z618,Z4704,Z618,Z618⟩,⟨(R Z1515 u89 89),Z5384,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2285 112),Z6802,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4871,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),Z5597,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),Z7098,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4893,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1723,Z5610,Z1723,Z1723⟩,⟨(R u48 Z2467 48),(R (R Z7120 u25 25) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z263,Z3715,Z263,Z263⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5068,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1911,Z6067,Z1911,Z1911⟩,⟨Z2748,Z7492,Z2748,Z2748⟩⟩,⟨⟨Z470,Z4088,Z470,Z470⟩,⟨(R u96 Z1242 96),Z5247,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2039 48),(R (R Z6494 u25 25) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u122 Z2985 122),Z7787,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4738,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z5398,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2304,Z6812,Z2304,Z2304⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4937,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5693,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z7202,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3811,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u85 Z1126 85),Z5118,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1951,Z6198,Z1951,Z1951⟩,⟨(R Z2783 u114 114),(R Z7538 u61 61),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R Z510 u66 66),Z4236,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1368,Z5272,Z1368,Z1368⟩,⟨(R u41 Z2084 41),(R (R (R Z6530 u25 25) u61 61) u89 89),(R u41 Z2084 41),(R u41 Z2084 41)⟩,(R u123 Z3044 123)⟩,⟨⟨Z670,Z4775,Z670,Z670⟩,⟨(R u32 Z1573 32),Z5448,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2348,Z6892,Z2348,Z2348⟩,Z3321⟩⟩,⟨⟨⟨Z158,Z3617,Z158,Z158⟩,⟨Z993,Z4979,Z993,Z993⟩,⟨Z1822,Z5879,Z1822,Z1822⟩,⟨Z2628,(R Z7271 u61 61),Z2628,Z2628⟩⟩,⟨⟨Z343,Z3858,Z343,Z343⟩,⟨Z1166,Z5152,Z1166,Z1166⟩,⟨Z1973,Z6298,Z1973,Z1973⟩,⟨Z2821,(R (R Z7688 u25 25) u89 89),Z2821,Z2821⟩⟩,⟨⟨Z558,Z4364,Z558,Z558⟩,⟨(R u32 Z1419 32),Z5317,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u122 Z2182 122),(R Z6600 u61 61),(R u122 Z2182 122),(R u122 Z2182 122)⟩,(R u123 Z3088 123)⟩,⟨⟨Z720,Z4803,Z720,Z720⟩,⟨(R u96 Z1605 96),Z5481,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),Z6961,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3663,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1028,Z5030,Z1028,Z1028⟩,⟨Z1863,Z6006,Z1863,Z1863⟩,⟨(R Z2675 u114 114),Z7364,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z378,Z3881,Z378,Z378⟩,⟨Z1192,Z5197,Z1192,Z1192⟩,⟨Z2009,(R (R Z6360 u25 25) u89 89),Z2009,Z2009⟩,⟨Z2864,(R (R Z7719 u25 25) u89 89),Z2864,Z2864⟩⟩,⟨⟨Z599,Z4596,Z599,Z599⟩,⟨Z1463,Z5356,Z1463,Z1463⟩,⟨(R u48 Z2255 48),(R (R Z6753 u25 25) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3184 u58 58)⟩,⟨⟨Z766,Z4842,Z766,Z766⟩,⟨(R u96 Z1646 96),Z5537,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),Z7012,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3489,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,Z4910,Z897,Z897⟩,⟨(R (R Z1733 u33 33) u50 50),Z5620,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R (R (R Z7127 u25 25) u61 61) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z270 u5 5),Z3759,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1095,Z5072,Z1095,Z1095⟩,⟨Z1922,Z6110,Z1922,Z1922⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7513 u25 25) u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z478,Z4124,Z478,Z478⟩,⟨Z1307,Z5254,Z1307,Z1307⟩,⟨(R u48 Z2048 48),(R (R Z6500 u25 25) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z7807 u61 61),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z647,Z4744,Z647,Z647⟩,⟨(R u32 Z1534 32),Z5421,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2330,(R (R Z6833 u25 25) u89 89),Z2330,Z2330⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z968,Z4943,Z968,Z968⟩,⟨Z1796,Z5727,Z1796,Z1796⟩,⟨(R u113 Z2516 113),Z7211,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z310,Z3818,Z310,Z310⟩,⟨(R u85 Z1130 85),Z5133,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1957,(R Z6230 u61 61),Z1957,Z1957⟩,⟨Z2797,(R Z7563 u61 61),Z2797,Z2797⟩⟩,⟨⟨Z519,Z4268,Z519,Z519⟩,⟨(R Z1385 u59 59),Z5287,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),Z6538,(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,(R u123 (R Z3048 u121 121) 123)⟩,⟨⟨Z678,Z4780,Z678,Z678⟩,⟨(R u32 Z1577 32),Z5459,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),Z6907,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3326⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3632,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1010,Z4994,Z1010,Z1010⟩,⟨Z1846,Z5895,Z1846,Z1846⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7296 u25 25) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z347,Z3863,Z347,Z347⟩,⟨(R u85 Z1175 85),Z5167,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1977,Z6314,Z1977,Z1977⟩,⟨Z2830,(R (R Z7693 u25 25) u89 89),Z2830,Z2830⟩⟩,⟨⟨Z562,Z4432,Z562,Z562⟩,⟨(R u32 Z1431 32),Z5326,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u41 Z2204 41),Z6654,(R u41 Z2204 41),(R u41 Z2204 41)⟩,Z3147⟩,⟨⟨Z735,Z4813,Z735,Z735⟩,⟨Z1624,Z5489,Z1624,Z1624⟩,⟨(R u112 Z2390 112),(R (R Z6984 u25 25) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3670,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1034,Z5045,Z1034,Z1034⟩,⟨Z1867,Z6030,Z1867,Z1867⟩,⟨(R Z2680 u114 114),(R (R Z7434 u25 25) u89 89),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z383,Z3885,Z383,Z383⟩,⟨Z1201,Z5211,Z1201,Z1201⟩,⟨Z2016,Z6378,Z2016,Z2016⟩,⟨Z2870,(R (R (R Z7729 u25 25) u61 61) u89 89),Z2870,Z2870⟩⟩,⟨⟨Z607,Z4640,Z607,Z607⟩,⟨(R u85 Z1500 85),Z5373,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2269 112),(R (R Z6768 u25 25) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3193⟩,⟨⟨Z771,Z4850,Z771,Z771⟩,⟨(R u96 Z1650 96),Z5552,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),Z7049,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3496,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z920,Z4916,Z920,Z920⟩,⟨(R (R Z1737 u33 33) u50 50),Z5658,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z7139,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z287,Z3763,Z287,Z287⟩,⟨Z1115,Z5088,Z1115,Z1115⟩,⟨Z1931,Z6134,Z1931,Z1931⟩,⟨Z2768,(R (R Z7518 u25 25) u89 89),Z2768,Z2768⟩⟩,⟨⟨(R Z484 u9 9),Z4168,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u122 Z1348 122),Z5261,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u112 Z2064 112),(R (R Z6509 u25 25) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u123 Z3030 123),(R Z7839 u61 61),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨Z656,Z4757,Z656,Z656⟩,⟨(R u96 Z1548 96),Z5429,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2337,Z6842,Z2337,Z2337⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z984 u81 81),Z4948,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1800,Z5745,Z1800,Z1800⟩,⟨(R u113 Z2604 113),(R (R Z7238 u25 25) u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3824,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1137,Z5141,Z1137,Z1137⟩,⟨Z1963,(R (R Z6250 u25 25) u89 89),Z1963,Z1963⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7582 u25 25) u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4296,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1403,Z5298,Z1403,Z1403⟩,⟨(R u41 Z2145 41),Z6554,(R u41 Z2145 41),(R u41 Z2145 41)⟩,Z3052⟩,⟨⟨Z694,Z4789,Z694,Z694⟩,⟨(R u32 Z1581 32),Z5467,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),(R (R Z6921 u25 25) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3333⟩⟩,⟨⟨⟨Z176,Z3641,Z176,Z176⟩,⟨Z1018,Z5001,Z1018,Z1018⟩,⟨Z1851,Z5970,Z1851,Z1851⟩,⟨Z2659,(R (R Z7321 u25 25) u89 89),Z2659,Z2659⟩⟩,⟨⟨Z351,Z3873,Z351,Z351⟩,⟨Z1184,Z5181,Z1184,Z1184⟩,⟨Z1993,Z6334,Z1993,Z1993⟩,⟨Z2834,(R (R Z7700 u25 25) u89 89),Z2834,Z2834⟩⟩,⟨⟨Z567,Z4468,Z567,Z567⟩,⟨(R u96 Z1445 96),Z5339,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u123 Z2232 123),(R Z6700 u61 61),(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3155⟩,⟨⟨Z739,Z4825,Z739,Z739⟩,⟨(R u32 Z1632 32),Z5508,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2404 48),(R (R (R Z6991 u25 25) u61 61) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3684,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1038,Z5060,Z1038,Z1038⟩,⟨Z1871,Z6046,Z1871,Z1871⟩,⟨(R u113 (R u85 Z2714 85) 113),(R (R Z7439 u25 25) u89 89),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z403,Z3988,Z403,Z403⟩,⟨(R u32 Z1218 32),Z5220,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2021,Z6411,Z2021,Z2021⟩,⟨Z2878,Z7737,Z2878,Z2878⟩⟩,⟨⟨Z614,Z4688,Z614,Z614⟩,⟨(R u85 Z1507 85),Z5381,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2279 112),Z6797,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3211⟩,⟨⟨Z775,Z4862,Z775,Z775⟩,⟨(R u96 Z1654 96),Z5589,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),Z7087,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3505,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4929,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5673,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2481 112),(R Z7166 u61 61),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z294 u66 66),Z3795,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1121,Z5104,Z1121,Z1121⟩,⟨Z1943,(R Z6168 u61 61),Z1943,Z1943⟩,⟨Z2776,Z7527,Z2776,Z2776⟩⟩,⟨⟨Z501,Z4204,Z501,Z501⟩,⟨(R u122 Z1352 122),Z5265,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u112 Z2071 112),(R (R Z6514 u25 25) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u123 Z3034 123)⟩,⟨⟨Z666,Z4768,Z666,Z666⟩,⟨(R u96 Z1558 96),Z5442,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2344 u105 105),(R Z6873 u61 61),(R Z2344 u105 105),(R Z2344 u105 105)⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,⟨Z989,Z4961,Z989,Z989⟩,⟨Z1817,Z5768,Z1817,Z1817⟩,⟨(R u113 Z2614 113),(R (R Z7243 u25 25) u89 89),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z332,Z3830,Z332,Z332⟩,⟨Z1141,Z5145,Z1141,Z1141⟩,⟨Z1969,Z6274,Z1969,Z1969⟩,⟨Z2817,(R Z7596 u61 61),Z2817,Z2817⟩⟩,⟨⟨Z546,Z4336,Z546,Z546⟩,⟨(R Z1407 u89 89),Z5305,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u122 Z2178 122),Z6578,(R u122 Z2178 122),(R u122 Z2178 122)⟩,(R u123 (R u122 Z3080 122) 123)⟩,⟨⟨Z706,Z4793,Z706,Z706⟩,⟨(R u96 Z1601 96),Z5475,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),(R (R Z6948 u25 25) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3351⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3647,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1023,Z5014,Z1023,Z1023⟩,⟨Z1857,(R (R Z5988 u25 25) u89 89),Z1857,Z1857⟩,⟨Z2671,(R (R Z7347 u25 25) u89 89),Z2671,Z2671⟩⟩,⟨⟨Z359,Z3877,Z359,Z359⟩,⟨(R u85 Z1188 85),Z5185,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1999,Z6351,Z1999,Z1999⟩,⟨Z2838,(R (R Z7707 u25 25) u89 89),Z2838,Z2838⟩⟩,⟨⟨Z591,Z4564,Z591,Z591⟩,⟨(R u96 Z1452 96),Z5345,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),Z6721,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z761,Z4831,Z761,Z761⟩,⟨(R u32 Z1642 32),Z5520,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),Z6997,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3399⟩⟩,⟨⟨⟨Z259,Z3707,Z259,Z259⟩,⟨(R u85 Z1070 85),Z5064,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6059 u25 25) u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2724 113),Z7448,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4028,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1235 96),Z5233,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2026,Z6430,Z2026,Z2026⟩,⟨Z2890,Z7771,Z2890,Z2890⟩⟩,⟨⟨Z621,Z4734,Z621,Z621⟩,⟨(R u32 Z1520 32),Z5385,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),(R Z6805 u61 61),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R Z3236 u59 59)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4876,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5599,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2461 48),Z7099,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4903,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1725,Z5611,Z1725,Z1725⟩,⟨(R u48 Z2468 48),(R (R Z7122 u25 25) u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z265,Z3716,Z265,Z265⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5069,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z1918,Z6082,Z1918,Z1918⟩,⟨(R (R Z2755 u50 50) u53 53),Z7495,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z471,Z4092,Z471,Z471⟩,⟨(R u96 Z1244 96),Z5248,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2041 48),(R (R Z6495 u25 25) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u122 Z2988 122),(R Z7790 u61 61),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4739,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),Z5402,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u41 Z2308 41),(R (R Z6829 u25 25) u89 89),(R u41 Z2308 41),(R u41 Z2308 41)⟩,(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4939,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5694,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),(R (R Z7204 u25 25) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z300,Z3813,Z300,Z300⟩,⟨(R u85 Z1127 85),Z5122,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1954,Z6202,Z1954,Z1954⟩,⟨(R Z2785 u114 114),Z7540,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R Z511 u66 66),Z4240,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1377,Z5277,Z1377,Z1377⟩,⟨(R u57 (R u41 Z2086 41) 57),(R (R (R Z6532 u25 25) u61 61) u89 89),(R u57 (R u41 Z2086 41) 57),(R u57 (R u41 Z2086 41) 57)⟩,(R u123 Z3045 123)⟩,⟨⟨Z671,Z4776,Z671,Z671⟩,⟨(R u32 Z1574 32),Z5452,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),Z6893,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3323⟩⟩,⟨⟨⟨Z159,Z3618,Z159,Z159⟩,⟨Z998,Z4981,Z998,Z998⟩,⟨Z1828,Z5883,Z1828,Z1828⟩,⟨Z2645,(R Z7282 u61 61),Z2645,Z2645⟩⟩,⟨⟨Z344,Z3859,Z344,Z344⟩,⟨Z1167,Z5157,Z1167,Z1167⟩,⟨Z1974,(R (R Z6306 u25 25) u89 89),Z1974,Z1974⟩,⟨Z2822,(R (R Z7689 u25 25) u89 89),Z2822,Z2822⟩⟩,⟨⟨Z559,Z4368,Z559,Z559⟩,⟨(R u32 Z1424 32),Z5318,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2184 u105 105),Z6606,(R Z2184 u105 105),(R Z2184 u105 105)⟩,(R u122 Z3092 122)⟩,⟨⟨Z721,Z4804,Z721,Z721⟩,⟨(R u96 Z1606 96),Z5482,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),Z6966,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3665,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1029,Z5031,Z1029,Z1029⟩,⟨Z1864,Z6010,Z1864,Z1864⟩,⟨(R Z2676 u114 114),Z7371,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z379,Z3882,Z379,Z379⟩,⟨Z1193,Z5198,Z1193,Z1193⟩,⟨Z2010,Z6361,Z2010,Z2010⟩,⟨Z2865,(R (R (R Z7722 u25 25) u61 61) u89 89),Z2865,Z2865⟩⟩,⟨⟨Z600,Z4604,Z600,Z600⟩,⟨Z1466,Z5357,Z1466,Z1466⟩,⟨(R u48 Z2259 48),Z6754,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u122 Z3189 122)⟩,⟨⟨Z767,Z4843,Z767,Z767⟩,⟨(R u96 Z1647 96),Z5542,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),Z7027,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3491,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z906 u17 17) u50 50),Z4911,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1734 u33 33),Z5624,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2474 112),Z7128,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z272 u5 5),Z3760,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1111,Z5077,Z1111,Z1111⟩,⟨Z1923,Z6114,Z1923,Z1923⟩,⟨Z2762,(R (R Z7514 u25 25) u89 89),Z2762,Z2762⟩⟩,⟨⟨Z479,Z4128,Z479,Z479⟩,⟨Z1324,Z5258,Z1324,Z1324⟩,⟨(R u48 Z2050 48),(R (R Z6501 u25 25) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7808,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z650,Z4745,Z650,Z650⟩,⟨(R u32 Z1535 32),Z5422,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2331,(R (R Z6834 u25 25) u89 89),Z2331,Z2331⟩,(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3542,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z969,Z4944,Z969,Z969⟩,⟨Z1797,Z5733,Z1797,Z1797⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R Z7214 u61 61),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩⟩,⟨⟨Z320,Z3820,Z320,Z320⟩,⟨(R u85 Z1131 85),Z5136,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1959,Z6234,Z1959,Z1959⟩,⟨Z2807,(R (R Z7578 u25 25) u89 89),Z2807,Z2807⟩⟩,⟨⟨Z522,Z4276,Z522,Z522⟩,⟨Z1394,Z5288,Z1394,Z1394⟩,⟨Z2136,Z6547,Z2136,Z2136⟩,(R u123 (R Z3049 u121 121) 123)⟩,⟨⟨Z679,Z4782,Z679,Z679⟩,⟨(R u32 Z1578 32),Z5464,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),Z6908,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3327⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3633,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1015,Z4996,Z1015,Z1015⟩,⟨Z1847,(R Z5951 u61 61),Z1847,Z1847⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7309 u25 25) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z348,Z3864,Z348,Z348⟩,⟨(R u85 Z1177 85),Z5170,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1989,Z6318,Z1989,Z1989⟩,⟨Z2831,(R (R (R Z7696 u25 25) u61 61) u89 89),Z2831,Z2831⟩⟩,⟨⟨Z563,Z4436,Z563,Z563⟩,⟨(R u32 Z1432 32),Z5328,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2214 u59 59),(R Z6670 u61 61),(R Z2214 u59 59),(R Z2214 u59 59)⟩,(R Z3152 u121 121)⟩,⟨⟨Z736,Z4816,Z736,Z736⟩,⟨(R u32 Z1627 32),Z5493,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2401,(R (R Z6986 u25 25) u89 89),Z2401,Z2401⟩,Z3385⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3672,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1035,Z5057,Z1035,Z1035⟩,⟨Z1868,Z6034,Z1868,Z1868⟩,⟨(R u113 Z2708 113),(R (R Z7435 u25 25) u89 89),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z385,Z3886,Z385,Z385⟩,⟨(R u32 Z1209 32),Z5212,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2018,(R (R Z6406 u25 25) u89 89),Z2018,Z2018⟩,⟨Z2872,Z7733,Z2872,Z2872⟩⟩,⟨⟨Z611,Z4644,Z611,Z611⟩,⟨(R u85 Z1501 85),Z5375,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2273 112),(R (R Z6782 u25 25) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u122 Z3201 122)⟩,⟨⟨Z772,Z4854,Z772,Z772⟩,⟨(R u96 Z1651 96),Z5558,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),(R (R Z7057 u25 25) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3498,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z931 u81 81) u114 114),Z4921,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1749,Z5665,Z1749,Z1749⟩,⟨(R u112 Z2478 112),Z7140,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z288,Z3764,Z288,Z288⟩,⟨(R Z1116 u21 21),Z5091,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1934,Z6138,Z1934,Z1934⟩,⟨Z2769,(R (R (R Z7521 u25 25) u61 61) u89 89),Z2769,Z2769⟩⟩,⟨⟨Z488,Z4172,Z488,Z488⟩,⟨(R u122 Z1349 122),Z5262,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u112 Z2065 112),(R (R Z6510 u25 25) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u123 Z3031 123),(R Z7845 u61 61),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z660,Z4759,Z660,Z660⟩,⟨(R u96 Z1549 96),Z5430,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2341,Z6844,Z2341,Z2341⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z985 u81 81),Z4951,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1812,Z5746,Z1812,Z1812⟩,⟨(R u113 Z2605 113),(R (R Z7239 u25 25) u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z328,Z3825,Z328,Z328⟩,⟨Z1138,Z5142,Z1138,Z1138⟩,⟨Z1966,(R (R Z6252 u25 25) u89 89),Z1966,Z1966⟩,⟨(R Z2812 u51 51),(R (R Z7583 u25 25) u89 89),(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨Z539,Z4308,Z539,Z539⟩,⟨(R u123 Z1404 123),Z5299,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R Z2162 u58 58),Z6555,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z697,Z4790,Z697,Z697⟩,⟨(R u32 Z1582 32),Z5472,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),(R (R Z6935 u25 25) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3335⟩⟩,⟨⟨⟨Z185,Z3642,Z185,Z185⟩,⟨Z1019,Z5003,Z1019,Z1019⟩,⟨Z1853,Z5974,Z1853,Z1853⟩,⟨Z2660,(R (R Z7343 u25 25) u89 89),Z2660,Z2660⟩⟩,⟨⟨Z352,Z3874,Z352,Z352⟩,⟨(R u85 Z1185 85),Z5182,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1994,(R Z6346 u61 61),Z1994,Z1994⟩,⟨Z2835,(R (R Z7701 u25 25) u89 89),Z2835,Z2835⟩⟩,⟨⟨Z586,Z4496,Z586,Z586⟩,⟨(R u96 Z1446 96),Z5340,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u123 Z2234 123),Z6714,(R u123 Z2234 123),(R u123 Z2234 123)⟩,(R Z3156 u121 121)⟩,⟨⟨Z740,Z4826,Z740,Z740⟩,⟨(R u32 Z1633 32),Z5511,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2405 48),Z6992,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3394⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3699,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1039,Z5061,Z1039,Z1039⟩,⟨Z1873,Z6050,Z1873,Z1873⟩,⟨(R u113 Z2718 113),(R (R Z7440 u25 25) u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z404,Z4012,Z404,Z404⟩,⟨(R u32 Z1221 32),Z5224,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2022,Z6414,Z2022,Z2022⟩,⟨Z2879,Z7742,Z2879,Z2879⟩⟩,⟨⟨Z616,Z4696,Z616,Z616⟩,⟨Z1508,Z5382,Z1508,Z1508⟩,⟨(R u112 Z2280 112),Z6798,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z777,Z4867,Z777,Z777⟩,⟨(R u96 Z1655 96),Z5591,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),Z7091,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3506,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,Z4931,Z936,Z936⟩,⟨(R (R Z1763 u66 66) u114 114),Z5679,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2482 112),(R (R Z7177 u25 25) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z295 u66 66),Z3799,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u85 Z1122 85),Z5110,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1944,Z6174,Z1944,Z1944⟩,⟨Z2780,(R Z7530 u61 61),Z2780,Z2780⟩⟩,⟨⟨(R Z506 u66 66),Z4212,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u122 Z1353 122),Z5266,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u112 Z2073 112),(R (R Z6516 u25 25) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u123 Z3035 123)⟩,⟨⟨Z667,Z4772,Z667,Z667⟩,⟨(R u96 Z1559 96),Z5444,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2345,(R Z6880 u61 61),Z2345,Z2345⟩,Z3317⟩⟩,⟨⟨⟨Z152,Z3614,Z152,Z152⟩,⟨Z990,Z4967,Z990,Z990⟩,⟨Z1818,Z5773,Z1818,Z1818⟩,⟨(R u123 (R u113 Z2615 113) 123),(R (R Z7244 u25 25) u89 89),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z333,Z3831,Z333,Z333⟩,⟨Z1147,Z5146,Z1147,Z1147⟩,⟨Z1970,Z6278,Z1970,Z1970⟩,⟨Z2818,Z7597,Z2818,Z2818⟩⟩,⟨⟨Z550,Z4344,Z550,Z550⟩,⟨Z1413,Z5306,Z1413,Z1413⟩,⟨(R u122 Z2179 122),Z6582,(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R u123 (R u122 Z3081 122) 123)⟩,⟨⟨Z707,Z4798,Z707,Z707⟩,⟨(R u96 Z1602 96),Z5476,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),Z6955,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3352⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3649,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1024,Z5015,Z1024,Z1024⟩,⟨Z1858,Z5991,Z1858,Z1858⟩,⟨Z2672,(R (R Z7348 u25 25) u89 89),Z2672,Z2672⟩⟩,⟨⟨Z365,Z3878,Z365,Z365⟩,⟨(R u85 Z1189 85),Z5186,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2004,(R (R Z6357 u25 25) u89 89),Z2004,Z2004⟩,⟨Z2839,(R (R Z7708 u25 25) u89 89),Z2839,Z2839⟩⟩,⟨⟨Z593,Z4568,Z593,Z593⟩,⟨(R u96 Z1456 96),Z5346,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),(R (R Z6737 u25 25) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z762,Z4837,Z762,Z762⟩,⟨(R u96 Z1643 96),Z5522,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2409 48),Z7001,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3412⟩⟩,⟨⟨⟨Z260,Z3708,Z260,Z260⟩,⟨(R u85 Z1072 85),Z5065,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6060 u25 25) u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7479,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4044,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1236 96),Z5236,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2027,Z6434,Z2027,Z2027⟩,⟨Z2891,Z7772,Z2891,Z2891⟩⟩,⟨⟨Z622,Z4735,Z622,Z622⟩,⟨(R u32 Z1521 32),Z5389,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),(R (R Z6807 u25 25) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u123 Z3248 123)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4878,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5603,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2462 48),Z7103,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,Z4904,Z883,Z883⟩,⟨Z1727,Z5616,Z1727,Z1727⟩,⟨(R u48 Z2471 48),(R (R Z7123 u25 25) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z268 u5 5),Z3756,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5070,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z1919,Z6086,Z1919,Z1919⟩,⟨(R (R Z2756 u50 50) u53 53),Z7497,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z472,Z4096,Z472,Z472⟩,⟨(R u96 Z1245 96),Z5250,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),(R (R Z6496 u25 25) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 Z2991 122),Z7803,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4741,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z5407,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u41 Z2313 41),(R (R Z6830 u25 25) u89 89),(R u41 Z2313 41),(R u41 Z2313 41)⟩,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3533,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4940,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5712,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2511 113),Z7205,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z308,Z3816,Z308,Z308⟩,⟨(R u85 Z1128 85),Z5127,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1955,Z6210,Z1955,Z1955⟩,⟨(R Z2786 u114 114),(R Z7545 u61 61),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z512,Z4256,Z512,Z512⟩,⟨(R (R Z1382 u25 25) u59 59),Z5280,(R (R Z1382 u25 25) u59 59),(R (R Z1382 u25 25) u59 59)⟩,⟨(R u57 (R u41 Z2089 41) 57),Z6533,(R u57 (R u41 Z2089 41) 57),(R u57 (R u41 Z2089 41) 57)⟩,(R u123 (R Z3046 u121 121) 123)⟩,⟨⟨Z676,Z4778,Z676,Z676⟩,⟨(R u32 Z1575 32),Z5453,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),Z6896,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3324⟩⟩,⟨⟨⟨Z160,Z3619,Z160,Z160⟩,⟨Z999,Z4992,Z999,Z999⟩,⟨Z1834,Z5887,Z1834,Z1834⟩,⟨Z2646,(R Z7286 u61 61),Z2646,Z2646⟩⟩,⟨⟨Z345,Z3860,Z345,Z345⟩,⟨(R Z1169 u21 21),Z5160,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1975,(R (R Z6308 u25 25) u89 89),Z1975,Z1975⟩,⟨Z2823,(R (R Z7691 u25 25) u89 89),Z2823,Z2823⟩⟩,⟨⟨Z560,Z4384,Z560,Z560⟩,⟨(R u32 Z1425 32),Z5320,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2189,Z6614,Z2189,Z2189⟩,Z3133⟩,⟨⟨Z723,Z4806,Z723,Z723⟩,⟨(R u96 Z1607 96),Z5486,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),(R (R Z6982 u25 25) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3378⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3666,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1030,Z5042,Z1030,Z1030⟩,⟨Z1865,Z6014,Z1865,Z1865⟩,⟨(R Z2677 u114 114),(R (R Z7400 u25 25) u89 89),(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z380,Z3883,Z380,Z380⟩,⟨Z1194,Z5202,Z1194,Z1194⟩,⟨Z2014,Z6363,Z2014,Z2014⟩,⟨Z2866,(R (R Z7723 u25 25) u89 89),Z2866,Z2866⟩⟩,⟨⟨Z605,Z4608,Z605,Z605⟩,⟨(R (R Z1489 u25 25) u61 61),Z5362,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u48 Z2260 48),Z6760,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u122 Z3190 122)⟩,⟨⟨Z768,Z4847,Z768,Z768⟩,⟨(R u96 Z1648 96),Z5544,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),(R Z7033 u61 61),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3493,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z907 u17 17) u50 50),Z4912,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5637,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),Z7132,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z276,Z3761,Z276,Z276⟩,⟨Z1112,Z5078,Z1112,Z1112⟩,⟨Z1924,(R (R Z6126 u25 25) u89 89),Z1924,Z1924⟩,⟨Z2763,(R (R Z7516 u25 25) u89 89),Z2763,Z2763⟩⟩,⟨⟨(R Z481 u9 9),Z4148,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R Z1333 u58 58),Z5259,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2058 112),(R (R Z6502 u25 25) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z7811 u61 61),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z651,Z4746,Z651,Z651⟩,⟨(R u96 Z1546 96),Z5424,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2335,(R (R Z6835 u25 25) u89 89),Z2335,Z2335⟩,(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z970,Z4945,Z970,Z970⟩,⟨Z1798,Z5743,Z1798,Z1798⟩,⟨(R u113 Z2602 113),(R (R Z7216 u25 25) u89 89),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3821,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1133,Z5138,Z1133,Z1133⟩,⟨Z1960,Z6238,Z1960,Z1960⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z7579 u25 25) u89 89),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z531,Z4280,Z531,Z531⟩,⟨(R u123 Z1395 123),Z5290,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u41 Z2138 41),Z6550,(R u41 Z2138 41),(R u41 Z2138 41)⟩,(R u123 Z3050 123)⟩,⟨⟨Z680,Z4785,Z680,Z680⟩,⟨(R u32 Z1579 32),Z5465,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),Z6913,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3328⟩⟩,⟨⟨⟨Z172,Z3635,Z172,Z172⟩,⟨Z1016,Z4997,Z1016,Z1016⟩,⟨Z1848,Z5958,Z1848,Z1848⟩,⟨(R (R Z2651 u50 50) u51 51),Z7311,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z349,Z3866,Z349,Z349⟩,⟨(R u85 Z1178 85),Z5173,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1990,Z6326,Z1990,Z1990⟩,⟨Z2832,(R (R Z7697 u25 25) u89 89),Z2832,Z2832⟩⟩,⟨⟨Z564,Z4444,Z564,Z564⟩,⟨(R u96 Z1440 96),Z5331,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u123 Z2223 123),(R Z6686 u61 61),(R u123 Z2223 123),(R u123 Z2223 123)⟩,(R Z3153 u121 121)⟩,⟨⟨Z737,Z4817,Z737,Z737⟩,⟨(R u32 Z1628 32),Z5497,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2402 48),(R (R Z6987 u25 25) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3675,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1036,Z5058,Z1036,Z1036⟩,⟨Z1869,Z6038,Z1869,Z1869⟩,⟨(R u113 Z2712 113),(R (R Z7436 u25 25) u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z391,Z3976,Z391,Z391⟩,⟨(R u32 Z1212 32),Z5215,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2019,(R (R Z6408 u25 25) u89 89),Z2019,Z2019⟩,⟨Z2873,Z7735,Z2873,Z2873⟩⟩,⟨⟨Z612,Z4652,Z612,Z612⟩,⟨Z1502,Z5376,Z1502,Z1502⟩,⟨(R u112 Z2274 112),(R (R Z6795 u25 25) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u122 Z3202 122)⟩,⟨⟨Z773,Z4859,Z773,Z773⟩,⟨(R u96 Z1652 96),Z5571,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),(R (R Z7071 u25 25) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3500,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4926,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1759 u114 114),Z5666,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2479 112),Z7147,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z289,Z3793,Z289,Z289⟩,⟨(R Z1117 u21 21),Z5097,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1937,Z6154,Z1937,Z1937⟩,⟨Z2774,Z7523,Z2774,Z2774⟩⟩,⟨⟨Z495,Z4192,Z495,Z495⟩,⟨Z1350,Z5263,Z1350,Z1350⟩,⟨(R u112 Z2067 112),(R (R Z6511 u25 25) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u123 Z3032 123)⟩,⟨⟨Z663,Z4760,Z663,Z663⟩,⟨(R u96 Z1556 96),Z5431,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2342 u105 105),(R Z6847 u61 61),(R Z2342 u105 105),(R Z2342 u105 105)⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z986 u81 81),Z4954,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1814,Z5754,Z1814,Z1814⟩,⟨(R u123 (R u113 Z2612 113) 123),(R (R Z7240 u25 25) u89 89),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z330,Z3827,Z330,Z330⟩,⟨Z1139,Z5143,Z1139,Z1139⟩,⟨Z1967,Z6270,Z1967,Z1967⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7584 u25 25) u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z542,Z4312,Z542,Z542⟩,⟨(R u123 Z1405 123),Z5303,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u122 Z2176 122),(R Z6566 u61 61),(R u122 Z2176 122),(R u122 Z2176 122)⟩,(R Z3077 u59 59)⟩,⟨⟨Z702,Z4791,Z702,Z702⟩,⟨(R u96 Z1599 96),Z5473,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z6938,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3337⟩⟩,⟨⟨⟨Z187,Z3644,Z187,Z187⟩,⟨Z1021,Z5007,Z1021,Z1021⟩,⟨Z1854,Z5978,Z1854,Z1854⟩,⟨Z2661,(R (R Z7344 u25 25) u89 89),Z2661,Z2661⟩⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,⟨(R u85 Z1186 85),Z5183,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1996,Z6349,Z1996,Z1996⟩,⟨Z2836,(R (R (R Z7704 u25 25) u61 61) u89 89),Z2836,Z2836⟩⟩,⟨⟨Z588,Z4536,Z588,Z588⟩,⟨(R u96 Z1450 96),Z5342,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 Z2235 123),Z6718,(R u123 Z2235 123),(R u123 Z2235 123)⟩,(R Z3157 u121 121)⟩,⟨⟨Z748,Z4828,Z748,Z748⟩,⟨(R u32 Z1636 32),Z5512,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2406 48),Z6993,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3395⟩⟩,⟨⟨⟨Z247,Z3703,Z247,Z247⟩,⟨Z1040,Z5062,Z1040,Z1040⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6057 u25 25) u89 89),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2719 113),(R (R (R Z7443 u25 25) u61 61) u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z405,Z4016,Z405,Z405⟩,⟨(R u96 Z1229 96),Z5230,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2024,Z6418,Z2024,Z2024⟩,⟨Z2887,Z7743,Z2887,Z2887⟩⟩,⟨⟨Z617,Z4700,Z617,Z617⟩,⟨(R u85 Z1512 85),Z5383,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2281 112),Z6800,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4868,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1656 96),Z5592,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),(R (R Z7096 u25 25) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3510,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z941,Z4932,Z941,Z941⟩,⟨Z1765,Z5681,Z1765,Z1765⟩,⟨(R u112 Z2483 112),Z7178,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3800,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u85 Z1124 85),Z5113,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1948,(R (R Z6190 u25 25) u89 89),Z1948,Z1948⟩,⟨(R Z2781 u114 114),Z7533,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z507 u66 66),Z4220,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R Z1354 u89 89),Z5267,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2074 112),(R (R Z6518 u25 25) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u123 Z3042 123)⟩,⟨⟨Z668,Z4773,Z668,Z668⟩,⟨(R u96 Z1560 96),Z5445,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2346 u105 105),(R (R Z6890 u25 25) u89 89),(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3319⟩⟩,⟨⟨⟨Z154,Z3615,Z154,Z154⟩,⟨Z991,Z4969,Z991,Z991⟩,⟨Z1819,Z5777,Z1819,Z1819⟩,⟨(R u123 (R u113 Z2616 113) 123),(R (R (R Z7247 u25 25) u61 61) u89 89),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z334,Z3832,Z334,Z334⟩,⟨Z1148,Z5147,Z1148,Z1148⟩,⟨Z1971,(R Z6290 u61 61),Z1971,Z1971⟩,⟨Z2819,Z7601,Z2819,Z2819⟩⟩,⟨⟨Z551,Z4348,Z551,Z551⟩,⟨(R u32 Z1414 32),Z5308,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2180,Z6586,Z2180,Z2180⟩,(R u123 (R u122 Z3082 122) 123)⟩,⟨⟨Z714,Z4799,Z714,Z714⟩,⟨(R u96 Z1603 96),Z5477,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),(R Z6958 u61 61),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3357⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3651,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1025,Z5020,Z1025,Z1025⟩,⟨Z1859,Z5994,Z1859,Z1859⟩,⟨Z2673,(R (R Z7349 u25 25) u89 89),Z2673,Z2673⟩⟩,⟨⟨Z374,Z3879,Z374,Z374⟩,⟨(R u85 Z1190 85),Z5192,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2006,(R (R Z6358 u25 25) u89 89),Z2006,Z2006⟩,⟨Z2840,(R (R (R Z7711 u25 25) u61 61) u89 89),Z2840,Z2840⟩⟩,⟨⟨Z594,Z4584,Z594,Z594⟩,⟨(R u96 Z1457 96),Z5353,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),Z6742,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z764,Z4839,Z764,Z764⟩,⟨(R u96 Z1644 96),Z5523,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),Z7004,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3417⟩⟩,⟨⟨⟨Z261,Z3710,Z261,Z261⟩,⟨(R u85 Z1077 85),Z5066,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6062,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 (R u85 Z2726 85) 113),(R (R Z7490 u25 25) u89 89),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4060,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R u96 Z1238 96),Z5238,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2028,(R Z6446 u61 61),Z2028,Z2028⟩,⟨Z2892,Z7782,Z2892,Z2892⟩⟩,⟨⟨Z628,Z4736,Z628,Z628⟩,⟨(R u32 Z1522 32),Z5390,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,Z6808,Z2295,Z2295⟩,(R u123 Z3249 123)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4879,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5608,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2465 48),(R (R Z7118 u25 25) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30640 ok30640)
